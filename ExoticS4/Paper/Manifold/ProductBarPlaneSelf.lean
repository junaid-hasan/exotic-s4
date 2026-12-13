module

public import ExoticS4.Paper.Manifold.ProductBarPlane
import all ExoticS4.Paper.Manifold.ProductBarPantsLegs
import all ExoticS4.Paper.Manifold.ProductBarPlaneBand

/-! # Smooth coordinates at the four ends of the cut product bar

In the self collars the radial coordinate tends to zero on both sides.
The angular direction is reversed at the positive level so that the
same complex disk can be used on both sides (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open private selfCollarAngle selfCollarAxial mem_selfCuffCollar_pants
  from ExoticS4.Paper.Manifold.ProductBarPantsLegs

/-- Radial variable in both self collars (X l.649–656). -/
def radius (t : ℝ) : ℝ := Real.exp (selfCollarAxial t)

theorem radius_pos (t) : 0 < radius t := Real.exp_pos _

private theorem angle_tendsto : Tendsto selfCollarAngle (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous selfCollarAngle :=
    continuous_const.mul (continuous_subtypeVal.comp externalHeightDiffeomorph.continuous)
  have h0 : selfCollarAngle 0 = 0 := by
    simp [selfCollarAngle, externalHeightDiffeomorph_val]
  simpa only [h0] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem sin_positive : ∀ᶠ t in 𝓝[>] 0, 0 < Real.sin (selfCollarAngle t) := by
  filter_upwards [angle_tendsto.eventually (gt_mem_nhds Real.pi_pos), self_mem_nhdsWithin]
    with t h ht
  apply Real.sin_pos_of_pos_of_lt_pi _ h
  rw [selfCollarAngle, externalHeightDiffeomorph_val]
  exact mul_pos (by positivity) (div_pos (Real.arctan_pos.mpr ht) Real.pi_div_two_pos)

theorem radius_tendsto : Tendsto radius (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t => Real.sin (selfCollarAngle t)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp angle_tendsto,
      sin_positive⟩
  have hc : Tendsto (fun t => 1 + Real.cos (selfCollarAngle t)) (𝓝[>] 0) (𝓝 (1 + 1)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_cos.tendsto 0).comp angle_tendsto)
  have h := hc.neg.neg_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hs)
  apply Real.tendsto_exp_atBot.comp
  apply h.congr'
  filter_upwards [sin_positive] with t ht
  change -(1 + Real.cos (selfCollarAngle t)) * (Real.sin (selfCollarAngle t))⁻¹ =
    -Real.sin (selfCollarAngle t) / (1 - Real.cos (selfCollarAngle t))
  have he := Real.sin_sq_add_cos_sq (selfCollarAngle t)
  have hn : 1 - Real.cos (selfCollarAngle t) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at he
    nlinarith
  field_simp
  nlinarith

theorem radius_eventually {P : ℂ → Prop} (hp : ∀ᶠ w in 𝓝 (0 : ℂ), P w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : Circle, P (radius t • (u : ℂ)) := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hε)] with t ht
  intro u
  exact he (by simpa [norm_smul, Real.norm_of_nonneg (radius_pos t).le] using ht)

/-- A point approaching one of the four ends. The angular parameter is
inverted on the positive side of each original self cuff (X l.649–656). -/
@[expose] def level (b s : Bool) (u : Circle) (t : ℝ) : RoundedBoundary :=
  selfCuffCollar b ((if s then u⁻¹ else u), if s then t else -t)

theorem level_mem (b s : Bool) (u : Circle) {t : ℝ} (ht : 0 < t) :
    level b s u t ∈ sheet b :=
  mem_selfCuffCollar_pants _ _ (by split <;> simp [ht.ne'])

theorem level_cut (b s : Bool) (u : Circle) {t : ℝ} (ht : 0 < t) :
    level b s u t ∈ cut := sheet_subset_cut b (level_mem _ s u ht)

theorem level_outside (d : Coordinates) (b s : Bool) (u : Circle) (t : ℝ) :
    level b s u t ∉ d.band := by
  intro h
  have h' : level b s u t ∈ (externalStrip : Set RoundedBoundary) := by
    rw [← externalCuffCollar_target]
    obtain ⟨p, _, he⟩ := h
    rw [← he]
    exact externalCuffCollar.map_source (by simp)
  refine disjoint_left.mp (selfStrip_disjoint_externalStrip b) ?_ h'
  rw [← selfCuffCollar_target]
  exact (selfCuffCollar b).map_source (by simp)

end ExoticS4.KnotBar.ProductBar.Plane
