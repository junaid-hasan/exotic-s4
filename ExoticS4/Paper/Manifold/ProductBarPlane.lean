module

public import ExoticS4.Paper.Manifold.ProductBarPlaneSmooth
import all ExoticS4.Paper.Manifold.ProductBarPlaneBand

/-! # The plane with three finite punctures from the cut along the two self cuffs

On bar 45 the open surface cut along the two self circles admits a single
smooth planar parametrization. The three finite punctures are zero, the
scale factor and its reciprocal; infinity is the fourth end of the
corresponding punctured sphere (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

/-- The finite part of the four-punctured sphere with reciprocal
nonzero punctures (X l.649–656). -/
def region (k : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ∀ b, side b z ≠ k}

theorem mem_region {z : ℂ} {k : ℝ} :
    z ∈ region k ↔ z ≠ 0 ∧ z ≠ (k : ℂ) ∧ z ≠ (k : ℂ)⁻¹ := by
  simp only [region, mem_ofPred_eq, Bool.forall_bool, side_false, side_true,
    Ne, inv_eq_iff_eq_inv]
  tauto

theorem side_region {z : ℂ} {k : ℝ} (b : Bool) : side b z ∈ region k ↔ z ∈ region k := by
  cases b <;> simp [region, Bool.forall_bool, and_comm]

theorem cut_open : IsOpen cut := by
  rw [cut, ThetaBand.selfCut_eq]
  exact (externalCuffCollar.open_target.union (roundedPantsChart true).open_source).union
    (roundedPantsChart false).open_source

namespace Coordinates

local instance : Nonempty RoundedBoundary := ⟨selfCuff true 1⟩

variable (d : Coordinates)

private theorem unique_side {b c : Bool} {z : ℂ} (hz : z ≠ 0)
    (hb : ‖side b z‖ < Real.exp (-d.a)) (hc : ‖side c z‖ < Real.exp (-d.a)) :
    b = c := by
  have ha := Real.exp_lt_one_iff.mpr (neg_neg_of_pos d.ha)
  have h : ¬ (‖z‖ < 1 ∧ ‖z⁻¹‖ < 1) := by
    rintro ⟨h1, h2⟩
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hz)] at h2
    exact h1.not_ge h2.le
  cases b <;> cases c
  · rfl
  · exact (h ⟨hc.trans ha, hb.trans ha⟩).elim
  · exact (h ⟨hb.trans ha, hc.trans ha⟩).elim
  · rfl

private theorem coord_small {b : Bool} {x} (hx : x ∈ sheet b) (hb : x ∉ d.band) :
    ‖side b (d.coord x)‖ < Real.exp (-d.a) := by
  rw [d.coord_sheet hx hb, side_side]
  exact (d.outside_iff hx).mp hb

private theorem coord_ne_zero {x} (hx : x ∈ cut) : d.coord x ≠ 0 := by
  by_cases h : x ∈ d.band
  · obtain ⟨p, ⟨_, hp⟩, rfl⟩ := h
    rw [d.coord_band p (abs_le.mpr hp)]
    exact d.polar_bij.mapsTo (mem_univ _)
  rcases (d.cases_cut hx).resolve_left h with ht | hf
  · rw [d.coord_sheet ht h]
    exact side_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr d.hk.ne')
      (d.map_sheet _ ht).1)
  · rw [d.coord_sheet hf h]
    exact side_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr d.hk.ne')
      (d.map_sheet _ hf).1)

private theorem coord_small_iff {b : Bool} {x} (hx : x ∈ cut) :
    ‖side b (d.coord x)‖ < Real.exp (-d.a) ↔ x ∈ sheet b ∧ x ∉ d.band := by
  refine ⟨fun h => ?_, fun h => d.coord_small h.1 h.2⟩
  have hb : x ∉ d.band := by
    rintro ⟨p, ⟨_, hp⟩, rfl⟩
    rw [d.coord_band p (abs_le.mpr hp)] at h
    exact h.not_ge ((d.polar_range p).mp (abs_le.mpr hp) b)
  refine ⟨?_, hb⟩
  rcases (d.cases_cut hx).resolve_left hb with h' | h'
  all_goals
    rw [d.unique_side (d.coord_ne_zero hx) h (d.coord_small h' hb)]
    exact h'

theorem coord_map : MapsTo d.coord cut (region d.k) := by
  intro x hx
  refine ⟨d.coord_ne_zero hx, fun b he => ?_⟩
  have h : ‖side b (d.coord x)‖ < Real.exp (-d.a) := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg d.hk.le]
    exact d.k_small
  obtain ⟨hs, hb⟩ := (d.coord_small_iff hx).mp h
  rw [d.coord_sheet hs hb, side_side] at he
  exact (d.map_sheet b hs).2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr d.hk.ne')
    (he.trans (mul_one _).symm))

private theorem inj_sheet {b : Bool} {x y} (hx : x ∈ sheet b) (hb : x ∉ d.band)
    (hy : y ∈ cut) (h : d.coord x = d.coord y) : x = y := by
  obtain ⟨hy, hyb⟩ := (d.coord_small_iff (b := b) hy).mp (h ▸ d.coord_small hx hb)
  rw [d.coord_sheet hx hb, d.coord_sheet hy hyb] at h
  exact (d.p b).toOpenPartialHomeomorph.injOn ((d.source b).symm ▸ hx) ((d.source b).symm ▸ hy)
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr d.hk.ne') (side_injective b h))

theorem coord_inj : InjOn d.coord cut := by
  intro x hx y hy h
  by_cases hxb : x ∈ d.band
  · by_cases hyb : y ∈ d.band
    · obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hxb
      obtain ⟨q, ⟨_, hq⟩, rfl⟩ := hyb
      rw [d.coord_band p (abs_le.mpr hp), d.coord_band q (abs_le.mpr hq)] at h
      exact congrArg externalCuffCollar (d.polar_bij.injOn (mem_univ _) (mem_univ _) h)
    rcases (d.cases_cut hy).resolve_left hyb with ht | ht <;>
      exact (d.inj_sheet ht hyb hx h.symm).symm
  rcases (d.cases_cut hx).resolve_left hxb with ht | ht <;> exact d.inj_sheet ht hxb hy h

private theorem surj_sheet {z : ℂ} (hz : z ∈ region d.k) (b : Bool)
    (hb : ‖side b z‖ < Real.exp (-d.a)) : z ∈ d.coord '' cut := by
  have hk := Complex.ofReal_ne_zero.mpr d.hk.ne'
  let w := side b z / (d.k : ℂ)
  have hw : w ∈ (d.p b).target := by
    rw [d.target]
    exact ⟨div_ne_zero (side_ne_zero.mpr hz.1) hk, mt (div_eq_one_iff_eq hk).mp (hz.2 b)⟩
  let x := (d.p b).symm w
  have hx : x ∈ sheet b := (d.source b) ▸ (d.p b).map_target hw
  have he : (d.k : ℂ) * d.p b x = side b z := by
    rw [show d.p b x = w from (d.p b).right_inv hw]
    exact mul_div_cancel₀ _ hk
  have ho := (d.outside_iff hx).mpr (by rw [he]; exact hb)
  exact ⟨x, sheet_subset_cut b hx, by rw [d.coord_sheet hx ho, he, side_side]⟩

theorem coord_image : d.coord '' cut = region d.k := by
  refine Subset.antisymm d.coord_map.image_subset ?_
  intro z hz
  by_cases h : ∃ b, ‖side b z‖ < Real.exp (-d.a)
  · exact d.surj_sheet hz h.choose h.choose_spec
  push Not at h
  obtain ⟨p, _, rfl⟩ := d.polar_bij.surjOn (show z ∈ ({0}ᶜ : Set ℂ) from hz.1)
  exact ⟨externalCuffCollar p, external_subset_cut (externalCuffCollar.map_source (by simp)),
    d.coord_band p ((d.polar_range p).mpr h)⟩

/-- Given compatible sheet and annulus coordinates, construct a smooth
planar parametrization of the twice-cut surface, with the two punctures
on each sheet recorded (X l.649–656, 1619–1624). -/
def plane : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞ :=
  d.local_coord.partialDiffeomorphOfInjOn cut_open d.coord_inj

@[simp] theorem plane_source : d.plane.source = cut := by simp [plane]

@[simp] theorem plane_target : d.plane.target = region d.k := by
  simp only [plane, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, d.coord_image]

theorem plane_apply (x) : d.plane x = d.coord x := by simp [plane]

end Coordinates
end ExoticS4.KnotBar.ProductBar.Plane
