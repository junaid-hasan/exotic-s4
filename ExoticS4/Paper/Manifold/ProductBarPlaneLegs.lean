module

public import ExoticS4.Paper.Manifold.ProductBarPlaneDisk
public import ExoticS4.Paper.Manifold.ProductBarPlaneStraighten
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph

/-! # Simultaneous parametrization of the four self legs

Choose a single positive width for both self collars. The adjustments
about zero and one have disjoint supports inside the outer leg, so the
three prescribed parametrizations hold simultaneously on each pair of
pants (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

/-- The standard parametrized circles at the finite punctures
(X l.649–656). -/
@[expose] def finiteLeg (b : Bool) (u : Circle) := label b + (1 / 4 : ℂ) * (u : ℂ)

private theorem leg_dist (b : Bool) (u : Circle) : ‖finiteLeg b u - label b‖ = 1 / 4 := by
  norm_num [finiteLeg, norm_mul]

private theorem far {z : ℂ} {b c : Bool} (h : b ≠ c) (hz : ‖z - label b‖ < 1 / 3) :
    1 / 3 ≤ ‖z - label c‖ := by
  have he : ‖label b - label c‖ = 1 := by
    cases b <;> cases c <;> simp_all [label]
  have ht := dist_triangle (label b) z (label c)
  rw [dist_eq_norm, dist_comm (label b) z, dist_eq_norm, dist_eq_norm, he] at ht
  linarith

private theorem combine (f : Bool → Circle → ℂ)
    (h : ∀ b, ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (j : Bool),
      ψ (label b) = label b ∧
      (∀ w : ℂ, 1 / 3 ≤ ‖w - label b‖ → ψ w = w) ∧
      ∀ u : Circle, ψ (f b u) = finiteLeg b (angle j u)) :
    ∃ (ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (j : Bool → Bool),
      (∀ b, ψ (label b) = label b) ∧
      (∀ w : ℂ, ‖w‖ = 2 → ψ w = w) ∧
      ∀ b u, ψ (f b u) = finiteLeg b (angle (j b) u) := by
  choose ψ j h0 hfix he using h
  have close (b) (u) : ‖f b u - label b‖ < 1 / 3 := by
    by_contra! hn
    have e := he b u
    rw [hfix b _ hn] at e
    rw [e, leg_dist] at hn
    norm_num at hn
  refine ⟨(ψ true).trans (ψ false), j, ?_, ?_, ?_⟩
  · intro b
    have hl (b c) : ψ b (label c) = label c := by
      by_cases hbc : c = b
      · exact hbc.symm ▸ h0 b
      · exact hfix _ _ (far hbc (by simp))
    change ψ false (ψ true _) = _
    rw [hl, hl]
  · intro w hw
    have hf (b) : ψ b w = w := by
      apply hfix
      have hh : ‖label b‖ ≤ 1 := by cases b <;> simp [label]
      linarith [norm_sub_norm_le w (label b)]
    exact (congrArg (ψ false) (hf true)).trans (hf false)
  · intro b u
    change ψ false (ψ true _) = _
    cases b
    · rw [hfix true _ (far (by decide : false ≠ true) (close false u)), he]
    · rw [he, hfix false _ (far (by decide : true ≠ false) (by rw [leg_dist]; norm_num))]

namespace MarkedPlane

variable (m : MarkedPlane)

/-- The side of each self collar in the indicated disk, in disk
coordinates (X l.1619–1624). -/
@[expose] def selfPoint (i b : Bool) (u : Circle) (t : ℝ) : ℂ :=
  side i (m.p (level b (sign i b) u t))

private theorem selfPoint_small (i b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : Circle, ‖m.selfPoint i b u t‖ < Real.exp (-2) := by
  have h : ‖point m.r i b‖ < Real.exp (-2) := by
    unfold point
    split
    · rw [norm_zero]; exact Real.exp_pos _
    · rw [Complex.norm_real, Real.norm_of_nonneg m.pos.le]
      exact m.small
  exact (m.ends i b).eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds h))

/-- The expanded disk with the two self legs and the outer leg prescribed
pointwise at the given height (X l.649–656, 1619–1624). -/
structure LegDisk (m : MarkedPlane) (t : ℝ) (i : Bool) where
  /-- Expansion of this disk to the plane with both finite legs fixed (X l.649–656). -/
  e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞
  /-- Choice of angular orientation on each finite leg (X l.649–656). -/
  j : Bool → Bool
  source : e.source = ball 0 1
  target : e.target = univ
  points : ∀ b, e (point m.r i b) = label b
  outer : ∀ u : Circle, e (Real.exp (-1) • (u : ℂ)) = 2 * (u : ℂ)
  legs : ∀ b u, e (m.selfPoint i b u t) = finiteLeg b (angle (j b) u)

private theorem legDisk_eventually (i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Nonempty (LegDisk m t i) := by
  obtain ⟨e, hs, ht, hp, ho⟩ := m.exists_disk i
  have h (b) : AtEnd (e ∘ (side i ∘ m.p)) b (sign i b) (label b) := by
    rw [← hp]
    exact (m.ends i b).comp (e.isLocalDiffeomorphAt _ _ _ (hs.symm ▸ m.point_mem i b))
  filter_upwards [eventually_all.mpr (fun b => (h b).straighten)] with t h
  obtain ⟨ψ, j, hψ, hf, he⟩ := combine (fun b u => e (m.selfPoint i b u t)) h
  refine ⟨⟨e.trans ψ.toPartialDiffeomorph, j, ?_, ?_, ?_, ?_, he⟩⟩
  · change e.source ∩ e ⁻¹' univ = _
    rw [hs, preimage_univ, inter_univ]
  · change univ ∩ ψ.symm ⁻¹' e.target = _
    rw [ht, preimage_univ, inter_univ]
  · intro b
    exact (congrArg ψ (hp b)).trans (hψ b)
  · intro u
    exact (congrArg ψ (ho u)).trans (hf _ (by simp))

/-- A common collar width, with both pairs of pants normalized at the
signed half-width and the whole closed collar outside the middle annulus
(X l.649–656, 1619–1624). -/
structure Width (m : MarkedPlane) where
  /-- The common width of the two self collars (X l.1619–1624). -/
  δ : ℝ
  pos : 0 < δ
  /-- Coordinates on each side matching all legs at half-width (X l.649–656). -/
  disks : ∀ i, LegDisk m (δ / 2) i
  small : ∀ i b (u : Circle), ∀ t ∈ Ioc 0 δ, ‖m.selfPoint i b u t‖ < Real.exp (-2)

theorem exists_width : Nonempty (Width m) := by
  have h := (eventually_all.mpr (fun i => eventually_all.mpr (m.selfPoint_small i))).and
    (eventually_all.mpr m.legDisk_eventually)
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨⟨δ, hδ, fun i => Classical.choice
    ((hd ⟨half_pos hδ, (half_lt_self hδ).le⟩).2 i),
    fun i b u _ ht => (hd ht).1 i b u⟩⟩

end MarkedPlane
end ExoticS4.KnotBar.ProductBar.Plane
