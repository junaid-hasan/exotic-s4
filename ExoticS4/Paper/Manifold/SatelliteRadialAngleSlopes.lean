import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import ExoticS4.Paper.Manifold.SatelliteSmoothRadialModel

/-!
# Exact end-pants slopes as smooth functions of the meridian angle

Write the meridian argument as `w = Circle.exp θ`, so `Re w = cos θ`.  The outer radius of the
end-pants half about the strand `b` (X l.652–656, 864–883) is `1 / max (A θ) (B θ)` with

* `A θ = 1 / rim b θ`, where `rim true θ = √(cos² θ + 3) - cos θ` and `rim false θ = 2` are the
  distances from the strand center to the circle of radius two;
* `B θ = -2 cos θ` for `b = true` and `B θ = 2 cos θ` for `b = false`, the signed slope of the
  separating chord `Re z = 1/2`.

(`SatelliteRadialAngle` identifies these with `RadialCollar.rimRadius`, `RadialCollar.chord`
and `EndPantsAnnuli.outerRadius` at `Circle.exp θ`.)

Both slopes are smooth in `θ`, `0 < A θ ≤ 1` and `B θ ≤ 2`.  With the concrete cutoff of
`SmoothRadialModel` the radius `(θ, t) ↦ radial cutoff (A θ) (B θ) t` is smooth jointly in
`(θ, t)` for `t < 1`, and its inverse `(θ, r) ↦ radiusInv b θ r` is smooth jointly in `(θ, r)`
for `1/4 < r < outerSlopeRadius b θ`.  Where the cutoff vanishes the radius is exactly `1/4 + t/8`
and the inverse is exactly `8 (r - 1/4)`.  Nothing is claimed at `t = 1`.
-/

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace EndPantsAnnuli
namespace RadialAngle

open SmoothRadialModel

/-- Distance from the center of strand `b` to the circle of radius two along the ray of
angle `θ`. -/
def rim (b : Bool) (θ : ℝ) : ℝ := if b then √(Real.cos θ ^ 2 + 3) - Real.cos θ else 2

/-- First slope: reciprocal of the distance to the radius-two circle. -/
def slopeA (b : Bool) (θ : ℝ) : ℝ := 1 / rim b θ

/-- Second slope: signed slope of the separating chord `Re z = 1/2`. -/
def slopeB (b : Bool) (θ : ℝ) : ℝ := if b then -2 * Real.cos θ else 2 * Real.cos θ

/-- The outer radius `1 / max (A θ) (B θ)`. -/
def outerSlopeRadius (b : Bool) (θ : ℝ) : ℝ := 1 / max (slopeA b θ) (slopeB b θ)

theorem re_circleExp (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_re θ

/-- `rim b θ` in terms of `Re w`, `w = Circle.exp θ` (the form of `RadialCollar.rimRadius`). -/
theorem rim_eq_re (b : Bool) (θ : ℝ) :
    rim b θ = if b then √(((Circle.exp θ : Circle) : ℂ).re ^ 2 + 3) -
      ((Circle.exp θ : Circle) : ℂ).re else 2 := by
  rw [re_circleExp]; rfl

/-- `slopeB b θ` in terms of `Re w`, `w = Circle.exp θ` (the form of `RadialCollar.chord`). -/
theorem slopeB_eq_re (b : Bool) (θ : ℝ) :
    slopeB b θ = if b then -2 * ((Circle.exp θ : Circle) : ℂ).re
      else 2 * ((Circle.exp θ : Circle) : ℂ).re := by
  rw [re_circleExp]; rfl

theorem one_le_rim (b : Bool) (θ : ℝ) : 1 ≤ rim b θ := by
  cases b
  · norm_num [rim]
  · have h1 := Real.cos_le_one θ
    have hs := Real.sq_sqrt (show 0 ≤ Real.cos θ ^ 2 + 3 by positivity)
    have hn := Real.sqrt_nonneg (Real.cos θ ^ 2 + 3)
    simp only [rim, ite_true]
    nlinarith [sq_nonneg (√(Real.cos θ ^ 2 + 3) - 1 - Real.cos θ)]

theorem slopeA_pos (b : Bool) (θ : ℝ) : 0 < slopeA b θ :=
  one_div_pos.mpr (by linarith [one_le_rim b θ])

theorem slopeA_le_one (b : Bool) (θ : ℝ) : slopeA b θ ≤ 1 := by
  rw [slopeA, div_le_one (by linarith [one_le_rim b θ])]; exact one_le_rim b θ

theorem slopeA_le_two (b : Bool) (θ : ℝ) : slopeA b θ ≤ 2 :=
  (slopeA_le_one b θ).trans one_le_two

theorem slopeB_le_two (b : Bool) (θ : ℝ) : slopeB b θ ≤ 2 := by
  have h1 := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos θ
  cases b <;> simp only [slopeB, Bool.false_eq_true, ite_false, ite_true] <;> linarith

theorem contDiff_rim {n : ℕ∞} (b : Bool) : ContDiff ℝ n (rim b) := by
  have hc : ContDiff ℝ n Real.cos := Real.contDiff_cos
  cases b
  · have h : rim false = fun _ => 2 := by funext θ; simp [rim]
    rw [h]; exact contDiff_const
  · have h : rim true = fun θ => √(Real.cos θ ^ 2 + 3) - Real.cos θ := by
      funext θ; simp [rim]
    rw [h]
    exact (((hc.pow 2).add contDiff_const).sqrt (fun θ => by positivity)).sub hc

/-- **Smooth first slope.** -/
theorem contDiff_slopeA {n : ℕ∞} (b : Bool) : ContDiff ℝ n (slopeA b) :=
  contDiff_const.div (contDiff_rim b) (fun θ => by linarith [one_le_rim b θ])

/-- **Smooth second slope.** -/
theorem contDiff_slopeB {n : ℕ∞} (b : Bool) : ContDiff ℝ n (slopeB b) := by
  have hc : ContDiff ℝ n Real.cos := Real.contDiff_cos
  cases b
  · have h : slopeB false = fun θ => 2 * Real.cos θ := by funext θ; simp [slopeB]
    rw [h]; exact contDiff_const.mul hc
  · have h : slopeB true = fun θ => -2 * Real.cos θ := by funext θ; simp [slopeB]
    rw [h]; exact contDiff_const.mul hc

/-- The map `(θ, s) ↦ (A θ, B θ, s)` is smooth. -/
theorem contDiff_slopes {n : ℕ∞} (b : Bool) :
    ContDiff ℝ n (fun p : ℝ × ℝ => (slopeA b p.1, slopeB b p.1, p.2)) :=
  ((contDiff_slopeA b).comp contDiff_fst).prodMk
    (((contDiff_slopeB b).comp contDiff_fst).prodMk contDiff_snd)

/-! ### The forward radius -/

/-- Radius at angle `θ` and collar parameter `t`, for the concrete cutoff. -/
def radius (b : Bool) (θ t : ℝ) : ℝ := radial cutoff (slopeA b θ) (slopeB b θ) t

/-- **Joint smoothness of the radius** at every point with `t < 1`. -/
theorem contDiffAt_radius {n : ℕ∞} (b : Bool) {θ t : ℝ} (ht : t < 1) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => radius b p.1 p.2) (θ, t) := by
  have h := (contDiffAt_radial (n := n) (p := (slopeA b θ, slopeB b θ, t)) contDiff_cutoff
    (slopeA_pos b θ) ht).comp (θ, t) ((contDiff_slopes (n := n) b).contDiffAt)
  exact h

theorem contDiffOn_radius {n : ℕ∞} (b : Bool) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => radius b p.1 p.2) (Set.univ ×ˢ Set.Ioo 0 1) :=
  fun p hp => (contDiffAt_radius (θ := p.1) b hp.2.2).contDiffWithinAt

theorem radius_zero (b : Bool) (θ : ℝ) : radius b θ 0 = 1 / 4 := radial_zero cutoff_zero

theorem radius_one (b : Bool) (θ : ℝ) : radius b θ 1 = outerSlopeRadius b θ :=
  radial_one cutoff_one

/-- **Exact inner expression.**  Where the cutoff vanishes the radius is `1/4 + t/8`. -/
theorem radius_of_le (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ≤ 1 / 3) :
    radius b θ t = 1 / 4 + t / 8 :=
  radial_of_chi_eq_zero (cutoff_eq_zero ht)

theorem radius_strictMonoOn (b : Bool) (θ : ℝ) : StrictMonoOn (radius b θ) (Set.Icc 0 1) :=
  radial_strictMonoOn (slopeA_pos b θ) (by linarith [slopeA_le_two b θ])
    (by linarith [slopeB_le_two b θ]) (fun t _ => cutoff_nonneg t) (monotone_cutoff.monotoneOn _)

theorem radius_mem_Icc (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radius b θ t ∈ Set.Icc (1 / 4) (outerSlopeRadius b θ) :=
  radial_mem_Icc (slopeA_pos b θ) (by linarith [slopeA_le_two b θ])
    (by linarith [slopeB_le_two b θ]) (fun t _ => cutoff_nonneg t)
    (monotone_cutoff.monotoneOn _) cutoff_zero cutoff_one ht

/-- The derivative in `t` is at least `1/8` on `(0,1)`. -/
theorem one_eighth_le_deriv_radius (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 8 ≤ deriv (radius b θ) t :=
  one_eighth_le_deriv_radial_cutoff (slopeA_pos b θ) (by linarith [slopeA_le_two b θ])
    (by linarith [slopeB_le_two b θ]) ht

/-! ### The inverse radius -/

/-- The collar parameter of radius `r` at angle `θ`: the inverse of `radius b θ` on `[0,1]`. -/
def radiusInv (b : Bool) (θ r : ℝ) : ℝ := radialInv cutoff (slopeA b θ) (slopeB b θ) r

theorem radiusInv_radius (b : Bool) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radiusInv b θ (radius b θ t) = t :=
  radialInv_radial (slopeA_pos b θ) (by linarith [slopeA_le_two b θ])
    (by linarith [slopeB_le_two b θ]) (fun t _ => cutoff_nonneg t)
    (monotone_cutoff.monotoneOn _) ht

theorem radiusInv_mem_and_radius (b : Bool) (θ : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (1 / 4 : ℝ) (outerSlopeRadius b θ)) :
    radiusInv b θ r ∈ Set.Icc (0 : ℝ) 1 ∧ radius b θ (radiusInv b θ r) = r := by
  obtain ⟨t, ht, rfl⟩ := radial_surjOn (B := slopeB b θ)
    (contDiff_cutoff (n := 0)).continuous (slopeA_pos b θ) cutoff_zero cutoff_one hr
  change radiusInv b θ (radius b θ t) ∈ _ ∧ radius b θ (radiusInv b θ (radius b θ t)) = _
  rw [radiusInv_radius b θ ht]
  exact ⟨ht, rfl⟩

/-- **Joint smoothness of the inverse radius** at every point with
`1/4 < r < outerSlopeRadius b θ`. -/
theorem contDiffAt_radiusInv {n : ℕ∞} (b : Bool) {θ r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 4 : ℝ) (outerSlopeRadius b θ)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => radiusInv b p.1 p.2) (θ, r) :=
  (contDiffAt_radialInv_cutoff_joint_of_le_two (n := n) (slopeA_pos b θ) (slopeA_le_two b θ)
    (slopeB_le_two b θ) hr).comp (θ, r) (contDiff_slopes b).contDiffAt

theorem contDiffOn_radiusInv {n : ℕ∞} (b : Bool) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => radiusInv b p.1 p.2)
      {p | 1 / 4 < p.2 ∧ p.2 < outerSlopeRadius b p.1} :=
  fun p hp => (contDiffAt_radiusInv (θ := p.1) (r := p.2) b hp).contDiffWithinAt

/-- **Exact inner expression of the inverse.**  For `1/4 ≤ r ≤ 1/4 + 1/24` the collar parameter
is `8 (r - 1/4)`. -/
theorem radiusInv_of_le (b : Bool) (θ : ℝ) {r : ℝ} (h0 : 1 / 4 ≤ r) (h1 : r ≤ 1 / 4 + 1 / 24) :
    radiusInv b θ r = 8 * (r - 1 / 4) := by
  have ht : 8 * (r - 1 / 4) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : radius b θ (8 * (r - 1 / 4)) = r := by
    rw [radius_of_le b θ (by linarith)]; ring
  conv_lhs => rw [← hp]
  exact radiusInv_radius b θ ht

end RadialAngle
end EndPantsAnnuli
end ExoticS4.KnotBar.Satellite.MarkedSatellite
