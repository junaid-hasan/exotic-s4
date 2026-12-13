import ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli
import ExoticS4.Paper.Manifold.SatelliteSmoothRadialModel

/-!
# Scalar radial profile versus the actual end-pants radii

For the satellite end-pants halves (X, lines 652–656 and 864–883),
`EndPantsAnnuli.outerRadius b w = 1 / max (1/D) c` where `D = diskRadius b w` is the
radius-two rim distance and `c = chordSlope b w` is the signed real-part slope.  Hence the
scalar profile `radial χ (1/D) c` of `SmoothRadialModel` (slopes `A = 1/D`, `B = c`)
has outer endpoint exactly `outerRadius b w`, inner endpoint `1/4`, and equals the linear
profile `1/4 + t/8` where the cutoff vanishes.  Note `A = 1/D ≤ 1`, not `1/2`: the
literal `A = 1/2` would give `min 2 (1/c)`, which differs from the true outer radius
whenever the rim binds before the chord and `D < 2`.

Every radius up to `outerRadius` lies in the sector (closed disk of radius two and closed
half-plane).
-/

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace EndPantsAnnuli
namespace RadialCollar

open SmoothRadialModel

/-- Radius-two rim distance on the ray of argument `w` (mirror of the private `diskRadius`). -/
def rimRadius (b : Bool) (w : Circle) : ℝ :=
  if b then √((w : ℂ).re ^ 2 + 3) - (w : ℂ).re else 2

/-- Signed real-part slope of the chord (mirror of the private `chordSlope`). -/
def chord (b : Bool) (w : Circle) : ℝ :=
  if b then -2 * (w : ℂ).re else 2 * (w : ℂ).re

theorem re_abs_le (w : Circle) : |(w : ℂ).re| ≤ 1 := by
  have h := Complex.abs_re_le_norm (w : ℂ)
  rwa [Circle.norm_coe] at h

theorem one_le_rimRadius (b : Bool) (w : Circle) : 1 ≤ rimRadius b w := by
  cases b
  · norm_num [rimRadius]
  · have h1 := (abs_le.mp (re_abs_le w)).2
    have hs := Real.sq_sqrt (show 0 ≤ (w : ℂ).re ^ 2 + 3 by positivity)
    have hn := Real.sqrt_nonneg ((w : ℂ).re ^ 2 + 3)
    simp only [rimRadius, ite_true]
    nlinarith [sq_nonneg (√((w : ℂ).re ^ 2 + 3) - 1 - (w : ℂ).re)]

theorem chord_le_two (b : Bool) (w : Circle) : chord b w ≤ 2 := by
  have h := abs_le.mp (re_abs_le w)
  cases b <;> simp only [chord, Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- The actual outer radius is the reciprocal of the max of `1/D` and the chord slope. -/
theorem outerRadius_eq (b : Bool) (w : Circle) :
    outerRadius b w = 1 / max (1 / rimRadius b w) (chord b w) := rfl

theorem rimInv_pos (b : Bool) (w : Circle) : 0 < 1 / rimRadius b w :=
  one_div_pos.mpr (by linarith [one_le_rimRadius b w])

theorem rimInv_le_one (b : Bool) (w : Circle) : 1 / rimRadius b w ≤ 1 := by
  rw [div_le_one (by linarith [one_le_rimRadius b w])]; exact one_le_rimRadius b w

/-- The radial profile of the end pants for cutoff `χ`. -/
def profile (χ : ℝ → ℝ) (b : Bool) (w : Circle) : ℝ → ℝ :=
  radial χ (1 / rimRadius b w) (chord b w)

/-- Exact inner endpoint. -/
theorem profile_zero {χ : ℝ → ℝ} (hχ : χ 0 = 0) (b : Bool) (w : Circle) :
    profile χ b w 0 = 1 / 4 := radial_zero hχ

/-- Exact outer endpoint: the original outer radius. -/
theorem profile_one {χ : ℝ → ℝ} (hχ : χ 1 = 1) (b : Bool) (w : Circle) :
    profile χ b w 1 = outerRadius b w := by
  rw [outerRadius_eq]; exact radial_one hχ

/-- Inner linear agreement on any set where the cutoff vanishes. -/
theorem profile_eqOn_of_chi_zero {χ : ℝ → ℝ} {S : Set ℝ} (h : ∀ s ∈ S, χ s = 0)
    (b : Bool) (w : Circle) : Set.EqOn (profile χ b w) (fun s => 1 / 4 + s / 8) S :=
  radial_eqOn_of_chi_zero h

/-- The profile is strictly increasing on `[0,1]`.  The chord slope `chord b w` is used
unmodified (it may be negative); only `0 < 1/D ≤ 2` and `chord b w ≤ 2` enter. -/
theorem profile_strictMonoOn {χ : ℝ → ℝ}
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (b : Bool) (w : Circle) : StrictMonoOn (profile χ b w) (Set.Icc 0 1) :=
  radial_strictMonoOn (rimInv_pos b w) (by linarith [rimInv_le_one b w])
    (by linarith [chord_le_two b w]) hχ0 hχ

/-- The profile stays in `[1/4, outerRadius b w]` on `[0,1]`, with the unmodified chord
slope. -/
theorem profile_mem_Icc {χ : ℝ → ℝ}
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) (b : Bool) (w : Circle) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    profile χ b w t ∈ Set.Icc (1 / 4) (outerRadius b w) := by
  rw [outerRadius_eq]
  exact radial_mem_Icc (rimInv_pos b w) (by linarith [rimInv_le_one b w])
    (by linarith [chord_le_two b w]) hχ0 hχ hχ₀ hχ₁ ht

/-- Radius-two disk bound on the sector. -/
theorem norm_ray_le_two (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ rimRadius b w) : ‖ray b w r‖ ≤ 2 := by
  cases b
  · simp only [ray, center, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      Circle.norm_coe, mul_one]
    simpa [rimRadius] using h
  · have hw : Complex.normSq (w : ℂ) = 1 := by
      rw [← Complex.sq_norm, Circle.norm_coe, one_pow]
    have hsq : ‖ray true w r‖ ^ 2 = 1 + r ^ 2 + 2 * r * (w : ℂ).re := by
      rw [ray, center, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
        Complex.normSq_ofReal, hw]
      simp
      ring
    have hs := Real.sq_sqrt (show 0 ≤ (w : ℂ).re ^ 2 + 3 by positivity)
    have hab := (abs_lt.mp (show |(w : ℂ).re| < √((w : ℂ).re ^ 2 + 3) by
      have hn := Real.sqrt_nonneg ((w : ℂ).re ^ 2 + 3)
      rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (w : ℂ).re])).1
    simp only [rimRadius, ite_true] at h
    have hp : 0 < r + (w : ℂ).re + √((w : ℂ).re ^ 2 + 3) := by linarith
    have hh : ‖ray true w r‖ ^ 2 - 4 ≤ 0 := by
      have : ‖ray true w r‖ ^ 2 - 4 =
          (r - (√((w : ℂ).re ^ 2 + 3) - (w : ℂ).re)) *
            (r + (w : ℂ).re + √((w : ℂ).re ^ 2 + 3)) := by
        rw [hsq]; nlinarith
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
    nlinarith [norm_nonneg (ray true w r)]

/-- Half-plane membership on the sector. -/
theorem inHalf_ray (b : Bool) (w : Circle) {r : ℝ}
    (h : r * chord b w ≤ 1) : inHalf b (ray b w r) := by
  cases b <;> simp [chord, inHalf, ray, center] at h ⊢ <;> linarith

/-- Exact sector containment: every radius in `[0, outerRadius]` lies in the closed radius-two
disk and the closed half-plane of the strand. -/
theorem sector_contained (b : Bool) (w : Circle) {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ outerRadius b w) : ‖ray b w r‖ ≤ 2 ∧ inHalf b (ray b w r) := by
  have hm := lt_of_lt_of_le (rimInv_pos b w) (le_max_left (1 / rimRadius b w) (chord b w))
  rw [outerRadius_eq, le_div_iff₀ hm, mul_max_of_nonneg _ _ hr, max_le_iff] at h
  refine ⟨norm_ray_le_two b w hr ?_, inHalf_ray b w (by linarith [h.2])⟩
  have hd : 0 < rimRadius b w := by linarith [one_le_rimRadius b w]
  have := h.1
  rwa [← mul_div_assoc, mul_one, div_le_iff₀ hd, one_mul] at this

end RadialCollar
end EndPantsAnnuli
end ExoticS4.KnotBar.Satellite.MarkedSatellite
