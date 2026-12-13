import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smoothed radial profile for the end-pants annulus

Scalar model for smoothing the radial coordinate of the satellite end-pants halves
(X, lines 652–656 and 864–883).  For real slopes `A, B` the smoothed maximum
`softmax δ A B = (A + B + √((A-B)² + δ²)) / 2` is smooth for `δ > 0`, lies between
`max A B` and `max A B + δ/2`, and is nondecreasing in `δ`.  The radial profile
`radial χ A B t = 1/4 + t/8 + χ t * (1 / softmax (1-t) A B - 3/8)`
is strictly increasing on `[0,1]` from `1/4` to `1 / max A B` when `0 < A`, `max A B ≤ 13/6`
(that is, when the outer radius is at least `6/13`) and `χ` is a nondecreasing
cutoff with `χ 0 = 0`, `χ 1 = 1`.  No sign condition on `B` is needed: positivity of the
smoothed maximum comes from `A ≤ softmax δ A B`.  The cap `13/6` is what keeps
`1 / softmax (1-t) A B ≥ 3/8`: `softmax (1-t) A B ≤ 13/6 + (1-t)/2 ≤ 8/3`.  It exceeds `2`
strictly, so slopes equal to `2` are interior to the admissible range.

Besides monotonicity, positivity and the endpoint values, the derivative in `t` is shown to be
at least `1/8` on `(0,1)` for a `C¹` cutoff, and a concrete smooth cutoff built from
`Real.smoothTransition` is given.  Smoothness
in `(A, B, t)` holds for `t < 1` (where `δ = 1 - t > 0`); at `t = 1` and `A = B` the
profile is still conical, so no global smoothness is claimed.

For a continuous cutoff the profile is a homeomorphism `[0,1] ≃ₜ [1/4, 1/max A B]`
(`radialHomeomorph`), and for a `Cⁿ` cutoff, `n ≥ 1`, its inverse `radialInv` is `Cⁿ` on the
open interval `(1/4, 1/max A B)` (`contDiffOn_radialInv`).  By the implicit function theorem
the inverse is also `Cⁿ` jointly in `(A, B, y)` at every point with `0 < A < 13/6`,
`B < 13/6`, `y ∈ (1/4, 1/max A B)` (`contDiffAt_radialInv_joint`), in particular at every
point with `0 < A ≤ 2`, `B ≤ 2` (`contDiffAt_radialInv_joint_of_le_two`).
-/

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SmoothRadialModel

/-- Smoothed maximum of two reals. -/
def softmax (δ A B : ℝ) : ℝ := (A + B + Real.sqrt ((A - B) ^ 2 + δ ^ 2)) / 2

theorem le_softmax_left (δ A B : ℝ) : A ≤ softmax δ A B := by
  have h : |A - B| ≤ Real.sqrt ((A - B) ^ 2 + δ ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
  unfold softmax; linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem le_softmax_right (δ A B : ℝ) : B ≤ softmax δ A B := by
  have h : |A - B| ≤ Real.sqrt ((A - B) ^ 2 + δ ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
  unfold softmax; linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem softmax_le {δ A B M : ℝ} (hδ : 0 ≤ δ) (hA : A ≤ M) (hB : B ≤ M) :
    softmax δ A B ≤ M + δ / 2 := by
  have hs : Real.sqrt ((A - B) ^ 2 + δ ^ 2) ≤ |A - B| + δ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (A - B), sq_abs (A - B), mul_nonneg (abs_nonneg (A - B)) hδ]
  have habs : |A - B| ≤ 2 * M - A - B := by
    rw [abs_le]; constructor <;> linarith
  unfold softmax; linarith

theorem softmax_mono {δ δ' : ℝ} (A B : ℝ) (h0 : 0 ≤ δ) (h : δ ≤ δ') :
    softmax δ A B ≤ softmax δ' A B := by
  unfold softmax
  have : Real.sqrt ((A - B) ^ 2 + δ ^ 2) ≤ Real.sqrt ((A - B) ^ 2 + δ' ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem softmax_zero (A B : ℝ) : softmax 0 A B = max A B := by
  unfold softmax
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total A B with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- The smoothed radial profile. -/
def radial (χ : ℝ → ℝ) (A B t : ℝ) : ℝ :=
  1 / 4 + t / 8 + χ t * (1 / softmax (1 - t) A B - 3 / 8)

section
variable {χ : ℝ → ℝ} {A B : ℝ}

/-- The smoothed maximum is positive as soon as one slope is; `B` may be negative. -/
theorem softmax_pos (hA : 0 < A) (δ : ℝ) : 0 < softmax δ A B :=
  lt_of_lt_of_le hA (le_softmax_left δ A B)

/-- The inverse softmax stays above `3/8` when both slopes are at most `13/6`:
`softmax (1-t) A B ≤ 13/6 + (1-t)/2 ≤ 8/3`. -/
theorem three_eighths_le (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 3 / 8 ≤ 1 / softmax (1 - t) A B := by
  rw [le_div_iff₀ (softmax_pos hA _)]
  have := softmax_le (δ := 1 - t) (by linarith [ht.2]) hA2 hB2
  linarith [ht.1]

/-- The smoothed reciprocal is nondecreasing in `t`. -/
theorem inv_softmax_mono (hA : 0 < A) {s t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hst : s ≤ t) :
    1 / softmax (1 - s) A B ≤ 1 / softmax (1 - t) A B :=
  one_div_le_one_div_of_le (softmax_pos hA _)
    (softmax_mono A B (by linarith [ht.2]) (by linarith))

/-- The profile is strictly increasing on `[0,1]`.  Only `0 < A` is needed; the second
slope `B` may be zero or negative. -/
theorem radial_strictMonoOn (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1)) :
    StrictMonoOn (radial χ A B) (Set.Icc 0 1) := by
  intro s hs t ht hst
  unfold radial
  have h1 : χ s ≤ χ t := hχ hs ht hst.le
  have h2 := inv_softmax_mono (B := B) hA ht hst.le
  have h3 := three_eighths_le hA hA2 hB2 hs
  have : χ s * (1 / softmax (1 - s) A B - 3 / 8) ≤ χ t * (1 / softmax (1 - t) A B - 3 / 8) :=
    mul_le_mul h1 (by linarith) (by linarith) (hχ0 t ht)
  linarith

theorem radial_zero (hχ : χ 0 = 0) : radial χ A B 0 = 1 / 4 := by
  simp [radial, hχ]

theorem radial_one (hχ : χ 1 = 1) : radial χ A B 1 = 1 / max A B := by
  simp only [radial, hχ, sub_self, softmax_zero]
  ring

/-- Positivity and the exact cuff and outer levels. -/
theorem radial_mem_Icc (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radial χ A B t ∈ Set.Icc (1 / 4) (1 / max A B) := by
  have hm := (radial_strictMonoOn hA hA2 hB2 hχ0 hχ).monotoneOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · simpa [radial_zero hχ₀] using hm h0 ht ht.1
  · simpa [radial_one hχ₁] using hm ht h1 ht.2

end

/-- Joint smoothness of `radial` in `(A, B, t)` at any point with
`0 < A`, `t < 1` (no sign condition on `B`).  Says nothing at `t = 1`. -/
theorem contDiffAt_radial {n : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    {p : ℝ × ℝ × ℝ} (hA : 0 < p.1) (ht : p.2.2 < 1) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radial χ q.1 q.2.1 q.2.2) p := by
  have h1 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.1) p :=
    contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have h4 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => 1 - q.2.2) p :=
    contDiffAt_const.sub h3
  -- the square-root argument is positive because `1 - t > 0`
  have hd : 0 < 1 - p.2.2 := by linarith
  have hpos : 0 < (p.1 - p.2.1) ^ 2 + (1 - p.2.2) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hd 2)
  have hsq : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ => Real.sqrt ((q.1 - q.2.1) ^ 2 + (1 - q.2.2) ^ 2)) p :=
    (((h1.sub h2).pow 2).add (h4.pow 2)).sqrt hpos.ne'
  have hS : ContDiffAt ℝ n
      (fun q : ℝ × ℝ × ℝ => softmax (1 - q.2.2) q.1 q.2.1) p := by
    change ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      (q.1 + q.2.1 + Real.sqrt ((q.1 - q.2.1) ^ 2 + (1 - q.2.2) ^ 2)) / 2) p
    exact ((h1.add h2).add hsq).div_const 2
  -- softmax ≥ A > 0, so the reciprocal is fine
  have hS0 : softmax (1 - p.2.2) p.1 p.2.1 ≠ 0 :=
    (lt_of_lt_of_le hA (le_softmax_left _ _ _)).ne'
  have hχt : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => χ q.2.2) p :=
    hχ.contDiffAt.comp p h3
  change ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
    1/4 + q.2.2/8 + χ q.2.2 * (1 / softmax (1 - q.2.2) q.1 q.2.1 - 3/8)) p
  exact (contDiffAt_const.add (h3.div_const 8)).add
    (hχt.mul ((contDiffAt_const.div hS hS0).sub contDiffAt_const))

/-- Joint version on the open domain. -/
theorem contDiffOn_radial {n : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => radial χ q.1 q.2.1 q.2.2)
      {q | 0 < q.1 ∧ q.2.2 < 1} :=
  fun _ hq => (contDiffAt_radial hχ hq.1 hq.2).contDiffWithinAt

/-- One-parameter version, for the annulus application. -/
theorem contDiffAt_radial_t {n : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    {A B t : ℝ} (hA : 0 < A) (ht : t < 1) :
    ContDiffAt ℝ n (radial χ A B) t := by
  have hf : ContDiffAt ℝ n (fun s : ℝ => (A, B, s)) t := by
    have ha : ContDiffAt ℝ n (fun _ : ℝ => A) t := contDiffAt_const
    have hb : ContDiffAt ℝ n (fun _ : ℝ => B) t := contDiffAt_const
    have hi : ContDiffAt ℝ n (fun s : ℝ => s) t := contDiffAt_id
    exact ha.prodMk (hb.prodMk hi)
  have hc := (contDiffAt_radial (p := (A, B, t)) hχ hA ht).comp t hf
  exact hc

theorem contDiffOn_radial_t {n : ℕ∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    {A B : ℝ} (hA : 0 < A) :
    ContDiffOn ℝ n (radial χ A B) (Set.Iio 1) :=
  fun _ ht => (contDiffAt_radial_t hχ hA ht).contDiffWithinAt

/-- Exact linear formula wherever the cutoff vanishes. -/
theorem radial_of_chi_eq_zero {χ : ℝ → ℝ} {A B t : ℝ} (h : χ t = 0) :
    radial χ A B t = 1/4 + t/8 := by
  simp [radial, h]

theorem radial_eqOn_of_chi_zero {χ : ℝ → ℝ} {A B : ℝ} {S : Set ℝ}
    (h : ∀ s ∈ S, χ s = 0) :
    Set.EqOn (radial χ A B) (fun s => 1/4 + s/8) S :=
  fun _ hs => radial_of_chi_eq_zero (h _ hs)

/-! ### Lower bound `1/8` on the derivative

The profile is the linear function `1/4 + t/8` plus the correction term
`χ t * (1 / softmax (1 - t) A B - 3/8)`.  The correction term is monotone on `[0,1]`,
so its derivative is nonnegative at interior points, and the derivative of the profile is
at least `1/8` on `(0,1)`.  In particular it does not vanish there, which is what the
inverse function theorem needs to invert the radial coordinate smoothly. -/

/-- The correction term of the radial profile. -/
def correction (χ : ℝ → ℝ) (A B t : ℝ) : ℝ :=
  χ t * (1 / softmax (1 - t) A B - 3 / 8)

theorem radial_eq_add_correction (χ : ℝ → ℝ) (A B t : ℝ) :
    radial χ A B t = 1 / 4 + t / 8 + correction χ A B t := rfl

section
variable {χ : ℝ → ℝ} {A B : ℝ}

/-- The correction term is nondecreasing on `[0,1]`. -/
theorem correction_monotoneOn (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1)) :
    MonotoneOn (correction χ A B) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have h2 := inv_softmax_mono (B := B) hA ht hst
  have h3 := three_eighths_le hA hA2 hB2 hs
  exact mul_le_mul (hχ hs ht hst) (by linarith) (by linarith) (hχ0 t ht)

/-- The derivative of the correction term is nonnegative on `(0,1)`. -/
theorem deriv_correction_nonneg (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ deriv (correction χ A B) t := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact (correction_monotoneOn hA hA2 hB2 hχ0 hχ).derivWithin_nonneg

/-- The derivative of the profile at `t < 1` is `1/8` plus that of the correction term. -/
theorem hasDerivAt_radial (hχ : ContDiff ℝ 1 χ) (hA : 0 < A) {t : ℝ} (ht : t < 1) :
    HasDerivAt (radial χ A B) (1 / 8 + deriv (correction χ A B) t) t := by
  have hr : DifferentiableAt ℝ (radial χ A B) t :=
    (contDiffAt_radial_t (n := 1) hχ hA ht).differentiableAt one_ne_zero
  have hc : DifferentiableAt ℝ (correction χ A B) t := by
    have : correction χ A B = fun s => radial χ A B s - (1 / 4 + s / 8) := by
      funext s; rw [radial_eq_add_correction]; ring
    rw [this]; exact hr.sub (by fun_prop)
  have hlin : HasDerivAt (fun s : ℝ => 1 / 4 + s / 8) (1 / 8) t := by
    simpa using ((hasDerivAt_id t).div_const 8).const_add (1 / 4)
  exact hlin.add hc.hasDerivAt

/-- **Derivative bound.**  On `(0,1)` the derivative of the profile is at least `1/8`.
Only `0 < A` is needed; `B` may be zero or negative. -/
theorem one_eighth_le_deriv_radial (hχ' : ContDiff ℝ 1 χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6) (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 1 / 8 ≤ deriv (radial χ A B) t := by
  rw [(hasDerivAt_radial hχ' hA ht.2).deriv]
  linarith [deriv_correction_nonneg hA hA2 hB2 hχ0 hχ ht]

theorem deriv_radial_pos (hχ' : ContDiff ℝ 1 χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6) (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < deriv (radial χ A B) t := by
  linarith [one_eighth_le_deriv_radial hχ' hA hA2 hB2 hχ0 hχ ht]

end

/-! ### A concrete cutoff

`cutoff t = Real.smoothTransition (3 t - 1)` is smooth, nondecreasing, takes values in
`[0,1]`, vanishes on `t ≤ 1/3` and equals `1` on `t ≥ 2/3`. -/

/-- A smooth nondecreasing cutoff, `0` on `(-∞, 1/3]` and `1` on `[2/3, ∞)`. -/
def cutoff (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

theorem contDiff_cutoff {n : ℕ∞} : ContDiff ℝ n cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem monotone_cutoff : Monotone cutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := Real.smoothTransition.nonneg _

theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff vanishes on a neighbourhood of `0`. -/
theorem cutoff_eventuallyEq_zero : cutoff =ᶠ[nhds 0] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
  exact cutoff_eq_zero (le_of_lt ht)

/-- The cutoff equals `1` on a neighbourhood of `1`. -/
theorem cutoff_eventuallyEq_one : cutoff =ᶠ[nhds 1] fun _ => 1 := by
  filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
  exact cutoff_eq_one (le_of_lt ht)

/-- The derivative bound for the concrete cutoff. -/
theorem one_eighth_le_deriv_radial_cutoff {A B : ℝ} (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 8 ≤ deriv (radial cutoff A B) t :=
  one_eighth_le_deriv_radial contDiff_cutoff hA hA2 hB2 (fun t _ => cutoff_nonneg t)
    (monotone_cutoff.monotoneOn _) ht

/-! ### The closed interval homeomorphism

For a continuous cutoff the profile is continuous on all of `ℝ`, including the outer
endpoint `t = 1` (the smoothed maximum is continuous in `δ`, and positive since `A > 0`).
By the intermediate value theorem and strict monotonicity it maps `[0,1]` bijectively onto
`[1/4, 1/max A B]`, and a continuous bijection from a compact space to a Hausdorff space is a
homeomorphism. -/

theorem continuous_softmax_delta (A B : ℝ) : Continuous fun δ : ℝ => softmax δ A B := by
  unfold softmax; fun_prop

theorem continuous_radial {χ : ℝ → ℝ} (hχ : Continuous χ) {A B : ℝ} (hA : 0 < A) :
    Continuous (radial χ A B) := by
  have hS : Continuous fun t : ℝ => softmax (1 - t) A B :=
    (continuous_softmax_delta A B).comp (continuous_const.sub continuous_id)
  have hinv : Continuous fun t : ℝ => 1 / softmax (1 - t) A B :=
    continuous_const.div hS fun t => (softmax_pos hA _).ne'
  unfold radial
  exact (continuous_const.add (continuous_id.div_const 8)).add
    (hχ.mul (hinv.sub continuous_const))

section
variable {χ : ℝ → ℝ} {A B : ℝ}

/-- The profile maps `[0,1]` onto `[1/4, 1/max A B]`. -/
theorem radial_surjOn (hχc : Continuous χ) (hA : 0 < A) (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) :
    Set.SurjOn (radial χ A B) (Set.Icc 0 1) (Set.Icc (1 / 4) (1 / max A B)) := by
  have h := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_radial hχc (B := B) hA).continuousOn
  rwa [radial_zero hχ₀, radial_one hχ₁] at h

/-- The profile as a bijection `[0,1] → [1/4, 1/max A B]`. -/
def radialEquiv (hχc : Continuous χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) :
    Set.Icc (0 : ℝ) 1 ≃ Set.Icc (1 / 4 : ℝ) (1 / max A B) :=
  Equiv.ofBijective
    (fun t => ⟨radial χ A B t, radial_mem_Icc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁ t.property⟩)
    ⟨fun s t hst => Subtype.ext
        ((radial_strictMonoOn hA hA2 hB2 hχ0 hχ).injOn
          s.property t.property (congrArg Subtype.val hst)),
      fun y => by
        obtain ⟨t, ht, hty⟩ := radial_surjOn (B := B) hχc hA hχ₀ hχ₁ y.property
        exact ⟨⟨t, ht⟩, Subtype.ext hty⟩⟩

/-- **Closed interval homeomorphism.**  The profile is a homeomorphism
`[0,1] ≃ₜ [1/4, 1/max A B]` for `0 < A ≤ 13/6`, `B ≤ 13/6` (`B` may be negative). -/
def radialHomeomorph (hχc : Continuous χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (1 / 4 : ℝ) (1 / max A B) :=
  (radialEquiv hχc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁).toHomeomorphOfContinuousClosed
    (by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_radial hχc hA).comp continuous_subtypeVal)
    (by
      refine Continuous.isClosedMap ?_
      refine Continuous.subtype_mk ?_ _
      exact (continuous_radial hχc hA).comp continuous_subtypeVal)

theorem radialHomeomorph_apply (hχc : Continuous χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) (t : Set.Icc (0 : ℝ) 1) :
    (radialHomeomorph hχc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁ t : ℝ) = radial χ A B t := rfl

/-! ### Smoothness of the inverse on the open interval -/

/-- The inverse of the profile on `[0,1]`, as a function on `ℝ`. -/
def radialInv (χ : ℝ → ℝ) (A B : ℝ) : ℝ → ℝ := Function.invFunOn (radial χ A B) (Set.Icc 0 1)

theorem radialInv_radial (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : radialInv χ A B (radial χ A B t) = t :=
  (radial_strictMonoOn hA hA2 hB2 hχ0 hχ).injOn.leftInvOn_invFunOn ht

/-- `radialInv` is the inverse of the closed interval homeomorphism. -/
theorem radialHomeomorph_symm_apply (hχc : Continuous χ) (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6) (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) (y : Set.Icc (1 / 4 : ℝ) (1 / max A B)) :
    ((radialHomeomorph hχc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁).symm y : ℝ) = radialInv χ A B y := by
  set h := radialHomeomorph hχc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁
  have hy : radial χ A B (h.symm y) = y := by
    rw [← radialHomeomorph_apply hχc hA hA2 hB2 hχ0 hχ hχ₀ hχ₁, h.apply_symm_apply]
  rw [← hy, radialInv_radial hA hA2 hB2 hχ0 hχ (h.symm y).property]

/-- **Smooth inverse.**  For a `Cⁿ` cutoff, `n ≥ 1`, the inverse of the profile is `Cⁿ` on the
open interval `(1/4, 1/max A B)`, by the inverse function theorem and the derivative bound
`1/8 ≤ deriv (radial χ A B)` on `(0,1)`. -/
theorem contDiffAt_radialInv {n : ℕ∞} (hn : 1 ≤ n) (hχs : ContDiff ℝ n χ) (hA : 0 < A)
    (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6) (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t)
    (hχ : MonotoneOn χ (Set.Icc 0 1)) (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1)
    {y : ℝ} (hy : y ∈ Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :
    ContDiffAt ℝ n (radialInv χ A B) y := by
  have hχ1 : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast hn)
  obtain ⟨t, ht, rfl⟩ := radial_surjOn (B := B) hχ1.continuous hA hχ₀ hχ₁
    (Set.Ioo_subset_Icc_self hy)
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; rw [radial_zero hχ₀] at hy; exact lt_irrefl _ hy.1
    · rintro rfl; rw [radial_one hχ₁] at hy; exact lt_irrefl _ hy.2
  set d := deriv (radial χ A B) t
  have hd : d ≠ 0 := (deriv_radial_pos hχ1 hA hA2 hB2 hχ0 hχ ht').ne'
  have hf : ContDiffAt ℝ (n : WithTop ℕ∞) (radial χ A B) t := contDiffAt_radial_t hχs hA ht'.2
  have hdiff : HasDerivAt (radial χ A B) d t :=
    ((contDiffAt_radial_t (n := 1) hχ1 hA ht'.2).differentiableAt one_ne_zero).hasDerivAt
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd)
  have hf' : HasFDerivAt (radial χ A B) (f' : ℝ →L[ℝ] ℝ) t := by
    convert hdiff.hasFDerivAt using 1
    ext; simp [f']
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : (0 : ℕ∞) < n := lt_of_lt_of_le zero_lt_one hn
    exact_mod_cast this.ne'
  have hloc := hf.to_localInverse hf' hn0
  have hs := hf.hasStrictFDerivAt hf' hn0
  refine hloc.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (hf.localInverse hf' hn0) (radial χ A B t) :=
    hs.localInverse_continuousAt
  have hval : hf.localInverse hf' hn0 (radial χ A B t) = t := hs.localInverse_apply_image
  have hmem : ∀ᶠ z in nhds (radial χ A B t), hf.localInverse hf' hn0 z ∈ Set.Ioo (0 : ℝ) 1 :=
    hcont.preimage_mem_nhds (by rw [hval]; exact Ioo_mem_nhds ht'.1 ht'.2)
  filter_upwards [hs.eventually_right_inverse, hmem] with z hz hzm
  conv_lhs => rw [← hz]
  exact radialInv_radial hA hA2 hB2 hχ0 hχ (Set.Ioo_subset_Icc_self hzm)

theorem contDiffOn_radialInv {n : ℕ∞} (hn : 1 ≤ n) (hχs : ContDiff ℝ n χ) (hA : 0 < A)
    (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6) (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ t)
    (hχ : MonotoneOn χ (Set.Icc 0 1)) (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) :
    ContDiffOn ℝ n (radialInv χ A B) (Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :=
  fun _ hy => (contDiffAt_radialInv hn hχs hA hA2 hB2 hχ0 hχ hχ₀ hχ₁ hy).contDiffWithinAt

end

theorem cutoff_zero : cutoff 0 = 0 := cutoff_eq_zero (by norm_num)

theorem cutoff_one : cutoff 1 = 1 := cutoff_eq_one (by norm_num)

/-- The closed interval homeomorphism for the concrete cutoff. -/
def radialHomeomorphCutoff {A B : ℝ} (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (1 / 4 : ℝ) (1 / max A B) :=
  radialHomeomorph (contDiff_cutoff (n := 0)).continuous hA hA2 hB2
    (fun t _ => cutoff_nonneg t) (monotone_cutoff.monotoneOn _) cutoff_zero cutoff_one

/-- For the concrete cutoff the inverse profile is smooth on `(1/4, 1/max A B)`. -/
theorem contDiffOn_radialInv_cutoff {n : ℕ∞} {A B : ℝ} (hA : 0 < A) (hA2 : A ≤ 13 / 6)
    (hB2 : B ≤ 13 / 6) :
    ContDiffOn ℝ n (radialInv cutoff A B) (Set.Ioo (1 / 4 : ℝ) (1 / max A B)) := by
  intro y hy
  exact ((contDiffAt_radialInv (n := ⊤) le_top contDiff_cutoff hA hA2 hB2
    (fun t _ => cutoff_nonneg t) (monotone_cutoff.monotoneOn _) cutoff_zero cutoff_one
    hy).of_le (by exact_mod_cast le_top)).contDiffWithinAt

/-! ### Joint smoothness of the inverse in the slopes and the radius

Apply the implicit function theorem (`ContDiffAt.implicitFunction`) to
`F ((A, B, y), t) = radial χ A B t - y` at a point with `t ∈ (0,1)`.  The partial derivative
in `t` is `deriv (radial χ A B) t ≥ 1/8 > 0`, so it is invertible.  This yields a `Cⁿ` local
solution `ψ (A, B, y)` of `radial χ A B (ψ (A, B, y)) = y`; for `0 < A < 13/6`, `B < 13/6` it agrees
near the base point with `radialInv`, by injectivity of each profile on `[0,1]`. -/

/-- **Local implicit solution.**  Near `(A, B, radial χ A B t)` with `t ∈ (0,1)` there is a
`Cⁿ` function `ψ` of `(A, B, y)` with `ψ (A, B, radial χ A B t) = t` and
`radial χ A' B' (ψ (A', B', y')) = y'`, and near `((A, B, radial χ A B t), t)` it describes all
solutions of `radial χ A' B' t' = y'`. -/
theorem exists_contDiffAt_radial_implicit {n : ℕ∞} (hn : 1 ≤ n) {χ : ℝ → ℝ}
    (hχs : ContDiff ℝ n χ) {A B t : ℝ} (hA : 0 < A) (hA2 : A ≤ 13 / 6) (hB2 : B ≤ 13 / 6)
    (hχ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ s) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ψ : ℝ × ℝ × ℝ → ℝ, ψ (A, B, radial χ A B t) = t ∧
      ContDiffAt ℝ n ψ (A, B, radial χ A B t) ∧
      (∀ᶠ q in nhds (A, B, radial χ A B t), radial χ q.1 q.2.1 (ψ q) = q.2.2) ∧
      (∀ᶠ v in nhds ((A, B, radial χ A B t), t),
        radial χ v.1.1 v.1.2.1 v.2 = v.1.2.2 ↔ ψ v.1 = v.2) := by
  have hχ1 : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast hn)
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : (0 : ℕ∞) < n := lt_of_lt_of_le zero_lt_one hn
    exact_mod_cast this.ne'
  let F : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun v => radial χ v.1.1 v.1.2.1 v.2 - v.1.2.2
  have hproj : ContDiff ℝ n (fun v : (ℝ × ℝ × ℝ) × ℝ => (v.1.1, v.1.2.1, v.2)) := by
    fun_prop
  have hlast : ContDiff ℝ n (fun v : (ℝ × ℝ × ℝ) × ℝ => v.1.2.2) := by fun_prop
  have cdf : ContDiffAt ℝ n F ((A, B, radial χ A B t), t) :=
    ((contDiffAt_radial (p := (A, B, t)) hχs hA ht.2).comp
      (f := fun v : (ℝ × ℝ × ℝ) × ℝ => (v.1.1, v.1.2.1, v.2))
      ((A, B, radial χ A B t), t) hproj.contDiffAt).sub
      hlast.contDiffAt
  have hFu : F ((A, B, radial χ A B t), t) = 0 := sub_self _
  -- the partial derivative in `t`
  set d := deriv (radial χ A B) t
  have hd : d ≠ 0 := (deriv_radial_pos hχ1 hA hA2 hB2 hχ0 hχ ht).ne'
  have hderiv : HasDerivAt (radial χ A B) d t :=
    ((contDiffAt_radial_t (n := 1) hχ1 hA ht.2).differentiableAt one_ne_zero).hasDerivAt
  have hFd : HasFDerivAt F (fderiv ℝ F ((A, B, radial χ A B t), t))
      ((A, B, radial χ A B t), t) :=
    (cdf.differentiableAt hn0).hasFDerivAt
  have hslice : HasFDerivAt (fun s : ℝ => F ((A, B, radial χ A B t), s))
      ((fderiv ℝ F ((A, B, radial χ A B t), t)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ)) t :=
    hFd.comp t (hasFDerivAt_prodMk_right (A, B, radial χ A B t) t)
  have hslice' : HasFDerivAt (fun s : ℝ => F ((A, B, radial χ A B t), s))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) t :=
    (hderiv.sub_const (radial χ A B t)).hasFDerivAt
  have if₂ : ((fderiv ℝ F ((A, B, radial χ A B t), t)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), ?_⟩
    rw [hslice.unique hslice']
    ext; simp
  refine ⟨cdf.implicitFunction hn0 if₂, cdf.implicitFunction_apply_self hn0 if₂,
    cdf.contDiffAt_implicitFunction hn0 if₂, ?_, ?_⟩
  · filter_upwards [cdf.eventually_apply_implicitFunction hn0 if₂] with q hq
    rw [hFu] at hq
    exact sub_eq_zero.mp hq
  · filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction hn0 if₂] with v hv
    rw [hFu, sub_eq_zero] at hv
    exact hv

/-- **Joint smooth inverse.**  For a `Cⁿ` cutoff, `n ≥ 1`, the inverse profile
`(A, B, y) ↦ radialInv χ A B y` is `Cⁿ` jointly in the two slopes and the radius at every
point with `0 < A < 13/6`, `B < 13/6` and `y ∈ (1/4, 1/max A B)`.  The strict bounds on the slopes
make the hypotheses of `radialInv_radial` hold at all nearby slopes. -/
theorem contDiffAt_radialInv_joint {n : ℕ∞} (hn : 1 ≤ n) {χ : ℝ → ℝ}
    (hχs : ContDiff ℝ n χ) {A B y : ℝ} (hA : 0 < A) (hA2 : A < 13 / 6) (hB2 : B < 13 / 6)
    (hχ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ s) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) (hy : y ∈ Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radialInv χ q.1 q.2.1 q.2.2) (A, B, y) := by
  have hχ1 : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast hn)
  obtain ⟨t, ht, rfl⟩ := radial_surjOn (B := B) hχ1.continuous hA hχ₀ hχ₁
    (Set.Ioo_subset_Icc_self hy)
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; rw [radial_zero hχ₀] at hy; exact lt_irrefl _ hy.1
    · rintro rfl; rw [radial_one hχ₁] at hy; exact lt_irrefl _ hy.2
  obtain ⟨ψ, hψt, hψ, hsol, -⟩ :=
    exists_contDiffAt_radial_implicit hn hχs hA hA2.le hB2.le hχ0 hχ ht'
  refine hψ.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ q in nhds (A, B, radial χ A B t), ψ q ∈ Set.Ioo (0 : ℝ) 1 :=
    hψ.continuousAt.preimage_mem_nhds (by rw [hψt]; exact Ioo_mem_nhds ht'.1 ht'.2)
  have h1 : ∀ᶠ q : ℝ × ℝ × ℝ in nhds (A, B, radial χ A B t), q.1 ∈ Set.Ioo (0 : ℝ) (13 / 6) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hA hA2)
  have h2 : ∀ᶠ q : ℝ × ℝ × ℝ in nhds (A, B, radial χ A B t), q.2.1 < 13 / 6 :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds hB2)
  filter_upwards [hsol, hmem, h1, h2] with q hq hqm hq1 hq2
  show radialInv χ q.1 q.2.1 q.2.2 = ψ q
  conv_lhs => rw [← hq]
  exact radialInv_radial hq1.1 hq1.2.le hq2.le hχ0 hχ (Set.Ioo_subset_Icc_self hqm)

/-- Joint smoothness of the inverse profile for the concrete cutoff. -/
theorem contDiffAt_radialInv_cutoff_joint {n : ℕ∞} {A B y : ℝ} (hA : 0 < A) (hA2 : A < 13 / 6)
    (hB2 : B < 13 / 6) (hy : y ∈ Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radialInv cutoff q.1 q.2.1 q.2.2) (A, B, y) :=
  (contDiffAt_radialInv_joint (n := ⊤) le_top contDiff_cutoff hA hA2 hB2
    (fun t _ => cutoff_nonneg t) (monotone_cutoff.monotoneOn _) cutoff_zero cutoff_one
    hy).of_le (by exact_mod_cast le_top)

/-- **Joint smooth inverse up to slope `2`.**  The inverse profile is `Cⁿ` jointly in
`(A, B, y)` at every point with `0 < A ≤ 2`, `B ≤ 2` and `y ∈ (1/4, 1/max A B)`; in particular
when a slope equals `2`.  This is `contDiffAt_radialInv_joint`, since `2 < 13/6`. -/
theorem contDiffAt_radialInv_joint_of_le_two {n : ℕ∞} (hn : 1 ≤ n) {χ : ℝ → ℝ}
    (hχs : ContDiff ℝ n χ) {A B y : ℝ} (hA : 0 < A) (hA2 : A ≤ 2) (hB2 : B ≤ 2)
    (hχ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ χ s) (hχ : MonotoneOn χ (Set.Icc 0 1))
    (hχ₀ : χ 0 = 0) (hχ₁ : χ 1 = 1) (hy : y ∈ Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radialInv χ q.1 q.2.1 q.2.2) (A, B, y) :=
  contDiffAt_radialInv_joint hn hχs hA (by linarith) (by linarith) hχ0 hχ hχ₀ hχ₁ hy

/-- Joint smoothness of the inverse profile for the concrete cutoff, for slopes `0 < A ≤ 2`,
`B ≤ 2`. -/
theorem contDiffAt_radialInv_cutoff_joint_of_le_two {n : ℕ∞} {A B y : ℝ} (hA : 0 < A)
    (hA2 : A ≤ 2) (hB2 : B ≤ 2) (hy : y ∈ Set.Ioo (1 / 4 : ℝ) (1 / max A B)) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => radialInv cutoff q.1 q.2.1 q.2.2) (A, B, y) :=
  contDiffAt_radialInv_cutoff_joint hA (by linarith) (by linarith) hy

end SmoothRadialModel
end ExoticS4.KnotBar.Satellite.MarkedSatellite
