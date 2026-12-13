module

public import ExoticS4.Paper.Manifold.BarSelfTransport
public import ExoticS4.Paper.Manifold.FiberMeridians
public import ExoticS4.Paper.Manifold.StationaryTaper

/-!
# Puncture deformation at the C end

The positive Artin meridian about `p` deforms to the puncture leg of the
stationary C seam (X l.589, 734–735, 804–811). The deformation increases
the small radius and introduces the radial coordinate change used by
the tapered collar. Its real part stays negative throughout.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.SeamFivePuncture

private noncomputable def topDirection : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

private noncomputable def puncturePhase : Path (-topDirection) 1 :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def punctureRadius (s : I) : ℝ := (1 + (s : ℝ)) / 8

private theorem punctureRadius_pos (s : I) : 0 < punctureRadius s :=
  by unfold punctureRadius; linarith [s.property.1]

private theorem punctureRadius_le (s : I) : punctureRadius s ≤ 1 / 4 :=
  by unfold punctureRadius; linarith [s.property.2]

private noncomputable def punctureInput (s t : I) : ℂ :=
  1 + (punctureRadius s : ℂ) * (↑(puncturePhase s * Circle.expLoop t) : ℂ)

private theorem punctureInput_norm (s t : I) : ‖punctureInput s t - 1‖ = punctureRadius s := by
  simp only [punctureInput, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos s)]

private theorem punctureInput_re (s t : I) : (3 : ℝ) / 4 ≤ (punctureInput s t).re := by
  have h := Complex.abs_re_le_norm (punctureInput s t - 1)
  rw [punctureInput_norm, Complex.sub_re, Complex.one_re] at h
  linarith [neg_abs_le ((punctureInput s t).re - 1), punctureRadius_le s]

private theorem punctureInput_norm_pos (s t : I) : 0 < ‖punctureInput s t‖ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4)
    ((punctureInput_re s t).trans (Complex.re_le_norm _))

private theorem punctureInput_norm_le (s t : I) :
    ‖punctureInput s t‖ ≤ (4 / 3 : ℝ) * (punctureInput s t).re := by
  have h := Complex.norm_le_abs_re_add_abs_im (punctureInput s t)
  have hi := Complex.abs_im_le_norm (punctureInput s t - 1)
  rw [punctureInput_norm, Complex.sub_im, Complex.one_im, sub_zero] at hi
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (punctureInput_re s t))] at h
  linarith [punctureInput_re s t, punctureRadius_le s]

/-- Deform the based fiber circle to the positive puncture leg (X l.589, 804–811). -/
noncomputable def motion (s t : I) : ℂ :=
  (↑(2 * (s : ℝ)) : ℂ) -
    (↑(1 + 2 * (s : ℝ) / ‖punctureInput s t‖) : ℂ) * punctureInput s t

private theorem punctureFamily_re (s t : I) : (motion s t).re < 0 := by
  have hr := punctureInput_re s t
  have hh : (3 / 4 : ℝ) ≤ (punctureInput s t).re / ‖punctureInput s t‖ :=
    (le_div_iff₀ (punctureInput_norm_pos s t)).2 (by linarith [punctureInput_norm_le s t])
  have hw := mul_le_mul_of_nonneg_left hh (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) s.property.1)
  simp only [motion, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
  linarith [s.property.2]

private theorem punctureFamily_ne_neg_one (s t : I) : motion s t ≠ -1 := by
  intro h
  let z := punctureInput s t
  have hn : 0 < ‖z‖ := punctureInput_norm_pos s t
  let a : ℝ := 1 + 2 * (s : ℝ) / ‖z‖
  have hs : 0 ≤ 2 * (s : ℝ) := mul_nonneg (by norm_num) s.property.1
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hs hn.le)
  have hmul : (a : ℂ) * z = (↑(1 + 2 * (s : ℝ)) : ℂ) := by
    push_cast
    calc
      _ = ↑(2 * (s : ℝ)) - motion s t := by unfold motion; dsimp only [a,z]; ring
      _ = _ := by rw [h]; push_cast; ring
  have hnorm := congrArg norm hmul
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs)] at hnorm
  have hcalc : a * ‖z‖ = ‖z‖ + 2 * (s : ℝ) := by
    dsimp only [a]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  have hnorm' : ‖z‖ = 1 := by linarith
  have ha' : a = 1 + 2 * (s : ℝ) := by simp [a, hnorm']
  have hza : z = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
    simpa only [mul_one, ha'] using hmul
  have hc := punctureInput_norm s t
  change ‖z - 1‖ = punctureRadius s at hc
  rw [hza, sub_self, norm_zero] at hc
  exact (punctureRadius_pos s).ne' hc.symm

/-- The deformation stays outside the C turn disk (X l.505–507, 804–811). -/
theorem motion_stationary (s t : I) : 2 < ‖motion s t - 2‖ :=
  (show 2 < (2 - motion s t).re by
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith [punctureFamily_re s t]).trans_le
      ((Complex.re_le_norm _).trans_eq (norm_sub_rev _ _))

/-- The deformation misses all fiber punctures (X l.734, 804–811). -/
theorem motion_notMem (s t : I) : motion s t ∉ punctures := by
  intro h
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h
  · exact punctureFamily_ne_neg_one s t h
  · have h' := punctureFamily_re s t
    norm_num [h] at h'
  · have h' := punctureFamily_re s t
    norm_num [h] at h'

private theorem continuous_punctureInput :
    Continuous (fun st : I × I ↦ punctureInput st.1 st.2) := by
  unfold punctureInput punctureRadius
  fun_prop

/-- The puncture deformation is jointly continuous (X l.804–811). -/
theorem continuous_motion :
    Continuous (fun st : I × I ↦ motion st.1 st.2) := by
  have hs : Continuous (fun st : I × I ↦ 2 * (st.1 : ℝ)) := by fun_prop
  have hne : ∀ st : I × I, ‖punctureInput st.1 st.2‖ ≠ 0 :=
    fun st ↦ (punctureInput_norm_pos st.1 st.2).ne'
  exact (Complex.continuous_ofReal.comp hs).sub
    ((Complex.continuous_ofReal.comp (continuous_const.add
      (hs.div continuous_punctureInput.norm hne))).mul continuous_punctureInput)

/-- Each intermediate curve closes at its moving basepoint (X l.804–811). -/
theorem motion_close (s : I) :
    motion s 1 = motion s 0 := by
  have h : punctureInput s 1 = punctureInput s 0 := by simp [punctureInput]
  simp only [motion, h]

/-- The initial curve is the marked Artin meridian of `p` (X l.734–735). -/
theorem motion_zero (t : I) :
    motion 0 t = meridianCircle (-1) t := by
  simp only [motion, punctureInput, punctureRadius, show ((0 : I) : ℝ) = 0 from rfl,
    mul_zero, zero_div, add_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub,
    puncturePhase.source, Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp]
  change -(1 + (↑(1 / 8 : ℝ) : ℂ) *
        (-Complex.I * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I))) =
    (↑(-1 : ℝ) : ℂ) + Complex.I / 8 * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)
  push_cast
  ring

private theorem punctureInput_one (t : I) : punctureInput 1 t = PantsShear.legLoop 1 t := by
  rw [punctureInput, puncturePhase.target, one_mul]
  change 1 + (↑((1 + 1) / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) =
    1 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)
  norm_num

/-- The final curve is exactly the fiber projection of the seam-5 puncture leg
(X l.589, 804–811). -/
theorem motion_one (t : I) :
    motion 1 t = seamFiveFiberMap (PantsShear.legLoop 1 t) := by
  unfold motion seamFiveFiberMap outerFiberMap
  rw [punctureInput_one]
  norm_num [show ((1 : I) : ℝ) = 1 from rfl]

end ExoticS4.KnotBar.SeamFivePuncture
