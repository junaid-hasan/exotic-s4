module

public import ExoticS4.Paper.Manifold.AEndExterior

/-!
# Fiber winding at a far A-end mark

The square of the centered fiber direction has an explicit real lift along
both clockwise turns in the actual base (X l.492–504, 525–535, 587).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private def exteriorClock (s : ℝ) : ℝ :=
  Real.smoothTransition (Real.smoothTransition s)

private theorem exteriorClock_zero {s : ℝ} (hs : s ≤ 0) : exteriorClock s = 0 := by
  simp [exteriorClock, Real.smoothTransition.zero_of_nonpos hs]

private theorem exteriorClock_one {s : ℝ} (hs : 1 ≤ s) : exteriorClock s = 1 := by
  simp [exteriorClock, Real.smoothTransition.one_of_one_le hs]

private theorem continuous_exteriorClock : Continuous exteriorClock :=
  Real.smoothTransition.continuous.comp Real.smoothTransition.continuous

private def twiceClockwiseBase (s : ℝ) : ℂ :=
  2 * Complex.exp ((↑(-4 * Real.pi * s) : ℂ) * Complex.I)

private theorem twiceClockwiseBase_periodic : Function.Periodic twiceClockwiseBase (1 / 2) := by
  intro s
  have h : -4 * (Real.pi : ℂ) * ((s : ℂ) + 1 / 2) + 2 * Real.pi =
      -4 * (Real.pi : ℂ) * s := by ring
  have he := Complex.exp_mul_I_periodic (-4 * (Real.pi : ℂ) * ((s : ℂ) + 1 / 2))
  change Complex.exp ((-4 * (Real.pi : ℂ) * ((s : ℂ) + 1 / 2) + 2 * Real.pi) * Complex.I) =
    Complex.exp ((-4 * (Real.pi : ℂ) * ((s : ℂ) + 1 / 2)) * Complex.I) at he
  rw [h] at he
  unfold twiceClockwiseBase
  push_cast
  exact congrArg (fun z : ℂ ↦ 2 * z) he.symm

private theorem aEndRotation_two : aEndExteriorRotation 2 = 1 := by
  have hc : aEndClock (2 : ℂ) ≤ 0 := by
    unfold aEndClock
    rw [show (-(2 : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0), div_self Real.pi_ne_zero]
    norm_num
  simp [aEndExteriorRotation, aEndAngle, Real.smoothTransition.zero_of_nonpos hc]

private theorem clockwiseClock (s : ℝ) (hs : 0 < s) (hs' : s < 1 / 2) :
    aEndClock (twiceClockwiseBase s) = 4 * s - 1 / 2 := by
  have hw : -twiceClockwiseBase s = (2 : ℂ) *
      Complex.exp ((↑(Real.pi - 4 * Real.pi * s) : ℂ) * Complex.I) := by
    unfold twiceClockwiseBase
    rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring_nf
  unfold aEndClock
  rw [hw, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.arg_ofReal_mul (by norm_num : 0 < (2 : ℝ)), Complex.arg_exp_mul_I]
  have hsI : Real.pi - 4 * Real.pi * s ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos hs,
      mul_pos Real.pi_pos (sub_pos.mpr hs')]
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hsI]
  field_simp [Real.pi_ne_zero]
  ring

private theorem exteriorRotation_sq (w : ℂ) : aEndExteriorRotation w ^ 2 =
    (Circle.exp (-2 * Real.pi * exteriorClock (aEndClock w)) : ℂ) := by
  rw [aEndExteriorRotation, aEndAngle, Circle.coe_exp, ← Complex.exp_natCast_mul]
  push_cast [exteriorClock]
  ring_nf

private theorem exteriorRotation_sq_oneTurn {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    aEndExteriorRotation (twiceClockwiseBase s) ^ 2 =
      (Circle.exp (-2 * Real.pi * exteriorClock (4 * s - 1 / 2)) : ℂ) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    rw [exteriorClock_zero (by norm_num)]
    simp [twiceClockwiseBase, aEndRotation_two]
  rcases eq_or_lt_of_le hs' with h' | h'
  · subst s
    rw [show (1 / 2 : ℝ) = 0 + 1 / 2 by ring, twiceClockwiseBase_periodic]
    have he : twiceClockwiseBase 0 = 2 := by simp [twiceClockwiseBase]
    rw [he, aEndRotation_two, one_pow, exteriorClock_one (by norm_num)]
    simp only [mul_one, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · rw [exteriorRotation_sq, clockwiseClock s h h']

/-- Along a single clockwise turn at base radius two, the squared exterior
rotation has a continuous angle lift whose net change is minus one turn. -/
theorem aEndExteriorRotation_clockwiseLift : ∃ θ : C(I, ℝ),
    θ 1 - θ 0 = -(2 * Real.pi) ∧ ∀ t : I,
      aEndExteriorRotation (2 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ)) ^ 2 = (Circle.exp (θ t) : ℂ) := by
  let θ : C(I, ℝ) := ⟨fun t ↦ -2 * Real.pi * exteriorClock (2 * (t : ℝ) - 1 / 2),
    continuous_const.mul (continuous_exteriorClock.comp (by fun_prop))⟩
  refine ⟨θ, ?_, fun t ↦ ?_⟩
  · change -2 * Real.pi * exteriorClock (2 * 1 - 1 / 2) -
      (-2 * Real.pi * exteriorClock (2 * 0 - 1 / 2)) = _
    rw [exteriorClock_one (by norm_num), exteriorClock_zero (by norm_num)]
    ring
  · have hw : 2 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ) = twiceClockwiseBase ((t : ℝ) / 2) := by
      rw [Circle.expLoop_apply, Circle.coe_inv, Circle.coe_exp, ← Complex.exp_neg, twiceClockwiseBase]
      congr 2
      push_cast
      ring
    rw [hw, exteriorRotation_sq_oneTurn (by linarith [t.property.1]) (by linarith [t.property.2])]
    change (Circle.exp (-2 * Real.pi * exteriorClock (4 * ((t : ℝ) / 2) - 1 / 2)) : ℂ) = _
    rw [show 4 * ((t : ℝ) / 2) = 2 * (t : ℝ) by ring]
    rfl

private def twiceClockLift (t : I) : ℝ :=
  -2 * Real.pi * (exteriorClock (4 * (t : ℝ) - 1 / 2) + exteriorClock (4 * (t : ℝ) - 5 / 2))

private theorem twiceClockLift_continuous : Continuous twiceClockLift := by
  exact continuous_const.mul ((continuous_exteriorClock.comp (by fun_prop)).add
    (continuous_exteriorClock.comp (by fun_prop)))

private theorem twiceClockLift_apply (t : I) :
    aEndExteriorRotation (twiceClockwiseBase t) ^ 2 = (Circle.exp (twiceClockLift t) : ℂ) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [exteriorRotation_sq_oneTurn t.property.1 h, twiceClockLift,
      exteriorClock_zero (by linarith : 4 * (t : ℝ) - 5 / 2 ≤ 0), add_zero]
  · have ht : (1 / 2 : ℝ) < t := lt_of_not_ge h
    have h' := exteriorRotation_sq_oneTurn (s := (t : ℝ) - 1 / 2) (by linarith)
      (by linarith [t.property.2])
    rw [show (t : ℝ) = ((t : ℝ) - 1 / 2) + 1 / 2 by ring, twiceClockwiseBase_periodic]
    rw [h', twiceClockLift, exteriorClock_one (by linarith : 1 ≤ 4 * (t : ℝ) - 1 / 2),
      show 4 * ((t : ℝ) - 1 / 2) - 1 / 2 = 4 * (t : ℝ) - 5 / 2 by ring,
      mul_add, mul_one, Circle.exp_add]
    have hperiod : Circle.exp (-2 * Real.pi) = 1 := by
      apply Circle.ext
      simp [neg_mul]
    rw [hperiod, one_mul]

private theorem twiceClockLift_change : twiceClockLift 1 - twiceClockLift 0 = (-2 : ℤ) * (2 * Real.pi) := by
  unfold twiceClockLift
  change -2 * Real.pi * (exteriorClock (4 * 1 - 1 / 2) + exteriorClock (4 * 1 - 5 / 2)) -
    -2 * Real.pi * (exteriorClock (4 * 0 - 1 / 2) + exteriorClock (4 * 0 - 5 / 2)) = _
  rw [exteriorClock_one (by norm_num), exteriorClock_one (by norm_num),
    exteriorClock_zero (by norm_num), exteriorClock_zero (by norm_num)]
  push_cast
  ring

/-- The phase centered at the middle puncture in the stationary exterior. -/
def stationaryExteriorPhase : C(StationaryExteriorFiber, Circle) :=
  let h (p : StationaryExteriorFiber) : p.val - 1 ≠ 0 := norm_pos_iff.mp (by linarith [p.property])
  ⟨fun p ↦ PantsShear.circlePhase (p.val - 1) (h p),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (continuous_subtypeVal.sub continuous_const) h).subtype_mk _⟩

private def farMark (R : ℝ) (hR : 4 < R) : AEndFarModel R := by
  have hρ : 0 < R + 1 := by linarith
  let q : ℂ × ℂ := (↑(R + 1 : ℝ), 2)
  have hsq : ‖q.1 ^ 2 * q.2‖ = (R + 1) ^ 2 * 2 := by
    change ‖((↑(R + 1 : ℝ) : ℂ) ^ 2 * 2)‖ = _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    norm_num
  have hq : q ∈ aEndModelRegion := by
    change 1 < ‖(2 : ℂ)‖ ∧ (↑(R + 1 : ℝ) : ℂ) ≠ 0 ∧ q.1 ^ 2 * q.2 ≠ 4
    refine ⟨by norm_num, Complex.ofReal_ne_zero.mpr hρ.ne', fun he ↦ ?_⟩
    rw [he] at hsq
    norm_num at hsq
    nlinarith [mul_pos (show 0 < R - 4 by linarith) (show 0 < R + 6 by linarith)]
  refine ⟨⟨q, hq⟩, ?_⟩
  change R ^ 2 ≤ ‖q.1 ^ 2 * q.2‖
  rw [hsq]
  nlinarith [sq_nonneg R]

private theorem farMark_base_apply (R : ℝ) (hR : 4 < R) (t : I) :
    aEndOrbitBase (farMark R hR).val t = twiceClockwiseBase t := by
  rw [aEndOrbitBase_apply]
  have he : ((farMark R hR).val.val.2 : ℂ) = 2 := rfl
  rw [he, twiceClockwiseBase, Circle.expLoop_apply, Circle.coe_exp, ← Complex.exp_neg,
    ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- At an actual far mark over `w = 2`, one positive regular A-end orbit winds
once clockwise in the centered exterior fiber (X l.492–504, 525–535, 587). -/
theorem aEndOrbit_farFiber_degree : ∃ (R : ℝ) (_ : 4 < R) (p : AEndFarModel R)
    (F : C(AEndFarModel R, StationaryExteriorFiber × ↥PantsShear.pants)),
    p.val.val.2 = 2 ∧ (∀ q, (F q).2.val = q.val.val.2) ∧
    (∀ q, stationaryExteriorMap (F q) = aEndModelInBundle q.val) ∧
    Circle.degree ((aEndFarOrbit p).map (stationaryExteriorPhase.continuous.comp
      (continuous_fst.comp F.continuous))) = -1 := by
  obtain ⟨R, hR, F, hbase, hcore, hsquare⟩ := aEndModel_farExterior
  let p := farMark R hR
  refine ⟨R, hR, p, F, rfl, hbase, hcore, ?_⟩
  let γ := (aEndFarOrbit p).map (stationaryExteriorPhase.continuous.comp
    (continuous_fst.comp F.continuous))
  let η := γ.map (continuous_pow 2)
  have hη : Circle.degree η = -2 := by
    apply Circle.degree_eq_of_sub_eq η twiceClockLift_continuous _ twiceClockLift_change
    intro t
    let q := aEndFarOrbit p t
    have hqbase : q.val.val.2 = twiceClockwiseBase t := by
      rw [← farMark_base_apply R hR t, ← aEndModelInBundle_proj]
      rfl
    have hinv := congrArg Prod.fst (aEndOrbitCoordinates_move (Circle.expLoop t) p.val)
    have hqinv : q.val.val.1 ^ 2 * q.val.val.2 = ↑((R + 1) ^ 2 * 2 : ℝ) := by
      change (aEndOrbitCoordinates (aEndOrbitMove (Circle.expLoop t) p.val)).1 = _
      rw [hinv]
      simp [p, farMark, aEndOrbitCoordinates]
    have h2 := hsquare q
    rw [hqinv, hqbase, twiceClockLift_apply, mul_comm] at h2
    apply Circle.ext
    change (Circle.exp (twiceClockLift t) : ℂ) = PantsShear.phase ((F q).1.val - 1) ^ 2
    have hphase (z : ℂ) : PantsShear.phase z ^ 2 = PantsShear.phase (z ^ 2) := by
      simp [PantsShear.phase, div_pow, norm_pow, Complex.ofReal_pow]
    rw [hphase, h2]
    exact (PantsShear.phase_pos_mul (by positivity) _).symm
  change Circle.degree γ = -1
  rw [show Circle.degree η = 2 * Circle.degree γ from Circle.degree_map_pow γ 2] at hη
  omega

/-- A far model point with positive real first coordinate and base on the circle of radius two. -/
def aEndFarOuterPoint (R : ℝ) (hR : 4 < R) (u : Circle) : AEndFarModel R := by
  let q : ℂ × ℂ := (↑(R + 1 : ℝ), 2 * (u : ℂ))
  have ha : 0 < R + 1 := by linarith
  have hn : ‖q.1 ^ 2 * q.2‖ = (R + 1) ^ 2 * 2 := by
    change ‖(↑(R + 1 : ℝ) : ℂ) ^ 2 * (2 * (u : ℂ))‖ = _
    rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    norm_num
  have hw : 1 < ‖q.2‖ := by change 1 < ‖(2 : ℂ) * u‖; simp
  refine ⟨⟨q, hw, Complex.ofReal_ne_zero.mpr ha.ne', fun e ↦ ?_⟩, ?_⟩
  · rw [e] at hn
    norm_num at hn
    nlinarith [sq_nonneg (R - 4)]
  · change R ^ 2 ≤ ‖q.1 ^ 2 * q.2‖
    rw [hn]
    nlinarith [sq_nonneg R]

/-- The far exterior reference section makes one clockwise base turn with the first
model coordinate fixed. -/
def aEndFarOuterLoop (R : ℝ) (hR : 4 < R) :
    Path (aEndFarOuterPoint R hR 1) (aEndFarOuterPoint R hR 1) :=
  (Circle.expLoop.map (f := fun u ↦ aEndFarOuterPoint R hR u⁻¹)
    (((continuous_const.prodMk (continuous_const.mul
      ((continuous_subtypeVal : Continuous (fun u : Circle ↦ (u : ℂ))).comp
        (continuous_inv : Continuous (Inv.inv : Circle → Circle))))).subtype_mk _).subtype_mk _)).cast
      (by rw [inv_one]) (by rw [inv_one])

private def outerClockLift (t : I) : ℝ :=
  -2 * Real.pi * (exteriorClock (2 * (t : ℝ) - 1 / 2) + (t : ℝ))

private theorem outerClockLift_change :
    outerClockLift 1 - outerClockLift 0 = (-2 : ℤ) * (2 * Real.pi) := by
  unfold outerClockLift
  change -2 * Real.pi * (exteriorClock (2 * 1 - 1 / 2) + 1) -
    (-2 * Real.pi * (exteriorClock (2 * 0 - 1 / 2) + 0)) = _
  rw [exteriorClock_one (by norm_num), exteriorClock_zero (by norm_num)]
  push_cast
  ring

/-- The outer section reads one clockwise winding in the actual centered exterior
fiber. The two factors of its squared phase are the framing rotation and the orbit
coordinate, each making one clockwise turn. -/
theorem aEndFarOuterLoop_degree (R : ℝ) (hR : 4 < R)
    (F : C(AEndFarModel R, StationaryExteriorFiber × ↥PantsShear.pants))
    (hsquare : ∀ q : AEndFarModel R, ((F q).1.val - 1) ^ 2 =
      aEndExteriorRotation q.val.val.2 ^ 2 * (q.val.val.1 ^ 2 * q.val.val.2)) :
    Circle.degree ((aEndFarOuterLoop R hR).map (stationaryExteriorPhase.continuous.comp
      (continuous_fst.comp F.continuous))) = -1 := by
  let γ := (aEndFarOuterLoop R hR).map (stationaryExteriorPhase.continuous.comp
    (continuous_fst.comp F.continuous))
  have hdeg : Circle.degree (γ.map (continuous_pow 2)) = -2 := by
    apply Circle.degree_eq_of_sub_eq _ (θ := outerClockLift)
      (continuous_const.mul ((continuous_exteriorClock.comp (by fun_prop)).add continuous_subtypeVal))
      _ outerClockLift_change
    intro t
    let q := aEndFarOuterLoop R hR t
    let u : Circle := (Circle.expLoop t)⁻¹
    have hu : (u : ℂ) = (Circle.exp (-2 * Real.pi * (t : ℝ)) : ℂ) := by
      simp only [u, Circle.expLoop_apply, Circle.coe_inv, Circle.coe_exp, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    have hw : q.val.val.2 = twiceClockwiseBase ((t : ℝ) / 2) := by
      change 2 * (u : ℂ) = _
      rw [hu, Circle.coe_exp, twiceClockwiseBase]
      congr 2
      push_cast
      ring
    have hr := exteriorRotation_sq_oneTurn (s := (t : ℝ) / 2) (by linarith [t.property.1])
      (by linarith [t.property.2])
    rw [show 4 * ((t : ℝ) / 2) - 1 / 2 = 2 * (t : ℝ) - 1 / 2 by ring] at hr
    have hs := hsquare q
    rw [show q.val.val.1 ^ 2 * q.val.val.2 = (((R + 1) ^ 2 * 2 : ℝ) : ℂ) * u by
      change (↑(R + 1 : ℝ) : ℂ) ^ 2 * (2 * (u : ℂ)) = _
      push_cast
      ring, hw, hr] at hs
    apply Circle.ext
    change (Circle.exp (outerClockLift t) : ℂ) = PantsShear.phase ((F q).1.val - 1) ^ 2
    rw [show ∀ z : ℂ, PantsShear.phase z ^ 2 = PantsShear.phase (z ^ 2) from
      fun z ↦ by simp [PantsShear.phase, div_pow, norm_pow, Complex.ofReal_pow], hs,
      mul_left_comm]
    rw [outerClockLift, mul_add, Circle.exp_add, Circle.coe_mul, ← hu]
    exact (PantsShear.phase_pos_mul (by positivity : 0 < (R + 1) ^ 2 * 2)
      (Circle.exp (-2 * Real.pi * exteriorClock (2 * (t : ℝ) - 1 / 2)) * u)).symm
  change Circle.degree γ = -1
  rw [Circle.degree_map_pow] at hdeg
  omega

end ExoticS4.KnotBar
