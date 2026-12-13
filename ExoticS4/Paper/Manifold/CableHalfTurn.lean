module

/-
The angular half-turn cut of the geometric cable seam.
X l.5840–5848, 5860–5861.
-/

public import ExoticS4.Paper.Manifold.CableBar
public import Mathlib.Topology.Maps.Strict.Basic

/-! # Half-turn suspension of the cable section

The chart `CableBar.Section` retains the order-two core. Its angular cut lifts
the ordinary hole to two punctures of the fibre, whose return interchanges them.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

namespace ExoticS4.KnotBar.CableBar

open Set

/-- The fibre of the angular map on the geometric cable section at `1` (X l.5840–5842). -/
def HalfTurnFiber : TopologicalSpace.Opens ℂ :=
  ⟨{z | ‖z ^ 2 - 1‖ < 3 / 2 ∧ z ^ 2 ≠ 2},
    (isOpen_lt ((continuous_id.pow 2).sub continuous_const).norm continuous_const).inter
      (isOpen_ne_fun (continuous_id.pow 2) continuous_const)⟩

private theorem halfTurn_mem {z : ℂ} (hz : z ∈ HalfTurnFiber) : -z ∈ HalfTurnFiber := by
  change ‖(-z) ^ 2 - 1‖ < 3 / 2 ∧ (-z) ^ 2 ≠ 2
  rw [neg_sq]
  exact hz

/-- The return on the cut fibre is the rigid rotation by π (X l.5840–5848). -/
def halfTurn : HalfTurnFiber ≃ₜ HalfTurnFiber where
  toFun z := ⟨-(z : ℂ), halfTurn_mem z.property⟩
  invFun z := ⟨-(z : ℂ), halfTurn_mem z.property⟩
  left_inv z := Subtype.ext (neg_neg (z : ℂ))
  right_inv z := Subtype.ext (neg_neg (z : ℂ))
  continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
  continuous_invFun := continuous_subtypeVal.neg.subtype_mk _

private def rotateAt (t : ℝ) : ℂ := Circle.exp (t / 2)

private theorem rotateAt_sq (t : ℝ) : rotateAt t ^ 2 = (Circle.exp t : ℂ) := by
  change ((Circle.exp (t / 2) : Circle) : ℂ) ^ 2 = _
  rw [← Circle.coe_pow, pow_two, ← Circle.exp_add, add_halves]

private theorem rotateAt_ne_zero (t : ℝ) : rotateAt t ≠ 0 :=
  Circle.coe_ne_zero _

private theorem rotateAt_add (s t : ℝ) : rotateAt (s + t) = rotateAt s * rotateAt t := by
  rw [rotateAt, add_div, Circle.exp_add, Circle.coe_mul]
  rfl

private theorem rotateAt_two_pi : rotateAt (2 * Real.pi) = -1 := by
  rw [rotateAt, show 2 * Real.pi / 2 = Real.pi by ring, Circle.coe_exp,
    Complex.exp_pi_mul_I]

private theorem orbit_at_angle (z : ℂ) (t : ℝ) :
    sectionOrbit (z / rotateAt t, Circle.exp t) = z ^ 2 := by
  change (z / rotateAt t) ^ 2 * (Circle.exp t : ℂ) = z ^ 2
  rw [div_pow, rotateAt_sq, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]

/-- The angular unfolding of the geometric cable seam (X l.5840–5844 and 5860). -/
def unfoldAngle (p : HalfTurnFiber × ℝ) : Section :=
  ⟨((p.1 : ℂ) / rotateAt p.2, Circle.exp p.2), by
    change ‖sectionOrbit ((p.1 : ℂ) / rotateAt p.2, Circle.exp p.2) - 1‖ < 3 / 2 ∧
      sectionOrbit ((p.1 : ℂ) / rotateAt p.2, Circle.exp p.2) ≠ 2
    rw [orbit_at_angle]
    exact p.1.property⟩

/-- The existing orbit coordinate is the square of the cut-fibre coordinate. -/
@[simp] theorem sectionOrbit_unfoldAngle (p : HalfTurnFiber × ℝ) :
    sectionOrbit (unfoldAngle p) = (p.1 : ℂ) ^ 2 :=
  orbit_at_angle p.1 p.2

private theorem continuous_rotateAt : Continuous rotateAt :=
  continuous_subtypeVal.comp
    (Circle.isCoveringMap_exp.continuous.comp (continuous_id.div_const 2))

private def unrotate : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (p.1 / rotateAt p.2, p.2)
  invFun p := (p.1 * rotateAt p.2, p.2)
  left_inv p := Prod.ext (div_mul_cancel₀ _ (rotateAt_ne_zero p.2)) rfl
  right_inv p := Prod.ext (mul_div_cancel_right₀ _ (rotateAt_ne_zero p.2)) rfl
  continuous_toFun := (continuous_fst.div (continuous_rotateAt.comp continuous_snd)
    (fun p => rotateAt_ne_zero p.2)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.mul (continuous_rotateAt.comp continuous_snd)).prodMk
    continuous_snd

/-- Angular unfolding is continuous in the geometric cable chart. -/
theorem continuous_unfoldAngle : Continuous unfoldAngle :=
  ((continuous_id.prodMap Circle.isCoveringMap_exp.continuous).comp
    (unrotate.continuous.comp (continuous_subtypeVal.prodMap continuous_id))).subtype_mk _

/-- Angular unfolding is open, including along the exceptional core. -/
theorem isOpenMap_unfoldAngle : IsOpenMap unfoldAngle :=
  (((IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).comp
    unrotate.isOpenMap).comp (HalfTurnFiber.isOpen.isOpenMap_subtypeVal.prodMap IsOpenMap.id)).subtype_mk _

/-- Every point of the cable has a real angle lift, including the exceptional core. -/
theorem unfoldAngle_surjective : Function.Surjective unfoldAngle := by
  intro p
  let t := Complex.arg ((p : ℂ × Circle).2 : ℂ)
  have ht : Circle.exp t = (p : ℂ × Circle).2 := Circle.exp_arg _
  let z := (p : ℂ × Circle).1 * rotateAt t
  have hz : z ∈ HalfTurnFiber := by
    change ‖z ^ 2 - 1‖ < 3 / 2 ∧ z ^ 2 ≠ 2
    have hOrbit : z ^ 2 = sectionOrbit p := by
      change ((p : ℂ × Circle).1 * rotateAt t) ^ 2 = sectionOrbit p
      rw [mul_pow, rotateAt_sq, ht]
      rfl
    rw [hOrbit]
    exact p.property
  exact ⟨(⟨z, hz⟩, t), Subtype.ext (Prod.ext (mul_div_cancel_right₀ _ (rotateAt_ne_zero t)) ht)⟩

private theorem unfoldAngle_eq_iff_rotate (p q : HalfTurnFiber × ℝ) :
    unfoldAngle p = unfoldAngle q ↔
      ∃ n : ℤ, p.2 = q.2 + n * (2 * Real.pi) ∧
        (p.1 : ℂ) = (q.1 : ℂ) * rotateAt (n * (2 * Real.pi)) := by
  rw [Subtype.ext_iff]
  change ((p.1 : ℂ) / rotateAt p.2, Circle.exp p.2) =
    ((q.1 : ℂ) / rotateAt q.2, Circle.exp q.2) ↔ _
  rw [Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨hz, n, hn⟩
    refine ⟨n, hn, ?_⟩
    have h := (div_eq_iff (rotateAt_ne_zero p.2)).mp hz
    rwa [hn, rotateAt_add, ← mul_assoc, div_mul_cancel₀ _ (rotateAt_ne_zero q.2)] at h
  · rintro ⟨n, hn, hz⟩
    refine ⟨?_, n, hn⟩
    rw [hz, hn, rotateAt_add]
    exact mul_div_mul_right _ _ (rotateAt_ne_zero _)

private theorem rotateAt_int_period (n : ℤ) :
    rotateAt (n * (2 * Real.pi)) = (-1 : ℂ) ^ n := by
  rw [rotateAt, show (n : ℝ) * (2 * Real.pi) / 2 = n * Real.pi by ring,
    Circle.exp_intCast_mul, Circle.coe_zpow, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Equality in the geometric cable is exactly the integer suspension relation
with the half-turn acting at each full revolution (X l.5840–5842). -/
theorem unfoldAngle_eq_iff (p q : HalfTurnFiber × ℝ) :
    unfoldAngle p = unfoldAngle q ↔
      ∃ n : ℤ, p.2 = q.2 + n * (2 * Real.pi) ∧ (p.1 : ℂ) = (q.1 : ℂ) * (-1 : ℂ) ^ n := by
  simpa only [rotateAt_int_period] using unfoldAngle_eq_iff_rotate p q

/-- One full turn in the angular parameter has the half-turn as its return map. -/
theorem unfoldAngle_halfTurn (z : HalfTurnFiber) (t : ℝ) :
    unfoldAngle (halfTurn z, t + 2 * Real.pi) = unfoldAngle (z, t) :=
  (unfoldAngle_eq_iff _ _).mpr ⟨1, by simp, by simp [halfTurn]⟩

/-- The cut-fibre suspension, using the integer return equivalence of `unfoldAngle_eq_iff`. -/
abbrev HalfTurnSuspension := Quotient (Setoid.ker unfoldAngle)

/-- The half-turn mapping torus is homeomorphic to the actual cable section,
with its exceptional core retained (X l.5840–5842 and 5860). -/
def halfTurnSuspensionHomeomorph : HalfTurnSuspension ≃ₜ Section :=
  (Homeomorph.quotientKerEquivRange
      (isOpenMap_unfoldAngle.isQuotientMap continuous_unfoldAngle unfoldAngle_surjective).isStrictMap).trans
    ((Homeomorph.setCongr (range_eq_univ.mpr unfoldAngle_surjective)).trans (Homeomorph.Set.univ Section))

/-- The homeomorphism respects the chosen angular coordinate and the original orbit coordinate. -/
@[simp] theorem halfTurnSuspensionHomeomorph_mk (p : HalfTurnFiber × ℝ) :
    halfTurnSuspensionHomeomorph (Quotient.mk (Setoid.ker unfoldAngle) p) = unfoldAngle p := rfl

private theorem angularCut_mem (z : HalfTurnFiber) : ((z : ℂ), (1 : Circle)) ∈ Section := by
  change ‖sectionOrbit ((z : ℂ), 1) - 1‖ < 3 / 2 ∧ sectionOrbit ((z : ℂ), 1) ≠ 2
  rw [sectionOrbit, Circle.coe_one, mul_one]
  exact z.property

private theorem angularCut_fst_mem {p : Section} (h : (p : ℂ × Circle).2 = 1) :
    (p : ℂ × Circle).1 ∈ HalfTurnFiber := by
  have hp := p.property
  change ‖sectionOrbit p - 1‖ < 3 / 2 ∧ sectionOrbit p ≠ 2 at hp
  change ‖(p : ℂ × Circle).1 ^ 2 - 1‖ < 3 / 2 ∧ (p : ℂ × Circle).1 ^ 2 ≠ 2
  simpa only [sectionOrbit, h, Circle.coe_one, mul_one] using hp

/-- The angular cut lies over `1` in the geometric cable chart.
The first projection gives its cut-fibre coordinate (X l.5860). -/
def angularCut : HalfTurnFiber ≃ₜ {p : Section // (p.1 : ℂ × Circle).2 = 1} where
  toFun z := ⟨⟨((z : ℂ), 1), angularCut_mem z⟩, rfl⟩
  invFun p := ⟨(p.1 : ℂ × Circle).1, angularCut_fst_mem p.property⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl p.property.symm))
  continuous_toFun :=
    ((continuous_subtypeVal.prodMk continuous_const).subtype_mk angularCut_mem).subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
    (fun p => angularCut_fst_mem p.property)

/-- The fibre has the two marked punctures above the ordinary hole in the orbit chart. -/
theorem mem_halfTurnFiber_iff (z : ℂ) :
    z ∈ HalfTurnFiber ↔ ‖z ^ 2 - 1‖ < 3 / 2 ∧
      z ≠ (Real.sqrt 2 : ℂ) ∧ z ≠ -(Real.sqrt 2 : ℂ) := by
  change (‖z ^ 2 - 1‖ < 3 / 2 ∧ z ^ 2 ≠ 2) ↔ _
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  simp only [ne_eq, ← h, sq_eq_sq_iff_eq_or_eq_neg, not_or]

/-- The angular cut embedding is the restriction of unfolding at angle zero. -/
@[simp] theorem unfoldAngle_zero (z : HalfTurnFiber) : unfoldAngle (z, 0) = (angularCut z).1 :=
  Subtype.ext (Prod.ext (by simp [unfoldAngle, angularCut, rotateAt]) Circle.exp_zero)

/-- The derivative of the ambient half-turn has positive real determinant (X l.5840). -/
theorem halfTurn_det : LinearMap.det (-(LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = 1 := by
  rw [← neg_one_smul ℝ (LinearMap.id : ℂ →ₗ[ℝ] ℂ), LinearMap.det_smul, LinearMap.det_id,
    Complex.finrank_real_complex]
  norm_num

end ExoticS4.KnotBar.CableBar
