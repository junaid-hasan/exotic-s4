import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Normalize

/-!
# Linearization of the meridian winding

For a complex normal coordinate with invertible real derivative at the core,
the direction of its restriction to a sufficiently small positive circle is
homotopic to the direction of the derivative. This compares the local winding
before deciding its sign (X, lines 947–961 and 1034–1035).
-/

open Filter Metric Set Topology
open scoped Asymptotics unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- Given a continuous map `f : ℂ → ℂ` and radius `r` such that `f` does not vanish on the circle
of radius `r`, the normalized image of that circle (X, lines 947–961 and 1034–1035). -/
def meridianPhase (f : C(ℂ, ℂ)) (r : ℝ) (hne : ∀ z : Circle, f (r • (z : ℂ)) ≠ 0) :
    C(Circle, Circle) :=
  (f.comp ⟨fun z : Circle ↦ r • (z : ℂ), by fun_prop⟩).normalizeToCircle hne

@[simp] theorem coe_meridianPhase_apply (f : C(ℂ, ℂ)) (r : ℝ)
    (hne : ∀ z : Circle, f (r • (z : ℂ)) ≠ 0) (z : Circle) :
    (meridianPhase f r hne z : ℂ) = f (r • (z : ℂ)) / ‖f (r • (z : ℂ))‖ :=
  ContinuousMap.coe_normalizeToCircle_apply _ _ _

/-- The direction of a real-linear derivative on the positive unit circle
(X, lines 947–961 and 1034–1035). -/
def linearMeridianPhase (e : ℂ ≃L[ℝ] ℂ) : C(Circle, Circle) :=
  (⟨fun z : Circle ↦ e (z : ℂ), e.continuous.comp continuous_subtypeVal⟩ :
    C(Circle, ℂ)).normalizeToCircle
      (fun z hz ↦ z.coe_ne_zero (e.injective (hz.trans e.map_zero.symm)))

@[simp] theorem coe_linearMeridianPhase_apply (e : ℂ ≃L[ℝ] ℂ) (z : Circle) :
    (linearMeridianPhase e z : ℂ) = e (z : ℂ) / ‖e (z : ℂ)‖ :=
  ContinuousMap.coe_normalizeToCircle_apply _ _ _

/-- The straight segment from the rescaled value of the normal coordinate to
the derivative, at each fixed circle argument (X, lines 947–961 and 1034–1035). -/
def meridianPhaseLinearizationSegment (f : C(ℂ, ℂ)) (e : ℂ ≃L[ℝ] ℂ) (r : ℝ) :
    C(I × Circle, ℂ) :=
  ⟨fun p ↦ e (p.2 : ℂ) + (1 - (p.1 : ℝ)) • (r⁻¹ • f (r • (p.2 : ℂ)) - e (p.2 : ℂ)),
    by fun_prop⟩

private theorem linearMeridian_norm_lower (e : ℂ ≃L[ℝ] ℂ) (z : Circle) :
    1 / (‖e.symm.toContinuousLinearMap‖ + 1) ≤ ‖e (z : ℂ)‖ := by
  have hc : 0 < ‖e.symm.toContinuousLinearMap‖ + 1 := by positivity
  apply (div_le_iff₀ hc).2
  have h := e.symm.toContinuousLinearMap.le_opNorm (e (z : ℂ))
  change ‖e.symm (e (z : ℂ))‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (z : ℂ)‖ at h
  rw [e.symm_apply_apply, Circle.norm_coe] at h
  nlinarith only [h, norm_nonneg (e (z : ℂ))]

private theorem exists_scaledMeridian_error_bound (f : C(ℂ, ℂ)) (h0 : f 0 = 0)
    (e : ℂ ≃L[ℝ] ℂ) (he : HasFDerivAt f e.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ z : Circle,
      ‖r⁻¹ • f (r • (z : ℂ)) - e (z : ℂ)‖ < ‖e (z : ℂ)‖ := by
  let μ : ℝ := 1 / (‖e.symm.toContinuousLinearMap‖ + 1)
  have hμ : 0 < μ := by unfold μ; positivity
  let c : ℝ := μ / 2
  have hc : 0 < c := half_pos hμ
  have hO : (fun x : ℂ ↦ f x - e x) =o[𝓝 0] (fun x : ℂ ↦ x) := by
    simpa only [h0, sub_zero, ContinuousLinearEquiv.coe_coe] using he.isLittleO
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hO.def hc)
  refine ⟨δ, hδ, fun r hr hrδ z ↦ ?_⟩
  have hn : ‖r • (z : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hr.le, mul_one]
  have hz : r • (z : ℂ) ∈ ball (0 : ℂ) δ :=
    mem_ball_zero_iff.mpr (by rw [hn]; exact hrδ)
  have h := hsmall hz
  change ‖f (r • (z : ℂ)) - e (r • (z : ℂ))‖ ≤ c * ‖r • (z : ℂ)‖ at h
  rw [hn] at h
  have hs : r⁻¹ • f (r • (z : ℂ)) - e (z : ℂ) = r⁻¹ • (f (r • (z : ℂ)) - e (r • (z : ℂ))) := by
    rw [smul_sub, map_smul e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  calc
    _ ≤ r⁻¹ * (c * r) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    _ = c := by rw [← mul_assoc, mul_comm r⁻¹ c, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    _ < ‖e (z : ℂ)‖ := by
      exact (half_lt_self hμ).trans_le (linearMeridian_norm_lower e z)

/-- Given a continuous map `f : ℂ → ℂ` with `f 0 = 0` and invertible real Fréchet derivative
`e : ℂ ≃L[ℝ] ℂ` at `0`, at every sufficiently small positive radius the normalized meridian image
is homotopic to the normalized derivative via the normalized straight segment from the rescaled
image to the derivative (X, lines 947–961 and 1034–1035). -/
theorem exists_meridianPhaseLinearization (f : C(ℂ, ℂ)) (h0 : f 0 = 0)
    (e : ℂ ≃L[ℝ] ℂ) (he : HasFDerivAt f e.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ (hne : ∀ z : Circle, f (r • (z : ℂ)) ≠ 0)
        (H : (meridianPhase f r hne).Homotopy (linearMeridianPhase e)),
        ∀ p : I × Circle, (H p : ℂ) =
          meridianPhaseLinearizationSegment f e r p /
            ‖meridianPhaseLinearizationSegment f e r p‖ := by
  obtain ⟨δ, hδ, hb⟩ := exists_scaledMeridian_error_bound f h0 e he
  refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
  let P := meridianPhaseLinearizationSegment f e r
  have hP (p : I × Circle) : P p ≠ 0 := by
    let a := r⁻¹ • f (r • (p.2 : ℂ)) - e (p.2 : ℂ)
    have ht : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
    have hu : 1 - (p.1 : ℝ) ≤ 1 := sub_le_self _ p.1.property.1
    have hlt : ‖(1 - (p.1 : ℝ)) • a‖ < ‖e (p.2 : ℂ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg a) hu).trans_lt (hb r hr hrδ p.2)
    intro hzero
    change e (p.2 : ℂ) + (1 - (p.1 : ℝ)) • a = 0 at hzero
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_neg] at hn
    exact hlt.ne hn.symm
  have hP₀ (z : Circle) : P (0, z) = r⁻¹ • f (r • (z : ℂ)) := by
    change e (z : ℂ) + (1 - (0 : ℝ)) • (r⁻¹ • f (r • (z : ℂ)) - e (z : ℂ)) = _
    rw [sub_zero, one_smul, ← add_sub_assoc, add_sub_cancel_left]
  have hP₁ (z : Circle) : P (1, z) = e (z : ℂ) := by
    change e (z : ℂ) + (1 - (1 : ℝ)) • (r⁻¹ • f (r • (z : ℂ)) - e (z : ℂ)) = _
    rw [sub_self, zero_smul, add_zero]
  have hne (z : Circle) : f (r • (z : ℂ)) ≠ 0 := by
    intro hz
    exact hP (0, z) (by rw [hP₀, hz, smul_zero])
  let H : (meridianPhase f r hne).Homotopy (linearMeridianPhase e) :=
    { toContinuousMap := P.normalizeToCircle hP
      map_zero_left := fun z ↦ Circle.ext (by
        change (P.normalizeToCircle hP (0, z) : ℂ) = (meridianPhase f r hne z : ℂ)
        rw [ContinuousMap.coe_normalizeToCircle_apply, coe_meridianPhase_apply, hP₀,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), Complex.real_smul,
          Complex.ofReal_mul,
          mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hr).ne')])
      map_one_left := fun z ↦ Circle.ext (by
        change (P.normalizeToCircle hP (1, z) : ℂ) = (linearMeridianPhase e z : ℂ)
        rw [ContinuousMap.coe_normalizeToCircle_apply, coe_linearMeridianPhase_apply, hP₁]) }
  refine ⟨hne, H, fun p ↦ ?_⟩
  change (P.normalizeToCircle hP p : ℂ) = P p / ‖P p‖
  exact ContinuousMap.coe_normalizeToCircle_apply P hP p

/-- Given a continuous map `f : ℂ → ℂ` with `f 0 = 0` and invertible real Fréchet derivative
`e : ℂ ≃L[ℝ] ℂ` at `0`, the winding of every sufficiently small positive meridian circle equals the
degree of the normalized real-linear derivative (X, lines 947–961 and 1034–1035). -/
theorem exists_meridianPhase_degree_eq (f : C(ℂ, ℂ)) (h0 : f 0 = 0)
    (e : ℂ ≃L[ℝ] ℂ) (he : HasFDerivAt f e.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ hne : ∀ z : Circle, f (r • (z : ℂ)) ≠ 0,
        Circle.degree (Circle.expLoop.map (meridianPhase f r hne).continuous) =
          Circle.degree (Circle.expLoop.map (linearMeridianPhase e).continuous) := by
  obtain ⟨δ, hδ, h⟩ := exists_meridianPhaseLinearization f h0 e he
  refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
  obtain ⟨hne, H, _⟩ := h r hr hrδ
  refine ⟨hne, ?_⟩
  let F : C(I × I, Circle) := H.toContinuousMap.comp
    ⟨fun p ↦ (p.1, Circle.expLoop p.2), continuous_fst.prodMk
      (Circle.expLoop.continuous.comp continuous_snd)⟩
  apply Circle.degree_eq_of_homotopy _ _ F
  · intro t
    exact H.map_zero_left (Circle.expLoop t)
  · intro t
    exact H.map_one_left (Circle.expLoop t)
  · intro t
    exact congrArg (fun z ↦ H (t, z)) (Circle.expLoop.source.trans Circle.expLoop.target.symm)

end ExoticS4.KnotBar.Satellite.FourPlat
