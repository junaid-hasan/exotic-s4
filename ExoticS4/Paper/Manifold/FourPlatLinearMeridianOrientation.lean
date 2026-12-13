import ExoticS4.Paper.Manifold.FourPlatMeridianPhaseLinearization
import Mathlib.Basic.Sign.Defs
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The winding of an oriented linear meridian

The determinant of a real-linear map on the complex plane is the difference
of the squared norms of its complex-linear and conjugate-linear coefficients.
Its normalized image of the positive unit circle has the winding of the
dominant term (X, lines 947–961 and 1034–1035).
-/

open Complex
open scoped unitInterval ComplexConjugate

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

private def linearCoefficient (e : ℂ ≃L[ℝ] ℂ) : ℂ := (e 1 - Complex.I * e Complex.I) / 2

private def conjugateLinearCoefficient (e : ℂ ≃L[ℝ] ℂ) : ℂ := (e 1 + Complex.I * e Complex.I) / 2

private theorem linear_meridian_decomposition (e : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    e z = linearCoefficient e * z + conjugateLinearCoefficient e * conj z := by
  have he : e z = z.re • e 1 + z.im • e Complex.I := by
    rw [← map_smul e, ← map_smul e, ← map_add]
    apply congrArg e
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  have hc : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc
    e z = (z.re : ℂ) * e 1 + (z.im : ℂ) * e Complex.I := by simpa only [Complex.real_smul] using he
    _ = linearCoefficient e * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) +
        conjugateLinearCoefficient e * ((z.re : ℂ) - (z.im : ℂ) * Complex.I) := by
      unfold linearCoefficient conjugateLinearCoefficient
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [Complex.re_add_im, hc]

private theorem linear_meridian_det (e : ℂ ≃L[ℝ] ℂ) :
    e.toLinearEquiv.toLinearMap.det =
      Complex.normSq (linearCoefficient e) - Complex.normSq (conjugateLinearCoefficient e) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    linearCoefficient, conjugateLinearCoefficient, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]
  ring

private def coefficientPhase (a : ℂ) (ha : a ≠ 0) : Circle :=
  ⟨a / ‖a‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ha)]⟩

private theorem coe_coefficientPhase_mul (a : ℂ) (ha : a ≠ 0) (z : Circle) :
    ((coefficientPhase a ha * z : Circle) : ℂ) = a * (z : ℂ) / ‖a * (z : ℂ)‖ := by
  rw [Circle.coe_mul, norm_mul, Circle.norm_coe, mul_one]
  change a / ↑‖a‖ * (z : ℂ) = a * (z : ℂ) / ↑‖a‖
  rw [div_mul_eq_mul_div]

private theorem degree_dominant_term {x y z : Circle}
    (γ : Path x x) (α : Path y y) (β : Path z z)
    (a b : ℂ) (h : ‖b‖ < ‖a‖)
    (hγ : ∀ t : I, (γ t : ℂ) =
      (a * (α t : ℂ) + b * (β t : ℂ)) / ‖a * (α t : ℂ) + b * (β t : ℂ)‖) :
    Circle.degree γ = Circle.degree α := by
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt h)
  let A := (Path.refl (coefficientPhase a ha)).mul α
  have hA : Circle.degree A = Circle.degree α := by
    rw [Circle.degree_mul, Circle.degree_refl, zero_add]
  rw [← hA]
  let F : C(I × I, ℂ) :=
    ⟨fun p ↦ a * (α p.2 : ℂ) + (1 - (p.1 : ℝ)) • (b * (β p.2 : ℂ)), by fun_prop⟩
  apply Circle.degree_eq_of_homotopy_div_norm _ _ F
  · intro p h0
    have hu : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
    have hv : 1 - (p.1 : ℝ) ≤ 1 := sub_le_self _ p.1.property.1
    have hn : ‖(1 - (p.1 : ℝ)) • (b * (β p.2 : ℂ))‖ < ‖a * (α p.2 : ℂ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu, norm_mul, norm_mul,
        Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg b) hv).trans_lt h
    change a * (α p.2 : ℂ) + (1 - (p.1 : ℝ)) • (b * (β p.2 : ℂ)) = 0 at h0
    have he := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg] at he
    exact hn.ne he.symm
  · intro t
    have he : F (0, t) = a * (α t : ℂ) + b * (β t : ℂ) := by
      change a * (α t : ℂ) + (1 - (0 : ℝ)) • (b * (β t : ℂ)) = _
      rw [sub_zero, one_smul]
    rw [he]
    exact hγ t
  · intro t
    have he : F (1, t) = a * (α t : ℂ) := by
      change a * (α t : ℂ) + (1 - (1 : ℝ)) • (b * (β t : ℂ)) = _
      rw [sub_self, zero_smul, add_zero]
    rw [he]
    exact coe_coefficientPhase_mul a ha (α t)
  · intro t
    change a * (α 0 : ℂ) + (1 - (t : ℝ)) • (b * (β 0 : ℂ)) =
      a * (α 1 : ℂ) + (1 - (t : ℝ)) • (b * (β 1 : ℂ))
    rw [α.source, α.target, β.source, β.target]

private theorem degree_linearMeridianPhase_of_norm_lt (e : ℂ ≃L[ℝ] ℂ)
    (h : ‖conjugateLinearCoefficient e‖ < ‖linearCoefficient e‖) :
    Circle.degree (Circle.expLoop.map (linearMeridianPhase e).continuous) = 1 := by
  rw [← Circle.degree_expLoop]
  refine degree_dominant_term _ Circle.expLoop Circle.expLoop.inv
    (linearCoefficient e) (conjugateLinearCoefficient e) h (fun t ↦ ?_)
  change (linearMeridianPhase e (Circle.expLoop t) : ℂ) = _
  rw [coe_linearMeridianPhase_apply, linear_meridian_decomposition e (Circle.expLoop t)]
  simp only [Path.inv_apply, Circle.coe_inv_eq_conj]

private theorem degree_linearMeridianPhase_of_norm_gt (e : ℂ ≃L[ℝ] ℂ)
    (h : ‖linearCoefficient e‖ < ‖conjugateLinearCoefficient e‖) :
    Circle.degree (Circle.expLoop.map (linearMeridianPhase e).continuous) = -1 := by
  rw [← Circle.degree_expLoop, ← Circle.degree_inv]
  refine degree_dominant_term _ Circle.expLoop.inv Circle.expLoop
    (conjugateLinearCoefficient e) (linearCoefficient e) h (fun t ↦ ?_)
  change (linearMeridianPhase e (Circle.expLoop t) : ℂ) = _
  rw [coe_linearMeridianPhase_apply, linear_meridian_decomposition e (Circle.expLoop t), add_comm]
  simp only [Path.inv_apply, Circle.coe_inv_eq_conj]

/-- Given an invertible real-linear map `e : ℂ ≃L[ℝ] ℂ`, the normalized positive unit circle under
`e` winds with the sign of its real determinant (X, lines 947–961 and 1034–1035). -/
theorem degree_linearMeridianPhase_eq_sign_det (e : ℂ ≃L[ℝ] ℂ) :
    Circle.degree (Circle.expLoop.map (linearMeridianPhase e).continuous) =
      (↑(SignType.sign e.toLinearEquiv.toLinearMap.det) : ℤ) := by
  have hne := e.toLinearEquiv.isUnit_det'.ne_zero
  have hdet := linear_meridian_det e
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [sign_neg hn, SignType.coe_neg_one]
    apply degree_linearMeridianPhase_of_norm_gt
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · rw [sign_pos hp, SignType.coe_one]
    apply degree_linearMeridianPhase_of_norm_lt
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Given a continuous map `f : ℂ → ℂ` with `f 0 = 0` and invertible real Fréchet derivative
`e : ℂ ≃L[ℝ] ℂ` at `0`, every sufficiently small positive meridian circle winds with the sign of
the real determinant of `e` (X, lines 947–961 and 1034–1035). -/
theorem exists_meridianPhase_degree_eq_sign_det (f : C(ℂ, ℂ)) (h0 : f 0 = 0)
    (e : ℂ ≃L[ℝ] ℂ) (he : HasFDerivAt f e.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∃ hne : ∀ z : Circle, f (r • (z : ℂ)) ≠ 0,
        Circle.degree (Circle.expLoop.map (meridianPhase f r hne).continuous) =
          (↑(SignType.sign e.toLinearEquiv.toLinearMap.det) : ℤ) := by
  obtain ⟨δ, hδ, h⟩ := exists_meridianPhase_degree_eq f h0 e he
  refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
  obtain ⟨hne, hn⟩ := h r hr hrδ
  exact ⟨hne, hn.trans (degree_linearMeridianPhase_eq_sign_det e)⟩

end ExoticS4.KnotBar.Satellite.FourPlat
