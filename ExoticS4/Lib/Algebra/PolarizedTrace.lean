/-
Trace identities behind paper F, Theorem 4.4 (F l.2456–2466) and the trace recurrences
used in its proof (F l.2612–2617).
-/
module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polarized trace identities and the trace recurrence

The sweep operator `T_g` of paper F, Theorem 4.4 satisfies, at a common parameter
(F l.2462–2463),

`T_g T_h T_j − T_g T_{hj} − T_h T_{jg} − T_j T_{gh} + T_{ghj} + T_{gjh} = 0`,   `T_1 = 2`,

and the recurrences derived in the proof (F l.2612–2617, "Evaluating the polarized identity
on `(a, b, b)` and using cyclic invariance")

* `T_{ab²} = T_b T_{ab} − d_b T_a`,
* `T_{ab} = T_a T_b − d_b T_{a b⁻¹}`,   `d_b := (T_b^2 − T_{b^2})/2`,
* `d_{ab} = d_a d_b`, `d_b d_{b⁻¹} = 1`,
* `P_g = T_g^2 / d_g`,

where `det b = d_b` by Cayley–Hamilton.

Given `2 × 2` matrices over a commutative ring, the statements below prove
the corresponding matrix identities. Matrix inverse formulas require the determinant
to be a unit, and formulas dividing by `2` require `Invertible (2 : R)`.
The paper's `T_g` is a sweep operation. No comparison of these operations with
matrix traces or construction of a representation from the sweep operations is
proved here. In a supplied matrix representation, `d_g` is its determinant
(F l.2618–2619), which need not be one.

## Main declarations

* `trace_polarized` : the polarized trace identity for `2 × 2` matrices.
* `two_mul_det` : `2 det M = (tr M)² − tr (M * M)` (Cayley–Hamilton in trace form).
* `trace_mul_mul` : `T_{a b²} = T_b T_{ab} − (det b) T_a` (no invertibility hypotheses).
* `Characters.trace_mul_adjugate_fin_two` supplies the existing adjugate identity.
* `trace_mul_inv` / `trace_mul_inv'` :
  the `d_b T_{a b⁻¹}` form of the recurrence when `det b` is invertible.
* `trace_sq_sub_sq` : `2 · ((T_{ab})² − T_{(ab)²}) = (T_a² − T_{a²}) (T_b² − T_{b²})`,
  i.e. `d_{ab} = d_a d_b` in determinant form.
* `trace_sq_eq_half_mul` : `P_g = T_g^2 / d_g` in the form `T_g^2 = d_g · T_g · T_{g⁻¹}`.
-/

@[expose] public section

namespace ExoticS4

open Matrix

variable {R : Type*} [CommRing R]

/-- Given three `2 × 2` matrices over a commutative ring, their traces satisfy
the polarized identity corresponding to Paper F, Theorem 4.4 (F l.2462–2463):

`T_A T_B T_C − T_A T_{BC} − T_B T_{CA} − T_C T_{AB} + T_{ABC} + T_{ACB} = 0`. -/
theorem trace_polarized (A B C : Matrix (Fin 2) (Fin 2) R) :
    A.trace * B.trace * C.trace - A.trace * (B * C).trace - B.trace * (C * A).trace
      - C.trace * (A * B).trace + (A * B * C).trace + (A * C * B).trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Given a `2 × 2` matrix over a commutative ring, Cayley–Hamilton gives
`2 det M = (tr M)² − tr (M * M)`.
This identifies the paper's `d_M = (T_M^2 − T_{M²})/2` (F l.2612) with `det M`. -/
theorem two_mul_det (A : Matrix (Fin 2) (Fin 2) R) :
    2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- Given two `2 × 2` matrices, multiplicativity of their determinants gives
the following polynomial identity (Paper F, Theorem 4.4 proof, l.2616–2619):
`2 · ((T_{AB})² − T_{(AB)²}) = (T_A² − T_{A²}) (T_B² − T_{B²})`, i.e. `d_{AB} = d_A d_B`
for `d_M := (T_M² − T_{M²})/2`. -/
theorem trace_sq_sub_sq (A B : Matrix (Fin 2) (Fin 2) R) :
    2 * ((A * B).trace ^ 2 - ((A * B) * (A * B)).trace)
      = (A.trace ^ 2 - (A * A).trace) * (B.trace ^ 2 - (B * B).trace) := by
  have hA := (two_mul_det A).symm
  have hB := (two_mul_det B).symm
  have hAB := two_mul_det (A * B)
  rw [Matrix.det_mul] at hAB
  have h3 : (A * B).trace ^ 2 - ((A * B) * (A * B)).trace = 2 * (A.det * B.det) :=
    hAB.symm
  rw [hA, hB, h3]
  ring

/-- Given two `2 × 2` matrices, the matrix form of the trace recurrence
(Paper F, Theorem 4.4 proof, l.2612–2614): `T_{a b²} = T_b T_{ab} − (det b) T_a`. -/
theorem trace_mul_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B * B).trace = B.trace * (A * B).trace - B.det * A.trace := by
  simpa only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] using
    congrArg (fun M ↦ (A * M).trace) (Characters.mul_self_fin_two B)

/-- Given `2 × 2` matrices and a unit determinant for `B`, the adjugate identity
gives `T_A T_B − T_{AB} = (det B) · T_{A B⁻¹}`
(Paper F, Theorem 4.4 proof, l.2612–2614). -/
theorem trace_mul_inv (A B : Matrix (Fin 2) (Fin 2) R) (hB : IsUnit B.det) :
    A.trace * B.trace - (A * B).trace = B.det * (A * B⁻¹).trace := by
  have key : (A * B⁻¹).trace = Ring.inverse B.det * (A * B.adjugate).trace := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [key, ← mul_assoc, Ring.mul_inverse_cancel _ hB, one_mul]
  exact (Characters.trace_mul_adjugate_fin_two A B).symm

section InvertibleTwo

variable [Invertible (2 : R)]

/-- Given two `2 × 2` matrices with `B.det` a unit and `2` invertible,
the matrix form of the second recurrence (Paper F, Theorem 4.4 proof, l.2612–2614):
`T_{ab} = T_a T_b − d_b T_{a b⁻¹}`
with `d_b = (T_b² − T_{b^2})/2`, valid for invertible `b`. -/
theorem trace_mul_inv' (A B : Matrix (Fin 2) (Fin 2) R) (hB : IsUnit B.det) :
    (A * B).trace = A.trace * B.trace
      - (⅟ (2 : R) * (B.trace ^ 2 - (B * B).trace)) * (A * B⁻¹).trace := by
  have hBd : (⅟ (2 : R)) * (B.trace ^ 2 - (B * B).trace) = B.det := by
    rw [← two_mul_det B, ← mul_assoc, invOf_mul_self', one_mul]
  rw [hBd, ← trace_mul_inv A B hB]
  ring

/-- Given a `2 × 2` matrix with unit determinant and invertible `2`,
`T_g^2 = (T_g² − T_{g^2})/2 · T_g · T_{g⁻¹}` i.e. `P_g = T_g^2/d_g` in the form
used on F l.2617, valid when `g` is invertible and `2` is invertible. -/
theorem trace_sq_eq_half_mul (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUnit A.det) :
    A.trace ^ 2
      = (⅟ (2 : R) * (A.trace ^ 2 - (A * A).trace)) * (A.trace * (A⁻¹).trace) := by
  have hAd : (⅟ (2 : R)) * (A.trace ^ 2 - (A * A).trace) = A.det := by
    rw [← two_mul_det A, ← mul_assoc, invOf_mul_self', one_mul]
  rw [hAd]
  have hinv : A.det * (A⁻¹).trace = A.trace := by
    have key : (A⁻¹).trace = Ring.inverse A.det * A.adjugate.trace := by
      rw [Matrix.inv_def, Matrix.trace_smul, smul_eq_mul]
    rw [key, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul, Matrix.adjugate_fin_two]
    simp [Matrix.trace_fin_two]
    ring
  rw [← hinv]
  ring

end InvertibleTwo

end ExoticS4
