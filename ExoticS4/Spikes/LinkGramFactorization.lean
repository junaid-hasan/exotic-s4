import ExoticS4.Lib.Algebra.AdjointSL2
import ExoticS4.Spikes.LinkGram
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The symbolic nine-word link Gram determinant

Given a diagonal determinant-one first strand matrix and a determinant-one
second strand matrix with the same trace, the adjoint columns of `u^i v u^j`
form a diagonally weighted Kronecker square of a Vandermonde matrix. The
trace pairing on the matrix units gives the sign of the Gram determinant
(R09; X §3.2, lines 1034–1066, and the minors at lines 2086–2095 and 3500–3501).
This is a matrix identity; it does not construct a matched pin or prove density.
-/

open Matrix Finset
open scoped Kronecker

namespace ExoticS4.Spikes.LinkGram

open ExoticS4.AdjointSL2

private abbrev Index := Fin 3 × Fin 3

variable {R : Type*} [CommRing R]

private def words (u v : Matrix.SpecialLinearGroup (Fin 2) R) (i : Index) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  u ^ i.1.val * v * u ^ i.2.val

private theorem word_index (u v : Matrix.SpecialLinearGroup (Fin 2) R) (i : Index) :
    (words u v i).val = word u.val v.val (finProdFinEquiv i) := by
  obtain ⟨i, j⟩ := i
  fin_cases i <;> fin_cases j <;> rfl

private def columns (u v : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix Index Index R :=
  .of fun r i ↦ adMat (words u v i) r.1 r.2

private def transposePair : Equiv.Perm Index := Equiv.prodComm (Fin 3) (Fin 3)

private def pairing : Matrix Index Index R := (1 : Matrix Index Index R).submatrix transposePair id

private theorem pairing_det : (pairing : Matrix Index Index R).det = -1 := by
  have h : transposePair = Equiv.swap (0, 1) (1, 0) *
      Equiv.swap (0, 2) (2, 0) * Equiv.swap (1, 2) (2, 1) := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  unfold pairing
  rw [Matrix.det_permute, Matrix.det_one, mul_one, h]
  simp

private theorem pairing_mul (C : Matrix Index Index R) (r i : Index) :
    ((pairing : Matrix Index Index R) * C) r i = C (r.2, r.1) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (transposePair r)]
  · change (1 : Matrix Index Index R) (transposePair r) (transposePair r) *
      C (transposePair r) i = _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  · intro j _ hj
    simp [pairing, Ne.symm hj]
  · simp

private theorem gram_factor (u v : Matrix.SpecialLinearGroup (Fin 2) R) :
    (Matrix.of fun i j : Index ↦ ((words u v i).val * (words u v j).val).trace ^ 2 - 1) =
      (columns u v)ᵀ * pairing * columns u v := by
  ext i j
  rw [Matrix.of_apply, ← trace_adMat_mul, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.trace, Fintype.sum_prod_type]
  simp_rw [pairing_mul]
  simp only [Matrix.transpose_apply, columns, Matrix.of_apply,
    Matrix.diag_apply, Matrix.mul_apply]

private def diagonalStrand (q r : R) (h : q * r = 1) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![q, 0; 0, r], by simpa [Matrix.det_fin_two] using h⟩

private def secondStrand (a b d f : R) (h : a * f - b * d = 1) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![a, b; d, f], by simpa [Matrix.det_fin_two] using h⟩

private def eigenvalues (q r : R) : Fin 3 → R := ![q ^ 2, 1, r ^ 2]

private theorem ad_diagonalStrand (q r : R) (h : q * r = 1) :
    adMat (diagonalStrand q r h) = Matrix.diagonal (eigenvalues q r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMat, adMatVal, diagonalStrand, eigenvalues, h]

private def vandermonde (q r : R) : Matrix (Fin 3) (Fin 3) R :=
  .of fun j i ↦ eigenvalues q r j ^ i.val

private theorem columns_factor (q r : R) (hq : q * r = 1)
    (v : Matrix.SpecialLinearGroup (Fin 2) R) :
    columns (diagonalStrand q r hq) v =
      Matrix.diagonal (fun p : Index ↦ adMat v p.1 p.2) *
        (vandermonde q r ⊗ₖ vandermonde q r) := by
  ext ⟨a, b⟩ ⟨i, j⟩
  simp only [columns, Matrix.of_apply, words, map_mul, map_pow, ad_diagonalStrand,
    Matrix.diagonal_pow, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kronecker_apply,
    vandermonde, Pi.pow_apply]
  ring

private theorem vandermonde_det_sq (q r : R) (h : q * r = 1) :
    (vandermonde q r).det ^ 2 = (q + r) ^ 2 * ((q + r) ^ 2 - 4) ^ 3 := by
  have hdet : (vandermonde q r).det =
      (1 - q ^ 2) * (r ^ 2 - q ^ 2) * (r ^ 2 - 1) := by
    simp [Matrix.det_fin_three, vandermonde, eigenvalues]
    ring
  have h₀ : 1 - q ^ 2 = -q * (q - r) := by linear_combination -h
  have h₁ : r ^ 2 - 1 = -r * (q - r) := by linear_combination h
  have h₂ : (q - r) ^ 2 = (q + r) ^ 2 - 4 := by linear_combination -4 * h
  rw [hdet, h₀, h₁]
  calc
    _ = (q * r) ^ 2 * (q + r) ^ 2 * ((q - r) ^ 2) ^ 3 := by ring
    _ = _ := by rw [h, h₂, one_pow, one_mul]

private theorem adjoint_entry_prod (a b d f : R) (h : a * f - b * d = 1) :
    (∏ i : Index, adMat (secondStrand a b d f h) i.1 i.2) =
      4 * (a * b * d * f) ^ 4 * (a * f + b * d) := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_three, adMat, adMatVal, secondStrand]
  ring

private theorem det_columns_sq (q r a b d f : R) (hq : q * r = 1)
    (hv : a * f - b * d = 1) :
    (columns (diagonalStrand q r hq) (secondStrand a b d f hv)).det ^ 2 =
      16 * (q + r) ^ 12 * (((q + r) ^ 2 - 4) * (b * d)) ^ 8 *
        (((q + r) ^ 2 - 4) * (a * f)) ^ 8 *
        (((q + r) ^ 2 - 4) * (a * f + b * d)) ^ 2 := by
  rw [columns_factor, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_kronecker,
    adjoint_entry_prod]
  simp only [Fintype.card_fin]
  calc
    _ = (4 * (a * b * d * f) ^ 4 * (a * f + b * d)) ^ 2 *
        ((vandermonde q r).det ^ 2) ^ 6 := by ring
    _ = _ := by
      rw [vandermonde_det_sq q r hq]
      generalize q + r = c
      generalize c ^ 2 - 4 = D
      ring

private theorem trace_relation (q r a b d f : R) (hq : q * r = 1)
    (hv : a * f - b * d = 1) (hc : a + f = q + r) :
    let c := q + r
    let t := q * f + r * a
    let D := c ^ 2 - 4
    let e := (t - 2) * (t + 2 - c ^ 2)
    D * (b * d) = -e := by
  have hsum : q * a + r * f = (q + r) ^ 2 - (q * f + r * a) := by
    calc
      _ = (q + r) * (a + f) - (q * f + r * a) := by ring
      _ = _ := by rw [hc, pow_two]
  have hprod : (q * f + r * a) * (q * a + r * f) =
      a * f * ((q + r) ^ 2 - 4) + (a + f) ^ 2 := by
    linear_combination (a - f) ^ 2 * hq
  rw [hsum, hc] at hprod
  dsimp
  linear_combination -hprod - ((q + r) ^ 2 - 4) * hv

private theorem minor_eq_neg_det_columns_sq (u v : Matrix.SpecialLinearGroup (Fin 2) R) :
    minor u.val v.val = -(columns u v).det ^ 2 := by
  let e : Index ≃ Fin 9 := finProdFinEquiv
  let G : Matrix (Fin 9) (Fin 9) R :=
    .of fun i j ↦ (word u.val v.val i * word u.val v.val j).trace ^ 2 - 1
  calc
    minor u.val v.val = (G.submatrix e e).det := (Matrix.det_submatrix_equiv_self e G).symm
    _ = ((columns u v)ᵀ * pairing * columns u v).det := by
      rw [← gram_factor]
      apply congrArg Matrix.det
      ext i j
      simp only [G, e, Matrix.submatrix_apply, Matrix.of_apply, word_index]
    _ = _ := by
      simp only [Matrix.det_mul, Matrix.det_transpose, pairing_det]
      ring

/-- Given `q * r = 1`, `a * f - b * d = 1`, and equal strand traces
`a + f = q + r`, the R09 minor has the displayed factorization. The first
strand matrix is already diagonal. The trace coordinates are
`c = tr(u) = tr(v)` and `t = tr(u v⁻¹)` from X §3.2, lines 1040–1049;
the Gram minor is the one used at X 2086–2095 and 3500–3501. -/
theorem minor_diagonal_factorization (q r a b d f : R) (hq : q * r = 1)
    (hv : a * f - b * d = 1) (hc : a + f = q + r) :
    let c := q + r
    let t := q * f + r * a
    let D := c ^ 2 - 4
    let e := (t - 2) * (t + 2 - c ^ 2)
    minor !![q, 0; 0, r] !![a, b; d, f] =
      -16 * c ^ 12 * e ^ 8 * (D - e) ^ 8 * (D - 2 * e) ^ 2 := by
  dsimp only
  change minor (diagonalStrand q r hq).val (secondStrand a b d f hv).val = _
  rw [minor_eq_neg_det_columns_sq, det_columns_sq]
  have hs := trace_relation q r a b d f hq hv hc
  dsimp only at hs
  set c := q + r
  set D := c ^ 2 - 4
  set e := (q * f + r * a - 2) * (q * f + r * a + 2 - c ^ 2)
  have hd : D * (b * d) = -e := hs
  have ha : D * (a * f) = D - e := by linear_combination hd + D * hv
  have hb : D * (a * f + b * d) = D - 2 * e := by linear_combination ha + hd
  have he : (-e) ^ 8 = e ^ 8 := by rw [neg_pow, show (-1 : R) ^ 8 = 1 by norm_num, one_mul]
  simp only [hd, ha, hb, he, neg_mul]

/-- The symbolic formula evaluates the prime-13 minor of the characteristic-41
specialization in R09, using the link-constituent words of X 3500–3501. -/
theorem gram_det_prime13 : minor u.val (v 1).val = 23 := by
  change minor !![2, 0; 0, 21] !![22, 1; 21, 1] = (23 : ZMod 41)
  rw [minor_diagonal_factorization (2 : ZMod 41) 21 22 1 21 1
    (by decide) (by decide) (by decide)]
  decide

end ExoticS4.Spikes.LinkGram
