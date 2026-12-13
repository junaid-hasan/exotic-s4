/-
Unreduced Burau representation `B_n → GL_n(ℤ[T, T⁻¹])`, determinant formula `(-T)^writhe`,
invariant constant vector, and specialization to permutation matrices at `T = 1`.
-/
module

public import ExoticS4.Lib.Algebra.ArtinBraidGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unreduced Burau Representation

Continuing `ExoticS4.Lib.Algebra.ArtinBraidGroup`: constructs the unreduced Burau representation
`burauRep : ArtinBraid n →* GL (Fin n) (LaurentPolynomial ℤ)` and proves `det_burauRep`,
`burauRep_mulVec_const`, and `burauRep_eval_one_eq_permMatrix`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArtinBraidBurau

open scoped Matrix

/-! ### Section 4: Unreduced Burau representation -/

/-- The unit `T ∈ (LaurentPolynomial ℤ)ˣ`. -/
def tUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

/-- The unit `-T ∈ (LaurentPolynomial ℤ)ˣ`. -/
def negTUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨-LaurentPolynomial.T 1, -LaurentPolynomial.T (-1),
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp,
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp⟩

@[simp]
theorem tUnit_val : (tUnit : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := rfl

@[simp]
theorem tUnit_inv_val : ((tUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T (-1) := rfl

@[simp]
theorem negTUnit_val : (negTUnit : LaurentPolynomial ℤ) = -LaurentPolynomial.T 1 := rfl

theorem tUnit_pow_val (k : ℕ) : ((tUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T (k : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Units.val_mul, ih, tUnit_val, ← LaurentPolynomial.T_add]
    push_cast
    rfl

theorem tUnit_zpow_val (k : ℤ) : ((tUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
    LaurentPolynomial.T k := by
  cases k with
  | ofNat m => exact tUnit_pow_val m
  | negSucc m =>
    rw [zpow_negSucc]
    have hmul :
        LaurentPolynomial.T (-(m + 1 : ℤ)) *
          ((tUnit ^ (m + 1) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 := by
      rw [tUnit_pow_val, ← LaurentPolynomial.T_add]
      push_cast
      simp
    have hmul' := congrArg (· * (((tUnit ^ (m + 1))⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ)) hmul
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] at hmul'
    rw [← hmul']
    rfl

theorem laurent_T_injective : Function.Injective (LaurentPolynomial.T (R := ℤ)) := by
  intro a b h
  have hc := congrArg (fun p => AddMonoidAlgebra.coeff p a) h
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at hc
  by_contra hne
  have hne' : b ≠ a := Ne.symm hne
  simp [hne'] at hc

theorem fintype_sum_eq_add {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → M) {a b : α} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2), Finset.sum_pair hab]

/-- The `n × n` unreduced Burau matrix for `σ_i`, acting on coordinates `(i, i + 1)` by
`[[1 - T, T], [1, 0]]` and as the identity elsewhere. -/
def burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r.val = i.val then
      if c.val = i.val then 1 - LaurentPolynomial.T 1
      else if c.val = i.val + 1 then LaurentPolynomial.T 1
      else 0
    else if r.val = i.val + 1 then
      if c.val = i.val then 1 else 0
    else
      if r = c then 1 else 0

/-- The inverse of `burauMatrix i`, acting on `(i, i + 1)` by `[[0, 1], [T⁻¹, 1 - T⁻¹]]`. -/
def burauMatrixInv {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r.val = i.val then
      if c.val = i.val + 1 then 1 else 0
    else if r.val = i.val + 1 then
      if c.val = i.val then LaurentPolynomial.T (-1)
      else if c.val = i.val + 1 then 1 - LaurentPolynomial.T (-1)
      else 0
    else
      if r = c then 1 else 0

theorem burauMatrix_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) (r c : Fin n) :
    (burauMatrix i * M) r c =
      if r.val = i.val then
        (1 - LaurentPolynomial.T 1) * M ⟨i.val, by omega⟩ c +
          LaurentPolynomial.T 1 * M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then
        M ⟨i.val, by omega⟩ c
      else
        M r c := by
  have hi := i.isLt
  rw [Matrix.mul_apply]
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte]
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
      have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
      have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
      simp [burauMatrix, hr0, hk0', hk1'])]
    simp [burauMatrix, hr0]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩ (fun k _ hk => by
        have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
        simp [burauMatrix, hr1, hk']) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrix, hr1]
    · simp only [hr0, hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun k _ hk => by
        simp [burauMatrix, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrix, hr0, hr1]

theorem burauMatrixInv_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) (r c : Fin n) :
    (burauMatrixInv i * M) r c =
      if r.val = i.val then
        M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then
        LaurentPolynomial.T (-1) * M ⟨i.val, by omega⟩ c +
          (1 - LaurentPolynomial.T (-1)) * M ⟨i.val + 1, by omega⟩ c
      else
        M r c := by
  have hi := i.isLt
  rw [Matrix.mul_apply]
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩ (fun k _ hk => by
      have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      simp [burauMatrixInv, hr0, hk']) (fun h => absurd (Finset.mem_univ _) h)]
    simp [burauMatrixInv, hr0]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte]
      have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
        have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
        have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
        simp [burauMatrixInv, hr1, hk0', hk1'])]
      simp [burauMatrixInv, hr1]
    · simp only [hr0, hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun k _ hk => by
        simp [burauMatrixInv, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [burauMatrixInv, hr0, hr1]

theorem burauMatrix_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    burauMatrix i * burauMatrixInv i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrix_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  have hne : i.val ≠ i.val + 1 := by omega
  have hne' : i.val + 1 ≠ i.val := by omega
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte, burauMatrixInv, Matrix.of_apply, hne']
    by_cases hc0 : c.val = i.val
    · have hrc : r = c := Fin.ext (by omega)
      simp only [hc0, hrc, hne, ↓reduceIte, mul_zero, zero_add, hT]
    · by_cases hc1 : c.val = i.val + 1
      · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
        simp only [hc1, hrc, hne', ↓reduceIte]
        linear_combination -hT
      · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
        simp [hc0, hc1, hrc]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte, burauMatrixInv, Matrix.of_apply]
      by_cases hc1 : c.val = i.val + 1
      · have hrc : r = c := Fin.ext (by omega)
        simp [hc1, hrc]
      · have hrc : r ≠ c := fun h => hc1 (by rw [← h, hr1])
        simp [hc1, hrc]
    · simp [burauMatrixInv, hr0, hr1]

theorem burauMatrixInv_mul {n : ℕ} (i : Fin (n - 1)) :
    burauMatrixInv i * burauMatrix i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrixInv_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  have hne' : i.val + 1 ≠ i.val := by omega
  by_cases hr0 : r.val = i.val
  · simp only [hr0, ↓reduceIte, burauMatrix, Matrix.of_apply, hne']
    by_cases hc0 : c.val = i.val
    · have hrc : r = c := Fin.ext (by omega)
      simp [hc0, hrc]
    · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
      simp [hc0, hrc]
  · by_cases hr1 : r.val = i.val + 1
    · simp only [hr1, ↓reduceIte, burauMatrix, Matrix.of_apply, hne']
      by_cases hc0 : c.val = i.val
      · have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
        simp only [hc0, hrc, ↓reduceIte]
        linear_combination -hT
      · by_cases hc1 : c.val = i.val + 1
        · have hrc : r = c := Fin.ext (by omega)
          simp only [hc1, hrc, hne', ↓reduceIte, mul_zero, add_zero, hT]
        · have hrc : r ≠ c := fun h => hc1 (by rw [← h, hr1])
          simp [hc0, hc1, hrc]
    · simp [burauMatrix, hr0, hr1]

/-- The unreduced Burau generator in `GL (Fin n) (LaurentPolynomial ℤ)`. -/
def burauGL {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  ⟨burauMatrix i, burauMatrixInv i, burauMatrix_mul_inv i, burauMatrixInv_mul i⟩

theorem burauMatrix_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    burauMatrix i * burauMatrix j = burauMatrix j * burauMatrix i := by
  refine Matrix.ext fun r c => ?_
  rw [burauMatrix_mul_apply, burauMatrix_mul_apply]
  have hi0j : i.val ≠ j.val := by omega
  have hi0j1 : i.val ≠ j.val + 1 := by omega
  have hi1j : i.val + 1 ≠ j.val := by omega
  have hi1j1 : i.val + 1 ≠ j.val + 1 := by omega
  have hj0i : j.val ≠ i.val := by omega
  have hj0i1 : j.val ≠ i.val + 1 := by omega
  have hj1i : j.val + 1 ≠ i.val := by omega
  have hj1i1 : j.val + 1 ≠ i.val + 1 := by omega
  have hi_ne' : i.val + 1 ≠ i.val := by omega
  have hj_ne' : j.val + 1 ≠ j.val := by omega
  by_cases hri : r.val = i.val
  · simp only [hri, ↓reduceIte, burauMatrix, Matrix.of_apply, hi0j, hi0j1, hi1j, hi1j1]
    by_cases hc0 : c.val = i.val
    · have hEq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
      have hNe1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c :=
        fun e => hi_ne' (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc0, hEq0, hNe1]
    · by_cases hc1 : c.val = i.val + 1
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hEq1 : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
        simp [hc1, hNe0, hEq1]
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hNe1 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun e => hc1 (congrArg Fin.val e).symm
        simp [hc0, hc1, hNe0, hNe1]
  · by_cases hri1 : r.val = i.val + 1
    · simp only [hri1, ↓reduceIte, burauMatrix, Matrix.of_apply, hi0j, hi0j1, hi1j, hi1j1, hi_ne']
      by_cases hc0 : c.val = i.val
      · have hEq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        simp [hc0, hEq0]
      · have hNe0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        simp [hc0, hNe0]
    · by_cases hrj : r.val = j.val
      · simp only [hrj, ↓reduceIte, burauMatrix, Matrix.of_apply, hj0i, hj0i1, hj1i, hj1i1]
        by_cases hc0 : c.val = j.val
        · have hEq0 : (⟨j.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          have hNe1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
            fun e => hj_ne' (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc0, hEq0, hNe1]
        · by_cases hc1 : c.val = j.val + 1
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            have hEq1 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
            simp [hc1, hNe0, hEq1]
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            have hNe1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
              fun e => hc1 (congrArg Fin.val e).symm
            simp [hc0, hc1, hNe0, hNe1]
      · by_cases hrj1 : r.val = j.val + 1
        · simp only [hrj1, ↓reduceIte, burauMatrix, Matrix.of_apply,
            hj0i, hj0i1, hj1i, hj1i1, hj_ne']
          by_cases hc0 : c.val = j.val
          · have hEq0 : (⟨j.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
            simp [hc0, hEq0]
          · have hNe0 : (⟨j.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp [hc0, hNe0]
        · simp [burauMatrix, hri, hri1, hrj, hrj1]

theorem burauMatrix_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    burauMatrix i * burauMatrix j * burauMatrix i =
      burauMatrix j * burauMatrix i * burauMatrix j := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [burauMatrix_mul_apply]
  have hi2 : i.val ≠ j.val := by omega
  have hi3 : i.val ≠ j.val + 1 := by omega
  have hj1 : j.val + 1 ≠ j.val := by omega
  have hj2 : j.val ≠ i.val := by omega
  have hj3 : j.val + 1 ≠ i.val := by omega
  have h1j : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := Fin.ext h
  simp only [h1j]
  by_cases h0 : r.val = i.val
  · simp only [h0, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
    by_cases hc0 : c.val = i.val
    · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
      have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
        fun e => hj3 (by have := congrArg Fin.val e; dsimp at this; omega)
      simp only [hc0, hi2, hi3, heq0, hne3, ↓reduceIte]; ring
    · by_cases hc2 : c.val = j.val
      · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
        have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c :=
          fun e => hj1 (by have := congrArg Fin.val e; dsimp at this; omega)
        simp only [hc2, hj2, hne0, hne3, ↓reduceIte]; ring
      · by_cases hc3 : c.val = j.val + 1
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          have heq3 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc3.symm
          simp only [hc3, hj1, hj3, hne0, heq3, ↓reduceIte]; ring
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          have hne3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ c := fun e => hc3 (congrArg Fin.val e).symm
          simp only [hc0, hc2, hc3, hne0, hne3, ↓reduceIte]; ring
  · by_cases h2 : r.val = j.val
    · have h1 : r.val = i.val + 1 := by omega
      simp only [h1, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
      by_cases hc0 : c.val = i.val
      · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
        simp only [hc0, hi2, heq0, ↓reduceIte]; ring
      · by_cases hc2 : c.val = j.val
        · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
          simp only [hc2, hj2, hne0, ↓reduceIte]; ring
        · by_cases hc3 : c.val = j.val + 1
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc3, hj1, hj3, hne0, ↓reduceIte]; ring
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc0, hc2, hne0, ↓reduceIte]; ring
    · by_cases h3 : r.val = j.val + 1
      · simp only [h3, hi2, hi3, hj1, hj2, hj3, h, ↓reduceIte, burauMatrix, Matrix.of_apply]
        by_cases hc0 : c.val = i.val
        · have heq0 : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          simp only [hc0, heq0, ↓reduceIte]
        · by_cases hc2 : c.val = j.val
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc2, hj2, hne0, ↓reduceIte]
          · have hne0 : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun e => hc0 (congrArg Fin.val e).symm
            simp only [hc0, hne0, ↓reduceIte]
      · have h1 : r.val ≠ i.val + 1 := by omega
        simp [h0, h1, h2, h3, burauMatrix]

/-- The unreduced Burau representation
`burauRep n : ArtinBraid n →* GL (Fin n) (LaurentPolynomial ℤ)`. -/
def burauRep (n : ℕ) : ArtinBraid n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  lift (burauGL (n := n))
    (fun _ _ h => Units.ext (burauMatrix_comm_far h))
    (fun _ _ h => Units.ext (burauMatrix_adj_rel h))

@[simp]
theorem burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) = burauMatrix i :=
  congrArg Units.val (lift_sigma _ _ _ i)

/-- The determinant of each unreduced Burau generator matrix is `-T`. -/
@[simp]
theorem det_burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix i).det = -LaurentPolynomial.T 1 := by
  have hi := i.isLt
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let π : Equiv.Perm (Fin n) := Equiv.swap a b
  let M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) := (burauMatrix i).submatrix π id
  have hlower : M.IsLowerTriangular := by
    intro r c hrc
    have hlt : r.val < c.val := hrc
    change burauMatrix i (π r) c = 0
    by_cases hra : r = a
    · subst hra
      have hπ : π a = b := Equiv.swap_apply_left a b
      rw [hπ]
      have hc : c.val ≠ i.val := by dsimp [a] at hlt; omega
      simp [burauMatrix, b, hc]
    · by_cases hrb : r = b
      · subst hrb
        have hπ : π b = a := Equiv.swap_apply_right a b
        rw [hπ]
        have hc0 : c.val ≠ i.val := by dsimp [b] at hlt; omega
        have hc1 : c.val ≠ i.val + 1 := by dsimp [b] at hlt; omega
        simp [burauMatrix, a, hc0, hc1]
      · have hπ : π r = r := Equiv.swap_apply_of_ne_of_ne hra hrb
        rw [hπ]
        have hr0 : r.val ≠ i.val := fun h => hra (Fin.ext h)
        have hr1 : r.val ≠ i.val + 1 := fun h => hrb (Fin.ext h)
        have hne : r ≠ c := fun h => Nat.lt_irrefl r.val (h ▸ hlt)
        simp [burauMatrix, hr0, hr1, hne]
  have hdetM : M.det = LaurentPolynomial.T 1 := by
    rw [Matrix.det_of_isLowerTriangular M hlower]
    rw [Finset.prod_eq_single b (fun r _ hrb => by
      change burauMatrix i (π r) r = 1
      by_cases hra : r = a
      · subst hra
        rw [Equiv.swap_apply_left]
        simp [burauMatrix, a, b]
      · rw [Equiv.swap_apply_of_ne_of_ne hra hrb]
        have hr0 : r.val ≠ i.val := fun h => hra (Fin.ext h)
        have hr1 : r.val ≠ i.val + 1 := fun h => hrb (Fin.ext h)
        simp [burauMatrix, hr0, hr1]) (fun h => absurd (Finset.mem_univ _) h)]
    change burauMatrix i (π b) b = LaurentPolynomial.T 1
    rw [Equiv.swap_apply_right]
    simp [burauMatrix, a, b]
  have hperm := Matrix.det_permute π (burauMatrix i)
  change M.det = Equiv.Perm.sign π * (burauMatrix i).det at hperm
  rw [hdetM, Equiv.Perm.sign_swap hab] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
  linear_combination hperm

theorem det_burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    Matrix.det (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      -LaurentPolynomial.T 1 := by
  rw [burauRep_sigma, det_burauMatrix]

/-- For every braid `b ∈ ArtinBraid n`, `det (burauRep n b) = (-T) ^ writheInt b`. -/
theorem det_burauRep {n : ℕ} (b : ArtinBraid n) :
    Matrix.GeneralLinearGroup.det (burauRep n b) = negTUnit ^ writheInt b := by
  let φ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (Matrix.GeneralLinearGroup.det).comp (burauRep n)
  let ψ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (zpowersHom (LaurentPolynomial ℤ)ˣ negTUnit).comp (writhe n)
  have h : φ = ψ := hom_ext fun i => by
    apply Units.ext
    change Matrix.det (burauRep n (sigma i) :
      Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      ((negTUnit ^ (1 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
    rw [det_burauRep_sigma]
    simp
  exact DFunLike.congr_fun h b

/-- Every unreduced Burau matrix fixes the all-ones column vector `(1, …, 1)`. -/
theorem burauRep_mulVec_const {n : ℕ} (b : ArtinBraid n) :
    (burauRep n b : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ
      Function.const (Fin n) (1 : LaurentPolynomial ℤ) =
    Function.const (Fin n) (1 : LaurentPolynomial ℤ) := by
  let v : Fin n → LaurentPolynomial ℤ := Function.const (Fin n) 1
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | (burauRep n x : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v = v}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
        rw [← Matrix.mulVec_mulVec, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v
            = (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ
              ((burauRep n a : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v) := by rw [ha]
          _ = ((burauRep n (a⁻¹ * a) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ))) *ᵥ v := by
              rw [Matrix.mulVec_mulVec, map_mul, Units.val_mul]
          _ = v := by simp }
  exact generated_by_sigma H (fun i => by
    change (burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) *ᵥ v = v
    rw [burauRep_sigma]
    funext r
    have hi := i.isLt
    simp only [Matrix.mulVec, dotProduct, v, Function.const_apply, mul_one]
    by_cases hr0 : r.val = i.val
    · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [fintype_sum_eq_add _ hne (fun k hk0 hk1 => by
        have hk0' : k.val ≠ i.val := fun h => hk0 (Fin.ext h)
        have hk1' : k.val ≠ i.val + 1 := fun h => hk1 (Fin.ext h)
        simp [burauMatrix, hr0, hk0', hk1'])]
      simp [burauMatrix, hr0]
    · by_cases hr1 : r.val = i.val + 1
      · rw [Finset.sum_eq_single ⟨i.val, by omega⟩ (fun k _ hk => by
          have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
          simp [burauMatrix, hr1, hk']) (fun h => absurd (Finset.mem_univ _) h)]
        simp [burauMatrix, hr1]
      · rw [Finset.sum_eq_single r (fun k _ hk => by
          simp [burauMatrix, hr0, hr1, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [burauMatrix, hr0, hr1]) b

/-- Evaluation of `LaurentPolynomial ℤ` at `T = 1`. -/
def evalOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

/-- Evaluating `burauRep n b` at `T = 1` recovers the permutation matrix of `braidToPerm n b`. -/
theorem burauRep_eval_one_eq_permMatrix {n : ℕ} (b : ArtinBraid n) :
    (burauRep n b : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne =
      Matrix.permMatrixHom (braidToPerm n b) := by
  let H : Subgroup (ArtinBraid n) :=
    { carrier := {x | (burauRep n x : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne =
        Matrix.permMatrixHom (braidToPerm n x)}
      mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hc ⊢
        rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
          ha, hc]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Units.val_one]
        rw [← RingHom.mapMatrix_apply, map_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have hmul :
            ((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
            Matrix.permMatrixHom (braidToPerm n a) = 1 := by
          rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
            ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
        calc (burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne
            = ((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
              (Matrix.permMatrixHom (braidToPerm n a) *
              Matrix.permMatrixHom (braidToPerm n a⁻¹)) := by
              rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]
          _ = (((burauRep n a⁻¹ : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) *
              Matrix.permMatrixHom (braidToPerm n a)) *
              Matrix.permMatrixHom (braidToPerm n a⁻¹) := (Matrix.mul_assoc _ _ _).symm
          _ = Matrix.permMatrixHom (braidToPerm n a⁻¹) := by rw [hmul, Matrix.one_mul] }
  exact generated_by_sigma H (fun i => by
    refine Matrix.ext fun r c => ?_
    have hi := i.isLt
    change ((burauRep n (sigma i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).map evalOne) r c =
      Matrix.permMatrixHom (braidToPerm n (sigma i)) r c
    rw [burauRep_sigma, braidToPerm_sigma, Matrix.map_apply, Matrix.permMatrixHom_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hinv : (swapGen i)⁻¹ = swapGen i := Equiv.swap_inv _ _
    rw [hinv]
    by_cases hr0 : r.val = i.val
    · have hrEq : r = ⟨i.val, by omega⟩ := Fin.ext hr0
      rw [hrEq, swapGen, Equiv.swap_apply_left]
      by_cases hc0 : c.val = i.val
      · have hc1 : c.val ≠ i.val + 1 := by omega
        have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
        simp [burauMatrix, evalOne, hc0, hne]
      · by_cases hc1 : c.val = i.val + 1
        · have heq : (⟨i.val + 1, by omega⟩ : Fin n) = c := Fin.ext hc1.symm
          simp [burauMatrix, evalOne, hc1, heq]
        · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (congrArg Fin.val h).symm
          simp [burauMatrix, evalOne, hc0, hc1, hne]
    · by_cases hr1 : r.val = i.val + 1
      · have hrEq : r = ⟨i.val + 1, by omega⟩ := Fin.ext hr1
        rw [hrEq, swapGen, Equiv.swap_apply_right]
        by_cases hc0 : c.val = i.val
        · have heq : (⟨i.val, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
          simp [burauMatrix, evalOne, hc0, heq]
        · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
          simp [burauMatrix, evalOne, hc0, hne]
      · have hne0 : r ≠ ⟨i.val, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
        have hne1 : r ≠ ⟨i.val + 1, by omega⟩ := fun h => hr1 (congrArg Fin.val h)
        rw [swapGen, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        by_cases hrc : r = c
        · simp [burauMatrix, evalOne, hr0, hr1, hrc.symm]
        · simp [burauMatrix, evalOne, hr0, hr1, hrc]) b


end ExoticS4.ArtinBraidBurau
