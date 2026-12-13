/-
Reduced Burau representation `B_n → GL_{n-1}(ℤ[T, T⁻¹])`, determinant formula, and action of the
Garside half-twist and full twist (`Δ_n² ↦ T^n • I`).
-/
module

public import ExoticS4.Lib.Algebra.BurauUnreduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Burau Representation

Continuing `ExoticS4.Lib.Algebra.BurauUnreduced`: constructs the reduced Burau representation
`reducedBurauRep : ArtinBraid n →* GL (Fin (n - 1)) (LaurentPolynomial ℤ)` and proves
`det_reducedBurauRep` and `reducedBurauRep_garsideFullTwist`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArtinBraidBurau

open scoped Matrix

/-! ### Section 5: Reduced Burau representation -/

/-- The `(n - 1) × (n - 1)` reduced Burau matrix for `σ_i`, differing from the identity only in
row `i` where `(i, i - 1) ↦ T`, `(i, i) ↦ -T`, `(i, i + 1) ↦ 1`. -/
def reducedBurauMatrix {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r = i then
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c.val = i.val + 1 then 1 else 0)
    else if r = c then 1 else 0

/-- The inverse of `reducedBurauMatrix i`, differing from the identity only in row `i` where
`(i, i - 1) ↦ 1`, `(i, i) ↦ -T⁻¹`, `(i, i + 1) ↦ T⁻¹`. -/
def reducedBurauMatrixInv {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun r c =>
    if r = i then
      (if c.val + 1 = i.val then 1 else 0) +
      (if c = i then -LaurentPolynomial.T (-1) else 0) +
      (if c.val = i.val + 1 then LaurentPolynomial.T (-1) else 0)
    else if r = c then 1 else 0

private theorem sum_ite_val_add_one {m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin m) (f : Fin m → M) :
    (∑ k : Fin m, if k.val + 1 = i.val then f k else 0) =
      if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩ (fun k _ hk => by
      have hk' : k.val + 1 ≠ i.val := fun h => hk (Fin.ext (by dsimp; omega))
      simp [hk']) (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : i.val - 1 + 1 = i.val := by omega
    simp [h1]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : k.val + 1 ≠ i.val := by omega
      simp [hk]

private theorem sum_ite_val_eq_add_one {m : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin m) (f : Fin m → M) :
    (∑ k : Fin m, if k.val = i.val + 1 then f k else 0) =
      if hi : i.val + 1 < m then f ⟨i.val + 1, hi⟩ else 0 := by
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩ (fun k _ hk => by
      have hk' : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
      simp [hk']) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : k.val ≠ i.val + 1 := by have := k.isLt; omega
      simp [hk]

theorem reducedBurauMatrix_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) (r c : Fin (n - 1)) :
    (reducedBurauMatrix i * M) r c =
      if r = i then
        (if hi : 0 < i.val then LaurentPolynomial.T 1 * M ⟨i.val - 1, by omega⟩ c else 0) +
        (-LaurentPolynomial.T 1 * M i c) +
        (if hi : i.val + 1 < n - 1 then M ⟨i.val + 1, hi⟩ c else 0)
      else
        M r c := by
  rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte, reducedBurauMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (n - 1),
        (if k.val + 1 = r.val then LaurentPolynomial.T 1 else 0) * M k c) =
        if hi : 0 < r.val then LaurentPolynomial.T 1 * M ⟨r.val - 1, by omega⟩ c else 0 := by
      simp_rw [ite_mul, zero_mul]
      exact sum_ite_val_add_one r (fun k => LaurentPolynomial.T 1 * M k c)
    have h2 : (∑ k : Fin (n - 1),
        (if k = r then -LaurentPolynomial.T 1 else 0) * M k c) =
        -LaurentPolynomial.T 1 * M r c := by
      rw [Finset.sum_eq_single r (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have h3 : (∑ k : Fin (n - 1),
        (if k.val = r.val + 1 then (1 : LaurentPolynomial ℤ) else 0) * M k c) =
        if hi : r.val + 1 < n - 1 then M ⟨r.val + 1, hi⟩ c else 0 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      exact sum_ite_val_eq_add_one r (fun k => M k c)
    rw [h1, h2, h3]
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r (fun k _ hk => by
      simp [reducedBurauMatrix, hr, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [reducedBurauMatrix, hr]

theorem reducedBurauMatrixInv_mul_apply {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) (r c : Fin (n - 1)) :
    (reducedBurauMatrixInv i * M) r c =
      if r = i then
        (if hi : 0 < i.val then M ⟨i.val - 1, by omega⟩ c else 0) +
        (-LaurentPolynomial.T (-1) * M i c) +
        (if hi : i.val + 1 < n - 1 then
          LaurentPolynomial.T (-1) * M ⟨i.val + 1, hi⟩ c else 0)
      else
        M r c := by
  rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte, reducedBurauMatrixInv, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin (n - 1),
        (if k.val + 1 = r.val then (1 : LaurentPolynomial ℤ) else 0) * M k c) =
        if hi : 0 < r.val then M ⟨r.val - 1, by omega⟩ c else 0 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      exact sum_ite_val_add_one r (fun k => M k c)
    have h2 : (∑ k : Fin (n - 1),
        (if k = r then -LaurentPolynomial.T (-1) else 0) * M k c) =
        -LaurentPolynomial.T (-1) * M r c := by
      rw [Finset.sum_eq_single r (fun k _ hk => by simp [hk])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have h3 : (∑ k : Fin (n - 1),
        (if k.val = r.val + 1 then LaurentPolynomial.T (-1) else 0) * M k c) =
        if hi : r.val + 1 < n - 1 then
          LaurentPolynomial.T (-1) * M ⟨r.val + 1, hi⟩ c else 0 := by
      simp_rw [ite_mul, zero_mul]
      exact sum_ite_val_eq_add_one r (fun k => LaurentPolynomial.T (-1) * M k c)
    rw [h1, h2, h3]
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r (fun k _ hk => by
      simp [reducedBurauMatrixInv, hr, hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [reducedBurauMatrixInv, hr]

private theorem dite_pred_eq_ite {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) :
    (if hi : 0 < i.val then
      a * (if (⟨i.val - 1, by omega⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val + 1 = i.val then a else 0 := by
  by_cases hc : c.val + 1 = i.val
  · have hi : 0 < i.val := by omega
    have heq : (⟨i.val - 1, by omega⟩ : Fin m) = c := Fin.ext (by dsimp; omega)
    simp [hc, hi, heq]
  · by_cases hi : 0 < i.val
    · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ c :=
        fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc, hi, hne]
    · simp [hc, hi]

private theorem dite_pred_eq_ite_one {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) :
    (if hi : 0 < i.val then
      (if (⟨i.val - 1, by omega⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val + 1 = i.val then 1 else 0 := by
  simpa using dite_pred_eq_ite i c (1 : R)

private theorem dite_succ_eq_ite {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) :
    (if hi : i.val + 1 < m then
      a * (if (⟨i.val + 1, hi⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val = i.val + 1 then a else 0 := by
  by_cases hc : c.val = i.val + 1
  · have hi : i.val + 1 < m := by have := c.isLt; omega
    have heq : (⟨i.val + 1, hi⟩ : Fin m) = c := Fin.ext (by dsimp; omega)
    simp [hc, hi, heq]
  · by_cases hi : i.val + 1 < m
    · have hne : (⟨i.val + 1, hi⟩ : Fin m) ≠ c :=
        fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
      simp [hc, hi, hne]
    · simp [hc, hi]

private theorem dite_succ_eq_ite_one {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) :
    (if hi : i.val + 1 < m then
      (if (⟨i.val + 1, hi⟩ : Fin m) = c then (1 : R) else 0) else 0) =
    if c.val = i.val + 1 then 1 else 0 := by
  simpa using dite_succ_eq_ite i c (1 : R)

private theorem dite_pred_eq_ite_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) (f : ∀ (_ : 0 < i.val), R)
    (hf : ∀ hi : 0 < i.val, f hi = if (⟨i.val - 1, by omega⟩ : Fin m) = c then 1 else 0) :
    (if hi : 0 < i.val then a * f hi else 0) = if c.val + 1 = i.val then a else 0 := by
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte, hf hi]
    have h := dite_pred_eq_ite (R := R) i c a
    simp only [hi, ↓reduceDIte] at h
    exact h
  · have hc : ¬ (c.val + 1 = i.val) := by omega
    simp [hi, hc]

private theorem dite_pred_eq_ite_one_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (f : ∀ (_ : 0 < i.val), R)
    (hf : ∀ hi : 0 < i.val, f hi = if (⟨i.val - 1, by omega⟩ : Fin m) = c then 1 else 0) :
    (if hi : 0 < i.val then f hi else 0) = if c.val + 1 = i.val then 1 else 0 := by
  simpa using dite_pred_eq_ite_of (R := R) i c 1 f hf

private theorem dite_succ_eq_ite_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (a : R) (f : ∀ (_ : i.val + 1 < m), R)
    (hf : ∀ hi : i.val + 1 < m, f hi = if (⟨i.val + 1, hi⟩ : Fin m) = c then 1 else 0) :
    (if hi : i.val + 1 < m then a * f hi else 0) = if c.val = i.val + 1 then a else 0 := by
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte, hf hi]
    have h := dite_succ_eq_ite (R := R) i c a
    simp only [hi, ↓reduceDIte] at h
    exact h
  · have hc : ¬ (c.val = i.val + 1) := by have := c.isLt; omega
    simp [hi, hc]

private theorem dite_succ_eq_ite_one_of {m : ℕ} {R : Type*} [Semiring R]
    (i c : Fin m) (f : ∀ (_ : i.val + 1 < m), R)
    (hf : ∀ hi : i.val + 1 < m, f hi = if (⟨i.val + 1, hi⟩ : Fin m) = c then 1 else 0) :
    (if hi : i.val + 1 < m then f hi else 0) = if c.val = i.val + 1 then 1 else 0 := by
  simpa using dite_succ_eq_ite_of (R := R) i c 1 f hf

private theorem reducedBurauMatrix_apply_ne {n : ℕ} {i r c : Fin (n - 1)} (hr : r ≠ i) :
    reducedBurauMatrix i r c = if r = c then 1 else 0 := by
  simp [reducedBurauMatrix, hr]

private theorem reducedBurauMatrix_apply_self {n : ℕ} (i c : Fin (n - 1)) :
    reducedBurauMatrix i i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c.val = i.val + 1 then 1 else 0) := by
  simp [reducedBurauMatrix]

private theorem reducedBurauMatrixInv_apply_ne {n : ℕ} {i r c : Fin (n - 1)} (hr : r ≠ i) :
    reducedBurauMatrixInv i r c = if r = c then 1 else 0 := by
  simp [reducedBurauMatrixInv, hr]

private theorem reducedBurauMatrixInv_apply_self {n : ℕ} (i c : Fin (n - 1)) :
    reducedBurauMatrixInv i i c =
      (if c.val + 1 = i.val then 1 else 0) +
      (if c = i then -LaurentPolynomial.T (-1) else 0) +
      (if c.val = i.val + 1 then LaurentPolynomial.T (-1) else 0) := by
  simp [reducedBurauMatrixInv]

theorem reducedBurauMatrix_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix i * reducedBurauMatrixInv i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrix_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  by_cases hr : r = i
  · subst hr
    have hne_m : ∀ (hi : 0 < r.val), (⟨r.val - 1, by omega⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : r.val + 1 < n - 1), (⟨r.val + 1, hi⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    simp only [↓reduceIte, reducedBurauMatrixInv_apply_self]
    have h1 : (if hi : 0 < r.val then
        LaurentPolynomial.T 1 * reducedBurauMatrixInv r ⟨r.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = r.val then LaurentPolynomial.T 1 else 0 :=
      dite_pred_eq_ite_of r c (LaurentPolynomial.T 1) _ fun hi =>
        reducedBurauMatrixInv_apply_ne (hne_m hi)
    have h2 : (if hi : r.val + 1 < n - 1 then
        reducedBurauMatrixInv r ⟨r.val + 1, hi⟩ c else 0) =
        if c.val = r.val + 1 then 1 else 0 :=
      dite_succ_eq_ite_one_of r c _ fun hi =>
        reducedBurauMatrixInv_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hrc : r = c
    · subst hrc
      have ha : ¬ (r.val + 1 = r.val) := by omega
      have hb : ¬ (r.val = r.val + 1) := by omega
      simp only [ha, hb, ↓reduceIte]; linear_combination hT
    · have hcr : c ≠ r := Ne.symm hrc
      by_cases ha : c.val + 1 = r.val
      · have hb : c.val ≠ r.val + 1 := by omega
        simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
      · by_cases hb : c.val = r.val + 1
        · simp only [ha, ↓reduceIte]
          simp only [hrc, hcr, hb, ↓reduceIte]; linear_combination -hT
        · simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
  · simp [reducedBurauMatrixInv_apply_ne hr, hr]

theorem reducedBurauMatrixInv_mul {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrixInv i * reducedBurauMatrix i = 1 := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrixInv_mul_apply, Matrix.one_apply]
  have hT : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]; simp
  by_cases hr : r = i
  · subst hr
    have hne_m : ∀ (hi : 0 < r.val), (⟨r.val - 1, by omega⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : r.val + 1 < n - 1), (⟨r.val + 1, hi⟩ : Fin (n - 1)) ≠ r :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    simp only [↓reduceIte, reducedBurauMatrix_apply_self]
    have h1 : (if hi : 0 < r.val then
        reducedBurauMatrix r ⟨r.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = r.val then 1 else 0 :=
      dite_pred_eq_ite_one_of r c _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_m hi)
    have h2 : (if hi : r.val + 1 < n - 1 then
        LaurentPolynomial.T (-1) * reducedBurauMatrix r ⟨r.val + 1, hi⟩ c else 0) =
        if c.val = r.val + 1 then LaurentPolynomial.T (-1) else 0 :=
      dite_succ_eq_ite_of r c (LaurentPolynomial.T (-1)) _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hrc : r = c
    · subst hrc
      have ha : ¬ (r.val + 1 = r.val) := by omega
      have hb : ¬ (r.val = r.val + 1) := by omega
      simp only [ha, hb, ↓reduceIte]; linear_combination hT
    · have hcr : c ≠ r := Ne.symm hrc
      by_cases ha : c.val + 1 = r.val
      · have hb : c.val ≠ r.val + 1 := by omega
        simp only [hb, ↓reduceIte]
        simp only [hrc, hcr, ha, ↓reduceIte]; linear_combination -hT
      · by_cases hb : c.val = r.val + 1
        · simp only [ha, ↓reduceIte]
          simp only [hrc, hcr, hb, ↓reduceIte]; ring
        · simp only [hrc, hcr, ha, hb, ↓reduceIte]; ring
  · simp [reducedBurauMatrix_apply_ne hr, hr]

/-- The reduced Burau generator in `GL (Fin (n - 1)) (LaurentPolynomial ℤ)`. -/
def reducedBurauGL {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  ⟨reducedBurauMatrix i, reducedBurauMatrixInv i,
    reducedBurauMatrix_mul_inv i, reducedBurauMatrixInv_mul i⟩

theorem reducedBurauMatrix_comm_far {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    reducedBurauMatrix i * reducedBurauMatrix j =
      reducedBurauMatrix j * reducedBurauMatrix i := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauMatrix_mul_apply, reducedBurauMatrix_mul_apply]
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  by_cases hri : r = i
  · rw [hri]
    simp only [↓reduceIte, hij, reducedBurauMatrix_apply_self, reducedBurauMatrix_apply_ne hij]
    have hne_m : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ j :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne_p : ∀ (hi : i.val + 1 < n - 1), (⟨i.val + 1, hi⟩ : Fin (n - 1)) ≠ j :=
      fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
    have h1 : (if hi : 0 < i.val then
        LaurentPolynomial.T 1 * reducedBurauMatrix j ⟨i.val - 1, by omega⟩ c else 0) =
        if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0 :=
      dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_m hi)
    have h2 : (if hi : i.val + 1 < n - 1 then
        reducedBurauMatrix j ⟨i.val + 1, hi⟩ c else 0) =
        if c.val = i.val + 1 then 1 else 0 :=
      dite_succ_eq_ite_one_of i c _ fun hi =>
        reducedBurauMatrix_apply_ne (hne_p hi)
    rw [h1, h2]
    by_cases hci : c = i
    · simp [hci]
    · have hic : i ≠ c := Ne.symm hci
      simp [hci, hic]
  · by_cases hrj : r = j
    · rw [hrj]
      simp only [↓reduceIte, hij.symm, reducedBurauMatrix_apply_self,
        reducedBurauMatrix_apply_ne hij.symm]
      have hne_m : ∀ (hj : 0 < j.val), (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠ i :=
        fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
      have hne_p : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ i :=
        fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
      have h1 : (if hj : 0 < j.val then
          LaurentPolynomial.T 1 * reducedBurauMatrix i ⟨j.val - 1, by omega⟩ c else 0) =
          if c.val + 1 = j.val then LaurentPolynomial.T 1 else 0 :=
        dite_pred_eq_ite_of j c (LaurentPolynomial.T 1) _ fun hj =>
          reducedBurauMatrix_apply_ne (hne_m hj)
      have h2 : (if hj : j.val + 1 < n - 1 then
          reducedBurauMatrix i ⟨j.val + 1, hj⟩ c else 0) =
          if c.val = j.val + 1 then 1 else 0 :=
        dite_succ_eq_ite_one_of j c _ fun hj =>
          reducedBurauMatrix_apply_ne (hne_p hj)
      rw [h1, h2]
      by_cases hcj : c = j
      · simp [hcj]
      · have hjc : j ≠ c := Ne.symm hcj
        simp [hcj, hjc]
    · simp [hri, hrj, reducedBurauMatrix_apply_ne hri, reducedBurauMatrix_apply_ne hrj]

theorem reducedBurauMatrix_adj_rel {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    reducedBurauMatrix i * reducedBurauMatrix j * reducedBurauMatrix i =
      reducedBurauMatrix j * reducedBurauMatrix i * reducedBurauMatrix j := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  have hi_lt : i.val + 1 < n - 1 := by have := j.isLt; omega
  have hj_pos : 0 < j.val := by omega
  have hi_next : (⟨i.val + 1, hi_lt⟩ : Fin (n - 1)) = j := Fin.ext h
  have hj_prev : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp; omega)
  have hne_im_i : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ i :=
    fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_im_j : ∀ (hi : 0 < i.val), (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ j :=
    fun hi e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_jp_i : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ i :=
    fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
  have hne_jp_j : ∀ (hj : j.val + 1 < n - 1), (⟨j.val + 1, hj⟩ : Fin (n - 1)) ≠ j :=
    fun hj e => by have := congrArg Fin.val e; dsimp at this; omega
  -- Helper simplifications for rows `i - 1` and `j + 1` of `R_i` and `R_j`:
  have him_R_i : ∀ (hi : 0 < i.val),
      reducedBurauMatrix i ⟨i.val - 1, by omega⟩ c =
        if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hi => reducedBurauMatrix_apply_ne (hne_im_i hi)
  have him_R_j : ∀ (hi : 0 < i.val),
      reducedBurauMatrix j ⟨i.val - 1, by omega⟩ c =
        if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hi => reducedBurauMatrix_apply_ne (hne_im_j hi)
  have hjp_R_i : ∀ (hj : j.val + 1 < n - 1),
      reducedBurauMatrix i ⟨j.val + 1, hj⟩ c =
        if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hj => reducedBurauMatrix_apply_ne (hne_jp_i hj)
  have hjp_R_j : ∀ (hj : j.val + 1 < n - 1),
      reducedBurauMatrix j ⟨j.val + 1, hj⟩ c =
        if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then 1 else 0 :=
    fun hj => reducedBurauMatrix_apply_ne (hne_jp_j hj)
  have hci : (c.val + 1 = j.val) ↔ c = i :=
    ⟨fun e => Fin.ext (by omega), fun e => by rw [e, h]⟩
  have hcj : (c.val = i.val + 1) ↔ c = j :=
    ⟨fun e => Fin.ext (by omega), fun e => by rw [e, h]⟩
  have h_im_eq : (if hi : 0 < i.val then
      LaurentPolynomial.T 1 *
        (if (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = c then (1 : LaurentPolynomial ℤ) else 0)
      else 0) = if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0 :=
    dite_pred_eq_ite i c (LaurentPolynomial.T 1)
  have h_jp_eq : (if hj : j.val + 1 < n - 1 then
      (if (⟨j.val + 1, hj⟩ : Fin (n - 1)) = c then (1 : LaurentPolynomial ℤ) else 0) else 0) =
      if c.val = j.val + 1 then 1 else 0 :=
    dite_succ_eq_ite_one (R := LaurentPolynomial ℤ) j c
  -- Compute the 2×2 action on rows `i` and `j`:
  have hRi_c : reducedBurauMatrix i i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (if c = i then -LaurentPolynomial.T 1 else 0) +
      (if c = j then 1 else 0) := by
    simp only [reducedBurauMatrix_apply_self, hcj]
  have hRj_c : reducedBurauMatrix j j c =
      (if c = i then LaurentPolynomial.T 1 else 0) +
      (if c = j then -LaurentPolynomial.T 1 else 0) +
      (if c.val = j.val + 1 then 1 else 0) := by
    simp only [reducedBurauMatrix_apply_self, hci]
  have hRj_Ri_i : (reducedBurauMatrix j * reducedBurauMatrix i) i c = reducedBurauMatrix i i c := by
    rw [reducedBurauMatrix_mul_apply]; simp [hij]
  have hRj_Ri_j : (reducedBurauMatrix j * reducedBurauMatrix i) j c =
      LaurentPolynomial.T 1 * reducedBurauMatrix i i c +
      (-LaurentPolynomial.T 1) * (if j = c then 1 else 0) +
      (if c.val = j.val + 1 then 1 else 0) := by
    rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hj_pos, hj_prev, ↓reduceDIte, reducedBurauMatrix_apply_ne hij.symm]
    rw [dite_succ_eq_ite_one_of j c _ hjp_R_i]
  have hRi_Rj_j : (reducedBurauMatrix i * reducedBurauMatrix j) j c = reducedBurauMatrix j j c := by
    rw [reducedBurauMatrix_mul_apply]; simp [hij.symm]
  have hRi_Rj_i : (reducedBurauMatrix i * reducedBurauMatrix j) i c =
      (if c.val + 1 = i.val then LaurentPolynomial.T 1 else 0) +
      (-LaurentPolynomial.T 1) * (if i = c then 1 else 0) +
      reducedBurauMatrix j j c := by
    rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hi_lt, hi_next, ↓reduceDIte, reducedBurauMatrix_apply_ne hij]
    rw [dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ him_R_j]
  by_cases hri : r = i
  · rw [hri]
    conv_lhs => rw [reducedBurauMatrix_mul_apply]
    conv_rhs => rw [reducedBurauMatrix_mul_apply]
    simp only [↓reduceIte, hij, hi_lt, hi_next, ↓reduceDIte, hRj_Ri_i, hRj_Ri_j, hRi_Rj_i]
    rw [dite_pred_eq_ite_of i c (LaurentPolynomial.T 1) _ fun hi => by
      rw [reducedBurauMatrix_mul_apply]
      simp only [hne_im_j hi, ↓reduceIte, him_R_i hi]]
    simp only [hRi_c, hRj_c]
    have hcj' : (j = c) ↔ (c = j) := eq_comm
    have hci' : (i = c) ↔ (c = i) := eq_comm
    simp only [hcj', hci']
    by_cases hci_c : c = i <;> by_cases hcj_c : c = j <;>
      simp only [hci_c, hcj_c, hij, hij.symm, ↓reduceIte] <;> ring
  · by_cases hrj : r = j
    · rw [hrj]
      conv_lhs => rw [reducedBurauMatrix_mul_apply]
      conv_rhs => rw [reducedBurauMatrix_mul_apply]
      simp only [↓reduceIte, hij.symm, hj_pos, hj_prev, ↓reduceDIte, hRj_Ri_j, hRi_Rj_i, hRi_Rj_j]
      rw [dite_succ_eq_ite_one_of j c _ fun hj => by
        rw [reducedBurauMatrix_mul_apply]
        simp only [hne_jp_i hj, ↓reduceIte, hjp_R_j hj]]
      simp only [hRi_c, hRj_c]
      have hcj' : (j = c) ↔ (c = j) := eq_comm
      have hci' : (i = c) ↔ (c = i) := eq_comm
      simp only [hcj', hci']
      by_cases hci_c : c = i <;> by_cases hcj_c : c = j <;>
        simp only [hci_c, hcj_c, hij, hij.symm, ↓reduceIte] <;> ring
    · conv_lhs => rw [reducedBurauMatrix_mul_apply]
      conv_rhs => rw [reducedBurauMatrix_mul_apply]
      simp only [hri, hrj, ↓reduceIte, reducedBurauMatrix_mul_apply,
        reducedBurauMatrix_apply_ne hri, reducedBurauMatrix_apply_ne hrj]

/-- The reduced Burau representation
`reducedBurauRep n : ArtinBraid n →* GL (Fin (n - 1)) (LaurentPolynomial ℤ)`. -/
def reducedBurauRep (n : ℕ) :
    ArtinBraid n →* Matrix.GeneralLinearGroup (Fin (n - 1)) (LaurentPolynomial ℤ) :=
  lift (reducedBurauGL (n := n))
    (fun _ _ h => Units.ext (reducedBurauMatrix_comm_far h))
    (fun _ _ h => Units.ext (reducedBurauMatrix_adj_rel h))

@[simp]
theorem reducedBurauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) = reducedBurauMatrix i :=
  congrArg Units.val (lift_sigma _ _ _ i)

/-- Explicit `B_3` reduced Burau matrix for `σ_0`: `[[-T, 1], [0, 1]]`. -/
theorem reducedBurauRep_three_sigma_zero :
    (reducedBurauRep 3 (sigma ⟨0, by omega⟩) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      !![-LaurentPolynomial.T 1, 1; 0, 1] := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauRep_sigma]
  fin_cases r <;> fin_cases c <;> simp [reducedBurauMatrix]

/-- Explicit `B_3` reduced Burau matrix for `σ_1`: `[[1, 0], [T, -T]]`. -/
theorem reducedBurauRep_three_sigma_one :
    (reducedBurauRep 3 (sigma ⟨1, by omega⟩) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      !![1, 0; LaurentPolynomial.T 1, -LaurentPolynomial.T 1] := by
  refine Matrix.ext fun r c => ?_
  rw [reducedBurauRep_sigma]
  fin_cases r <;> fin_cases c <;> simp [reducedBurauMatrix]

/-- The determinant of each reduced Burau generator matrix is `-T`. -/
@[simp]
theorem det_reducedBurauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (reducedBurauMatrix i).det = -LaurentPolynomial.T 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n - 1))) (fun π _ hπ => by
    have hex : ∃ s : Fin (n - 1), s ≠ i ∧ π.symm s ≠ s := by
      by_contra hall
      push Not at hall
      apply hπ
      have hsymm : π.symm = 1 := Equiv.ext fun x => by
        by_cases hxi : x = i
        · subst hxi
          by_contra hne
          have hne' : π.symm x ≠ x := hne
          have := hall (π.symm x) hne'
          exact hne' (π.symm.injective this)
        · exact hall x hxi
      exact Equiv.ext fun x => by
        have h1 : π (π.symm x) = π x := congrArg π (DFunLike.congr_fun hsymm x)
        simpa using h1.symm
    rcases hex with ⟨s, hsi, hπs⟩
    let r : Fin (n - 1) := π.symm s
    have hπr_eq : π r = s := Equiv.apply_symm_apply π s
    have hzero : reducedBurauMatrix i (π r) r = 0 := by
      rw [hπr_eq]
      have hsr : s ≠ r := hπs.symm
      simp [reducedBurauMatrix, hsi, hsr]
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) hzero))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single i (fun r _ hri => by simp [reducedBurauMatrix, hri])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [reducedBurauMatrix]

theorem det_reducedBurauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    Matrix.det (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) = -LaurentPolynomial.T 1 := by
  rw [reducedBurauRep_sigma, det_reducedBurauMatrix]

/-- For every braid `b ∈ ArtinBraid n`, `det (reducedBurauRep n b) = (-T) ^ writheInt b`. -/
theorem det_reducedBurauRep {n : ℕ} (b : ArtinBraid n) :
    Matrix.GeneralLinearGroup.det (reducedBurauRep n b) = negTUnit ^ writheInt b := by
  let φ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (Matrix.GeneralLinearGroup.det).comp (reducedBurauRep n)
  let ψ : ArtinBraid n →* (LaurentPolynomial ℤ)ˣ :=
    (zpowersHom (LaurentPolynomial ℤ)ˣ negTUnit).comp (writhe n)
  have h : φ = ψ := hom_ext fun i => by
    apply Units.ext
    change Matrix.det (reducedBurauRep n (sigma i) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) =
      ((negTUnit ^ (1 : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
    rw [det_reducedBurauRep_sigma]
    simp
  exact DFunLike.congr_fun h b

/-! #### Action of the Garside half-twist and full twist under `reducedBurauRep` -/

private theorem reducedBurauRep_embedLe_sweep {m : ℕ} :
    ∀ (k : ℕ) (hk : k + 1 ≤ m) (r c : Fin (m - 1)),
      (reducedBurauRep m (embedLe hk (sweep k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c =
        if r.val < k then
          (if 0 < r.val ∧ c.val + 1 = r.val then LaurentPolynomial.T 1 else 0) +
          (if c.val + 1 = k then -LaurentPolynomial.T 1 else 0) +
          (if c.val = k then 1 else 0)
        else
          if r = c then 1 else 0
  | 0, hk, r, c => by
    simp [sweep, Matrix.one_apply]
  | k + 1, hk, r, c => by
    rw [sweep, map_mul, embedLe_sigma]
    have hcomp : embedLe hk (embedSucc (k + 1) (sweep k)) =
        embedLe (by omega : k + 1 ≤ m) (sweep k) :=
      DFunLike.congr_fun (embedLe_comp_embedSucc hk) (sweep k)
    rw [hcomp, map_mul, Units.val_mul, reducedBurauRep_sigma, Matrix.mul_apply]
    -- In `∑ t, A r t * reducedBurauMatrix k t c`:
    -- Only `t = k` and `t = c` can have `reducedBurauMatrix k t c ≠ 0`!
    let kFin : Fin (m - 1) := ⟨k, by omega⟩
    have hterm : ∀ t : Fin (m - 1), t ≠ kFin → t ≠ c →
        (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r t *
          reducedBurauMatrix kFin t c = 0 := fun t htk htc => by
      simp [reducedBurauMatrix, htk, htc]
    have hsum :
        (∑ t : Fin (m - 1),
          (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
            Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r t *
            reducedBurauMatrix kFin t c) =
        (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
          Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r kFin *
          reducedBurauMatrix kFin kFin c +
        if c = kFin then 0 else
          (reducedBurauRep m (embedLe (by omega : k + 1 ≤ m) (sweep k)) :
            Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c := by
      by_cases hck : c = kFin
      · subst hck
        simp only [↓reduceIte, add_zero]
        exact Finset.sum_eq_single kFin (fun t _ ht => hterm t ht ht)
          (fun h => absurd (Finset.mem_univ _) h)
      · simp only [hck, ↓reduceIte]
        rw [fintype_sum_eq_add _ (Ne.symm hck) hterm]
        simp [reducedBurauMatrix, hck]
    rw [hsum, reducedBurauRep_embedLe_sweep k (by omega) r kFin,
      reducedBurauRep_embedLe_sweep k (by omega) r c]
    simp only [reducedBurauMatrix, Matrix.of_apply, ↓reduceIte]
    by_cases hrk : r.val < k
    · have hrk1 : r.val < k + 1 := by omega
      have hne1 : ¬ (0 < r.val ∧ k + 1 = r.val) := by omega
      have hne2 : ¬ (k + 1 = k) := by omega
      have hne3 : ¬ (k = k + 1) := by omega
      have heq3 : kFin.val = k := rfl
      simp only [heq3, hrk, hrk1, hne1, hne2, ↓reduceIte, zero_add, one_mul]
      by_cases hck : c = kFin
      · rw [hck]
        have h1 : ¬ (0 < r.val ∧ k + 1 = r.val) := by omega
        simp [heq3, h1]
      · have hcval : c.val ≠ k := fun h => hck (Fin.ext h)
        by_cases hc_prev : c.val + 1 = k
        · have hc_next : c.val ≠ k + 1 := by omega
          simp only [hck, hcval, hc_prev, hc_next, hne3, ↓reduceIte]
          ring
        · by_cases hc_next : c.val = k + 1
          · simp only [hck, hc_next, ↓reduceIte]
            have hc_prev' : ¬ (k + 1 + 1 = k) := by omega
            have hc_prev_k1' : ¬ (k + 1 + 1 = k + 1) := by omega
            have hnr' : ¬ (0 < r.val ∧ k + 1 + 1 = r.val) := by omega
            simp only [hc_prev', hc_prev_k1', hnr', hne2, ↓reduceIte]
            ring
          · have hc_prev_k1 : c.val + 1 ≠ k + 1 := by omega
            simp only [hck, hcval, hc_prev, hc_next, hc_prev_k1, ↓reduceIte]
            ring
    · by_cases hreq : r.val = k
      · have hrkFin : r = kFin := Fin.ext hreq
        simp only [hrkFin, ↓reduceIte]
        by_cases hck : c = kFin
        · rw [hck]
          simp [kFin]
        · have hne : kFin ≠ c := Ne.symm hck
          have hcval : c.val ≠ k := fun h => hck (Fin.ext h)
          have h1 : (0 < kFin.val ∧ c.val + 1 = kFin.val) ↔ c.val + 1 = kFin.val := by
            dsimp [kFin]; omega
          simp [kFin, hck, hne, hcval, h1]
      · have hrk1 : ¬ (r.val < k + 1) := by omega
        have hne : r ≠ kFin := fun e => hreq (congrArg Fin.val e)
        simp only [hrk, hrk1, hne, ↓reduceIte, zero_mul, zero_add]
        by_cases hck : c = kFin
        · rw [hck]
          simp [hne]
        · simp [hck]

/-- General formula for `reducedBurauRep m (embedLe h (garsideHalfTwist k))` for all `k ≤ m`. -/
theorem reducedBurauRep_embedLe_garsideHalfTwist {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (r c : Fin (m - 1)),
      (reducedBurauRep m (embedLe hk (garsideHalfTwist k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) r c =
        if r.val + 1 < k then
          (if r.val + c.val + 2 = k then -LaurentPolynomial.T (r.val + 1 : ℤ) else 0) +
          (if c.val + 1 = k then 1 else 0)
        else
          if r = c then 1 else 0
  | 0, hk, r, c => by
    simp [garsideHalfTwist, Matrix.one_apply]
  | k + 1, hk, r, c => by
    rw [garsideHalfTwist, map_mul]
    have hcomp : embedLe hk (embedSucc k (garsideHalfTwist k)) =
        embedLe (by omega : k ≤ m) (garsideHalfTwist k) :=
      DFunLike.congr_fun (embedLe_comp_embedSucc hk) (garsideHalfTwist k)
    rw [hcomp, map_mul, Units.val_mul, Matrix.mul_apply]
    simp_rw [reducedBurauRep_embedLe_sweep k hk r]
    by_cases hrk : r.val < k
    · simp only [hrk, ↓reduceIte]
      have h1 : ∀ t : Fin (m - 1),
          ((if 0 < r.val ∧ t.val + 1 = r.val then LaurentPolynomial.T 1 else 0) +
           (if t.val + 1 = k then -LaurentPolynomial.T 1 else 0) +
           (if t.val = k then (1 : LaurentPolynomial ℤ) else 0)) *
            (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
              Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c =
          (if 0 < r.val ∧ t.val + 1 = r.val then
            LaurentPolynomial.T 1 *
              (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
                Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) +
          (if t.val + 1 = k then
            -LaurentPolynomial.T 1 *
              (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
                Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) +
          (if t.val = k then
            (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
              Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) t c else 0) := by
        intro t
        simp only [add_mul, ite_mul, zero_mul, one_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      let M := (reducedBurauRep m (embedLe (by omega : k ≤ m) (garsideHalfTwist k)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))
      have hS1 : (∑ t : Fin (m - 1),
          if 0 < r.val ∧ t.val + 1 = r.val then LaurentPolynomial.T 1 * M t c else 0) =
          if hr0 : 0 < r.val then LaurentPolynomial.T 1 * M ⟨r.val - 1, by omega⟩ c else 0 := by
        by_cases hr0 : 0 < r.val
        · simp only [hr0, true_and, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩ (fun t _ ht => by
            have ht' : t.val + 1 ≠ r.val := fun e => ht (Fin.ext (by dsimp; omega))
            simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
          have : r.val - 1 + 1 = r.val := by omega
          simp [this]
        · simp [hr0]
      have hS2 : (∑ t : Fin (m - 1),
          if t.val + 1 = k then -LaurentPolynomial.T 1 * M t c else 0) =
          -LaurentPolynomial.T 1 * M ⟨k - 1, by omega⟩ c := by
        rw [Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun t _ ht => by
          have ht' : t.val + 1 ≠ k := fun e => ht (Fin.ext (by dsimp; omega))
          simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
        have : k - 1 + 1 = k := by omega
        simp [this]
      have hS3 : (∑ t : Fin (m - 1), if t.val = k then M t c else 0) =
          if hklt : k < m - 1 then M ⟨k, hklt⟩ c else 0 := by
        by_cases hklt : k < m - 1
        · simp only [hklt, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨k, hklt⟩ (fun t _ ht => by
            have ht' : t.val ≠ k := fun e => ht (Fin.ext e)
            simp [ht']) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · simp only [hklt, ↓reduceDIte]
          exact Finset.sum_eq_zero fun t _ => by
            have : t.val ≠ k := by have := t.isLt; omega
            simp [this]
      rw [hS1, hS2, hS3]
      have hMk1 : M ⟨k - 1, by omega⟩ c = if c.val + 1 = k then 1 else 0 := by
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp only [hnot, ↓reduceIte]
        by_cases hc : c.val + 1 = k
        · have heq : (⟨k - 1, by omega⟩ : Fin (m - 1)) = c := Fin.ext (by dsimp; omega)
          simp [hc, heq]
        · have hne : (⟨k - 1, by omega⟩ : Fin (m - 1)) ≠ c :=
            fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc, hne]
      have hMk : ∀ (hklt : k < m - 1), M ⟨k, hklt⟩ c = if c.val = k then 1 else 0 := by
        intro hklt
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hnot : ¬ (k + 1 < k) := by omega
        simp only [hnot, ↓reduceIte]
        by_cases hc : c.val = k
        · have heq : (⟨k, hklt⟩ : Fin (m - 1)) = c := Fin.ext hc.symm
          simp [hc, heq]
        · have hne : (⟨k, hklt⟩ : Fin (m - 1)) ≠ c :=
            fun e => hc (by have := congrArg Fin.val e; dsimp at this; omega)
          simp [hc, hne]
      rw [hMk1]
      have hS3' : (if hklt : k < m - 1 then M ⟨k, hklt⟩ c else 0) =
          if c.val = k then 1 else 0 := by
        by_cases hklt : k < m - 1
        · simp only [hklt, ↓reduceDIte, hMk hklt]
        · simp only [hklt, ↓reduceDIte]
          have hc : c.val ≠ k := by have := c.isLt; omega
          simp [hc]
      rw [hS3']
      have hrk1 : r.val + 1 < k + 1 := by omega
      simp only [hrk1, ↓reduceIte]
      have hc1 : (c.val + 1 = k + 1) ↔ c.val = k := by omega
      simp only [hc1]
      by_cases hr0 : 0 < r.val
      · simp only [hr0, ↓reduceDIte]
        dsimp [M]
        rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
        have hlt : r.val - 1 + 1 < k := by omega
        have heq_sum : (r.val - 1 + c.val + 2 = k) ↔ (r.val + c.val + 2 = k + 1) := by omega
        simp only [hlt, heq_sum, ↓reduceIte]
        have hTpow :
            (LaurentPolynomial.T (R := ℤ) (1 : ℤ)) *
              (-LaurentPolynomial.T (((r.val - 1 : ℕ) : ℤ) + 1)) =
            -LaurentPolynomial.T ((r.val : ℤ) + 1) := by
          rw [mul_neg, ← LaurentPolynomial.T_add]
          congr 2
          omega
        by_cases hsum : r.val + c.val + 2 = k + 1 <;> by_cases hck : c.val + 1 = k
        · simp only [hsum, hck, ↓reduceIte, mul_add, hTpow]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add, hTpow]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add]; ring
        · simp only [hsum, hck, ↓reduceIte, mul_add]; ring
      · have hrzero : r.val = 0 := by omega
        simp only [hr0, ↓reduceDIte]
        simp only [hrzero, Nat.cast_zero, zero_add]
        have heq_sum : (c.val + 2 = k + 1) ↔ (c.val + 1 = k) := by omega
        simp only [heq_sum]
        by_cases hck : c.val + 1 = k
        · simp only [hck, ↓reduceIte]; ring
        · simp only [hck, ↓reduceIte]; ring
    · simp only [hrk, ↓reduceIte]
      have hnot : ¬ (r.val + 1 < k + 1) := by omega
      simp only [hnot, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun t _ ht => by simp [ht.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, one_mul]
      rw [reducedBurauRep_embedLe_garsideHalfTwist k (by omega)]
      have hnot' : ¬ (r.val + 1 < k) := by omega
      simp [hnot']

/-- `reducedBurauRep n (garsideHalfTwist n)` is the anti-diagonal matrix with `(r, n - 2 - r)`
entry equal to `-T^{r+1}`. -/
theorem reducedBurauRep_garsideHalfTwist (n : ℕ) (r c : Fin (n - 1)) :
    (reducedBurauRep n (garsideHalfTwist n) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial ℤ)) r c =
      if r.val + c.val + 2 = n then -LaurentPolynomial.T (r.val + 1 : ℤ) else 0 := by
  have h := reducedBurauRep_embedLe_garsideHalfTwist (m := n) n (le_refl n) r c
  rw [embedLe_refl, MonoidHom.id_apply] at h
  rw [h]
  have hr : r.val + 1 < n := by have := r.isLt; omega
  have hc : ¬ (c.val + 1 = n) := by have := c.isLt; omega
  simp [hr, hc]

/-- Under the reduced Burau representation, the Garside full twist `Δ_n²` acts as the scalar
matrix `T^n • I` for every `n : ℕ`. -/
theorem reducedBurauRep_garsideFullTwist (n : ℕ) :
    reducedBurauRep n (garsideHalfTwist n ^ 2) =
      Matrix.GeneralLinearGroup.scalar (Fin (n - 1)) (tUnit ^ n) := by
  apply Units.ext
  refine Matrix.ext fun r c => ?_
  rw [map_pow, sq, Units.val_mul, Matrix.mul_apply,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, tUnit_pow_val]
  simp_rw [reducedBurauRep_garsideHalfTwist n]
  have hr := r.isLt
  have hc := c.isLt
  let m : Fin (n - 1) := ⟨n - 2 - r.val, by omega⟩
  rw [Finset.sum_eq_single m (fun t _ ht => by
    have hne : r.val + t.val + 2 ≠ n := fun e => ht (Fin.ext (by dsimp [m]; omega))
    simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : r.val + m.val + 2 = n := by dsimp [m]; omega
  simp only [h1, ↓reduceIte]
  by_cases hrc : r = c
  · subst hrc
    have h2 : m.val + r.val + 2 = n := by dsimp [m]; omega
    simp only [h2, ↓reduceIte, neg_mul_neg, ← LaurentPolynomial.T_add, Matrix.diagonal_apply_eq]
    congr 1
    dsimp [m]
    omega
  · have h2 : m.val + c.val + 2 ≠ n := fun e => hrc (Fin.ext (by dsimp [m] at e; omega))
    simp [h2, Matrix.diagonal_apply_ne _ hrc]

/-- In `B_3`, `reducedBurauRep 3 (Δ_3²) = T³ • I`. -/
theorem reducedBurauRep_three_garsideFullTwist :
    reducedBurauRep 3 (garsideHalfTwist 3 ^ 2) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (tUnit ^ 3) :=
  reducedBurauRep_garsideFullTwist 3


end ExoticS4.ArtinBraidBurau
