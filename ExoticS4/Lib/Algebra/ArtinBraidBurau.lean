/-
Specialization `B_3 ↠ SL₂(ℤ)` at `T = -1`, Magnus–Peluso faithfulness of the reduced Burau
representation on `B_3`, center `Z(B_3) = ⟨Δ_3²⟩`, and 3- and 4-strand half-twist relations.
-/
module

public import ExoticS4.Lib.Algebra.BurauReduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Magnus–Peluso Faithfulness and Center of `B_3`

Continuing `ExoticS4.Lib.Algebra.BurauReduced` (supporting Paper X §2.1–2.2, l.492, l.736, and
Paper F §2.1–2.4): proves the surjection `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` with kernel
`⟨Δ_3⁴⟩`, Magnus–Peluso injectivity `reducedBurauRep_B3_injective`,
`center_artinBraid_three_eq_zpowers : Z(B_3) = ⟨Δ_3²⟩`, and 3- and 4-strand pillowcase relations.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArtinBraidBurau

open scoped Matrix

/-! ### Section 6: `B_3 → SL₂(ℤ)`, integer-cone Ping-Pong, Magnus–Peluso, and center of `B_3` -/

/-- Evaluation of `LaurentPolynomial ℤ` at `T = -1`. -/
def evalNegOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

@[simp]
theorem evalNegOne_T_one : evalNegOne (LaurentPolynomial.T 1) = -1 := by
  simp [evalNegOne]

@[simp]
theorem evalNegOne_T_neg_one : evalNegOne (LaurentPolynomial.T (-1)) = -1 := by
  simp [evalNegOne]

/-- First generator `[[1, 1], [0, 1]] ∈ SL₂(ℤ)` (image of `σ_0 ∈ B_3` at `T = -1`). -/
def sl2GenA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- Second generator `[[1, 0], [-1, 1]] ∈ SL₂(ℤ)` (image of `σ_1 ∈ B_3` at `T = -1`). -/
def sl2GenB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -1, 1], by decide⟩

/-- Modular inversion `S = [[0, 1], [-1, 0]] ∈ SL₂(ℤ)` (image of `Δ_3 ∈ B_3`). -/
def sl2S : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; -1, 0], by decide⟩

/-- Order-6 element `U = [[0, 1], [-1, 1]] ∈ SL₂(ℤ)` (image of `σ_0 σ_1 ∈ B_3`). -/
def sl2U : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; -1, 1], by decide⟩

/-- Central involution `-I = [[-1, 0], [0, -1]] ∈ SL₂(ℤ)` (image of `Δ_3² ∈ B_3`). -/
def sl2NegOne : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], by decide⟩

theorem sl2GenA_braid_rel :
    sl2GenA * sl2GenB * sl2GenA = sl2GenB * sl2GenA * sl2GenB := by
  ext r c
  fin_cases r <;> fin_cases c <;> decide

/-- The canonical surjection `B_3 →* SL₂(ℤ)` obtained by specializing `reducedBurauRep 3`
at `T = -1`. -/
def braidThreeToSL2 : ArtinBraid 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  lift (fun i => if i.val = 0 then sl2GenA else sl2GenB)
    (fun i j hij => absurd hij (by have := j.isLt; omega))
    (fun i j hij => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj, ↓reduceIte, one_ne_zero]
      exact sl2GenA_braid_rel)

theorem braidThreeToSL2_sigma_zero :
    braidThreeToSL2 (sigma ⟨0, by omega⟩) = sl2GenA := by
  simp [braidThreeToSL2]

theorem braidThreeToSL2_sigma_one :
    braidThreeToSL2 (sigma ⟨1, by omega⟩) = sl2GenB := by
  simp [braidThreeToSL2]

theorem braidThreeToSL2_garsideHalfTwist :
    braidThreeToSL2 (garsideHalfTwist 3) = sl2S := by
  rw [garsideHalfTwist_three, map_mul, map_mul, braidThreeToSL2_sigma_zero,
    braidThreeToSL2_sigma_one]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_coxeter :
    braidThreeToSL2 (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) = sl2U := by
  rw [map_mul, braidThreeToSL2_sigma_zero, braidThreeToSL2_sigma_one]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_garsideFullTwist :
    braidThreeToSL2 (garsideHalfTwist 3 ^ 2) = sl2NegOne := by
  rw [map_pow, braidThreeToSL2_garsideHalfTwist]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

theorem braidThreeToSL2_garsideHalfTwist_pow_four :
    braidThreeToSL2 (garsideHalfTwist 3 ^ 4) = 1 := by
  rw [map_pow, braidThreeToSL2_garsideHalfTwist]
  ext r c
  fin_cases r <;> fin_cases c <;> decide

/-- Evaluating `reducedBurauRep 3` at `T = -1` coincides with `braidThreeToSL2`. -/
theorem reducedBurauRep_B3_eval_neg_one (b : ArtinBraid 3) :
    (reducedBurauRep 3 b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne =
      (braidThreeToSL2 b : Matrix (Fin 2) (Fin 2) ℤ) := by
  let H : Subgroup (ArtinBraid 3) :=
    { carrier := {x | (reducedBurauRep 3 x :
        Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne =
        (braidThreeToSL2 x : Matrix (Fin 2) (Fin 2) ℤ)}
      mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul,
          Matrix.SpecialLinearGroup.coe_mul] at ha hc ⊢
        rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, ha, hc]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one, Units.val_one, Matrix.SpecialLinearGroup.coe_one]
        rw [← RingHom.mapMatrix_apply, map_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have hmul :
            ((reducedBurauRep 3 a⁻¹ :
              Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
            (braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
          rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
            ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
        calc (reducedBurauRep 3 a⁻¹ :
              Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne
            = ((reducedBurauRep 3 a⁻¹ :
                Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
              ((braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ) *
              (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
                Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = (((reducedBurauRep 3 a⁻¹ :
                Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)).map evalNegOne) *
              (braidThreeToSL2 a : Matrix (Fin 2) (Fin 2) ℤ)) *
              (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := (Matrix.mul_assoc _ _ _).symm
          _ = (braidThreeToSL2 a⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by
              rw [hmul, Matrix.one_mul] }
  exact generated_by_sigma H (fun i => by
    refine Matrix.ext fun r c => ?_
    change evalNegOne ((reducedBurauRep 3 (sigma i) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) r c) =
      (braidThreeToSL2 (sigma i) : Matrix (Fin 2) (Fin 2) ℤ) r c
    fin_cases i
    · rw [reducedBurauRep_three_sigma_zero, braidThreeToSL2_sigma_zero]
      fin_cases r <;> fin_cases c <;> simp [sl2GenA]
    · rw [reducedBurauRep_three_sigma_one, braidThreeToSL2_sigma_one]
      fin_cases r <;> fin_cases c <;> simp [sl2GenB]) b

/-! #### Surjectivity of `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` -/

private theorem sl2GenA_pow_coe (k : ℕ) :
    ((sl2GenA ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp [sl2GenA, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem sl2GenA_inv_coe :
    ((sl2GenA⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -1; 0, 1] := by
  have h : sl2GenA * ⟨!![1, -1; 0, 1], by decide⟩ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hinv : sl2GenA⁻¹ = ⟨!![1, -1; 0, 1], by decide⟩ := inv_eq_of_mul_eq_one_right h
  rw [hinv]

private theorem sl2GenA_zpow_coe (k : ℤ) :
    ((sl2GenA ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, k; 0, 1] := by
  cases k with
  | ofNat m => simpa using sl2GenA_pow_coe m
  | negSucc m =>
    rw [zpow_negSucc]
    let B : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![1, -(m + 1 : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : (sl2GenA ^ (m + 1)) * B = 1 := by
      apply Subtype.ext
      change ((sl2GenA ^ (m + 1) * B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      rw [Matrix.SpecialLinearGroup.coe_mul, sl2GenA_pow_coe, Matrix.SpecialLinearGroup.coe_one]
      refine Matrix.ext fun r c => ?_
      fin_cases r <;> fin_cases c <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv := inv_eq_of_mul_eq_one_right hmul
    rw [hinv]
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> simp [B, Int.negSucc_eq]

private theorem sl2_mem_range_of_natAbs :
    ∀ (n : ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      (M 1 0).natAbs = n → M ∈ braidThreeToSL2.range := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM
    have hA : sl2GenA ∈ braidThreeToSL2.range := ⟨sigma ⟨0, by omega⟩, braidThreeToSL2_sigma_zero⟩
    have hS : sl2S ∈ braidThreeToSL2.range :=
      ⟨garsideHalfTwist 3, braidThreeToSL2_garsideHalfTwist⟩
    have hNeg : sl2NegOne ∈ braidThreeToSL2.range :=
      ⟨garsideHalfTwist 3 ^ 2, braidThreeToSL2_garsideFullTwist⟩
    by_cases hn : n = 0
    · have hc0 : M 1 0 = 0 := Int.natAbs_eq_zero.mp (hM.trans hn)
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        have := M.prop
        rw [Matrix.det_fin_two] at this
        exact this
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha_cases : M 0 0 = 1 ∨ M 0 0 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.elim
        (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      rcases ha_cases with ha1 | han1
      · have hd1 : M 1 1 = 1 := by nlinarith
        have hEq : M = sl2GenA ^ (M 0 1) := by
          apply Subtype.ext
          rw [sl2GenA_zpow_coe]
          refine Matrix.ext fun r c => ?_
          fin_cases r <;> fin_cases c <;> simp [ha1, hd1, hc0]
        rw [hEq]
        exact Subgroup.zpow_mem _ hA _
      · have hd1 : M 1 1 = -1 := by nlinarith
        have hEq : M = sl2NegOne * sl2GenA ^ (-(M 0 1)) := by
          apply Subtype.ext
          rw [Matrix.SpecialLinearGroup.coe_mul, sl2GenA_zpow_coe]
          refine Matrix.ext fun r c => ?_
          fin_cases r <;> fin_cases c <;>
            simp [sl2NegOne, Matrix.mul_apply, Fin.sum_univ_two, han1, hd1, hc0]
        rw [hEq]
        exact Subgroup.mul_mem _ hNeg (Subgroup.zpow_mem _ hA _)
    · have hc_ne : M 1 0 ≠ 0 := fun h => hn (by rw [← hM, h]; rfl)
      let q : ℤ := M 0 0 / M 1 0
      let r : ℤ := M 0 0 % M 1 0
      have hdiv : M 1 0 * q + r = M 0 0 := Int.mul_ediv_add_emod (M 0 0) (M 1 0)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg (M 0 0) hc_ne
      have hr_lt : r < ((M 1 0).natAbs : ℤ) := Int.emod_lt (M 0 0) hc_ne
      let M' : Matrix.SpecialLinearGroup (Fin 2) ℤ := sl2S * (sl2GenA ^ (-q) * M)
      have hM'10 : M' 1 0 = -r := by
        change ((sl2S * (sl2GenA ^ (-q) * M) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -r
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          sl2GenA_zpow_coe]
        simp only [sl2S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      have hlt : (M' 1 0).natAbs < n := by
        rw [← hM, hM'10, Int.natAbs_neg]
        have hr_abs : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
        omega
      have hM'_mem : M' ∈ braidThreeToSL2.range := ih (M' 1 0).natAbs hlt M' rfl
      have hM_eq : M = sl2GenA ^ q * (sl2S⁻¹ * M') := by
        dsimp [M']
        group
      rw [hM_eq]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hA q)
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hS) hM'_mem)

/-- `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` is surjective. -/
theorem braidThreeToSL2_surjective : Function.Surjective braidThreeToSL2 := fun M =>
  sl2_mem_range_of_natAbs (M 1 0).natAbs M rfl

/-! #### Normal form in `ArtinBraid 3` and integer-cone Ping-Pong -/

private def s3 : ArtinBraid 3 := garsideHalfTwist 3
private def u3 : ArtinBraid 3 := sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩
private def z3 : ArtinBraid 3 := garsideHalfTwist 3 ^ 2

private theorem z3_comm (x : ArtinBraid 3) : z3 * x = x * z3 :=
  (Subgroup.mem_center_iff.mp (garsideFullTwist_mem_center 3) x).symm

private theorem z3_zpow_comm (k : ℤ) (x : ArtinBraid 3) : z3 ^ k * x = x * z3 ^ k :=
  (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ (garsideFullTwist_mem_center 3) k) x).symm

private theorem s3_mul_s3 : s3 * s3 = z3 := (sq s3).symm

private theorem u3_cube : u3 ^ 3 = z3 := by
  have h := sweep_pow_eq_garsideFullTwist 2
  have hsw : sweep 2 = u3 := by simp [sweep, u3]
  rw [hsw] at h
  exact h

private theorem u3_mul_u3 : u3 * u3 = z3 * u3⁻¹ := by
  have h := u3_cube
  rw [pow_succ] at h
  calc u3 * u3 = u3 ^ 2 := (sq u3).symm
    _ = u3 ^ 2 * u3 * u3⁻¹ := by group
    _ = z3 * u3⁻¹ := by rw [h]

private theorem u3_inv_mul_u3_inv : u3⁻¹ * u3⁻¹ = z3⁻¹ * u3 := by
  have h := u3_cube
  calc u3⁻¹ * u3⁻¹ = (u3 ^ 3)⁻¹ * u3 := by group
    _ = z3⁻¹ * u3 := by rw [h]

private theorem s3_inv_eq : s3⁻¹ = z3⁻¹ * s3 := by
  rw [← s3_mul_s3]
  group

private theorem sigma_zero_eq_u3_inv_mul_s3 : sigma (n := 3) ⟨0, by omega⟩ = u3⁻¹ * s3 := by
  rw [s3, garsideHalfTwist_three, u3]
  group

private theorem sigma_one_eq_s3_mul_u3_inv : sigma (n := 3) ⟨1, by omega⟩ = s3 * u3⁻¹ := by
  rw [s3, garsideHalfTwist_three,
    braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl, u3]
  group

private def evalAltBraid : List (Option Bool) → ArtinBraid 3
  | [] => 1
  | none :: t => s3 * evalAltBraid t
  | some true :: t => u3 * evalAltBraid t
  | some false :: t => u3⁻¹ * evalAltBraid t

private def IsAlt : List (Option Bool) → Prop
  | [] => True
  | [_] => True
  | none :: some _ :: t => IsAlt (some true :: t)
  | some _ :: none :: t => IsAlt (none :: t)
  | none :: none :: _ => False
  | some _ :: some _ :: _ => False

private theorem isAlt_tail {a : Option Bool} {t : List (Option Bool)}
    (h : IsAlt (a :: t)) : IsAlt t := by
  cases a with
  | none =>
    cases t with
    | nil => simp [IsAlt]
    | cons b t' =>
      cases b with
      | none => simp [IsAlt] at h
      | some e =>
        cases t' with
        | nil => simp [IsAlt]
        | cons c t'' =>
          cases c with
          | none => simpa [IsAlt] using h
          | some _ => simp [IsAlt] at h
  | some e =>
    cases t with
    | nil => simp [IsAlt]
    | cons b t' =>
      cases b with
      | none => simpa [IsAlt] using h
      | some _ => simp [IsAlt] at h

private theorem isAlt_some_iff {e₁ e₂ : Bool} {t : List (Option Bool)} :
    IsAlt (some e₁ :: t) ↔ IsAlt (some e₂ :: t) := by
  cases t with
  | nil => simp [IsAlt]
  | cons b t' =>
    cases b <;> simp [IsAlt]

private def HasNormalForm (b : ArtinBraid 3) : Prop :=
  ∃ (k : ℤ) (w : List (Option Bool)), IsAlt w ∧ b = z3 ^ k * evalAltBraid w

private theorem hasNormalForm_mul_z3 (m : ℤ) {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (z3 ^ m * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  refine ⟨m + k, w, hw, ?_⟩
  rw [zpow_add, mul_assoc]

private theorem hasNormalForm_mul_s3 {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (s3 * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k s3, mul_assoc]
  cases w with
  | nil => exact ⟨k, [none], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      refine ⟨k + 1, t, isAlt_tail hw, ?_⟩
      simp only [evalAltBraid]
      rw [← mul_assoc s3 s3, s3_mul_s3, zpow_add_one]
      group
    | some e =>
      refine ⟨k, none :: some e :: t, ?_, rfl⟩
      simpa [IsAlt] using isAlt_some_iff.mp hw

private theorem hasNormalForm_mul_u3 {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (u3 * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k u3, mul_assoc]
  cases w with
  | nil => exact ⟨k, [some true], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      exact ⟨k, some true :: none :: t, by simpa [IsAlt] using hw, rfl⟩
    | some e =>
      cases e with
      | true =>
        refine ⟨k + 1, some false :: t, isAlt_some_iff.mp hw, ?_⟩
        simp only [evalAltBraid]
        rw [← mul_assoc u3 u3, u3_mul_u3, zpow_add_one]
        group
      | false =>
        refine ⟨k, t, isAlt_tail hw, ?_⟩
        simp only [evalAltBraid]
        group

private theorem hasNormalForm_mul_u3_inv {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (u3⁻¹ * b) := by
  rcases hb with ⟨k, w, hw, rfl⟩
  rw [← mul_assoc, ← z3_zpow_comm k u3⁻¹, mul_assoc]
  cases w with
  | nil => exact ⟨k, [some false], by simp [IsAlt], by simp [evalAltBraid]⟩
  | cons a t =>
    cases a with
    | none =>
      exact ⟨k, some false :: none :: t, by simpa [IsAlt] using hw, rfl⟩
    | some e =>
      cases e with
      | true =>
        refine ⟨k, t, isAlt_tail hw, ?_⟩
        simp only [evalAltBraid]
        group
      | false =>
        refine ⟨k - 1, some true :: t, isAlt_some_iff.mp hw, ?_⟩
        simp only [evalAltBraid]
        rw [← mul_assoc u3⁻¹ u3⁻¹, u3_inv_mul_u3_inv, zpow_sub_one]
        group

private theorem hasNormalForm_mul_s3_inv {b : ArtinBraid 3} (hb : HasNormalForm b) :
    HasNormalForm (s3⁻¹ * b) := by
  rw [s3_inv_eq, mul_assoc]
  simpa using hasNormalForm_mul_z3 (-1) (hasNormalForm_mul_s3 hb)

/-- Every element of `ArtinBraid 3` admits the normal form `Δ_3^{2k} * w` where `w` is an
alternating word in `s = Δ_3` and `{u, u⁻¹}` (`u = σ_0 σ_1`). -/
private theorem braidThree_normalForm (b : ArtinBraid 3) : HasNormalForm b := by
  let H : Subgroup (ArtinBraid 3) :=
    { carrier := {x | ∀ y, (HasNormalForm y → HasNormalForm (x * y)) ∧
        (HasNormalForm y → HasNormalForm (x⁻¹ * y))}
      mul_mem' := fun {a c} ha hc y => by
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        constructor
        · intro hy; rw [mul_assoc]; exact (ha _).1 ((hc y).1 hy)
        · intro hy; rw [mul_inv_rev, mul_assoc]; exact (hc _).2 ((ha y).2 hy)
      one_mem' := fun y => by simp
      inv_mem' := fun {a} ha y => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact ⟨(ha y).2, by simpa using (ha y).1⟩ }
  have hH : b ∈ H := generated_by_sigma H (fun i y => by
    fin_cases i
    · constructor
      · intro hy
        rw [sigma_zero_eq_u3_inv_mul_s3, mul_assoc]
        exact hasNormalForm_mul_u3_inv (hasNormalForm_mul_s3 hy)
      · intro hy
        rw [sigma_zero_eq_u3_inv_mul_s3, mul_inv_rev, inv_inv, mul_assoc]
        exact hasNormalForm_mul_s3_inv (hasNormalForm_mul_u3 hy)
    · constructor
      · intro hy
        rw [sigma_one_eq_s3_mul_u3_inv, mul_assoc]
        exact hasNormalForm_mul_s3 (hasNormalForm_mul_u3_inv hy)
      · intro hy
        rw [sigma_one_eq_s3_mul_u3_inv, mul_inv_rev, inv_inv, mul_assoc]
        exact hasNormalForm_mul_u3 (hasNormalForm_mul_s3_inv hy)) b
  have h1 : HasNormalForm (1 : ArtinBraid 3) := ⟨0, [], by simp [IsAlt], by simp [evalAltBraid]⟩
  simpa using (hH 1).1 h1

/-! #### Integer-cone Ping-Pong on `ℤ × ℤ` -/

private def actSL2 (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private def l1Norm (v : ℤ × ℤ) : ℤ := |v.1| + |v.2|

private theorem actSL2_one (v : ℤ × ℤ) : actSL2 1 v = v := by
  simp [actSL2]

private theorem actSL2_negOne (v : ℤ × ℤ) : actSL2 sl2NegOne v = (-v.1, -v.2) := by
  simp [actSL2, sl2NegOne]

private theorem actSL2_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    actSL2 (M * N) v = actSL2 M (actSL2 N v) := by
  ext <;>
    simp only [actSL2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem actSL2_S (v : ℤ × ℤ) : actSL2 sl2S v = (v.2, -v.1) := by
  simp [actSL2, sl2S]

private theorem actSL2_U (v : ℤ × ℤ) : actSL2 sl2U v = (v.2, -v.1 + v.2) := by
  simp [actSL2, sl2U]

private theorem sl2U_inv_coe :
    ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -1; 1, 0] := by
  have h : sl2U * ⟨!![1, -1; 1, 0], by decide⟩ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  rw [inv_eq_of_mul_eq_one_right h]

private theorem actSL2_U_inv (v : ℤ × ℤ) : actSL2 sl2U⁻¹ v = (v.1 - v.2, v.1) := by
  change (((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 +
      ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
    ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 +
      ((sl2U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2) =
    (v.1 - v.2, v.1)
  rw [sl2U_inv_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext <;> ring

private theorem ping_S {v : ℤ × ℤ} (hv : 0 < v.1 * v.2) :
    (actSL2 sl2S v).1 * (actSL2 sl2S v).2 < 0 ∧ l1Norm (actSL2 sl2S v) = l1Norm v := by
  rw [actSL2_S]
  refine ⟨by nlinarith, ?_⟩
  simp only [l1Norm, abs_neg, add_comm]

private theorem ping_U {v : ℤ × ℤ} (hv : v.1 * v.2 < 0) :
    0 < (actSL2 sl2U v).1 * (actSL2 sl2U v).2 ∧ l1Norm v < l1Norm (actSL2 sl2U v) := by
  rw [actSL2_U]
  have hprod : 0 < v.2 * (-v.1 + v.2) := by nlinarith [sq_nonneg v.2]
  refine ⟨hprod, ?_⟩
  simp only [l1Norm]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h; rw [h, zero_mul] at hv; exact lt_irrefl 0 hv)
    with h1 | h1
  · have h2 : 0 < v.2 := by nlinarith
    rw [abs_of_neg h1, abs_of_pos h2, abs_of_pos (by linarith : 0 < -v.1 + v.2)]
    linarith
  · have h2 : v.2 < 0 := by nlinarith
    rw [abs_of_pos h1, abs_of_neg h2, abs_of_neg (by linarith : -v.1 + v.2 < 0)]
    linarith

private theorem ping_U_inv {v : ℤ × ℤ} (hv : v.1 * v.2 < 0) :
    0 < (actSL2 sl2U⁻¹ v).1 * (actSL2 sl2U⁻¹ v).2 ∧ l1Norm v < l1Norm (actSL2 sl2U⁻¹ v) := by
  rw [actSL2_U_inv]
  have hprod : 0 < (v.1 - v.2) * v.1 := by nlinarith [sq_nonneg v.1]
  refine ⟨hprod, ?_⟩
  simp only [l1Norm]
  rcases lt_or_gt_of_ne (show v.1 ≠ 0 by intro h; rw [h, zero_mul] at hv; exact lt_irrefl 0 hv)
    with h1 | h1
  · have h2 : 0 < v.2 := by nlinarith
    rw [abs_of_neg h1, abs_of_pos h2, abs_of_neg (by linarith : v.1 - v.2 < 0)]
    linarith
  · have h2 : v.2 < 0 := by nlinarith
    rw [abs_of_pos h1, abs_of_neg h2, abs_of_pos (by linarith : 0 < v.1 - v.2)]
    linarith

private def hasU : List (Option Bool) → Prop
  | [] => False
  | none :: t => hasU t
  | some _ :: _ => True

private def lastIsS : List (Option Bool) → Bool
  | [] => false
  | [none] => true
  | [some _] => false
  | _ :: b :: t => lastIsS (b :: t)

private theorem ping_pong_alt :
    ∀ (w : List (Option Bool)), IsAlt w → w ≠ [] →
      ∀ v : ℤ × ℤ,
        (if lastIsS w then 0 < v.1 * v.2 else v.1 * v.2 < 0) →
        let v' := actSL2 (braidThreeToSL2 (evalAltBraid w)) v
        (match w with
         | none :: _ => v'.1 * v'.2 < 0
         | some _ :: _ => 0 < v'.1 * v'.2
         | [] => True) ∧
        (l1Norm v ≤ l1Norm v') ∧
        (hasU w → l1Norm v < l1Norm v')
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, v, hv => by
    cases a with
    | none =>
      simp only [lastIsS, ↓reduceIte] at hv
      have hS : braidThreeToSL2 (evalAltBraid [none]) = sl2S := by
        simp [evalAltBraid, s3, braidThreeToSL2_garsideHalfTwist]
      rw [hS]
      have ⟨h1, h2⟩ := ping_S hv
      exact ⟨h1, le_of_eq h2.symm, fun h => False.elim h⟩
    | some e =>
      simp only [lastIsS, Bool.false_eq_true, ↓reduceIte] at hv
      cases e with
      | true =>
        have hU : braidThreeToSL2 (evalAltBraid [some true]) = sl2U := by
          rw [evalAltBraid, evalAltBraid, mul_one, u3, braidThreeToSL2_coxeter]
        rw [hU]
        have ⟨h1, h2⟩ := ping_U hv
        exact ⟨h1, le_of_lt h2, fun _ => h2⟩
      | false =>
        have hU : braidThreeToSL2 (evalAltBraid [some false]) = sl2U⁻¹ := by
          rw [evalAltBraid, evalAltBraid, mul_one, map_inv, u3, braidThreeToSL2_coxeter]
        rw [hU]
        have ⟨h1, h2⟩ := ping_U_inv hv
        exact ⟨h1, le_of_lt h2, fun _ => h2⟩
  | a :: b :: t, hw, _, v, hv => by
    have hlast : lastIsS (a :: b :: t) = lastIsS (b :: t) := by
      cases a <;> cases b <;> cases t <;> rfl
    rw [hlast] at hv
    have ih := ping_pong_alt (b :: t) (isAlt_tail hw) (List.cons_ne_nil b t) v hv
    rcases ih with ⟨hsign, hle, hlt⟩
    cases a with
    | none =>
      cases b with
      | none => simp [IsAlt] at hw
      | some e =>
        have heval : braidThreeToSL2 (evalAltBraid (none :: some e :: t)) =
            sl2S * braidThreeToSL2 (evalAltBraid (some e :: t)) := by
          conv_lhs => rw [evalAltBraid]
          rw [map_mul, s3, braidThreeToSL2_garsideHalfTwist]
        rw [heval, actSL2_mul]
        have ⟨h1, h2⟩ := ping_S hsign
        have hgt : l1Norm v < l1Norm (actSL2 (braidThreeToSL2 (evalAltBraid (some e :: t))) v) :=
          hlt trivial
        exact ⟨h1, le_of_lt (h2 ▸ hgt), fun _ => h2 ▸ hgt⟩
    | some e =>
      cases b with
      | some _ => simp [IsAlt] at hw
      | none =>
        cases e with
        | true =>
          have heval : braidThreeToSL2 (evalAltBraid (some true :: none :: t)) =
              sl2U * braidThreeToSL2 (evalAltBraid (none :: t)) := by
            conv_lhs => rw [evalAltBraid]
            rw [map_mul, u3, braidThreeToSL2_coxeter]
          rw [heval, actSL2_mul]
          have ⟨h1, h2⟩ := ping_U hsign
          exact ⟨h1, le_of_lt (lt_of_le_of_lt hle h2), fun _ => lt_of_le_of_lt hle h2⟩
        | false =>
          have heval : braidThreeToSL2 (evalAltBraid (some false :: none :: t)) =
              sl2U⁻¹ * braidThreeToSL2 (evalAltBraid (none :: t)) := by
            conv_lhs => rw [evalAltBraid]
            rw [map_mul, map_inv, u3, braidThreeToSL2_coxeter]
          rw [heval, actSL2_mul]
          have ⟨h1, h2⟩ := ping_U_inv hsign
          exact ⟨h1, le_of_lt (lt_of_le_of_lt hle h2), fun _ => lt_of_le_of_lt hle h2⟩

private theorem evalAltBraid_SL2_ne_pm_one {w : List (Option Bool)} (hw : IsAlt w) (hne : w ≠ []) :
    braidThreeToSL2 (evalAltBraid w) ≠ 1 ∧ braidThreeToSL2 (evalAltBraid w) ≠ sl2NegOne := by
  by_cases hwS : w = [none]
  · subst hwS
    have hS : braidThreeToSL2 (evalAltBraid [none]) = sl2S := by
      simp [evalAltBraid, s3, braidThreeToSL2_garsideHalfTwist]
    rw [hS]
    exact ⟨by decide, by decide⟩
  · have hhasU : hasU w := by
      cases w with
      | nil => exact absurd rfl hne
      | cons a t =>
        cases a with
        | some _ => trivial
        | none =>
          cases t with
          | nil => exact absurd rfl hwS
          | cons b t' =>
            cases b with
            | none => simp [IsAlt] at hw
            | some _ => trivial
    let v : ℤ × ℤ := if lastIsS w then (1, 1) else (1, -1)
    have hv : if lastIsS w then 0 < v.1 * v.2 else v.1 * v.2 < 0 := by
      dsimp [v]
      cases lastIsS w <;> norm_num
    have hgt : l1Norm v < l1Norm (actSL2 (braidThreeToSL2 (evalAltBraid w)) v) :=
      (ping_pong_alt w hw hne v hv).2.2 hhasU
    constructor
    · intro h1
      rw [h1, actSL2_one] at hgt
      exact lt_irrefl _ hgt
    · intro hneg
      rw [hneg, actSL2_negOne] at hgt
      have hnorm : l1Norm (-v.1, -v.2) = l1Norm v := by simp [l1Norm]
      rw [hnorm] at hgt
      exact lt_irrefl _ hgt

private theorem sl2NegOne_zpow (k : ℤ) :
    sl2NegOne ^ k = if Even k then 1 else sl2NegOne := by
  have hsq : sl2NegOne ^ 2 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [← two_mul, zpow_mul, zpow_ofNat, hsq, one_zpow]
  · have hodd : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩; omega
    simp only [hodd, ↓reduceIte]
    rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]

/-- An element of `ArtinBraid 3` maps to `±I` in `SL₂(ℤ)` if and only if it is a power of `Δ_3²`. -/
theorem braidThreeToSL2_eq_pm_one_iff (b : ArtinBraid 3) :
    (braidThreeToSL2 b = 1 ∨ braidThreeToSL2 b = sl2NegOne) ↔
      b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) := by
  constructor
  · intro hpm
    rcases braidThree_normalForm b with ⟨k, w, hw, rfl⟩
    have hmap : braidThreeToSL2 (z3 ^ k * evalAltBraid w) =
        sl2NegOne ^ k * braidThreeToSL2 (evalAltBraid w) := by
      rw [map_mul, map_zpow, z3, braidThreeToSL2_garsideFullTwist]
    rw [hmap, sl2NegOne_zpow] at hpm
    have hw_nil : w = [] := by
      by_contra hne
      have ⟨h1, hneg⟩ := evalAltBraid_SL2_ne_pm_one hw hne
      have hsq : sl2NegOne * sl2NegOne = 1 := by ext r c; fin_cases r <;> fin_cases c <;> decide
      split_ifs at hpm with hev
      · rw [one_mul] at hpm
        rcases hpm with h | h
        · exact h1 h
        · exact hneg h
      · rcases hpm with h | h
        · have h' := congrArg (sl2NegOne * ·) h
          rw [← mul_assoc, hsq, one_mul, mul_one] at h'
          exact hneg h'
        · have h' := congrArg (sl2NegOne * ·) h
          rw [← mul_assoc, hsq, one_mul] at h'
          exact h1 h'
    subst hw_nil
    simp only [evalAltBraid, mul_one]
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideFullTwist, sl2NegOne_zpow]
    split_ifs <;> simp

/-- The kernel of `braidThreeToSL2 : ArtinBraid 3 →* SL₂(ℤ)` is `⟨Δ_3⁴⟩`. -/
theorem ker_braidThreeToSL2 :
    braidThreeToSL2.ker = Subgroup.zpowers (garsideHalfTwist 3 ^ 4) := by
  ext b
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  constructor
  · intro hb
    have hmem : b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) :=
      (braidThreeToSL2_eq_pm_one_iff b).mp (Or.inl hb)
    rcases hmem with ⟨k, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideFullTwist, sl2NegOne_zpow] at hb
    have hev : Even k := by
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hb
      have hne : sl2NegOne ≠ 1 := by decide
      exact hne hb
    rcases hev with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    have h4 : (garsideHalfTwist 3 ^ 4 : ArtinBraid 3) = (garsideHalfTwist 3 ^ 2) ^ 2 := by
      rw [← pow_mul]
    rw [h4, ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  · rintro ⟨m, rfl⟩
    rw [map_zpow, braidThreeToSL2_garsideHalfTwist_pow_four, one_zpow]

/-- **Magnus–Peluso Theorem**: the reduced Burau representation `B_3 → GL₂(ℤ[T, T⁻¹])` is
injective. -/
theorem reducedBurauRep_B3_injective : Function.Injective (reducedBurauRep 3) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  have hSL : braidThreeToSL2 b = 1 := by
    apply Subtype.ext
    rw [← reducedBurauRep_B3_eval_neg_one, hb, Units.val_one, Matrix.SpecialLinearGroup.coe_one]
    rw [← RingHom.mapMatrix_apply, map_one]
  have hmem : b ∈ Subgroup.zpowers (garsideHalfTwist 3 ^ 2) :=
    (braidThreeToSL2_eq_pm_one_iff b).mp (Or.inl hSL)
  rcases hmem with ⟨k, rfl⟩
  rw [map_zpow, reducedBurauRep_three_garsideFullTwist] at hb
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) =>
    (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 0 0) hb
  rw [← map_zpow, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at h00
  rw [← zpow_natCast, ← zpow_mul, tUnit_zpow_val] at h00
  have hT0 : (1 : LaurentPolynomial ℤ) = LaurentPolynomial.T 0 := by simp
  rw [hT0] at h00
  have hk0 : (3 : ℤ) * k = 0 := laurent_T_injective h00
  have hk : k = 0 := by omega
  simp [hk]

/-- The center of `ArtinBraid 3` is the infinite cyclic subgroup generated by the Garside full
twist `Δ_3²`. -/
theorem center_artinBraid_three_eq_zpowers :
    Subgroup.center (ArtinBraid 3) = Subgroup.zpowers (garsideHalfTwist 3 ^ 2) := by
  apply le_antisymm
  · intro b hb
    have hcommA : braidThreeToSL2 b * sl2GenA = sl2GenA * braidThreeToSL2 b := by
      rw [← braidThreeToSL2_sigma_zero, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp hb (sigma ⟨0, by omega⟩)]
    have hcommB : braidThreeToSL2 b * sl2GenB = sl2GenB * braidThreeToSL2 b := by
      rw [← braidThreeToSL2_sigma_one, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp hb (sigma ⟨1, by omega⟩)]
    set M := braidThreeToSL2 b
    have hA00 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcommA
    have hA01 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hcommA
    have hB00 := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcommB
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hA00 hA01 hB00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2GenA, sl2GenB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hA00 hA01 hB00
    have hr0 : (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
    have hq0 : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by linarith
    have hps : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      linarith
    have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      have := M.prop
      rw [Matrix.det_fin_two] at this
      exact this
    rw [hr0, hq0, mul_zero, sub_zero, ← hps] at hdet
    have hp : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).elim
        (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hpm : M = 1 ∨ M = sl2NegOne := by
      rcases hp with hp1 | hpn1
      · left
        apply Subtype.ext
        refine Matrix.ext fun r c => ?_
        fin_cases r <;> fin_cases c <;> simp [hp1, ← hps, hq0, hr0]
      · right
        apply Subtype.ext
        refine Matrix.ext fun r c => ?_
        fin_cases r <;> fin_cases c <;> simp [sl2NegOne, hpn1, ← hps, hq0, hr0]
    exact (braidThreeToSL2_eq_pm_one_iff b).mp hpm
  · rw [Subgroup.zpowers_le]
    exact garsideFullTwist_mem_center 3

/-! ### Section 7: 3-strand and 4-strand half-twist and pillowcase relations -/

/-- The 3-strand Coxeter cube identity `(σ_0 σ_1)³ = Δ_3²`. -/
theorem braidThree_coxeter_cube :
    (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 3 = garsideHalfTwist 3 ^ 2 :=
  u3_cube

/-- The 3-strand 4-half-twist / 6th-power identity `(σ_0 σ_1)⁶ = Δ_3⁴`. -/
theorem braidThree_four_half_twists :
    (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 6 = garsideHalfTwist 3 ^ 4 := by
  calc (sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 6
      = ((sigma (n := 3) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩) ^ 3) ^ 2 := by rw [← pow_mul]
    _ = (garsideHalfTwist 3 ^ 2) ^ 2 := by rw [braidThree_coxeter_cube]
    _ = garsideHalfTwist 3 ^ 4 := by rw [← pow_mul]

/-- Explicit word for the 4-strand Garside half-twist `Δ_4`. -/
theorem braidFour_halfTwist_eq :
    garsideHalfTwist 4 =
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩) *
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩) := by
  simp [garsideHalfTwist, sweep]

/-- The 4-strand Coxeter 4th-power identity `(σ_0 σ_1 σ_2)⁴ = Δ_4²`. -/
theorem braidFour_coxeter_pow_four :
    (sigma (n := 4) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩) ^ 4 =
      garsideHalfTwist 4 ^ 2 := by
  have h := sweep_pow_eq_garsideFullTwist 3
  have hsw : sweep 3 =
      sigma (n := 4) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ := by
    simp [sweep]
  rw [hsw] at h
  exact h

/-- Explicit pure-braid factorization of the 4-strand full twist `Δ_4²`:
`Δ_4² = (σ_0 σ_1 σ_2² σ_1 σ_0) * (σ_1 σ_2² σ_1) * σ_2²`. -/
theorem braidFour_fullTwist_pure_factorization :
    garsideHalfTwist 4 ^ 2 =
      (sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ ^ 2 *
        sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩) *
      (sigma ⟨1, by omega⟩ * sigma ⟨2, by omega⟩ ^ 2 * sigma ⟨1, by omega⟩) *
      sigma ⟨2, by omega⟩ ^ 2 := by
  let a : ArtinBraid 4 := sigma ⟨0, by omega⟩
  let b : ArtinBraid 4 := sigma ⟨1, by omega⟩
  let c : ArtinBraid 4 := sigma ⟨2, by omega⟩
  have hΔ_left : garsideHalfTwist 4 = (b * c * b) * (a * b * c) := by
    change sweep 3 * embedSucc 3 (garsideHalfTwist 3) = (b * c * b) * (a * b * c)
    rw [sweep_mul_embedSucc 3 (garsideHalfTwist 3), garsideHalfTwist_three]
    simp [sweep, a, b, c, mul_assoc]
  have hΔ_rev : revAut 4 (garsideHalfTwist 4) = garsideHalfTwist 4 := by
    have h := garside_conj_elem 4 (garsideHalfTwist 4)
    exact (mul_right_cancel h).symm
  have hΔ_right : garsideHalfTwist 4 = (c * b * a) * (c * b * c) := by
    rw [← hΔ_rev, braidFour_halfTwist_eq]
    simp only [map_mul, revAut_sigma]
    rfl
  have hcbc : c * b * c = b * c * b :=
    (braid_adj_rel (n := 4) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) rfl).symm
  have hconj : (b * c * b)⁻¹ * garsideHalfTwist 4 ^ 2 * (b * c * b) =
      garsideHalfTwist 4 ^ 2 := by
    have hcomm := Subgroup.mem_center_iff.mp (garsideFullTwist_mem_center 4) (b * c * b)
    calc (b * c * b)⁻¹ * garsideHalfTwist 4 ^ 2 * (b * c * b)
        = (b * c * b)⁻¹ * (garsideHalfTwist 4 ^ 2 * (b * c * b)) := mul_assoc _ _ _
      _ = (b * c * b)⁻¹ * ((b * c * b) * garsideHalfTwist 4 ^ 2) := by rw [← hcomm]
      _ = garsideHalfTwist 4 ^ 2 := inv_mul_cancel_left _ _
  have hsq : garsideHalfTwist 4 ^ 2 =
      ((b * c * b) * (a * b * c)) * ((c * b * a) * (b * c * b)) := by
    rw [sq]
    exact (congrArg₂ (· * ·) hΔ_left hΔ_right).trans (by rw [hcbc])
  have h1 : garsideHalfTwist 4 ^ 2 =
      (a * b * c ^ 2 * b * a) * (b * c * b) ^ 2 := by
    rw [← hconj, hsq]
    simp only [sq]
    group
  have h2 : (b * c * b) ^ 2 = (b * c ^ 2 * b) * c ^ 2 := by
    calc (b * c * b) ^ 2 = (b * c * b) * (c * b * c) := by rw [sq, hcbc]
      _ = b * c * (b * c * b) * c := by group
      _ = b * c * (c * b * c) * c := by rw [← hcbc]
      _ = (b * c ^ 2 * b) * c ^ 2 := by simp only [sq]; group
  rw [h1, h2]
  change (a * b * c ^ 2 * b * a) * ((b * c ^ 2 * b) * c ^ 2) =
    (a * b * c ^ 2 * b * a) * (b * c ^ 2 * b) * c ^ 2
  group

/-- The pillowcase / hyperelliptic quotient homomorphism `B_4 →* B_3` sending
`σ_0 ↦ σ_0`, `σ_1 ↦ σ_1`, `σ_2 ↦ σ_0` (identifying opposite half-twists on the 4-punctured
sphere `T² / ι`). -/
def braidFourToThree : ArtinBraid 4 →* ArtinBraid 3 :=
  lift (fun i => if i.val = 1 then sigma ⟨1, by omega⟩ else sigma ⟨0, by omega⟩)
    (fun i j hij => by
      have hi : i.val = 0 := by have := j.isLt; omega
      have hj : j.val = 2 := by have := j.isLt; omega
      simp [hi, hj])
    (fun i j hij => by
      have hj := j.isLt
      have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) := by omega
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [hi, hj, ↓reduceIte, zero_ne_one]
        exact braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl
      · simp only [hi, hj, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
        exact (braid_adj_rel (n := 3) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl).symm)

theorem braidFourToThree_surjective : Function.Surjective braidFourToThree := by
  intro b
  suffices h : b ∈ braidFourToThree.range from h
  exact generated_by_sigma braidFourToThree.range (fun i => by
    fin_cases i
    · exact ⟨sigma ⟨0, by omega⟩, by simp [braidFourToThree]⟩
    · exact ⟨sigma ⟨1, by omega⟩, by simp [braidFourToThree]⟩) b

/-- Under the pillowcase quotient `B_4 → B_3`, the 4-strand half-twist `Δ_4` maps to the
3-strand full twist `Δ_3²`. -/
theorem braidFourToThree_garsideHalfTwist :
    braidFourToThree (garsideHalfTwist 4) = garsideHalfTwist 3 ^ 2 := by
  rw [braidFour_halfTwist_eq, garsideHalfTwist_three]
  simp only [map_mul, braidFourToThree, lift_sigma, ↓reduceIte,
    show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide]
  rw [sq]

/-- Opposite half-twists `σ_0` and `σ_2` become equal under `braidFourToThree : B_4 →* B_3`. -/
theorem braidFourToThree_opposite_halfTwists :
    sigma (n := 4) ⟨0, by omega⟩ * (sigma ⟨2, by omega⟩)⁻¹ ∈ braidFourToThree.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv]
  simp [braidFourToThree]

end ExoticS4.ArtinBraidBurau
