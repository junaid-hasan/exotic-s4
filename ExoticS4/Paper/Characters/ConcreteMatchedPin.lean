module

public import ExoticS4.Paper.Characters.ConcreteBarPresentations
public import ExoticS4.Paper.Characters.Descent
public import ExoticS4.Paper.Characters.MatchedFreeDensity
public import ExoticS4.Paper.Characters.MatchedPinRigidity
public import ExoticS4.Paper.Characters.Matching
public import ExoticS4.Paper.Characters.PresentedSatelliteDensity
public import ExoticS4.Paper.Characters.SatelliteRealization
public import ExoticS4.Paper.Characters.TwoPrimeCharacters
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Concrete rigid matched pin on the satellite bar groups (Proposition 3.2)

This file constructs an explicit `MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)` over an
algebraically closed characteristic-zero field `K` and proves `pin.Rigid`, discharging the
symbolic Jacobian rank-three criterion, constituent density, and existence of a rigid matched pin
(paper X, Proposition 3.2(1)–(2), lines 1117–1313; `PLAN.md` I.15, I.18–I.22).
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 Polynomial KnotBar.Satellite

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Symbolic `matchingJacobian` rank-3 criterion -/

section Jacobian

private theorem rank_eq_three_of_submatrix_det_ne_zero {k : Type*} [Field k] {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) k) (ι : Fin 3 → Fin n)
    (hdet : (M.submatrix id ι).det ≠ 0) : M.rank = 3 := by
  have hle : M.rank ≤ 3 := by
    simpa using M.rank_le_card_height
  have hN : (M.submatrix id ι).rank = 3 := by
    rw [Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
  have hmul : M.submatrix id ι = M * (1 : Matrix (Fin n) (Fin n) k).submatrix id ι := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hge : 3 ≤ M.rank := calc
    3 = (M.submatrix id ι).rank := hN.symm
    _ = (M * (1 : Matrix (Fin n) (Fin n) k).submatrix id ι).rank := congrArg Matrix.rank hmul
    _ ≤ M.rank := Matrix.rank_mul_le_left M _
  exact le_antisymm hle hge

/-- Deleting any of the first four columns `(x, y, X, Y)` of `matchingJacobian` leaves a
`3 × 4` matrix of rank 3 whenever the explicit triangular minor factors are nonzero. -/
theorem matchingJacobian_rank_three {k : Type} [Field k] {c h C H' x y X Y Z : k}
    (h2Z : 2 * Z ≠ 0) (hh : h ≠ 0) (hH : H' ≠ 0)
    (hyx : 2 * y - c * x ≠ 0) (hxy : 1 - h * (2 * x - c * y) ≠ 0)
    (hXY : 2 * X - C * Y ≠ 0) (hYX : 2 * Y - C * X ≠ 0) :
    ∀ v : Fin 4,
      ((matchingJacobian c h C H' x y X Y Z).submatrix id (Fin.succAbove v.castSucc)).rank = 3 := by
  intro v
  fin_cases v
  · refine rank_eq_three_of_submatrix_det_ne_zero _ ![0, 1, 3] ?_
    change (((matchingJacobian c h C H' x y X Y Z).submatrix id
      (Fin.succAbove (0 : Fin 4).castSucc)).submatrix id ![0, 1, 3]).det ≠ 0
    have hdet :
        (((matchingJacobian c h C H' x y X Y Z).submatrix id
          (Fin.succAbove (0 : Fin 4).castSucc)).submatrix id ![0, 1, 3]).det =
          (-h * (2 * y - c * x)) * (-H' * (2 * X - C * Y)) * (2 * Z) := by
      simp [matchingJacobian, Matrix.det_fin_three]
    rw [hdet]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh) hyx)
        (mul_ne_zero (neg_ne_zero.mpr hH) hXY)) h2Z
  · refine rank_eq_three_of_submatrix_det_ne_zero _ ![0, 1, 3] ?_
    change (((matchingJacobian c h C H' x y X Y Z).submatrix id
      (Fin.succAbove (1 : Fin 4).castSucc)).submatrix id ![0, 1, 3]).det ≠ 0
    have hdet :
        (((matchingJacobian c h C H' x y X Y Z).submatrix id
          (Fin.succAbove (1 : Fin 4).castSucc)).submatrix id ![0, 1, 3]).det =
          (1 - h * (2 * x - c * y)) * (-H' * (2 * X - C * Y)) * (2 * Z) := by
      simp [matchingJacobian, Matrix.det_fin_three, Fin.succAbove]
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hxy (mul_ne_zero (neg_ne_zero.mpr hH) hXY)) h2Z
  · refine rank_eq_three_of_submatrix_det_ne_zero _ ![0, 2, 3] ?_
    change (((matchingJacobian c h C H' x y X Y Z).submatrix id
      (Fin.succAbove (2 : Fin 4).castSucc)).submatrix id ![0, 2, 3]).det ≠ 0
    have hdet :
        (((matchingJacobian c h C H' x y X Y Z).submatrix id
          (Fin.succAbove (2 : Fin 4).castSucc)).submatrix id ![0, 2, 3]).det =
          (1 - h * (2 * x - c * y)) * (-H' * (2 * Y - C * X)) * (2 * Z) := by
      simp [matchingJacobian, Matrix.det_fin_three, Fin.succAbove]
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hxy (mul_ne_zero (neg_ne_zero.mpr hH) hYX)) h2Z
  · refine rank_eq_three_of_submatrix_det_ne_zero _ ![0, 2, 3] ?_
    change (((matchingJacobian c h C H' x y X Y Z).submatrix id
      (Fin.succAbove (3 : Fin 4).castSucc)).submatrix id ![0, 2, 3]).det ≠ 0
    have hdet :
        (((matchingJacobian c h C H' x y X Y Z).submatrix id
          (Fin.succAbove (3 : Fin 4).castSucc)).submatrix id ![0, 2, 3]).det =
          (1 - h * (2 * x - c * y)) * (-H' * (2 * X - C * Y)) * (2 * Z) := by
      simp [matchingJacobian, Matrix.det_fin_three, Fin.succAbove]
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hxy (mul_ne_zero (neg_ne_zero.mpr hH) hXY)) h2Z

end Jacobian

/-! ### 2. Elementary `SL₂` and satellite-group realization helpers -/

section Realization

private theorem exists_pair_of_traces {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {x y c : K} (hx : x ^ 2 ≠ 4) :
    ∃ a b : SL₂ K, tr a = x ∧ tr b = y ∧ tr (a * b) = c := by
  obtain ⟨q, hq, hq1, hqx⟩ := DoubleTwist.exists_eigenvalue_of_trace hx
  have hqd : q - q⁻¹ ≠ 0 := by
    intro h0
    apply hq1
    have : q = q⁻¹ := sub_eq_zero.mp h0
    rw [pow_two]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ hq
  let d : K := (c - q⁻¹ * y) / (q - q⁻¹)
  let a : SL₂ K := ⟨!![q, 0; 0, q⁻¹], by simp [det_fin_two, hq]⟩
  let b : SL₂ K := ⟨!![d, 1; d * (y - d) - 1, y - d], by simp [det_fin_two]⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · simp [a, tr, trace_fin_two, hqx]
  · simp [b, tr, trace_fin_two]
  · change (a.val * b.val).trace = c
    change (!![q, 0; 0, q⁻¹] * !![d, 1; d * (y - d) - 1, y - d]).trace = c
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, zero_mul, add_zero, zero_add, d]
    field_simp [hq, hqd]
    ring

private theorem exists_unit_col_zero {K : Type*} [Field K] {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ, (P : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = v := by
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i; fin_cases i <;> simp [hv0, hv1]
    refine ⟨Matrix.nonsingInvUnit !![0, 1; v 1, 0] (isUnit_iff_ne_zero.mpr (by
      simpa [det_fin_two] using neg_ne_zero.mpr hv1)), ?_⟩
    change !![0, 1; v 1, 0] *ᵥ ![1, 0] = v
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]
  · refine ⟨Matrix.nonsingInvUnit !![v 0, 0; v 1, 1] (isUnit_iff_ne_zero.mpr (by
      simpa [det_fin_two] using hv0)), ?_⟩
    change !![v 0, 0; v 1, 1] *ᵥ ![1, 0] = v
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem trace_commutator_ne_two_of_not_isReduciblePair {K : Type*} [Field K]
    [IsAlgClosed K] {A B : SL₂ K} (hirr : ¬ IsReduciblePair A.val B.val) :
    tr (A * B * A⁻¹ * B⁻¹) ≠ 2 := by
  intro htr
  apply hirr
  obtain ⟨lam, v, hv, hAv⟩ := exists_eigenvector A.val
  obtain ⟨P, hPv⟩ := exists_unit_col_zero hv
  let Pm : Matrix (Fin 2) (Fin 2) K := P
  let Pi : Matrix (Fin 2) (Fin 2) K := ↑(P⁻¹)
  let A' : Matrix (Fin 2) (Fin 2) K := Pi * A.val * Pm
  let B' : Matrix (Fin 2) (Fin 2) K := Pi * B.val * Pm
  have hPiPm : Pi * Pm = 1 := by simp [Pi, Pm]
  have hPmPi : Pm * Pi = 1 := by simp [Pi, Pm]
  have hA'e : A' *ᵥ ![1, 0] = lam • ![1, 0] := by
    calc A' *ᵥ ![1, 0]
        = Pi *ᵥ (A.val *ᵥ (Pm *ᵥ ![1, 0])) := by
          dsimp only [A']
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Pi *ᵥ (lam • (Pm *ᵥ ![1, 0])) := by rw [hPv, hAv]
      _ = lam • ((Pi * Pm) *ᵥ ![1, 0]) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = lam • ![1, 0] := by rw [hPiPm, one_mulVec]
  have hA00 : A' 0 0 = lam := by
    have := congrFun hA'e 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hA10 : A' 1 0 = 0 := by
    have := congrFun hA'e 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hcomm_det : (A' * B' - B' * A').det = 0 := by
    have h1 : A' * B' = Pi * (A.val * B.val) * Pm := by
      calc (Pi * A.val * Pm) * (Pi * B.val * Pm)
          = Pi * A.val * ((Pm * Pi) * (B.val * Pm)) := by simp only [mul_assoc]
        _ = Pi * (A.val * B.val) * Pm := by rw [hPmPi, one_mul]; simp only [mul_assoc]
    have h2 : B' * A' = Pi * (B.val * A.val) * Pm := by
      calc (Pi * B.val * Pm) * (Pi * A.val * Pm)
          = Pi * B.val * ((Pm * Pi) * (A.val * Pm)) := by simp only [mul_assoc]
        _ = Pi * (B.val * A.val) * Pm := by rw [hPmPi, one_mul]; simp only [mul_assoc]
    have hconj : A' * B' - B' * A' = Pi * (A.val * B.val - B.val * A.val) * Pm := by
      rw [h1, h2, mul_sub, sub_mul]
    have hdetAB : (A.val * B.val - B.val * A.val).det = 0 := by
      have h := SL2.trace_commutator_sub_two A B
      rw [htr, sub_self] at h
      exact neg_eq_zero.mp h.symm
    rw [hconj, det_mul, det_mul, hdetAB, mul_zero, zero_mul]
  let a := A' 0 1; let μ := A' 1 1
  let b₁ := B' 0 0; let b₂ := B' 0 1; let b₃ := B' 1 0; let b₄ := B' 1 1
  have hfac : b₃ * (a ^ 2 * b₃ - (lam - μ) ^ 2 * b₂ + a * (μ - lam) * (b₄ - b₁)) = 0 := by
    have hdet' := hcomm_det
    simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA10]
      at hdet'
    have hid : -(b₃ * (a ^ 2 * b₃ - (lam - μ) ^ 2 * b₂ + a * (μ - lam) * (b₄ - b₁))) = 0 := by
      dsimp only [a, μ, b₁, b₂, b₃, b₄]
      linear_combination hdet'
    exact neg_eq_zero.mp hid
  by_cases hb3 : b₃ = 0
  · refine ⟨v, hv, ⟨lam, hAv⟩, b₁, ?_⟩
    have hB'e : B' *ᵥ ![1, 0] = b₁ • ![1, 0] := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b₁]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb3
    have hPmB' : Pm * B' = B.val * Pm := by
      calc Pm * (Pi * B.val * Pm)
          = (Pm * Pi) * (B.val * Pm) := by simp only [mul_assoc]
        _ = B.val * Pm := by rw [hPmPi, one_mul]
    calc B.val *ᵥ v
        = (B.val * Pm) *ᵥ ![1, 0] := by rw [← hPv, ← Matrix.mulVec_mulVec]
      _ = (Pm * B') *ᵥ ![1, 0] := by rw [hPmB']
      _ = Pm *ᵥ (b₁ • ![1, 0]) := by rw [← Matrix.mulVec_mulVec, hB'e]
      _ = b₁ • v := by rw [Matrix.mulVec_smul, hPv]
  · have hq : a ^ 2 * b₃ - (lam - μ) ^ 2 * b₂ + a * (μ - lam) * (b₄ - b₁) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hb3
    by_cases hlm : lam = μ
    · have ha0 : a = 0 := by
        rw [hlm, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, mul_zero,
          zero_mul, add_zero] at hq
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq).resolve_right hb3)
      have hA'sc : A' = lam • (1 : Matrix (Fin 2) (Fin 2) K) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hA00, hA10, ha0, hlm, a, μ]
      have hAsc : A.val = lam • (1 : Matrix (Fin 2) (Fin 2) K) := by
        calc A.val
            = (Pm * Pi) * A.val * (Pm * Pi) := by rw [hPmPi, one_mul, mul_one]
          _ = Pm * A' * Pi := by dsimp only [A']; simp only [mul_assoc]
          _ = lam • (Pm * Pi) := by rw [hA'sc, Matrix.mul_smul, Matrix.smul_mul, mul_one]
          _ = lam • 1 := by rw [hPmPi]
      rw [hAsc]
      exact isReduciblePair_of_scalar_left lam B.val
    · have hd : lam - μ ≠ 0 := sub_ne_zero.mpr hlm
      let w' : Fin 2 → K := ![-a, lam - μ]
      have hw' : w' ≠ 0 := by
        intro h0
        have := congrFun h0 1
        exact hd (by simpa [w'] using this)
      let w : Fin 2 → K := Pm *ᵥ w'
      have hw : w ≠ 0 := by
        intro h0
        apply hw'
        calc w' = (Pi * Pm) *ᵥ w' := by rw [hPiPm, one_mulVec]
          _ = Pi *ᵥ w := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hA'w : A' *ᵥ w' = μ • w' := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w', hA00, hA10, a, μ]; ring
      let ν : K := b₄ - a * b₃ / (lam - μ)
      have hB'w : B' *ᵥ w' = ν • w' := by
        ext i; fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w',
            Matrix.cons_val_zero, Matrix.cons_val_one, ν]
          change b₁ * -a + b₂ * (lam - μ) = (b₄ - a * b₃ / (lam - μ)) * -a
          field_simp [hd]
          linear_combination -hq
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w',
            Matrix.cons_val_zero, Matrix.cons_val_one, ν]
          change b₃ * -a + b₄ * (lam - μ) = (b₄ - a * b₃ / (lam - μ)) * (lam - μ)
          field_simp [hd]
          ring
      have hPmA' : Pm * A' = A.val * Pm := by
        calc Pm * (Pi * A.val * Pm)
            = (Pm * Pi) * (A.val * Pm) := by simp only [mul_assoc]
          _ = A.val * Pm := by rw [hPmPi, one_mul]
      have hPmB' : Pm * B' = B.val * Pm := by
        calc Pm * (Pi * B.val * Pm)
            = (Pm * Pi) * (B.val * Pm) := by simp only [mul_assoc]
          _ = B.val * Pm := by rw [hPmPi, one_mul]
      refine ⟨w, hw, ⟨μ, ?_⟩, ν, ?_⟩
      · calc A.val *ᵥ w = (A.val * Pm) *ᵥ w' := Matrix.mulVec_mulVec w' A.val Pm
          _ = (Pm * A') *ᵥ w' := by rw [hPmA']
          _ = Pm *ᵥ (μ • w') := by rw [← Matrix.mulVec_mulVec, hA'w]
          _ = μ • w := by rw [Matrix.mulVec_smul]
      · calc B.val *ᵥ w = (B.val * Pm) *ᵥ w' := Matrix.mulVec_mulVec w' B.val Pm
          _ = (Pm * B') *ᵥ w' := by rw [hPmB']
          _ = Pm *ᵥ (ν • w') := by rw [← Matrix.mulVec_mulVec, hB'w]
          _ = ν • w := by rw [Matrix.mulVec_smul]

private theorem exists_neg_one_root_of_odd {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) : ∃ z : K, z ^ p = -1 ∧ z ≠ -1 := by
  let q : K[X] := ∑ i ∈ Finset.range p, (-X : K[X]) ^ i
  have hmul : q * (X + 1) = X ^ p + 1 := by
    have h := geom_sum_mul (-X : K[X]) p
    have hodd : (-X : K[X]) ^ p = -(X ^ p) := by
      rw [neg_pow, hp.neg_one_pow, neg_one_mul]
    rw [hodd] at h
    linear_combination -h
  have hcoeff : q.coeff (p - 1) = 1 := by
    change (Polynomial.lcoeff K (p - 1)) (∑ i ∈ Finset.range p, (-X : K[X]) ^ i) = 1
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range p,
        (Polynomial.lcoeff K (p - 1)) ((-X : K[X]) ^ i) =
          if i = p - 1 then (-1 : K) ^ (p - 1) else 0 := by
      intro i _
      change ((-X : K[X]) ^ i).coeff (p - 1) = _
      have : (-X : K[X]) ^ i = C ((-1 : K) ^ i) * X ^ i := by
        rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
      rw [this, coeff_C_mul_X_pow]
      by_cases hi : i = p - 1
      · simp [hi]
      · simp [hi, Ne.symm hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (p - 1)]
    have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left hmem]
    obtain ⟨m, rfl⟩ := hp
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this, pow_mul, neg_one_sq, one_pow]
  have hdeg : q.degree ≠ 0 := by
    intro h0
    have hnat : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hle : p - 1 ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨z, ?_, ?_⟩
  · have he := congrArg (Polynomial.eval z) hmul
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_pow, hz.eq_zero, zero_mul] at he
    linear_combination -he
  · rintro rfl
    have hev : q.eval (-1 : K) = (p : K) := by
      change (Polynomial.evalRingHom (-1 : K)) (∑ i ∈ Finset.range p, (-X : K[X]) ^ i) = (p : K)
      rw [map_sum]
      simp
    have hp0 : (p : K) = 0 := hev.symm.trans hz.eq_zero
    have : p = 0 := Nat.cast_eq_zero.mp hp0
    omega

private theorem conj_inv_w {G : Type*} [Group G] (u v : G) :
    ((u⁻¹ * v) ^ 2)⁻¹ * (DoubleTwist.w u v)⁻¹ * (u⁻¹ * v) ^ 2 = DoubleTwist.w v u := by
  simp only [DoubleTwist.w, pow_two]
  group

private def dtKnotRep {K : Type*} [Field K] {n : ℤ} (U V : SL₂ K)
    (hrel : DoubleTwist.w U V ^ n * U * (DoubleTwist.w U V ^ n)⁻¹ = V) :
    LinkGroup.DoubleTwistGroup n →* SL₂ K :=
  PresentedGroup.toGroup (f := ![U, V]) (by
    rintro _ (rfl : _ = LinkGroup.doubleTwistRelator n)
    have hw : U * (U⁻¹ * V) ^ 2 * U⁻¹ * ((U⁻¹ * V) ^ 2)⁻¹ = DoubleTwist.w U V := by
      simp only [DoubleTwist.w, pow_two]; group
    simp [LinkGroup.doubleTwistRelator, LinkGroup.doubleTwistWWord, hw, hrel])

private theorem exists_presented_satellite_of_peripheral {F K : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] [Field K] [IsAlgClosed K] [Algebra F K] {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p)
    (rep : DoubleTwist.PeripheralRepresentation K (-(2 * p : ℕ)) 1)
    (hW : Transcendental F (tr (DoubleTwist.w rep.u rep.v))) :
    ∃ σ : SatelliteKnotGroup p →* SL₂ K,
      σ (satelliteMeridian p) = rep.u ∧
      σ (satelliteLinkHom p LinkGroup.v) = rep.v ∧
      σ (satelliteGluingMeridian p) = DoubleTwist.w rep.u rep.v ∧
      rep.h * (tr rep.u ^ 2 - 4) = tr (σ (satelliteLongitude p)) ^ 2 - 4 ∧
      ConstituentDense (σ.comp (satelliteLinkHom p)) ∧
      ConstituentDense (σ.comp (satelliteCompanionHom p)) ∧
      tr (σ (satelliteCompanionHom p
        (companionAxis p * companionB p * (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h2 : (2 : K) ≠ 0 := by norm_num
  obtain ⟨z, hzp, hz⟩ := exists_neg_one_root_of_odd (K := K) hp (by omega)
  let n : ℤ := -(2 * p : ℕ)
  let U := rep.u; let V := rep.v; let W := DoubleTwist.w U V
  have hn5 : 5 ≤ n.natAbs := by simp [n]; omega
  have hU2 : Transcendental F (tr U ^ 2) :=
    (DoubleTwist.generic_peripheral_traces hn5 rep.equalTrace rep.relator hW).1
  have hW2 : Transcendental F (tr W ^ 2) := fun ha =>
    hW (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hV : tr V ≠ 0 := fun hv => hU2.ne_zero (by rw [rep.equalTrace, hv]; simp)
  have hhalg : IsAlgebraic F z :=
    IsAlgebraic.of_pow hp.pos (hzp ▸ (isAlgebraic_one (R := F) (A := K)).neg)
  have hWreg : tr W ^ 2 ≠ 4 := fun e => hW2 (e ▸ isAlgebraic_natCast 4)
  have hWexc : tr W ^ 2 ≠ 2 + (z + z⁻¹) := fun e =>
    hW2 (e ▸ (isAlgebraic_natCast 2).add (hhalg.add hhalg.inv))
  obtain ⟨β, hβμ, hβr, _, hβLong, hβirr⟩ :=
    exists_companion_representation_of_regular_meridian hp hzp hz W hWreg hWexc
  let τ := (dtKnotRep U V rep.relator).comp (LinkGroup.toDoubleTwistAux n)
  have hτu : τ LinkGroup.u = U := by
    simp [τ, dtKnotRep, LinkGroup.toDoubleTwistAux, LinkGroup.u, LinkGroup.doubleTwistGen]
  have hτv : τ LinkGroup.v = V := by
    simp [τ, dtKnotRep, LinkGroup.toDoubleTwistAux, LinkGroup.v, LinkGroup.doubleTwistGen]
  have hτlJ : τ LinkGroup.lJ = W := by
    rw [LinkGroup.lJ_eq_doubleTwist_w]
    simp only [DoubleTwist.w, map_mul, map_inv, map_pow, hτu, hτv, W]
  have hτmJ : τ LinkGroup.mJ = W ^ n := by
    have hw : U * (U⁻¹ * V) ^ 2 * U⁻¹ * ((U⁻¹ * V) ^ 2)⁻¹ = W := by
      simp only [W, DoubleTwist.w, pow_two]; group
    simp [τ, dtKnotRep, LinkGroup.toDoubleTwistAux, LinkGroup.mJ, LinkGroup.doubleTwistGen, hw]
  have hτmJ' : τ LinkGroup.mJ = (W ^ (2 * p))⁻¹ := by
    rw [hτmJ]
    dsimp only [n]
    rw [_root_.zpow_neg, zpow_natCast]
  have hτlD : τ LinkGroup.lD = DoubleTwist.w V U ^ n * W ^ n := by
    have hτc : τ LinkGroup.c = (U⁻¹ * V) ^ 2 := by
      simp [LinkGroup.c, hτu, hτv]
    rw [LinkGroup.lD, map_mul, map_mul, map_mul, map_inv, map_inv, hτc, hτmJ]
    have hconj : ((U⁻¹ * V) ^ 2)⁻¹ * (W ^ n)⁻¹ * (U⁻¹ * V) ^ 2 = DoubleTwist.w V U ^ n := by
      let c₀ := ((U⁻¹ * V) ^ 2)⁻¹
      have h1 : (c₀ * W⁻¹ * c₀⁻¹) ^ n = c₀ * W⁻¹ ^ n * c₀⁻¹ := conj_zpow
      have h2' : c₀ * W⁻¹ * c₀⁻¹ = DoubleTwist.w V U := by
        simpa only [c₀, inv_inv] using conj_inv_w U V
      rw [← _root_.inv_zpow]
      simpa only [c₀, inv_inv] using h1.symm.trans (congrArg (· ^ n) h2')
    rw [hconj]
  let ρ := signTwist LinkGroup.paritySign τ
  have hρu : ρ LinkGroup.u = U := (signTwist_positive _ _ LinkGroup.paritySign_mD).trans hτu
  have hρv : ρ LinkGroup.v = V := (signTwist_positive _ _ LinkGroup.paritySign_v).trans hτv
  have hρlJ : ρ LinkGroup.lJ = W := (signTwist_positive _ _ LinkGroup.paritySign_lJ).trans hτlJ
  have hρlD : ρ LinkGroup.lD = DoubleTwist.w V U ^ n * W ^ n :=
    (signTwist_positive _ _ LinkGroup.paritySign_lD).trans hτlD
  have hm : ρ LinkGroup.mJ = β (companionLongitude p) := by
    change signTwist LinkGroup.paritySign τ LinkGroup.mJ = _
    rw [signTwist_negative _ _ LinkGroup.paritySign_mJ, hτmJ']
    exact Subtype.ext hβLong.symm
  have hl : ρ LinkGroup.lJ = β (companionMeridian p) := hρlJ.trans hβμ.symm
  let σ : SatelliteKnotGroup p →* SL₂ K :=
    KnotBar.Satellite.lift LinkGroup.mJ LinkGroup.lJ
      (companionMeridian p) (companionLongitude p) ρ β hm hl
  have hL : σ.comp (satelliteLinkHom p) = ρ := by
    apply MonoidHom.ext; intro x
    change σ (link LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p) x) = ρ x
    exact lift_link _ _ _ _ _ _ _ _ x
  have hT : σ.comp (satelliteCompanionHom p) = β := by
    apply MonoidHom.ext; intro x
    change σ (companion LinkGroup.mJ LinkGroup.lJ
      (companionMeridian p) (companionLongitude p) x) = β x
    exact lift_companion _ _ _ _ _ _ _ _ x
  have hmer : σ (satelliteMeridian p) = U := (DFunLike.congr_fun hL LinkGroup.mD).trans hρu
  have hv_eq : σ (satelliteLinkHom p LinkGroup.v) = V :=
    (DFunLike.congr_fun hL LinkGroup.v).trans hρv
  have hgl : σ (satelliteGluingMeridian p) = W := (DFunLike.congr_fun hL LinkGroup.lJ).trans hρlJ
  have hlong : σ (satelliteLongitude p) = DoubleTwist.w V U ^ n * W ^ n :=
    (DFunLike.congr_fun hL LinkGroup.lD).trans hρlD
  have hU4 : tr U ^ 2 ≠ 4 := fun e => hU2 (e ▸ isAlgebraic_natCast 4)
  have hh_def : rep.h * (tr U ^ 2 - 4) = tr (σ (satelliteLongitude p)) ^ 2 - 4 := by
    rw [hlong]
    have hq := rep.quotient
    rw [zpow_one] at hq
    rw [← hq, div_mul_cancel₀ _ (sub_ne_zero.mpr hU4)]
  have hLd : ConstituentDense (σ.comp (satelliteLinkHom p)) := by
    rw [hL]
    exact ConstituentDense.of_pair (F := F) ρ LinkGroup.u LinkGroup.v
      (by rw [hρu, hρv]; exact not_isReduciblePair_of_trace_commutator rep.irreducible)
      (hρu ▸ hU2) (hρv ▸ hV)
  have hTd : ConstituentDense (σ.comp (satelliteCompanionHom p)) := by
    rw [hT]
    exact companion_constituentDense (F := F) hp hzp h2 β (hβμ ▸ hW2) hβr hβirr
  have hcomp :
      tr (σ (satelliteCompanionHom p
        (companionAxis p * companionB p * (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
    have ha : σ (satelliteCompanionHom p (companionAxis p)) = β (PresentedGroup.of 1) :=
      DFunLike.congr_fun hT (companionAxis p)
    have hb : σ (satelliteCompanionHom p (companionB p)) = β (PresentedGroup.of 0) :=
      DFunLike.congr_fun hT (companionB p)
    rw [ha, hb]
    exact trace_commutator_ne_two_of_not_isReduciblePair hβirr
  exact ⟨σ, hmer, hv_eq, hgl, hh_def, hLd, hTd, hcomp⟩

end Realization

/-! ### 3. Generic conic point `(T, U, Z)` over `AlgebraicClosure (RatFunc (RatFunc K₀))` -/

section GenericConic

local instance ratFuncRatFuncTower (K₀ : Type) [Field K₀] :
    IsScalarTower K₀ (RatFunc K₀) (RatFunc (RatFunc K₀)) := by
  refine ⟨fun a b c => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  change RatFunc.mk (Polynomial.C (algebraMap K₀ (RatFunc K₀) a * b)) 1 =
    RatFunc.mk (Polynomial.C (algebraMap K₀ (RatFunc K₀) a)) 1 * RatFunc.mk (Polynomial.C b) 1
  rw [Polynomial.C_mul, RatFunc.mk_one, RatFunc.mk_one, RatFunc.mk_one, map_mul]

local instance conicFieldTower₀₁ (K₀ : Type) [Field K₀] :
    IsScalarTower K₀ (RatFunc K₀) (AlgebraicClosure (RatFunc (RatFunc K₀))) := by
  refine ⟨fun a b c => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [IsScalarTower.algebraMap_apply (RatFunc K₀) (RatFunc (RatFunc K₀))
        (AlgebraicClosure (RatFunc (RatFunc K₀))),
      IsScalarTower.algebraMap_apply K₀ (RatFunc (RatFunc K₀))
        (AlgebraicClosure (RatFunc (RatFunc K₀))),
      IsScalarTower.algebraMap_apply (RatFunc K₀) (RatFunc (RatFunc K₀))
        (AlgebraicClosure (RatFunc (RatFunc K₀))),
      map_mul, ← IsScalarTower.algebraMap_apply K₀ (RatFunc K₀) (RatFunc (RatFunc K₀)),
      map_mul]

private theorem transcendental_of_monic_quad {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t x a b c : E} (ht : Transcendental F t)
    (ha : IsIntegral F a) (hb : IsIntegral F b) (hc : IsIntegral F c)
    (heq : t ^ 2 + (a * x + b) * t + c = 0) : Transcendental F x := by
  intro hx
  let A := integralClosure F E
  have hxa : IsIntegral F (a * x + b) := (ha.mul hx.isIntegral).add hb
  let p : A := ⟨a * x + b, hxa⟩
  let q : A := ⟨c, hc⟩
  have htA : IsIntegral A t := by
    refine ⟨X ^ 2 + C p * X + C q, ?_, ?_⟩
    · monicity!
    · simpa [p, q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using heq
  have hmem : t ∈ integralClosure A E := htA
  rw [integralClosure_idem] at hmem
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp hmem
  rw [← hy] at ht
  exact ht y.property.isAlgebraic

private theorem quadratic_ne_zero_of_transcendental {F E : Type*} [Field F] [Field E]
    [Algebra F E] {t : E} (ht : Transcendental F t) (a : F) :
    t ^ 2 + algebraMap F E a ≠ 0 := by
  intro h0
  apply ht
  refine ⟨X ^ 2 + C a, ?_, ?_⟩
  · intro h
    have := congrArg (fun P : F[X] => P.coeff 2) h
    simp at this
  · simpa [aeval_add, map_pow, aeval_X, aeval_C] using h0

private theorem quartic_ne_zero_of_transcendental {F E : Type*} [Field F] [Field E]
    [Algebra F E] {u : E} (hu : Transcendental F u) {a₄ a₃ a₂ a₁ a₀ : F} (ha₄ : a₄ ≠ 0) :
    algebraMap F E a₄ * u ^ 4 + algebraMap F E a₃ * u ^ 3 + algebraMap F E a₂ * u ^ 2 +
      algebraMap F E a₁ * u + algebraMap F E a₀ ≠ 0 := by
  intro h0
  apply hu
  let P : F[X] := C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  refine ⟨P, ?_, ?_⟩
  · intro h
    have := congrArg (fun Q : F[X] => Q.coeff 4) h
    exact ha₄ (by simpa [P] using this)
  · simpa [P, aeval_add, aeval_mul, map_pow, aeval_X, aeval_C] using h0

private theorem algebraicIndependent_ratFunc_tower (K₀ : Type) [Field K₀] :
    AlgebraicIndependent K₀
      ![algebraMap (RatFunc K₀) (AlgebraicClosure (RatFunc (RatFunc K₀))) RatFunc.X,
        algebraMap (RatFunc (RatFunc K₀)) (AlgebraicClosure (RatFunc (RatFunc K₀))) RatFunc.X] := by
  let K₁ := RatFunc K₀; let K₂ := RatFunc K₁; let K := AlgebraicClosure K₂
  have hT₁ : Transcendental K₀ (RatFunc.X : K₁) := RatFunc.transcendental_X (K := K₀)
  have hU : Transcendental K₁ (algebraMap K₂ K (RatFunc.X : K₂)) :=
    (transcendental_algebraMap_iff (algebraMap K₂ K).injective).mpr
      (RatFunc.transcendental_X (K := K₁))
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hPQ
  have hsub : MvPolynomial.aeval ![algebraMap K₁ K (RatFunc.X : K₁),
      algebraMap K₂ K (RatFunc.X : K₂)] (P - Q) = 0 := by
    rw [map_sub, hPQ, sub_self]
  suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
  set R := P - Q
  let swap : Fin 2 → Fin 2 := Equiv.swap 0 1
  let e := MvPolynomial.finSuccEquiv K₀ 1
  let S : (MvPolynomial (Fin 1) K₀)[X] := e (MvPolynomial.rename swap R)
  let evT : MvPolynomial (Fin 1) K₀ →+* K₁ := (MvPolynomial.aeval ![(RatFunc.X : K₁)]).toRingHom
  have hevT_inj : Function.Injective evT := by
    let toP : MvPolynomial (Fin 1) K₀ →ₐ[K₀] K₀[X] := MvPolynomial.aeval ![Polynomial.X]
    let fromP : K₀[X] →ₐ[K₀] MvPolynomial (Fin 1) K₀ := Polynomial.aeval (MvPolynomial.X 0)
    have hinv : fromP.comp toP = AlgHom.id K₀ _ := by
      ext i; fin_cases i; simp [fromP, toP]
    have hcomp : (Polynomial.aeval (RatFunc.X : K₁)).comp toP =
        MvPolynomial.aeval ![(RatFunc.X : K₁)] := by
      ext i; fin_cases i; simp [toP]
    intro a b hab
    have hto : toP a = toP b := by
      apply (transcendental_iff_injective.mp hT₁)
      have := congrArg (fun f : MvPolynomial (Fin 1) K₀ →ₐ[K₀] K₁ => f a = f b) hcomp
      exact this.mpr hab
    calc a = fromP (toP a) := (DFunLike.congr_fun hinv a).symm
      _ = fromP (toP b) := congrArg fromP hto
      _ = b := DFunLike.congr_fun hinv b
  have hhom : ((Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂))).toRingHom.comp
      (Polynomial.mapRingHom evT)).comp e.toRingHom =
      (MvPolynomial.aeval ![algebraMap K₂ K (RatFunc.X : K₂),
        algebraMap K₁ K (RatFunc.X : K₁)]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C, Polynomial.coe_mapRingHom]
      have hC : e.toRingEquiv.toRingHom (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
        e.commutes r
      rw [hC, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K₁ K (evT (MvPolynomial.C r)) = algebraMap K₀ K r
      simp only [evT, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply K₀ K₁ K r).symm
    · intro i; fin_cases i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
        change Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂))
          (Polynomial.map evT (e (MvPolynomial.X 0))) = algebraMap K₂ K (RatFunc.X : K₂)
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
        change Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂))
          (Polynomial.map evT (e (MvPolynomial.X (Fin.succ 0)))) = algebraMap K₁ K (RatFunc.X : K₁)
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C]
        simp [evT]
  have hS_eval : Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂)) (S.map evT) = 0 := by
    have h1 := RingHom.congr_fun hhom (MvPolynomial.rename swap R)
    change Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂)) (S.map evT) =
      MvPolynomial.aeval ![algebraMap K₂ K (RatFunc.X : K₂),
        algebraMap K₁ K (RatFunc.X : K₁)] (MvPolynomial.rename swap R) at h1
    rw [h1, MvPolynomial.aeval_rename]
    have hvec : ![algebraMap K₂ K (RatFunc.X : K₂), algebraMap K₁ K (RatFunc.X : K₁)] ∘ swap =
        ![algebraMap K₁ K (RatFunc.X : K₁), algebraMap K₂ K (RatFunc.X : K₂)] := by
      funext i; fin_cases i <;> simp [swap]
    rw [hvec]
    exact hsub
  have hS_map : S.map evT = 0 :=
    (transcendental_iff_injective.mp hU) (by simpa [map_zero] using hS_eval)
  have hS0 : S = 0 := (Polynomial.map_eq_zero_iff hevT_inj).mp hS_map
  have hren0 : MvPolynomial.rename swap R = 0 := e.injective (hS0.trans (map_zero e).symm)
  exact MvPolynomial.rename_injective swap (Equiv.swap (0 : Fin 2) 1).injective
    (hren0.trans (map_zero _).symm)

/-! Algebraic identities for the conic parametrisation `Certificate.{x, y, X, Y}` -/

private theorem cert_map_x₀ {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.x₀ (f q) (f h) = f (Certificate.x₀ q h) := by
  simp [Certificate.x₀, Certificate.tr, map_ofNat]

private theorem cert_map_y₀ {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.y₀ (f q) (f h) = f (Certificate.y₀ q h) := by
  simp [Certificate.y₀, Certificate.tr, cert_map_x₀, map_ofNat]

private theorem cert_map_b {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.b (f q) (f h) = f (Certificate.b q h) := by
  simp [Certificate.b, Certificate.tr, cert_map_x₀, cert_map_y₀, map_ofNat]

private theorem cert_map_x {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q h T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.x (f q) (f h) (f T) = f (Certificate.x q h T) := by
  have hfq : f q ≠ 0 := (map_ne_zero f).mpr hq
  have hfq1 : f q ^ 2 ≠ 1 := fun e => hq1 (f.injective (by simpa using e))
  rw [Certificate.x_eq hfq hfq1, Certificate.x_eq hq hq1, cert_map_x₀, cert_map_b]
  simp

private theorem cert_map_y {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q h T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.y (f q) (f h) (f T) = f (Certificate.y q h T) := by
  have hfq : f q ≠ 0 := (map_ne_zero f).mpr hq
  have hfq1 : f q ^ 2 ≠ 1 := fun e => hq1 (f.injective (by simpa using e))
  rw [Certificate.y_eq hfq hfq1, Certificate.y_eq hq hq1, cert_map_y₀, cert_map_b]
  simp

private theorem cert_map_B {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q Q h H' T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.B (f q) (f Q) (f h) (f H') (f T) = f (Certificate.B q Q h H' T) := by
  simp [Certificate.B, Certificate.tr, cert_map_y f hq hq1, map_ofNat]

private theorem cert_first_conic_identities {K : Type*} [Field K] {q h T : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hT : T ≠ 0) :
    let x := Certificate.x q h T
    let y := Certificate.y q h T
    (T ^ 2 + ((q ^ 2 - 1) * x + -(q ^ 2 - 1) * Certificate.x₀ q h) * T +
        (-(q ^ 2 * Certificate.b q h)) = 0) ∧
    (T ^ 2 + (((q ^ 2 - 1) / q) * y + -((q ^ 2 - 1) / q) * Certificate.y₀ q h) * T +
        (-Certificate.b q h) = 0) ∧
    (1 - h * (2 * x - Certificate.tr q * y) = -h * (T ^ 2 + Certificate.b q h) / T) ∧
    (2 * y - Certificate.tr q * x = -(T ^ 2 + q ^ 2 * Certificate.b q h) / (q * T)) ∧
    (x - Certificate.x₀ q h - q * (y - Certificate.y₀ q h) = T) := by
  have hq21 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hx := Certificate.x_eq (h := h) (T := T) hq hq1
  have hy := Certificate.y_eq (h := h) (T := T) hq hq1
  have hconst := certificate_constants h2 hq hq1 hh
  have hc1 : 2 * Certificate.y₀ q h = Certificate.tr q * Certificate.x₀ q h := hconst.1
  have hc2 : h * (2 * Certificate.x₀ q h - Certificate.tr q * Certificate.y₀ q h) = 1 := by
    have h2' : h * Certificate.x₀ q h * (4 - Certificate.tr q ^ 2) = 2 := hconst.2.1
    have : 2 * (h * (2 * Certificate.x₀ q h - Certificate.tr q * Certificate.y₀ q h) - 1) = 0 := by
      linear_combination h2' - h * Certificate.tr q * hc1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; field_simp [hq21, hT]; ring
  · rw [hy]; field_simp [hq, hq21, hT]; ring
  · have hstep : 1 - h * (2 * Certificate.x q h T - Certificate.tr q * Certificate.y q h T) =
        -h * (2 * (Certificate.x q h T - Certificate.x₀ q h) -
          Certificate.tr q * (Certificate.y q h T - Certificate.y₀ q h)) := by
      linear_combination -hc2
    rw [hstep, hx, hy]
    simp only [Certificate.tr]
    field_simp [hq, hq21, hT]
    ring
  · have hstep : 2 * Certificate.y q h T - Certificate.tr q * Certificate.x q h T =
        2 * (Certificate.y q h T - Certificate.y₀ q h) -
          Certificate.tr q * (Certificate.x q h T - Certificate.x₀ q h) := by
      linear_combination hc1
    rw [hstep, hx, hy]
    simp only [Certificate.tr]
    field_simp [hq, hq21, hT]
    ring
  · rw [hx, hy]; field_simp [hq21, hT]; ring

private theorem cert_second_conic_identities {K : Type*} [Field K] {q Q h H' T U : K}
    (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) (hU : U ≠ 0) :
    let X := Certificate.X q Q h H' T U
    let Y := Certificate.Y q Q h H' T U
    let B := Certificate.B q Q h H' T
    (U ^ 2 + ((Q ^ 2 - 1) * X + 0) * U + (-(Q ^ 2 * B)) = 0) ∧
    (U ^ 2 + (((Q ^ 2 - 1) / Q) * Y + 0) * U + (-B) = 0) ∧
    (2 * X - Certificate.tr Q * Y = (U ^ 2 + B) / U) ∧
    (2 * Y - Certificate.tr Q * X = -(U ^ 2 + Q ^ 2 * B) / (Q * U)) ∧
    (X - Q * Y = U) := by
  have hQ21 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  have hX := Certificate.X_eq q Q h H' T U
  have hY := Certificate.Y_eq q Q h H' T U
  rw [Certificate.α_eq hQ hQ1, Certificate.β_eq hQ hQ1] at hX
  rw [Certificate.γ_eq hQ hQ1, Certificate.ε_eq hQ hQ1] at hY
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hX]; field_simp [hQ21, hU]; ring
  · rw [hY]; field_simp [hQ, hQ21, hU]; ring
  · rw [hX, hY]; simp only [Certificate.tr]; field_simp [hQ, hQ21, hU]; ring
  · rw [hX, hY]; simp only [Certificate.tr]; field_simp [hQ, hQ21, hU]; ring
  · rw [hX, hY]; field_simp [hQ21, hU]; ring

private structure GenericConicPoint (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K]
    (q Q h H' : K₀) where
  (x y X Y Z : K)
  eqs : MatchingEquations (algebraMap K₀ K (Certificate.tr q)) (algebraMap K₀ K h)
    (algebraMap K₀ K (Certificate.tr Q)) (algebraMap K₀ K H') x y X Y Z
  trans : ∀ i : Fin 4, Transcendental K₀ (![x, y, X, Y] i)
  indep : let f := algebraMap K₀ K
    AlgebraicIndependent K₀ ![x - f (Certificate.x₀ q h) -
      f q * (y - f (Certificate.y₀ q h)), X - f Q * Y]
  jac : ∀ v : Fin 4,
    ((matchingJacobian (algebraMap K₀ K (Certificate.tr q)) (algebraMap K₀ K h)
      (algebraMap K₀ K (Certificate.tr Q)) (algebraMap K₀ K H') x y X Y Z).submatrix
        id (Fin.succAbove v.castSucc)).rank = 3

private theorem exists_generic_conic_point {K₀ : Type} [Field K₀] [CharZero K₀]
    {q Q h H' : K₀} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1)
    (hh : h ≠ 0) (hH : H' ≠ 0) :
    Nonempty (GenericConicPoint K₀ (AlgebraicClosure (RatFunc (RatFunc K₀))) q Q h H') := by
  let K₁ := RatFunc K₀; let K₂ := RatFunc K₁; let K := AlgebraicClosure K₂
  let φ₁ : K₀ →+* K₁ := algebraMap K₀ K₁
  let ι₁ : K₁ →+* K := algebraMap K₁ K
  let ι₀ : K₀ →+* K := algebraMap K₀ K
  have hι₁_inj : Function.Injective ι₁ := RingHom.injective ι₁
  have hι₀_inj : Function.Injective ι₀ := RingHom.injective ι₀
  have : CharZero K := charZero_of_injective_algebraMap hι₀_inj
  have h2K : (2 : K) ≠ 0 := by norm_num
  let T₁ : K₁ := RatFunc.X
  let T : K := ι₁ T₁
  let U : K := algebraMap K₂ K (RatFunc.X : K₂)
  have hT_trans : Transcendental K₀ T :=
    (transcendental_algebraMap_iff hι₁_inj).mpr (RatFunc.transcendental_X (K := K₀))
  have hU_trans : Transcendental K₁ U :=
    (transcendental_algebraMap_iff (algebraMap K₂ K).injective).mpr
      (RatFunc.transcendental_X (K := K₁))
  have hT_ne : T ≠ 0 := hT_trans.ne_zero
  have hU_ne : U ≠ 0 := hU_trans.ne_zero
  have hTU_indep : AlgebraicIndependent K₀ ![T, U] := algebraicIndependent_ratFunc_tower K₀
  let q₁ := φ₁ q; let Q₁ := φ₁ Q; let h₁ := φ₁ h; let H₁ := φ₁ H'
  let qK := ι₀ q; let QK := ι₀ Q; let hK := ι₀ h; let HK := ι₀ H'
  have hqK : qK ≠ 0 := (map_ne_zero ι₀).mpr hq
  have hqK1 : qK ^ 2 ≠ 1 := fun e => hq1 (ι₀.injective (by simpa [qK] using e))
  have hQK : QK ≠ 0 := (map_ne_zero ι₀).mpr hQ
  have hQK1 : QK ^ 2 ≠ 1 := fun e => hQ1 (ι₀.injective (by simpa [QK] using e))
  have hhK : hK ≠ 0 := (map_ne_zero ι₀).mpr hh
  have hHK : HK ≠ 0 := (map_ne_zero ι₀).mpr hH
  have hq₁ : q₁ ≠ 0 := (map_ne_zero φ₁).mpr hq
  have hq₁1 : q₁ ^ 2 ≠ 1 := fun e => hq1 (φ₁.injective (by simpa [q₁] using e))
  have hQ₁ : Q₁ ≠ 0 := (map_ne_zero φ₁).mpr hQ
  have hQ₁1 : Q₁ ^ 2 ≠ 1 := fun e => hQ1 (φ₁.injective (by simpa [Q₁] using e))
  let x := Certificate.x qK hK T; let y := Certificate.y qK hK T
  let B := Certificate.B qK QK hK HK T
  let X := Certificate.X qK QK hK HK T U; let Y := Certificate.Y qK QK hK HK T U
  have hι₀_eq (a : K₀) : ι₀ a = ι₁ (φ₁ a) := IsScalarTower.algebraMap_apply K₀ K₁ K a
  have hx_eq : Certificate.x qK hK T = ι₁ (Certificate.x q₁ h₁ T₁) := cert_map_x ι₁ hq₁ hq₁1
  have hB_eq : Certificate.B qK QK hK HK T = ι₁ (Certificate.B q₁ Q₁ h₁ H₁ T₁) :=
    cert_map_B ι₁ hq₁ hq₁1
  obtain ⟨hx_quad, hy_quad, hxy_id, hyx_id, hrecT⟩ :=
    cert_first_conic_identities h2K hqK hqK1 hhK hT_ne
  obtain ⟨hX_quad, hY_quad, hXY_id, hYX_id, hrecU⟩ :=
    cert_second_conic_identities (q := qK) (h := hK) (H' := HK) (T := T) hQK hQK1 hU_ne
  have hi₀ (a : K₀) : IsIntegral K₀ (ι₀ a) := isIntegral_algebraMap
  have hi₁ (a : K₁) : IsIntegral K₁ (ι₁ a) := isIntegral_algebraMap
  have hx_trans : Transcendental K₀ x :=
    transcendental_of_monic_quad hT_trans
      (by convert hi₀ (q ^ 2 - 1) using 1; simp only [qK, map_sub, map_pow, map_one])
      (by convert hi₀ (-(q ^ 2 - 1) * Certificate.x₀ q h) using 1
          rw [cert_map_x₀]; simp only [qK, map_mul, map_neg, map_sub, map_pow, map_one])
      (by convert hi₀ (-(q ^ 2 * Certificate.b q h)) using 1
          rw [cert_map_b]; simp only [qK, map_neg, map_mul, map_pow])
      hx_quad
  have hy_trans : Transcendental K₀ y :=
    transcendental_of_monic_quad hT_trans
      (by convert hi₀ ((q ^ 2 - 1) / q) using 1
          simp only [qK, map_div₀, map_sub, map_pow, map_one])
      (by convert hi₀ (-((q ^ 2 - 1) / q) * Certificate.y₀ q h) using 1
          rw [cert_map_y₀]; simp only [qK, map_mul, map_neg, map_div₀, map_sub, map_pow, map_one])
      (by convert hi₀ (-Certificate.b q h) using 1
          rw [cert_map_b]; simp only [map_neg])
      hy_quad
  have hX_trans₁ : Transcendental K₁ X :=
    transcendental_of_monic_quad hU_trans
      (by convert hi₁ (Q₁ ^ 2 - 1) using 1; simp only [QK, Q₁, hι₀_eq, map_sub, map_pow, map_one])
      isIntegral_zero
      (by convert hi₁ (-(Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁)) using 1
          rw [hB_eq]; simp only [QK, Q₁, hι₀_eq, map_neg, map_mul, map_pow])
      hX_quad
  have hY_trans₁ : Transcendental K₁ Y :=
    transcendental_of_monic_quad hU_trans
      (by convert hi₁ ((Q₁ ^ 2 - 1) / Q₁) using 1
          simp only [QK, Q₁, hι₀_eq, map_div₀, map_sub, map_pow, map_one])
      isIntegral_zero
      (by convert hi₁ (-Certificate.B q₁ Q₁ h₁ H₁ T₁) using 1
          rw [hB_eq]; simp only [map_neg])
      hY_quad
  let a₄₁ := Certificate.a₄ q₁ Q₁ h₁ H₁ T₁; let a₃₁ := Certificate.a₃ q₁ Q₁ h₁ H₁ T₁
  let a₂₁ := Certificate.a₂ q₁ Q₁ h₁ H₁ T₁; let a₁₁ := Certificate.a₁ q₁ Q₁ h₁ H₁ T₁
  let a₀₁ := Certificate.a₀ q₁ Q₁ h₁ H₁ T₁
  have ha₄_map : Certificate.a₄ qK QK hK HK T = ι₁ a₄₁ := by
    simp only [Certificate.a₄, Certificate.A, Certificate.α_eq hQK hQK1, Certificate.α_eq hQ₁ hQ₁1,
      a₄₁, hx_eq]; simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₃_map : Certificate.a₃ qK QK hK HK T = ι₁ a₃₁ := by
    simp only [Certificate.a₃, Certificate.γ_eq hQK hQK1, Certificate.γ_eq hQ₁ hQ₁1, a₃₁]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₂_map : Certificate.a₂ qK QK hK HK T = ι₁ a₂₁ := by
    simp only [Certificate.a₂, Certificate.A, Certificate.α_eq hQK hQK1, Certificate.α_eq hQ₁ hQ₁1,
      Certificate.β_eq hQK hQK1, Certificate.β_eq hQ₁ hQ₁1, a₂₁, hx_eq, hB_eq]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₁_map : Certificate.a₁ qK QK hK HK T = ι₁ a₁₁ := by
    simp only [Certificate.a₁, Certificate.ε_eq hQK hQK1, Certificate.ε_eq hQ₁ hQ₁1, a₁₁, hB_eq]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₀_map : Certificate.a₀ qK QK hK HK T = ι₁ a₀₁ := by
    simp only [Certificate.a₀, Certificate.A, Certificate.β_eq hQK hQK1, Certificate.β_eq hQ₁ hQ₁1,
      a₀₁, hx_eq, hB_eq]; simp [QK, Q₁, hι₀_eq, map_ofNat]
  let rhs : K := Certificate.a₄ qK QK hK HK T * U ^ 4 + Certificate.a₃ qK QK hK HK T * U ^ 3 +
    Certificate.a₂ qK QK hK HK T * U ^ 2 + Certificate.a₁ qK QK hK HK T * U +
    Certificate.a₀ qK QK hK HK T
  obtain ⟨W, hWsq⟩ := IsAlgClosed.exists_pow_nat_eq rhs (by decide : 0 < 2)
  let Z : K := W / U
  have hUZ : (U * Z) ^ 2 = rhs := by rw [show U * Z = W from mul_div_cancel₀ W hU_ne, hWsq]
  have hmatched : IsMatched (Certificate.tr qK) hK (Certificate.tr QK) HK x y X Y Z :=
    (isMatched_param_iff h2K hqK hqK1 hQK hQK1 hhK hHK hT_ne hU_ne).mpr hUZ
  have ha₄_ne : a₄₁ ≠ 0 := by
    intro h0
    have hK0 : Certificate.a₄ qK QK hK HK T = 0 := by rw [ha₄_map, h0, map_zero]
    rw [Certificate.a₄, Certificate.α_eq hQK hQK1, Certificate.A] at hK0
    rcases mul_eq_zero.mp hK0 with hα | hA
    · exact div_ne_zero (by norm_num) (sub_ne_zero.mpr hQK1) (eq_zero_of_pow_eq_zero hα)
    · exact hx_trans (IsAlgebraic.of_pow (by decide : 0 < 2)
        (by rw [sub_eq_zero.mp hA]; exact isAlgebraic_natCast 4))
  have h2Z : 2 * Z ≠ 0 := by
    intro h0
    have hZ0 : Z = 0 := (mul_eq_zero.mp h0).resolve_left h2K
    rw [hZ0, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hUZ
    apply quartic_ne_zero_of_transcendental hU_trans ha₄_ne
    change ι₁ a₄₁ * U ^ 4 + ι₁ a₃₁ * U ^ 3 + ι₁ a₂₁ * U ^ 2 + ι₁ a₁₁ * U + ι₁ a₀₁ = 0
    rw [← ha₄_map, ← ha₃_map, ← ha₂_map, ← ha₁_map, ← ha₀_map]
    exact hUZ.symm
  have hxy_fac : 1 - hK * (2 * x - Certificate.tr qK * y) ≠ 0 := by
    rw [hxy_id, cert_map_b]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hhK)
      (quadratic_ne_zero_of_transcendental hT_trans (Certificate.b q h))) hT_ne
  have hyx_fac : 2 * y - Certificate.tr qK * x ≠ 0 := by
    rw [hyx_id, cert_map_b]
    have hq2b : T ^ 2 + qK ^ 2 * ι₀ (Certificate.b q h) ≠ 0 := by
      have h0 := quadratic_ne_zero_of_transcendental hT_trans (q ^ 2 * Certificate.b q h)
      change T ^ 2 + ι₀ (q ^ 2 * Certificate.b q h) ≠ 0 at h0
      simpa only [qK, map_mul, map_pow] using h0
    exact div_ne_zero (neg_ne_zero.mpr hq2b) (mul_ne_zero hqK hT_ne)
  have hXY_fac : 2 * X - Certificate.tr QK * Y ≠ 0 := by
    rw [hXY_id, hB_eq]
    exact div_ne_zero
      (quadratic_ne_zero_of_transcendental hU_trans (Certificate.B q₁ Q₁ h₁ H₁ T₁)) hU_ne
  have hYX_fac : 2 * Y - Certificate.tr QK * X ≠ 0 := by
    rw [hYX_id, hB_eq]
    have hQ2B : U ^ 2 + QK ^ 2 * ι₁ (Certificate.B q₁ Q₁ h₁ H₁ T₁) ≠ 0 := by
      have h0 :=
        quadratic_ne_zero_of_transcendental hU_trans (Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁)
      change U ^ 2 + ι₁ (Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁) ≠ 0 at h0
      simpa only [QK, Q₁, hι₀_eq, map_mul, map_pow] using h0
    exact div_ne_zero (neg_ne_zero.mpr hQ2B) (mul_ne_zero hQK hU_ne)
  have htr_q : ι₀ (Certificate.tr q) = Certificate.tr qK := by simp [Certificate.tr, qK]
  have htr_Q : ι₀ (Certificate.tr Q) = Certificate.tr QK := by simp [Certificate.tr, QK]
  refine ⟨⟨x, y, X, Y, Z, ?_, ?_, ?_, ?_⟩⟩
  · rw [htr_q, htr_Q]
    exact ⟨hmatched.first, hmatched.second, hmatched.third⟩
  · intro i
    fin_cases i
    · exact hx_trans
    · exact hy_trans
    · exact fun ha => hX_trans₁ (ha.extendScalars φ₁.injective)
    · exact fun ha => hY_trans₁ (ha.extendScalars φ₁.injective)
  · convert hTU_indep using 1
    funext i
    fin_cases i
    · change x - ι₀ (Certificate.x₀ q h) - ι₀ q * (y - ι₀ (Certificate.y₀ q h)) = T
      rw [← cert_map_x₀, ← cert_map_y₀]; exact hrecT
    · exact hrecU
  · rw [htr_q, htr_Q]
    exact matchingJacobian_rank_three h2Z hhK hHK hyx_fac hxy_fac hXY_fac hYX_fac

end GenericConic

/-! ### 4. Free-constituent density and the concrete rigid matched pin -/

section ConcretePin

attribute [local instance] ratFuncRatFuncTower conicFieldTower₀₁

private abbrev PinBaseField := AlgebraicClosure ℚ
private abbrev PinKnotField :=
  DoubleTwist.SpecializationField (DoubleTwist.SpecializationField PinBaseField)

private local instance pinBaseRatFuncTower₁ :
    IsScalarTower PinBaseField PinKnotField (RatFunc PinKnotField) := by
  refine ⟨fun a b c => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  change RatFunc.mk (Polynomial.C (algebraMap PinBaseField PinKnotField a * b)) 1 =
    RatFunc.mk (Polynomial.C (algebraMap PinBaseField PinKnotField a)) 1 *
      RatFunc.mk (Polynomial.C b) 1
  rw [Polynomial.C_mul, RatFunc.mk_one, RatFunc.mk_one, RatFunc.mk_one, map_mul]

private local instance pinBaseRatFuncTower₂ :
    IsScalarTower PinBaseField PinKnotField (RatFunc (RatFunc PinKnotField)) :=
  ⟨fun a b c => c.induction_on' fun p q _ => by
    rw [← RatFunc.mk_smul, ← RatFunc.mk_smul, ← RatFunc.mk_smul, smul_assoc]⟩

private local instance pinBaseTower :
    IsScalarTower PinBaseField PinKnotField
      (AlgebraicClosure (RatFunc (RatFunc PinKnotField))) := by
  refine ⟨fun a b c => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [IsScalarTower.algebraMap_apply PinKnotField (RatFunc (RatFunc PinKnotField))
        (AlgebraicClosure (RatFunc (RatFunc PinKnotField))),
      IsScalarTower.algebraMap_apply PinBaseField (RatFunc (RatFunc PinKnotField))
        (AlgebraicClosure (RatFunc (RatFunc PinKnotField))),
      IsScalarTower.algebraMap_apply PinKnotField (RatFunc (RatFunc PinKnotField))
        (AlgebraicClosure (RatFunc (RatFunc PinKnotField))),
      map_mul,
      ← IsScalarTower.algebraMap_apply PinBaseField PinKnotField (RatFunc (RatFunc PinKnotField)),
      map_mul]

private theorem free_constituentDense_of_transcendental {F K : Type} [Field F] [Field K]
    [IsAlgClosed K] [Algebra F K] {B : BarGroups} (ρ : ∀ i, B.H i →* SL₂ K)
    {x y X Y Z c h C H' : K} (m : PolygonMatched B (fun i g => tr (ρ i g)) ![x, y, X, Y])
    (e : MatchingEquations c h C H' x y X Y Z)
    (hc : tr (ρ 0 (B.selfA 0 * B.selfB 0)) = c)
    (hC : tr (ρ 1 (B.selfA 1 * B.selfB 1)) = C)
    (hZ : Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - X * x)
    (ht : ∀ i : Fin 4, Transcendental F (![x, y, X, Y] i)) (h2 : (2 : K) ≠ 0) :
    ∀ i : Fin 3, ConstituentDense ((ρ i).comp (B.incl i 0)) := by
  have ht2 (i : Fin 4) : Transcendental F (![x, y, X, Y] i ^ 2) :=
    fun ha => ht i (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hn2 (i : Fin 4) : ![x, y, X, Y] i ≠ 2 :=
    fun he => ht i (he ▸ isAlgebraic_natCast 2)
  have hcomm_ne : ∀ {u v : SL₂ K} {a b m₀ k₀ t₀ : K}, tr u = a → tr v = b → tr (u * v) = m₀ →
      t₀ - 2 = k₀ * (a ^ 2 + b ^ 2 + m₀ ^ 2 - m₀ * a * b - 4) → t₀ ≠ 2 →
      tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
    intro u v a b m₀ k₀ t₀ ha hb hm he ht0 hr
    rw [SL2.trace_commutator, ha, hb, hm] at hr
    apply ht0
    linear_combination he + k₀ * hr
  have freeD : ∀ i : Fin 3, Transcendental F (tr (ρ i (B.selfA i)) ^ 2) →
      tr (ρ i (B.selfB i)) ≠ 0 →
      tr (ρ i (B.selfA i) * ρ i (B.selfB i) * (ρ i (B.selfA i))⁻¹ * (ρ i (B.selfB i))⁻¹) ≠ 2 →
      ConstituentDense ((ρ i).comp (B.incl i 0)) := by
    intro i hu hv hcm
    obtain ⟨a, ha⟩ := (B.self_mem i).1
    obtain ⟨b, hb⟩ := (B.self_mem i).2
    apply ConstituentDense.of_pair (F := F) _ a b
    · simpa only [MonoidHom.comp_apply, ha, hb] using not_isReduciblePair_of_trace_commutator hcm
    · simpa only [MonoidHom.comp_apply, ha] using hu
    · simpa only [MonoidHom.comp_apply, hb] using hv
  simp only [map_mul] at hc hC hZ
  intro i
  fin_cases i
  · exact freeD 0 (m.p0.1 ▸ ht2 0) (m.p1.1 ▸ (ht 1).ne_zero)
      (hcomm_ne m.p0.1 m.p1.1 hc e.first (hn2 0))
  · exact freeD 1 (m.p2.1 ▸ ht2 2) (m.p3.1 ▸ (ht 3).ne_zero)
      (hcomm_ne m.p2.1 m.p3.1 hC e.second (hn2 1))
  · exact freeD 2 (m.p2.2 ▸ ht2 2) (m.p0.2.1 ▸ (ht 0).ne_zero)
      ((matchedFree_commutator m.p2.2 m.p0.2.1 hZ e.fricke h2) ▸ hn2 3)

private theorem external_trace_of_matching {K : Type*} [Field K] {a b l : SL₂ K}
    {x y c h t : K} (ha : tr a = x) (hb : tr b = y) (hc : tr (a * b) = c)
    (hcomm : Commute l (a * b)) (hreg : c ^ 2 ≠ 4)
    (hh : h * (c ^ 2 - 4) = tr l ^ 2 - 4)
    (heq : t - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)) :
    tr (a * l * a⁻¹ * l⁻¹) = t := by
  have hex := PeripheralTrace.external_trace_of_isUnit a b l hcomm
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc.symm ▸ hreg)))
  rw [ha, hb, hc, ← hh] at hex
  have hsub : (c ^ 2 - 4) * (tr (a * l * a⁻¹ * l⁻¹) - t) = 0 := by
    linear_combination hex - (c ^ 2 - 4) * heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hreg))

/-- Helper bundling the two generic prime knot characters over `K₀` with degree-36 `j`-invariant
and regular nonzero meridian traces. -/
private theorem exists_two_prime_knot_data :
    let k₀ := AlgebraicClosure ℚ
    let K₀ := DoubleTwist.SpecializationField (DoubleTwist.SpecializationField k₀)
    ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      ∃ (rep₁ : DoubleTwist.PeripheralRepresentation K₀ (-(2 * p₁ : ℕ)) 1)
        (rep₂ : DoubleTwist.PeripheralRepresentation K₀ (-(2 * p₂ : ℕ)) 1)
        (q Q : K₀),
        Transcendental k₀ (tr (DoubleTwist.w rep₁.u rep₁.v)) ∧
        Transcendental k₀ (tr (DoubleTwist.w rep₂.u rep₂.v)) ∧
        q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = rep₁.point.1 ∧
        Q ≠ 0 ∧ Q ^ 2 ≠ 1 ∧ Q + Q⁻¹ = rep₂.point.1 ∧
        rep₁.point.1 ≠ 0 ∧ rep₂.point.1 ≠ 0 ∧
        rep₁.point.1 ^ 2 ≠ 4 ∧ rep₂.point.1 ^ 2 ≠ 4 ∧
        max (External.jInvariant q Q rep₁.h rep₂.h).num.natDegree
          (External.jInvariant q Q rep₁.h rep₂.h).denom.natDegree = 36 := by
  let k₀ := AlgebraicClosure ℚ
  obtain ⟨R₀, hR₀, hopen⟩ := Descent.exists_open_j_degree_descended
  let Rk : MvPolynomial (Fin 4) k₀ := R₀.map (algebraMap ℤ k₀)
  have hRk : Rk ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hR₀
  have hX0 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k₀) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1 : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) k₀) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX04 : (MvPolynomial.X (0 : Fin 4) ^ 2 - 4 : MvPolynomial (Fin 4) k₀) ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (0 : Fin 4 → k₀)) h
    simp [map_ofNat] at he
  have hX14 : (MvPolynomial.X (1 : Fin 4) ^ 2 - 4 : MvPolynomial (Fin 4) k₀) ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (0 : Fin 4 → k₀)) h
    simp [map_ofNat] at he
  let P : MvPolynomial (Fin 4) k₀ :=
    Rk * MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 - 4) *
      (MvPolynomial.X 1 ^ 2 - 4)
  have hP : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hRk hX0) hX1) hX04) hX14
  let twist : ℕ → ℤ := fun p => -(2 * p : ℕ)
  have htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p) := fun p =>
    Or.inr (by simp [twist])
  obtain ⟨p₁, p₂, hp₁_prime, hp₂_prime, _, hp₁5, hp12, rep₁, rep₂, hW₁₀, hW₂₀, hPne⟩ :=
    DoubleTwist.exists_two_prime_genericRepresentations (k := k₀) 5 twist (fun _ => 1)
      htwist (fun _ _ _ => one_ne_zero) P hP
  let K₀ := DoubleTwist.SpecializationField (DoubleTwist.SpecializationField k₀)
  have : CharZero K₀ :=
    charZero_of_injective_algebraMap (algebraMap k₀ K₀).injective
  let c₀ : K₀ := rep₁.point.1; let C₀ : K₀ := rep₂.point.1
  let h₀ : K₀ := rep₁.h; let H₀ : K₀ := rep₂.h
  simp only [P, map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hPne
  have hRk_ne : MvPolynomial.aeval ![c₀, C₀, h₀, H₀] Rk ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPne)))
  have hc₀_ne : c₀ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPne)))
  have hC₀_ne : C₀ ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPne))
  have hc₀4 : c₀ ^ 2 ≠ 4 :=
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hPne))
  have hC₀4 : C₀ ^ 2 ≠ 4 := sub_ne_zero.mp (right_ne_zero_of_mul hPne)
  obtain ⟨q, hq, hq1, hqc⟩ := DoubleTwist.exists_eigenvalue_of_trace hc₀4
  obtain ⟨Q, hQ, hQ1, hQC⟩ := DoubleTwist.exists_eigenvalue_of_trace hC₀4
  have hR₀_ne : @MvPolynomial.aeval ℤ K₀ (Fin 4) _ _ (Ring.toIntAlgebra K₀)
      ![c₀, C₀, h₀, H₀] R₀ ≠ 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hRk_ne
    have hhom : (algebraMap k₀ K₀).comp (algebraMap ℤ k₀) = Int.castRingHom K₀ :=
      Subsingleton.elim _ _
    rw [hhom] at hRk_ne
    exact hRk_ne
  have hdeg36 : max (External.jInvariant q Q h₀ H₀).num.natDegree
      (External.jInvariant q Q h₀ H₀).denom.natDegree = 36 :=
    (hopen K₀ (by norm_num) c₀ C₀ h₀ H₀ q Q hq hQ hqc hQC hR₀_ne).2.2
  exact ⟨p₁, p₂, hp₁_prime, hp₂_prime, hp₁5, hp12, rep₁, rep₂, q, Q,
    hW₁₀, hW₂₀, hq, hq1, hqc, hQ, hQ1, hQC, hc₀_ne, hC₀_ne, hc₀4, hC₀4, hdeg36⟩

/-- Build a concrete `MatchedPinData` and prove `pin.Rigid` from the two satellite knot
representations and a generic conic point over `K`. -/
private theorem exists_rigid_pin_of_satellites {K₀ K : Type} [Field K₀] [IsAlgClosed K₀]
    [CharZero K₀] [Field K] [IsAlgClosed K] [CharZero K] [Algebra K₀ K]
    {p₁ p₂ : ℕ} (hp₁ : Odd p₁) (hp₂ : Odd p₂) (hp₁5 : 5 ≤ p₁) (hp12 : p₁ < p₂)
    {q Q h₀ H₀ : K₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hc_ne : algebraMap K₀ K (Certificate.tr q) ≠ 0)
    (hC_ne : algebraMap K₀ K (Certificate.tr Q) ≠ 0)
    (hc4 : algebraMap K₀ K (Certificate.tr q) ^ 2 ≠ 4)
    (hC4 : algebraMap K₀ K (Certificate.tr Q) ^ 2 ≠ 4)
    (hh_ne : algebraMap K₀ K h₀ ≠ 0) (hH_ne : algebraMap K₀ K H₀ ≠ 0)
    (hdeg36 : max (External.jInvariant q Q h₀ H₀).num.natDegree
      (External.jInvariant q Q h₀ H₀).denom.natDegree = 36)
    (pt : GenericConicPoint K₀ K q Q h₀ H₀)
    (σ₁ : SatelliteKnotGroup p₁ →* SL₂ K) (σ₂ : SatelliteKnotGroup p₂ →* SL₂ K)
    (hσ₁_mer : tr (σ₁ (satelliteMeridian p₁)) = algebraMap K₀ K (Certificate.tr q))
    (hσ₂_mer : tr (σ₂ (satelliteMeridian p₂)) = algebraMap K₀ K (Certificate.tr Q))
    (hσ₁_h : algebraMap K₀ K h₀ * (algebraMap K₀ K (Certificate.tr q) ^ 2 - 4) =
      tr (σ₁ (satelliteLongitude p₁)) ^ 2 - 4)
    (hσ₂_h : algebraMap K₀ K H₀ * (algebraMap K₀ K (Certificate.tr Q) ^ 2 - 4) =
      tr (σ₂ (satelliteLongitude p₂)) ^ 2 - 4)
    (hσ₁_gl : tr (σ₁ (satelliteGluingMeridian p₁)) ^ 2 ≠ 4)
    (hσ₂_gl : tr (σ₂ (satelliteGluingMeridian p₂)) ^ 2 ≠ 4)
    (hσ₁_Ld : ConstituentDense (σ₁.comp (satelliteLinkHom p₁)))
    (hσ₂_Ld : ConstituentDense (σ₂.comp (satelliteLinkHom p₂)))
    (hσ₁_Td : ConstituentDense (σ₁.comp (satelliteCompanionHom p₁)))
    (hσ₂_Td : ConstituentDense (σ₂.comp (satelliteCompanionHom p₂)))
    (hσ₁_link : tr (σ₁ (satelliteLinkHom p₁
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2)
    (hσ₂_link : tr (σ₂ (satelliteLinkHom p₂
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2)
    (hσ₁_comp : tr (σ₁ (satelliteCompanionHom p₁
      (companionAxis p₁ * companionB p₁ * (companionAxis p₁)⁻¹ * (companionB p₁)⁻¹))) ≠ 2)
    (hσ₂_comp : tr (σ₂ (satelliteCompanionHom p₂
      (companionAxis p₂ * companionB p₂ * (companionAxis p₂)⁻¹ * (companionB p₂)⁻¹))) ≠ 2) :
    ∃ pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂), pin.Rigid := by
  have h2K : (2 : K) ≠ 0 := by norm_num
  let c := algebraMap K₀ K (Certificate.tr q)
  let C := algebraMap K₀ K (Certificate.tr Q)
  let h := algebraMap K₀ K h₀
  let H' := algebraMap K₀ K H₀
  have hx_tr : Transcendental K₀ pt.x := pt.trans 0
  have hX_tr : Transcendental K₀ pt.X := pt.trans 2
  have hx4 : pt.x ^ 2 ≠ 4 := fun e =>
    hx_tr (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4))
  have hX4 : pt.X ^ 2 ≠ 4 := fun e =>
    hX_tr (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4))
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := exists_pair_of_traces (x := pt.x) (y := pt.y) (c := c) hx4
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := exists_pair_of_traces (x := pt.X) (y := pt.Y) (c := C) hX4
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁₂⟩ :=
    exists_pair_of_traces (x := pt.X) (y := pt.x) (c := (pt.Z + pt.X * pt.x) / 2) hX4
  let f₀ : FreeGroup (Fin 2) →* SL₂ K := FreeGroup.lift ![a₀, b₀]
  let f₁ : FreeGroup (Fin 2) →* SL₂ K := FreeGroup.lift ![a₁, b₁]
  let ρ₂ : FreeGroup (Fin 2) →* SL₂ K := FreeGroup.lift ![g₁, g₂]
  obtain ⟨ρ₀, Cmat₀, hρ₀_knot, hρ₀_free⟩ :=
    SatelliteRealization.exists_knotBar_rep (satelliteMeridian p₁) σ₁ f₀
      (by rw [hσ₁_mer]; simp [f₀, hab₀, c]) (by rw [hσ₁_mer]; exact hc4)
  obtain ⟨ρ₁, Cmat₁, hρ₁_knot, hρ₁_free⟩ :=
    SatelliteRealization.exists_knotBar_rep (satelliteMeridian p₂) σ₂ f₁
      (by rw [hσ₂_mer]; simp [f₁, hab₁, C]) (by rw [hσ₂_mer]; exact hC4)
  let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
  let ρ : ∀ i, B.H i →* SL₂ K
    | ⟨0, _⟩ => ρ₀
    | ⟨1, _⟩ => ρ₁
    | ⟨_ + 2, _⟩ => ρ₂
  have htr_0a : tr (ρ 0 (B.selfA 0)) = pt.x := by
    change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)))) = pt.x
    rw [hρ₀_free, SatelliteRealization.trace_changeBasis]; simp [f₀, ha₀]
  have htr_0b : tr (ρ 0 (B.selfB 0)) = pt.y := by
    change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)))) = pt.y
    rw [hρ₀_free, SatelliteRealization.trace_changeBasis]; simp [f₀, hb₀]
  have htr_0ab : tr (ρ 0 (B.selfA 0 * B.selfB 0)) = c := by
    change tr (ρ₀ (satelliteSelfA p₁ * satelliteSelfB p₁)) = c
    rw [satelliteSelf_mul_eq_meridian, satelliteKnotIncl]
    change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteMeridian p₁)))) = c
    rw [hρ₀_knot, hσ₁_mer]
  have htr_1a : tr (ρ 1 (B.selfA 1)) = pt.X := by
    change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)))) = pt.X
    rw [hρ₁_free, SatelliteRealization.trace_changeBasis]; simp [f₁, ha₁]
  have htr_1b : tr (ρ 1 (B.selfB 1)) = pt.Y := by
    change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)))) = pt.Y
    rw [hρ₁_free, SatelliteRealization.trace_changeBasis]; simp [f₁, hb₁]
  have htr_1ab : tr (ρ 1 (B.selfA 1 * B.selfB 1)) = C := by
    change tr (ρ₁ (satelliteSelfA p₂ * satelliteSelfB p₂)) = C
    rw [satelliteSelf_mul_eq_meridian, satelliteKnotIncl]
    change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteMeridian p₂)))) = C
    rw [hρ₁_knot, hσ₂_mer]
  have htr_2a : tr (ρ 2 (B.selfA 2)) = pt.X := by
    change tr (ρ₂ (FreeGroup.of 0)) = pt.X
    simpa [ρ₂] using hg₁
  have htr_2b : tr (ρ 2 (B.selfB 2)) = pt.x := by
    change tr (ρ₂ (FreeGroup.of 1)) = pt.x
    simpa [ρ₂] using hg₂
  have hZ_def : pt.Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - pt.X * pt.x := by
    have hmul : ρ 2 (B.selfA 2 * B.selfB 2) = g₁ * g₂ := by
      rw [map_mul]
      change ρ₂ (FreeGroup.of 0) * ρ₂ (FreeGroup.of 1) = g₁ * g₂
      simp [ρ₂]
    rw [hmul, hg₁₂]
    field_simp [h2K]
    ring
  have hh_def : h * (c ^ 2 - 4) = tr (ρ 0 (B.long 0)) ^ 2 - 4 := by
    change h * (c ^ 2 - 4) =
      tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLongitude p₁)))) ^ 2 - 4
    rw [hρ₀_knot]; exact hσ₁_h
  have hH_def : H' * (C ^ 2 - 4) = tr (ρ 1 (B.long 1)) ^ 2 - 4 := by
    change H' * (C ^ 2 - 4) =
      tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLongitude p₂)))) ^ 2 - 4
    rw [hρ₁_knot]; exact hσ₂_h
  have htr_0ext : tr (ρ 0 (B.ext 0)) = pt.x := by
    change tr (ρ 0 (B.selfA 0 * B.long 0 * (B.selfA 0)⁻¹ * (B.long 0)⁻¹)) = pt.x
    simp only [map_mul, map_inv]
    exact external_trace_of_matching htr_0a htr_0b (by simpa [map_mul] using htr_0ab)
      (by simpa [map_mul] using (B.long_comm 0).map (ρ 0)) hc4 hh_def pt.eqs.first
  have htr_1ext : tr (ρ 1 (B.ext 1)) = pt.y := by
    change tr (ρ 1 (B.selfA 1 * B.long 1 * (B.selfA 1)⁻¹ * (B.long 1)⁻¹)) = pt.y
    simp only [map_mul, map_inv]
    exact external_trace_of_matching htr_1a htr_1b (by simpa [map_mul] using htr_1ab)
      (by simpa [map_mul] using (B.long_comm 1).map (ρ 1)) hC4 hH_def pt.eqs.second
  have htr_2ext : tr (ρ 2 (B.ext 2)) = pt.Y := by
    change tr (ρ 2 (B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)) = pt.Y
    simp only [map_mul, map_inv]
    exact matchedFree_commutator htr_2a htr_2b (by simpa [map_mul] using hZ_def) pt.eqs.fricke h2K
  have hpoly : PolygonMatched B (fun i g => (ρ i g).val.trace) ![pt.x, pt.y, pt.X, pt.Y] :=
    ⟨⟨htr_0a, htr_2b, htr_0ext⟩, ⟨htr_0b, htr_1ext⟩, ⟨htr_1a, htr_2a⟩, ⟨htr_1b, htr_2ext⟩⟩
  have hreg_gl : ∀ i : Fin 2, (ρ i.castSucc (B.gluingMeridian i)).val.trace ^ 2 ≠ 4 := by
    intro i; fin_cases i
    · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteGluingMeridian p₁)))) ^ 2 ≠ 4
      rw [hρ₀_knot]; exact hσ₁_gl
    · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteGluingMeridian p₂)))) ^ 2 ≠ 4
      rw [hρ₁_knot]; exact hσ₂_gl
  have hfree_dense : ∀ i : Fin 3, ConstituentDense ((ρ i).comp (B.incl i 0)) :=
    free_constituentDense_of_transcendental (F := K₀) ρ hpoly pt.eqs htr_0ab htr_1ab hZ_def
      pt.trans h2K
  have hdense : ∀ (i j : Fin 3), (i ≠ 2 ∨ j = 0) → ConstituentDense ((ρ i).comp (B.incl i j)) := by
    intro i j hij
    fin_cases j
    · exact hfree_dense i
    · fin_cases i
      · change ConstituentDense ((ρ 0).comp (B.incl 0 1))
        have hcomp : (ρ 0).comp (B.incl 0 1) = σ₁.comp (satelliteLinkHom p₁) := by
          apply MonoidHom.ext; intro g; exact hρ₀_knot (satelliteLinkHom p₁ g)
        rw [hcomp]; exact hσ₁_Ld
      · change ConstituentDense ((ρ 1).comp (B.incl 1 1))
        have hcomp : (ρ 1).comp (B.incl 1 1) = σ₂.comp (satelliteLinkHom p₂) := by
          apply MonoidHom.ext; intro g; exact hρ₁_knot (satelliteLinkHom p₂ g)
        rw [hcomp]; exact hσ₂_Ld
      · exact (hij.elim (fun h => h rfl) (by decide)).elim
    · fin_cases i
      · change ConstituentDense ((ρ 0).comp (B.incl 0 2))
        have hcomp : (ρ 0).comp (B.incl 0 2) = σ₁.comp (satelliteCompanionHom p₁) := by
          apply MonoidHom.ext; intro g; exact hρ₀_knot (satelliteCompanionHom p₁ g)
        rw [hcomp]; exact hσ₁_Td
      · change ConstituentDense ((ρ 1).comp (B.incl 1 2))
        have hcomp : (ρ 1).comp (B.incl 1 2) = σ₂.comp (satelliteCompanionHom p₂) := by
          apply MonoidHom.ext; intro g; exact hρ₁_knot (satelliteCompanionHom p₂ g)
        rw [hcomp]; exact hσ₂_Td
      · exact (hij.elim (fun h => h rfl) (by decide)).elim
  let pin : MatchedPinData K B :=
    { ρ := ρ, c := c, h := h, C := C, H' := H', x := pt.x, y := pt.y, X := pt.X, Y := pt.Y,
      Z := pt.Z, eqs := pt.eqs, matched := hpoly, tr_c := htr_0ab, tr_C := htr_1ab,
      h_def := hh_def, H'_def := hH_def, Z_def := hZ_def,
      generic := ⟨hc4, hh_ne, hC4, hH_ne⟩, regular_gluing := hreg_gl,
      dense_constituent := hdense, jacobian := pt.jac }
  refine ⟨pin, ?_⟩
  refine MatchedPoint.rigid_of_marked_satellites (k₀ := K₀) pin
    (MatchedPoint.satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂) (p := ![p₁, p₂])
    (MatchedPoint.satelliteKnotBarSatellite p₁ p₂ hp₁ hp₂)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> dsimp <;> omega)
    (MatchedPoint.satelliteBarGroups_handle_generators p₁ p₂ hp₁ hp₂)
    (MatchedPoint.satelliteBarGroups_handle_external p₁ p₂ hp₁ hp₂)
    hq hQ hdeg36 ⟨rfl, rfl, rfl, rfl⟩ pt.indep
    ⟨(pt.trans 0).ne_zero, (pt.trans 1).ne_zero, (pt.trans 2).ne_zero, (pt.trans 3).ne_zero,
      hc_ne, hC_ne⟩ ?_ ?_
  · intro i; fin_cases i
    · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLinkHom p₁ _)))) ≠ 2
      rw [hρ₀_knot]; exact hσ₁_link
    · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLinkHom p₂ _)))) ≠ 2
      rw [hρ₁_knot]; exact hσ₂_link
  · intro i; fin_cases i
    · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteCompanionHom p₁ _)))) ≠ 2
      rw [hρ₀_knot]; exact hσ₁_comp
    · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteCompanionHom p₂ _)))) ≠ 2
      rw [hρ₁_knot]; exact hσ₂_comp

/-- **Existence of a concrete rigid matched pin** (Proposition 3.2(1)–(2),
paper X lines 1117–1313; `PLAN.md` I.15, I.18–I.22). There exist distinct primes `5 ≤ p₁ < p₂`,
an algebraically closed characteristic-zero field `K`, and a `MatchedPinData` on the concrete
satellite bar groups `satelliteBarGroups p₁ p₂ hp₁ hp₂` satisfying `pin.Rigid`. -/
theorem exists_concrete_rigid_matchedPin :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧ pin.Rigid := by
  let k₀ := AlgebraicClosure ℚ
  let K₀ := DoubleTwist.SpecializationField (DoubleTwist.SpecializationField k₀)
  have : CharZero K₀ :=
    charZero_of_injective_algebraMap (algebraMap k₀ K₀).injective
  obtain ⟨p₁, p₂, hp₁_prime, hp₂_prime, hp₁5, hp12, rep₁, rep₂, q, Q,
    hW₁₀, hW₂₀, hq, hq1, hqc, hQ, hQ1, hQC, hc₀_ne, hC₀_ne, hc₀4, hC₀4, hdeg36⟩ :=
    exists_two_prime_knot_data
  have hp₁ : Odd p₁ := hp₁_prime.odd_of_ne_two (by omega)
  have hp₂ : Odd p₂ := hp₂_prime.odd_of_ne_two (by omega)
  let K := AlgebraicClosure (RatFunc (RatFunc K₀))
  let ι₀ : K₀ →+* K := algebraMap K₀ K
  have hι₀_inj : Function.Injective ι₀ := RingHom.injective ι₀
  have : CharZero K := charZero_of_injective_algebraMap hι₀_inj
  obtain ⟨pt⟩ := exists_generic_conic_point hq hq1 hQ hQ1 rep₁.nonzero rep₂.nonzero
  let rep₁K := rep₁.map ι₀; let rep₂K := rep₂.map ι₀
  have hW₁ : Transcendental k₀ (tr (DoubleTwist.w rep₁K.u rep₁K.v)) := by
    rw [DoubleTwist.PeripheralRepresentation.map_wordTrace]
    exact (transcendental_algebraMap_iff hι₀_inj).mpr hW₁₀
  have hW₂ : Transcendental k₀ (tr (DoubleTwist.w rep₂K.u rep₂K.v)) := by
    rw [DoubleTwist.PeripheralRepresentation.map_wordTrace]
    exact (transcendental_algebraMap_iff hι₀_inj).mpr hW₂₀
  obtain ⟨σ₁, hσ₁_mer, hσ₁_v, hσ₁_gl, hσ₁_h, hσ₁_Ld, hσ₁_Td, hσ₁_comp⟩ :=
    exists_presented_satellite_of_peripheral (F := k₀) hp₁ hp₁5 rep₁K hW₁
  obtain ⟨σ₂, hσ₂_mer, hσ₂_v, hσ₂_gl, hσ₂_h, hσ₂_Ld, hσ₂_Td, hσ₂_comp⟩ :=
    exists_presented_satellite_of_peripheral (F := k₀) hp₂ (by omega) rep₂K hW₂
  have hrep₁_tr : tr rep₁K.u = ι₀ (Certificate.tr q) := by
    have := congrArg Prod.fst (rep₁.map_point ι₀)
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₁K, Certificate.tr, hqc] using this
  have hrep₂_tr : tr rep₂K.u = ι₀ (Certificate.tr Q) := by
    have := congrArg Prod.fst (rep₂.map_point ι₀)
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₂K, Certificate.tr, hQC] using this
  have hrep₁_h : rep₁K.h = ι₀ rep₁.h := by
    have := congrArg Prod.snd (rep₁.map_point ι₀)
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₁K] using this
  have hrep₂_h : rep₂K.h = ι₀ rep₂.h := by
    have := congrArg Prod.snd (rep₂.map_point ι₀)
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₂K] using this
  have hc_tr : ι₀ (Certificate.tr q) = ι₀ rep₁.point.1 := congrArg ι₀ hqc
  have hC_tr : ι₀ (Certificate.tr Q) = ι₀ rep₂.point.1 := congrArg ι₀ hQC
  have hσ₁_link : tr (σ₁ (satelliteLinkHom p₁
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
    change tr (σ₁ (satelliteMeridian p₁) * σ₁ (satelliteLinkHom p₁ LinkGroup.v) *
      (σ₁ (satelliteMeridian p₁))⁻¹ * (σ₁ (satelliteLinkHom p₁ LinkGroup.v))⁻¹) ≠ 2
    rw [hσ₁_mer, hσ₁_v]; exact rep₁K.irreducible
  have hσ₂_link : tr (σ₂ (satelliteLinkHom p₂
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv]
    change tr (σ₂ (satelliteMeridian p₂) * σ₂ (satelliteLinkHom p₂ LinkGroup.v) *
      (σ₂ (satelliteMeridian p₂))⁻¹ * (σ₂ (satelliteLinkHom p₂ LinkGroup.v))⁻¹) ≠ 2
    rw [hσ₂_mer, hσ₂_v]; exact rep₂K.irreducible
  obtain ⟨pin, hrigid⟩ := exists_rigid_pin_of_satellites hp₁ hp₂ hp₁5 hp12 hq hQ
    (by change ι₀ (Certificate.tr q) ≠ 0; rw [hc_tr]; exact (map_ne_zero ι₀).mpr hc₀_ne)
    (by change ι₀ (Certificate.tr Q) ≠ 0; rw [hC_tr]; exact (map_ne_zero ι₀).mpr hC₀_ne)
    (by change ι₀ (Certificate.tr q) ^ 2 ≠ 4; rw [hc_tr]; intro e
        exact hc₀4 (ι₀.injective (by simpa [map_pow, map_ofNat] using e)))
    (by change ι₀ (Certificate.tr Q) ^ 2 ≠ 4; rw [hC_tr]; intro e
        exact hC₀4 (ι₀.injective (by simpa [map_pow, map_ofNat] using e)))
    ((map_ne_zero ι₀).mpr rep₁.nonzero) ((map_ne_zero ι₀).mpr rep₂.nonzero)
    hdeg36 pt σ₁ σ₂
    (by rw [hσ₁_mer]; exact hrep₁_tr) (by rw [hσ₂_mer]; exact hrep₂_tr)
    (by change ι₀ rep₁.h * (ι₀ (Certificate.tr q) ^ 2 - 4) = _;
        rw [← hrep₁_h, ← hrep₁_tr]; exact hσ₁_h)
    (by change ι₀ rep₂.h * (ι₀ (Certificate.tr Q) ^ 2 - 4) = _;
        rw [← hrep₂_h, ← hrep₂_tr]; exact hσ₂_h)
    (by rw [hσ₁_gl]; intro e
        exact hW₁ (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4)))
    (by rw [hσ₂_gl]; intro e
        exact hW₂ (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4)))
    hσ₁_Ld hσ₂_Ld hσ₁_Td hσ₂_Td hσ₁_link hσ₂_link hσ₁_comp hσ₂_comp
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    hp₁_prime, hp₂_prime, hp₁5, hp12, hrigid⟩

end ConcretePin

end ExoticS4.Characters
