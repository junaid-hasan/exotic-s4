module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Binomial square roots of unipotent elements

Given a ring in which two is a unit and a nilpotent element, construct its
unipotent square root, prove uniqueness, and compute it by finite Newton iteration.
These are the algebraic facts used in F 3441–3449; the filtered geometric
comparisons remain separate inputs.
-/

open Finset Polynomial

@[expose] public noncomputable section

namespace ExoticS4.NilpotentSquareRoot

/-! ### Section 1: Binomial half-integer coefficients and polynomial congruence -/

section HalfBinom

variable {R S : Type*} [Ring R] [Ring S]

/-- The canonical inverse of `2` in a ring `R` given `IsUnit (2 : R)`. -/
def invTwo (h2 : IsUnit (2 : R)) : R :=
  ↑h2.unit⁻¹

@[simp]
theorem two_mul_invTwo (h2 : IsUnit (2 : R)) : (2 : R) * invTwo h2 = 1 := by
  simp [invTwo]

@[simp]
theorem invTwo_mul_two (h2 : IsUnit (2 : R)) : invTwo h2 * (2 : R) = 1 := by
  simp [invTwo]

theorem invTwo_eq_of_mul_eq_one {h2 : IsUnit (2 : R)} {u : R} (hu : (2 : R) * u = 1) :
    invTwo h2 = u := by
  calc
    invTwo h2 = invTwo h2 * ((2 : R) * u) := by rw [hu, mul_one]
    _ = (invTwo h2 * 2) * u := by rw [mul_assoc]
    _ = u := by rw [invTwo_mul_two, one_mul]

theorem commute_two_left (r : R) : Commute (2 : R) r := by
  simpa using (Nat.commute_cast r 2).symm

theorem commute_invTwo_left (h2 : IsUnit (2 : R)) (r : R) : Commute (invTwo h2) r := by
  have h : Commute (h2.unit : R) r := by
    simpa [IsUnit.unit_spec] using commute_two_left r
  simpa [invTwo] using h.units_inv_left

theorem commute_invTwo_right (h2 : IsUnit (2 : R)) (r : R) : Commute r (invTwo h2) :=
  (commute_invTwo_left h2 r).symm

theorem isUnit_two_map (f : R →+* S) (h2 : IsUnit (2 : R)) : IsUnit (2 : S) := by
  have h := h2.map f
  rwa [map_ofNat] at h

theorem map_invTwo (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S)) :
    f (invTwo h2) = invTwo h2' := by
  symm
  apply invTwo_eq_of_mul_eq_one
  rw [← map_ofNat f 2, ← map_mul, two_mul_invTwo, map_one]

/-- The half-integer binomial coefficient `choose (1/2) n` in any ring `R` where `2` is a unit:
`c₀ = 1` and `c_{k+1} = (-1)^k * catalan k * (2⁻¹)^(2k + 1)`. -/
def halfBinom (h2 : IsUnit (2 : R)) : ℕ → R
  | 0 => 1
  | k + 1 => (-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1)

@[simp]
theorem halfBinom_zero (h2 : IsUnit (2 : R)) : halfBinom h2 0 = 1 := rfl

@[simp]
theorem halfBinom_one (h2 : IsUnit (2 : R)) : halfBinom h2 1 = invTwo h2 := by
  simp [halfBinom]

theorem halfBinom_succ (h2 : IsUnit (2 : R)) (k : ℕ) :
    halfBinom h2 (k + 1) = (-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1) := rfl

theorem commute_halfBinom_left (h2 : IsUnit (2 : R)) (n : ℕ) (r : R) :
    Commute (halfBinom h2 n) r := by
  cases n with
  | zero => exact Commute.one_left r
  | succ k =>
    rw [halfBinom_succ]
    refine Commute.mul_left ?_ ((commute_invTwo_left h2 r).pow_left _)
    exact Commute.mul_left (((Commute.one_left r).neg_left).pow_left _)
      (Nat.commute_cast r (catalan k)).symm

theorem commute_halfBinom_right (h2 : IsUnit (2 : R)) (n : ℕ) (r : R) :
    Commute r (halfBinom h2 n) :=
  (commute_halfBinom_left h2 n r).symm

theorem map_halfBinom (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S)) (n : ℕ) :
    f (halfBinom h2 n) = halfBinom h2' n := by
  cases n with
  | zero => simp
  | succ k =>
    simp [halfBinom_succ, map_invTwo f h2 h2']

/-- Clearing the power of `2` in `halfBinom h2 (k + 1)` recovers the signed Catalan integer. -/
theorem two_pow_mul_halfBinom_succ (h2 : IsUnit (2 : R)) (k : ℕ) :
    (2 : R) ^ (2 * k + 1) * halfBinom h2 (k + 1) = (-1 : R) ^ k * (catalan k : R) := by
  rw [halfBinom_succ]
  have hcomm : Commute ((2 : R) ^ (2 * k + 1)) ((-1 : R) ^ k * (catalan k : R)) :=
    (commute_two_left _).pow_left _
  calc
    (2 : R) ^ (2 * k + 1) * ((-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1))
        = ((-1 : R) ^ k * (catalan k : R)) * ((2 : R) ^ (2 * k + 1) * invTwo h2 ^ (2 * k + 1)) := by
          rw [← mul_assoc, hcomm.eq, mul_assoc]
    _ = ((-1 : R) ^ k * (catalan k : R)) * ((2 : R) * invTwo h2) ^ (2 * k + 1) := by
          rw [(commute_two_left (invTwo h2)).mul_pow]
    _ = (-1 : R) ^ k * (catalan k : R) := by
          rw [two_mul_invTwo, one_pow, mul_one]

/-- Exact Catalan convolution identity for `halfBinom`:
`∑_{k=0}^n c_k c_{n-k} = 1` for `n = 0, 1` and `0` for `n ≥ 2`. -/
theorem sum_halfBinom_mul_halfBinom (h2 : IsUnit (2 : R)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), halfBinom h2 k * halfBinom h2 (n - k) =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  match n with
  | 0 => simp
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [← two_mul]
  | m + 2 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, halfBinom_zero, one_mul, mul_one]
    have hfirst :
        halfBinom h2 (m + 2) + halfBinom h2 (m + 2) =
          (-1 : R) ^ (m + 1) * (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2) := by
      rw [← two_mul, halfBinom_succ]
      set A : R := (-1 : R) ^ (m + 1) * (catalan (m + 1) : R)
      have hcomm : Commute (2 : R) A := commute_two_left A
      have hexp : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      calc
        (2 : R) * (A * invTwo h2 ^ (2 * (m + 1) + 1))
            = (2 : R) * A * (invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by
              rw [hexp, pow_succ']; simp only [A, mul_assoc]
        _ = (A * 2) * (invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by rw [hcomm.eq]
        _ = A * ((2 : R) * invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by simp only [mul_assoc]
        _ = A * invTwo h2 ^ (2 * m + 2) := by rw [two_mul_invTwo, one_mul]
    have hmid :
        ∑ k ∈ Finset.range (m + 1),
            halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) =
          (-1 : R) ^ m * (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2) := by
      have hterm : ∀ k ∈ Finset.range (m + 1),
          halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) =
            (-1 : R) ^ m * ((catalan k : R) * (catalan (m - k) : R)) *
              invTwo h2 ^ (2 * m + 2) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 2 - (k + 1) = (m - k) + 1 := by omega
        rw [hsub, halfBinom_succ, halfBinom_succ]
        have h1 : Commute (invTwo h2 ^ (2 * k + 1))
            ((-1 : R) ^ (m - k) * (catalan (m - k) : R)) :=
          (commute_invTwo_left h2 _).pow_left _
        have h2c : Commute (catalan k : R) ((-1 : R) ^ (m - k)) :=
          (Nat.commute_cast ((-1 : R) ^ (m - k)) (catalan k)).symm
        have hexp1 : k + (m - k) = m := Nat.add_sub_of_le hkm
        have hexp2 : (2 * k + 1) + (2 * (m - k) + 1) = 2 * m + 2 := by omega
        calc
          ((-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1)) *
              ((-1 : R) ^ (m - k) * (catalan (m - k) : R) * invTwo h2 ^ (2 * (m - k) + 1))
              = ((-1 : R) ^ k * (catalan k : R)) *
                  (invTwo h2 ^ (2 * k + 1) * ((-1 : R) ^ (m - k) * (catalan (m - k) : R))) *
                  invTwo h2 ^ (2 * (m - k) + 1) := by
                simp only [mul_assoc]
          _ = ((-1 : R) ^ k * (catalan k : R)) *
                  (((-1 : R) ^ (m - k) * (catalan (m - k) : R)) * invTwo h2 ^ (2 * k + 1)) *
                  invTwo h2 ^ (2 * (m - k) + 1) := by
                rw [h1.eq]
          _ = ((-1 : R) ^ k * ((catalan k : R) * (-1 : R) ^ (m - k)) * (catalan (m - k) : R)) *
                  (invTwo h2 ^ (2 * k + 1) * invTwo h2 ^ (2 * (m - k) + 1)) := by
                simp only [mul_assoc]
          _ = ((-1 : R) ^ k * ((-1 : R) ^ (m - k) * (catalan k : R)) * (catalan (m - k) : R)) *
                  invTwo h2 ^ (2 * m + 2) := by
                rw [h2c.eq, ← pow_add, hexp2]
          _ = ((-1 : R) ^ k * (-1 : R) ^ (m - k)) *
                  ((catalan k : R) * (catalan (m - k) : R)) * invTwo h2 ^ (2 * m + 2) := by
                simp only [mul_assoc]
          _ = (-1 : R) ^ m * ((catalan k : R) * (catalan (m - k) : R)) *
                  invTwo h2 ^ (2 * m + 2) := by
                rw [← pow_add, hexp1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      have hcat : (catalan (m + 1) : R) =
          ∑ k ∈ Finset.range (m + 1), (catalan k : R) * (catalan (m - k) : R) := by
        rw [catalan_succ, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
          (fun k => (catalan k : R) * (catalan (m - k) : R))]
        simp [Nat.cast_mul]
      rw [← hcat]
    set C : R := (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2)
    calc
      (∑ k ∈ Finset.range (m + 1), halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) +
          halfBinom h2 (m + 2)) + halfBinom h2 (m + 2)
          = (∑ k ∈ Finset.range (m + 1), halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1))) +
              (halfBinom h2 (m + 2) + halfBinom h2 (m + 2)) := by rw [add_assoc]
      _ = (-1 : R) ^ m * C + (-1 : R) ^ (m + 1) * C := by
          rw [hmid, hfirst]; simp only [C, mul_assoc]
      _ = (-1 : R) ^ m * C + -((-1 : R) ^ m * C) := by
          rw [pow_succ', neg_one_mul, neg_mul]
      _ = 0 := add_neg_cancel _

/-- Antidiagonal form of `sum_halfBinom_mul_halfBinom`. -/
theorem sum_antidiagonal_halfBinom (h2 : IsUnit (2 : R)) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2 =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => halfBinom h2 i * halfBinom h2 j)]
  exact sum_halfBinom_mul_halfBinom h2 n

/-- The `N`-th truncated binomial square-root polynomial `∑_{k < N} choose (1/2) k * X^k`. -/
def sqrtPoly (h2 : IsUnit (2 : R)) (N : ℕ) : R[X] :=
  ∑ k ∈ Finset.range N, Polynomial.C (halfBinom h2 k) * Polynomial.X ^ k

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

theorem coeff_sqrtPoly (h2 : IsUnit (2 : R)) (N k : ℕ) :
    (sqrtPoly h2 N).coeff k = if k < N then halfBinom h2 k else 0 := by
  rw [sqrtPoly, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr (fun h => absurd h.symm hbk)
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b ≠ k := by
      have : b < N := Finset.mem_range.mp hb
      omega
    exact ite_eq_right_iff.mpr (fun h => absurd h.symm hbk)

theorem coeff_sqrtPoly_sq_lt (h2 : IsUnit (2 : R)) {N n : ℕ} (hn : n < N) :
    ((sqrtPoly h2 N) ^ 2).coeff n = if n = 0 then 1 else if n = 1 then 1 else 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hcongr : ∀ ij ∈ Finset.antidiagonal n,
      (sqrtPoly h2 N).coeff ij.1 * (sqrtPoly h2 N).coeff ij.2 =
        halfBinom h2 ij.1 * halfBinom h2 ij.2 := by
    intro ij hij
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have h1 : ij.1 < N := by omega
    have h2' : ij.2 < N := by omega
    rw [coeff_sqrtPoly, coeff_sqrtPoly,
      ite_eq_left_iff.mpr (fun h => absurd h1 h),
      ite_eq_left_iff.mpr (fun h => absurd h2' h)]
  rw [Finset.sum_congr rfl hcongr, sum_antidiagonal_halfBinom]

/-- Polynomial congruence: `(sqrtPoly h2 N) ^ 2 ≡ 1 + X (mod X ^ N)` in `R[X]`. -/
theorem sqrtPoly_sq_mod_X_pow (h2 : IsUnit (2 : R)) (N : ℕ) :
    Polynomial.X ^ N ∣ (sqrtPoly h2 N) ^ 2 - (1 + Polynomial.X) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_sqrtPoly_sq_lt h2 hd, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X]
  by_cases h0 : d = 0
  · subst h0; simp
  · by_cases h1 : d = 1
    · subst h1; simp
    · simp [h0, h1, Ne.symm h1]

end HalfBinom

/-! ### Section 2: Canonical nilpotent square root, inverse, uniqueness, and Newton iteration -/

section NilSqrt

variable {R S : Type*} [Ring R] [Ring S]

/-- Helper: a positive power of a nilpotent element is nilpotent. -/
theorem isNilpotent_pow_pos {x : R} (hx : IsNilpotent x) {k : ℕ} (hk : 0 < k) :
    IsNilpotent (x ^ k) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, ?_⟩
  rw [← pow_mul]
  exact pow_eq_zero_of_le (Nat.le_mul_of_pos_left N hk) hN

/-- Truncated binomial square-root evaluation `∑_{k < N} halfBinom h2 k * x^k`. -/
def nilSqrtTrunc (h2 : IsUnit (2 : R)) (x : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range N, halfBinom h2 k * x ^ k

theorem nilSqrtTrunc_eq_of_pow_eq_zero (h2 : IsUnit (2 : R)) {x : R} {N M : ℕ}
    (hxN : x ^ N = 0) (hNM : N ≤ M) :
    nilSqrtTrunc h2 x M = nilSqrtTrunc h2 x N := by
  unfold nilSqrtTrunc
  symm
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro k _ hkN
  have hle : N ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hkN)
  rw [pow_eq_zero_of_le hle hxN, mul_zero]

theorem nilSqrtTrunc_sq_eq (h2 : IsUnit (2 : R)) {x : R} {N : ℕ} (hxN : x ^ N = 0) :
    (nilSqrtTrunc h2 x N) ^ 2 = 1 + x := by
  cases N with
  | zero =>
    rw [pow_zero] at hxN
    have h0 : ∀ r : R, r = 0 := fun r => by rw [← one_mul r, hxN, zero_mul]
    rw [h0 ((nilSqrtTrunc h2 x 0) ^ 2), h0 (1 + x)]
  | succ N' =>
    cases N' with
    | zero =>
      rw [pow_one] at hxN
      simp [nilSqrtTrunc, hxN]
    | succ M =>
      set N := M + 2
      have hsq : (nilSqrtTrunc h2 x N) ^ 2 =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (halfBinom h2 k * halfBinom h2 l) * x ^ (k + l) := by
        rw [sq, nilSqrtTrunc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hc : Commute (x ^ k) (halfBinom h2 l) := commute_halfBinom_right h2 l (x ^ k)
        calc
          halfBinom h2 k * x ^ k * (halfBinom h2 l * x ^ l)
              = halfBinom h2 k * (x ^ k * halfBinom h2 l) * x ^ l := by simp only [mul_assoc]
          _ = halfBinom h2 k * (halfBinom h2 l * x ^ k) * x ^ l := by rw [hc.eq]
          _ = (halfBinom h2 k * halfBinom h2 l) * (x ^ k * x ^ l) := by simp only [mul_assoc]
          _ = (halfBinom h2 k * halfBinom h2 l) * x ^ (k + l) := by rw [← pow_add]
      rw [hsq, ← Finset.sum_product']
      have hfilter :
          ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hp'
        have hge : N ≤ p.1 + p.2 := by
          simp only [Finset.mem_filter, hp, true_and, not_lt] at hp'
          exact hp'
        rw [pow_eq_zero_of_le hge hxN, mul_zero]
      rw [hfilter]
      have hbi :
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) =
            ∑ n ∈ Finset.range N,
              (∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2) * x ^ n := by
        have hset :
            (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) =
              (Finset.range N).biUnion Finset.antidiagonal := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_biUnion, Finset.mem_antidiagonal]
          constructor
          · rintro ⟨⟨_, _⟩, hij⟩
            exact ⟨i + j, hij, rfl⟩
          · rintro ⟨n, hn, rfl⟩
            exact ⟨⟨by omega, by omega⟩, hn⟩
        rw [hset, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij => ?_
          rw [Finset.mem_antidiagonal.mp hij]
        · intro a _ b _ hab
          change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
          rw [Finset.disjoint_left]
          intro p hpa hpb
          exact hab ((Finset.mem_antidiagonal.mp hpa).symm.trans (Finset.mem_antidiagonal.mp hpb))
      rw [hbi]
      have hconv :
          ∑ n ∈ Finset.range N,
              (∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2) * x ^ n =
            ∑ n ∈ Finset.range N,
              (if n = 0 then (1 : R) else if n = 1 then 1 else 0) * x ^ n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sum_antidiagonal_halfBinom]
      rw [hconv]
      have hN : N = M + 2 := rfl
      rw [hN, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, pow_one]
      have hrest :
          ∑ k ∈ Finset.range M,
              (if k + 1 + 1 = 1 then (1 : R) else 0) * x ^ (k + 1 + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp
      rw [hrest, zero_add, add_comm]

/-- The canonical binomial square root of `1 + x` for a nilpotent element `x` in any ring `R`
where `2` is a unit. -/
def nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) : R :=
  nilSqrtTrunc h2 x (Classical.choose hx)

/-- `nilSqrt h2 hx` agrees with `nilSqrtTrunc h2 x N` for EVERY `N` such that `x ^ N = 0`. -/
theorem nilSqrt_eq_trunc (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ N = 0) :
    nilSqrt h2 hx = nilSqrtTrunc h2 x N := by
  unfold nilSqrt
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  have h1 := nilSqrtTrunc_eq_of_pow_eq_zero h2 hxM (le_max_left M N)
  have h2' := nilSqrtTrunc_eq_of_pow_eq_zero h2 hxN (le_max_right M N)
  exact h1.symm.trans h2'

@[simp]
theorem nilSqrt_zero (h2 : IsUnit (2 : R)) :
    nilSqrt h2 (IsNilpotent.zero : IsNilpotent (0 : R)) = 1 := by
  rw [nilSqrt_eq_trunc h2 IsNilpotent.zero (N := 1) (by simp)]
  simp [nilSqrtTrunc]

/-- The square of `nilSqrt h2 hx` equals `1 + x`. -/
theorem nilSqrt_sq (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (nilSqrt h2 hx) ^ 2 = 1 + x :=
  nilSqrtTrunc_sq_eq h2 (Classical.choose_spec hx)

theorem commute_nilSqrt_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilSqrt h2 hx) := by
  unfold nilSqrt nilSqrtTrunc
  refine Commute.sum_right _ _ _ fun k _ => ?_
  exact Commute.mul_right (commute_halfBinom_right h2 k y) (hxy.pow_right k)

theorem nilSqrt_commute_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute x y) : Commute (nilSqrt h2 hx) y :=
  (commute_nilSqrt_of_commute h2 hx hxy.symm).symm

theorem nilSqrt_commute_self (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    Commute (nilSqrt h2 hx) x :=
  nilSqrt_commute_of_commute h2 hx (Commute.refl x)

/-- `nilSqrt h2 hx - 1` factors as `x * s` for an explicit commuting element `s`. -/
theorem nilSqrt_sub_one_eq_mul (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ (N + 1) = 0) :
    nilSqrt h2 hx - 1 =
      x * ∑ k ∈ Finset.range N, halfBinom h2 (k + 1) * x ^ k := by
  rw [nilSqrt_eq_trunc h2 hx hxN, nilSqrtTrunc, Finset.sum_range_succ']
  simp only [pow_zero, halfBinom_zero, mul_one, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : Commute x (halfBinom h2 (k + 1)) := commute_halfBinom_right h2 (k + 1) x
  calc
    halfBinom h2 (k + 1) * x ^ (k + 1)
        = halfBinom h2 (k + 1) * (x * x ^ k) := by rw [pow_succ']
    _ = (halfBinom h2 (k + 1) * x) * x ^ k := by rw [mul_assoc]
    _ = (x * halfBinom h2 (k + 1)) * x ^ k := by rw [hc.eq]
    _ = x * (halfBinom h2 (k + 1) * x ^ k) := by rw [mul_assoc]

/-- If `x ^ N = 0`, then `(nilSqrt h2 hx - 1) ^ N = 0`. -/
theorem nilSqrt_sub_one_pow_eq_zero (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ N = 0) : (nilSqrt h2 hx - 1) ^ N = 0 := by
  cases N with
  | zero =>
    rw [pow_zero] at hxN ⊢
    exact hxN
  | succ N' =>
    rw [nilSqrt_sub_one_eq_mul h2 hx hxN]
    set s := ∑ k ∈ Finset.range N', halfBinom h2 (k + 1) * x ^ k
    have hc : Commute x s := by
      refine Commute.sum_right _ _ _ fun k _ => ?_
      exact Commute.mul_right (commute_halfBinom_right h2 (k + 1) x) ((Commute.refl x).pow_right k)
    rw [hc.mul_pow, hxN, zero_mul]

/-- `nilSqrt h2 hx - 1` is nilpotent. -/
theorem nilSqrt_sub_one_isNilpotent (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilSqrt h2 hx - 1) :=
  ⟨Classical.choose hx, nilSqrt_sub_one_pow_eq_zero h2 hx (Classical.choose_spec hx)⟩

/-- `nilSqrt h2 hx` is a unit in `R`. -/
theorem nilSqrt_isUnit (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilSqrt h2 hx) := by
  have h := (nilSqrt_sub_one_isNilpotent h2 hx).isUnit_one_add
  simpa using h

/-- `nilSqrt h2 hx` lies in the subring generated by `x` and `invTwo h2`. -/
theorem nilSqrt_mem_subring (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx ∈ Subring.closure ({x, invTwo h2} : Set R) := by
  unfold nilSqrt nilSqrtTrunc
  refine sum_mem fun k _ => mul_mem ?_ (pow_mem (Subring.subset_closure (by simp)) k)
  cases k with
  | zero => exact one_mem _
  | succ j =>
    rw [halfBinom_succ]
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) j) (natCast_mem _ _)) ?_
    exact pow_mem (Subring.subset_closure (by simp)) _

/-- `nilSqrt h2 hx - 1` lies in the subring generated by `x` and `invTwo h2`. -/
theorem nilSqrt_sub_one_mem_subring (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx - 1 ∈ Subring.closure ({x, invTwo h2} : Set R) :=
  sub_mem (nilSqrt_mem_subring h2 hx) (one_mem _)

/-- Explicit inverse of `1 + x` for nilpotent `x`, given by the alternating geometric series
`∑_{k < N} (-1)^k * x^k`. -/
def nilInvOneAdd {x : R} (hx : IsNilpotent x) : R :=
  ∑ k ∈ Finset.range (Classical.choose hx), (-1 : R) ^ k * x ^ k

theorem one_add_mul_nilInvOneAdd {x : R} (hx : IsNilpotent x) :
    (1 + x) * nilInvOneAdd hx = 1 := by
  unfold nilInvOneAdd
  set N := Classical.choose hx
  have hxN : x ^ N = 0 := Classical.choose_spec hx
  have hneg : (-x) ^ N = 0 := by rw [neg_pow, hxN, mul_zero]
  have hsum : ∑ k ∈ Finset.range N, (-1 : R) ^ k * x ^ k = ∑ k ∈ Finset.range N, (-x) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_pow]
  rw [hsum]
  have hg := mul_neg_geom_sum (-x) N
  have h1 : (1 - (-x)) * ∑ k ∈ Finset.range N, (-x) ^ k = 1 - (-x) ^ N := by
    simpa [sub_neg_eq_add] using hg
  simpa [sub_neg_eq_add, hneg] using h1

theorem nilInvOneAdd_mul_one_add {x : R} (hx : IsNilpotent x) :
    nilInvOneAdd hx * (1 + x) = 1 := by
  have hc : Commute (1 + x) (nilInvOneAdd hx) := by
    unfold nilInvOneAdd
    refine Commute.sum_right _ _ _ fun k _ => ?_
    have h1x : Commute (1 + x) x := Commute.add_left (Commute.one_left x) (Commute.refl x)
    exact Commute.mul_right (((Commute.one_right _).neg_right).pow_right k) (h1x.pow_right k)
  rw [← hc.eq, one_add_mul_nilInvOneAdd]

theorem commute_nilInvOneAdd_of_commute {x y : R} (hx : IsNilpotent x) (hxy : Commute y x) :
    Commute y (nilInvOneAdd hx) := by
  unfold nilInvOneAdd
  refine Commute.sum_right _ _ _ fun k _ => ?_
  exact Commute.mul_right (((Commute.one_right y).neg_right).pow_right k) (hxy.pow_right k)

/-- Explicit inverse square root `(1 + x)^(-1/2)` for nilpotent `x`, defined as
`nilSqrt h2 hx * (1 + x)⁻¹`. -/
def nilInvSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) : R :=
  nilSqrt h2 hx * nilInvOneAdd hx

theorem nilSqrt_mul_nilInvSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx * nilInvSqrt h2 hx = 1 := by
  unfold nilInvSqrt
  rw [← mul_assoc, ← sq, nilSqrt_sq, one_add_mul_nilInvOneAdd]

theorem nilInvSqrt_mul_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilInvSqrt h2 hx * nilSqrt h2 hx = 1 := by
  unfold nilInvSqrt
  have hc : Commute (nilInvOneAdd hx) (nilSqrt h2 hx) :=
    commute_nilSqrt_of_commute h2 hx (commute_nilInvOneAdd_of_commute hx (Commute.refl x)).symm
  rw [mul_assoc, hc.eq, ← mul_assoc, ← sq, nilSqrt_sq, one_add_mul_nilInvOneAdd]

theorem nilInvSqrt_sq_mul (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (nilInvSqrt h2 hx) ^ 2 * (1 + x) = 1 := by
  rw [← nilSqrt_sq h2 hx, sq, sq]
  calc
    nilInvSqrt h2 hx * nilInvSqrt h2 hx * (nilSqrt h2 hx * nilSqrt h2 hx)
        = nilInvSqrt h2 hx * (nilInvSqrt h2 hx * nilSqrt h2 hx) * nilSqrt h2 hx := by
          simp only [mul_assoc]
    _ = nilInvSqrt h2 hx * 1 * nilSqrt h2 hx := by rw [nilInvSqrt_mul_nilSqrt]
    _ = nilInvSqrt h2 hx * nilSqrt h2 hx := by rw [mul_one]
    _ = 1 := nilInvSqrt_mul_nilSqrt h2 hx

theorem mul_nilInvSqrt_sq (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (1 + x) * (nilInvSqrt h2 hx) ^ 2 = 1 := by
  rw [← nilSqrt_sq h2 hx, sq, sq]
  calc
    nilSqrt h2 hx * nilSqrt h2 hx * (nilInvSqrt h2 hx * nilInvSqrt h2 hx)
        = nilSqrt h2 hx * (nilSqrt h2 hx * nilInvSqrt h2 hx) * nilInvSqrt h2 hx := by
          simp only [mul_assoc]
    _ = nilSqrt h2 hx * 1 * nilInvSqrt h2 hx := by rw [nilSqrt_mul_nilInvSqrt]
    _ = nilSqrt h2 hx * nilInvSqrt h2 hx := by rw [mul_one]
    _ = 1 := nilSqrt_mul_nilInvSqrt h2 hx

theorem nilInvSqrt_isUnit (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilInvSqrt h2 hx) :=
  ⟨⟨nilInvSqrt h2 hx, nilSqrt h2 hx, nilInvSqrt_mul_nilSqrt h2 hx,
    nilSqrt_mul_nilInvSqrt h2 hx⟩, rfl⟩

theorem commute_nilInvSqrt_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilInvSqrt h2 hx) :=
  Commute.mul_right (commute_nilSqrt_of_commute h2 hx hxy) (commute_nilInvOneAdd_of_commute hx hxy)

theorem nilInvSqrt_sub_one_isNilpotent (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilInvSqrt h2 hx - 1) := by
  have heq : nilInvSqrt h2 hx - 1 = -(nilInvSqrt h2 hx * (nilSqrt h2 hx - 1)) := by
    rw [mul_sub, nilInvSqrt_mul_nilSqrt, mul_one, neg_sub]
  rw [heq]
  have hc : Commute (nilInvSqrt h2 hx) (nilSqrt h2 hx - 1) :=
    Commute.sub_right
      (commute_nilSqrt_of_commute h2 hx
        (commute_nilInvSqrt_of_commute h2 hx (Commute.refl x)).symm)
      (Commute.one_right _)
  exact (hc.isNilpotent_mul_left (nilSqrt_sub_one_isNilpotent h2 hx)).neg

/-- Uniqueness of the square root of `1 + x` under the weak unit condition `IsUnit (y + 1)`. -/
theorem eq_nilSqrt_of_sq_eq_of_isUnit_add_one (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ 2 = 1 + x) (hcomm : Commute y x) (hunit : IsUnit (y + 1)) :
    y = nilSqrt h2 hx := by
  set s := nilSqrt h2 hx
  have hys : Commute y s := commute_nilSqrt_of_commute h2 hx hcomm
  have hprod : (y - s) * (y + s) = 0 := by
    calc
      (y - s) * (y + s) = y * y + y * s - s * y - s * s := by noncomm_ring
      _ = y ^ 2 - s ^ 2 := by rw [hys.eq, sq, sq]; abel
      _ = 0 := by rw [hy, nilSqrt_sq, sub_self]
  have hsum_eq : y + s = (y + 1) + (s - 1) := by abel
  have hcomm_sum : Commute (s - 1) (y + 1) :=
    Commute.add_right (Commute.sub_left hys.symm (Commute.one_left y))
      (Commute.one_right (s - 1))
  have hunit_sum : IsUnit (y + s) := by
    rw [hsum_eq]
    exact (nilSqrt_sub_one_isNilpotent h2 hx).isUnit_add_left_of_commute hunit hcomm_sum
  have hsub : y - s = 0 := hunit_sum.mul_left_eq_zero.mp hprod
  exact sub_eq_zero.mp hsub

/-- Uniqueness of the nilpotent square root of `1 + x`: if `y ^ 2 = 1 + x`, `Commute y x`,
and `IsNilpotent (y - 1)`, then `y = nilSqrt h2 hx`. -/
theorem eq_nilSqrt_of_sq_eq (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ 2 = 1 + x) (hcomm : Commute y x) (hynil : IsNilpotent (y - 1)) :
    y = nilSqrt h2 hx := by
  have hunit : IsUnit (y + 1) := by
    have heq : y + 1 = (2 : R) + (y - 1) := by
      rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm]
      abel
    rw [heq]
    exact hynil.isUnit_add_left_of_commute h2 (commute_two_left (y - 1)).symm
  exact eq_nilSqrt_of_sq_eq_of_isUnit_add_one h2 hx hy hcomm hunit

/-- If `x` and `y` are commuting nilpotent elements, then `x + y + x * y` is nilpotent. -/
theorem isNilpotent_add_add_mul {x y : R} (hxy : Commute x y) (hx : IsNilpotent x)
    (hy : IsNilpotent y) : IsNilpotent (x + y + x * y) := by
  have h1 : IsNilpotent (x + y) := hxy.isNilpotent_add hx hy
  have h2 : IsNilpotent (x * y) := hxy.isNilpotent_mul_right hx
  have hc : Commute (x + y) (x * y) :=
    Commute.add_left (Commute.mul_right (Commute.refl x) hxy)
      (Commute.mul_right hxy.symm (Commute.refl y))
  exact hc.isNilpotent_add h1 h2

/-- Multiplicativity of `nilSqrt` for commuting nilpotent elements:
`nilSqrt h2 hx * nilSqrt h2 hy = nilSqrt h2 (x + y + x * y)`. -/
theorem nilSqrt_mul_nilSqrt (h2 : IsUnit (2 : R)) {x y : R} (hxy : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilSqrt h2 hx * nilSqrt h2 hy = nilSqrt h2 (isNilpotent_add_add_mul hxy hx hy) := by
  set sx := nilSqrt h2 hx
  set sy := nilSqrt h2 hy
  have hsxy : Commute sx sy :=
    commute_nilSqrt_of_commute h2 hy (nilSqrt_commute_of_commute h2 hx hxy)
  have hsq : (sx * sy) ^ 2 = 1 + (x + y + x * y) := by
    rw [hsxy.mul_pow, nilSqrt_sq, nilSqrt_sq]
    noncomm_ring
  have hcomm : Commute (sx * sy) (x + y + x * y) := by
    have hsx_x : Commute sx x := nilSqrt_commute_self h2 hx
    have hsx_y : Commute sx y := nilSqrt_commute_of_commute h2 hx hxy
    have hsy_x : Commute sy x := nilSqrt_commute_of_commute h2 hy hxy.symm
    have hsy_y : Commute sy y := nilSqrt_commute_self h2 hy
    have h1 : Commute (sx * sy) x := Commute.mul_left hsx_x hsy_x
    have h2' : Commute (sx * sy) y := Commute.mul_left hsx_y hsy_y
    exact Commute.add_right (Commute.add_right h1 h2') (Commute.mul_right h1 h2')
  have hnil : IsNilpotent (sx * sy - 1) := by
    have heq : sx * sy - 1 = (sx - 1) + (sy - 1) + (sx - 1) * (sy - 1) := by noncomm_ring
    rw [heq]
    have hc : Commute (sx - 1) (sy - 1) :=
      Commute.sub_right (Commute.sub_left hsxy (Commute.one_left sy)) (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (nilSqrt_sub_one_isNilpotent h2 hx)
      (nilSqrt_sub_one_isNilpotent h2 hy)
  exact eq_nilSqrt_of_sq_eq h2 (isNilpotent_add_add_mul hxy hx hy) hsq hcomm hnil

/-- Functoriality of `nilSqrt` under ring homomorphisms. -/
theorem map_nilSqrt (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S))
    {x : R} (hx : IsNilpotent x) :
    f (nilSqrt h2 hx) = nilSqrt h2' (hx.map f) := by
  obtain ⟨N, hxN⟩ := hx
  have hfxN : f x ^ N = 0 := by rw [← map_pow, hxN, map_zero]
  have hx' : IsNilpotent x := ⟨N, hxN⟩
  rw [nilSqrt_eq_trunc h2 hx' hxN, nilSqrt_eq_trunc h2' (hx'.map f) hfxN]
  simp only [nilSqrtTrunc, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_halfBinom f h2 h2' k]

/-! #### Heron / Newton quadratic iteration for `nilSqrt` -/

/-- Heron / Newton iteration for `y ^ 2 = 1 + x` starting at `y₀ = 1`:
`y_{n+1} = 2⁻¹ * (y_n + (1 + x) * Ring.inverse y_n)`. -/
def newtonSqrtIter (h2 : IsUnit (2 : R)) (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => invTwo h2 * (newtonSqrtIter h2 x n + (1 + x) * Ring.inverse (newtonSqrtIter h2 x n))

@[simp]
theorem newtonSqrtIter_zero (h2 : IsUnit (2 : R)) (x : R) :
    newtonSqrtIter h2 x 0 = 1 := rfl

theorem newtonSqrtIter_succ (h2 : IsUnit (2 : R)) (x : R) (n : ℕ) :
    newtonSqrtIter h2 x (n + 1) =
      invTwo h2 * (newtonSqrtIter h2 x n + (1 + x) * Ring.inverse (newtonSqrtIter h2 x n)) := rfl

/-- Helper: if `y` is a unit commuting with `z`, then `Ring.inverse y` commutes with `z`. -/
theorem commute_ringInverse_of_commute {y z : R} (hy : IsUnit y) (h : Commute y z) :
    Commute (Ring.inverse y) z := by
  have hinv : Ring.inverse y = ↑hy.unit⁻¹ := by
    simp [Ring.inverse, hy]
  rw [hinv]
  have hu : Commute (hy.unit : R) z := by simpa [IsUnit.unit_spec] using h
  exact hu.units_inv_left

/-- Quadratic convergence invariant for `newtonSqrtIter`:
at step `n`, `newtonSqrtIter h2 x n` commutes with `x`, is unipotent (`IsNilpotent (y_n - 1)`),
and its error `y_n - nilSqrt h2 hx` is divisible by `x ^ (2 ^ n)`. -/
theorem newtonSqrtIter_invariant (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) (n : ℕ) :
    Commute (newtonSqrtIter h2 x n) x ∧
      IsNilpotent (newtonSqrtIter h2 x n - 1) ∧
      ∃ r : R, Commute x r ∧ newtonSqrtIter h2 x n - nilSqrt h2 hx = x ^ (2 ^ n) * r := by
  set s := nilSqrt h2 hx
  induction n with
  | zero =>
    refine ⟨Commute.one_left x, by simp, ?_⟩
    obtain ⟨N, hxN⟩ := hx
    have hxN1 : x ^ (N + 1) = 0 := by rw [pow_succ, hxN, zero_mul]
    have hfac := nilSqrt_sub_one_eq_mul h2 ⟨N, hxN⟩ hxN1
    set r0 := ∑ k ∈ Finset.range N, halfBinom h2 (k + 1) * x ^ k
    refine ⟨-r0, ?_, ?_⟩
    · refine (Commute.sum_right _ _ _ fun k _ => ?_).neg_right
      exact Commute.mul_right (commute_halfBinom_right h2 (k + 1) x) ((Commute.refl x).pow_right k)
    · rw [newtonSqrtIter_zero, pow_zero, pow_one, mul_neg]
      have : (1 : R) - s = -(s - 1) := by abel
      rw [this, hfac]
  | succ n ih =>
    rcases ih with ⟨hcomm_n, hnil_n, r, hxr, herr_n⟩
    set y := newtonSqrtIter h2 x n
    have hy_unit : IsUnit y := by
      simpa using hnil_n.isUnit_one_add
    have hy_mul_inv : y * Ring.inverse y = 1 := Ring.mul_inverse_cancel y hy_unit
    have hinv_x : Commute (Ring.inverse y) x := commute_ringInverse_of_commute hy_unit hcomm_n
    have hys : Commute y s := commute_nilSqrt_of_commute h2 hx hcomm_n
    have hcomm_succ : Commute (newtonSqrtIter h2 x (n + 1)) x := by
      rw [newtonSqrtIter_succ]
      refine Commute.mul_left (commute_invTwo_left h2 x) ?_
      exact Commute.add_left hcomm_n
        (Commute.mul_left (Commute.add_left (Commute.one_left x) (Commute.refl x)) hinv_x)
    have herr_step :
        newtonSqrtIter h2 x (n + 1) - s = invTwo h2 * (y - s) ^ 2 * Ring.inverse y := by
      rw [newtonSqrtIter_succ, ← nilSqrt_sq h2 hx]
      have h2s : invTwo h2 * (2 * s) = s := by
        rw [← mul_assoc, invTwo_mul_two, one_mul]
      have h2s' : 2 * s * y * Ring.inverse y = 2 * s := by
        rw [mul_assoc, hy_mul_inv, mul_one]
      have hy' : y * y * Ring.inverse y = y := by
        rw [mul_assoc, hy_mul_inv, mul_one]
      have hsq_exp : (y - s) ^ 2 = y * y - 2 * s * y + s ^ 2 := by
        rw [sq]
        have : s * y = y * s := hys.symm.eq
        calc
          (y - s) * (y - s) = y * y - y * s - s * y + s * s := by noncomm_ring
          _ = y * y - (s * y + s * y) + s ^ 2 := by rw [← this, sq]; abel
          _ = y * y - 2 * s * y + s ^ 2 := by rw [two_mul, add_mul]
      have hinner :
          y + s ^ 2 * Ring.inverse y - 2 * s = (y - s) ^ 2 * Ring.inverse y := by
        rw [hsq_exp]
        calc
          y + s ^ 2 * Ring.inverse y - 2 * s
              = y * y * Ring.inverse y + s ^ 2 * Ring.inverse y - 2 * s * y * Ring.inverse y := by
                rw [hy', h2s']
          _ = (y * y - 2 * s * y + s ^ 2) * Ring.inverse y := by noncomm_ring
      calc
        invTwo h2 * (y + s ^ 2 * Ring.inverse y) - s
            = invTwo h2 * (y + s ^ 2 * Ring.inverse y) - invTwo h2 * (2 * s) := by rw [h2s]
        _ = invTwo h2 * (y + s ^ 2 * Ring.inverse y - 2 * s) := by rw [mul_sub]
        _ = invTwo h2 * (y - s) ^ 2 * Ring.inverse y := by rw [hinner, mul_assoc]
    have hpow_err : (y - s) ^ 2 = x ^ (2 ^ (n + 1)) * r ^ 2 := by
      rw [herr_n, (hxr.pow_left _).mul_pow, ← pow_mul, ← pow_succ]
    have hcomm_x_inv : Commute x (Ring.inverse y) := hinv_x.symm
    have herr_succ : ∃ r' : R, Commute x r' ∧
        newtonSqrtIter h2 x (n + 1) - s = x ^ (2 ^ (n + 1)) * r' := by
      refine ⟨invTwo h2 * r ^ 2 * Ring.inverse y, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right (commute_invTwo_right h2 x) (hxr.pow_right 2)) hcomm_x_inv
      · rw [herr_step, hpow_err]
        have hc1 : Commute (invTwo h2) (x ^ (2 ^ (n + 1))) := commute_invTwo_left h2 _
        calc
          invTwo h2 * (x ^ (2 ^ (n + 1)) * r ^ 2) * Ring.inverse y
              = (invTwo h2 * x ^ (2 ^ (n + 1))) * r ^ 2 * Ring.inverse y := by
                simp only [mul_assoc]
          _ = (x ^ (2 ^ (n + 1)) * invTwo h2) * r ^ 2 * Ring.inverse y := by rw [hc1.eq]
          _ = x ^ (2 ^ (n + 1)) * (invTwo h2 * r ^ 2 * Ring.inverse y) := by
                simp only [mul_assoc]
    rcases herr_succ with ⟨r', hxr', hdiff⟩
    have hnil_diff : IsNilpotent (newtonSqrtIter h2 x (n + 1) - s) := by
      rw [hdiff]
      exact (hxr'.pow_left _).isNilpotent_mul_right (isNilpotent_pow_pos hx (by positivity))
    have hnil_succ : IsNilpotent (newtonSqrtIter h2 x (n + 1) - 1) := by
      have heq : newtonSqrtIter h2 x (n + 1) - 1 =
          (newtonSqrtIter h2 x (n + 1) - s) + (s - 1) := by abel
      rw [heq]
      have hc : Commute (newtonSqrtIter h2 x (n + 1) - s) (s - 1) := by
        have hc1 : Commute (newtonSqrtIter h2 x (n + 1)) s :=
          commute_nilSqrt_of_commute h2 hx hcomm_succ
        exact Commute.sub_right (Commute.sub_left hc1 (Commute.refl s)) (Commute.one_right _)
      exact hc.isNilpotent_add hnil_diff (nilSqrt_sub_one_isNilpotent h2 hx)
    exact ⟨hcomm_succ, hnil_succ, r', hxr', hdiff⟩

/-- Heron / Newton iteration stabilizes to `nilSqrt h2 hx` in `⌈log₂ N⌉` steps:
whenever `x ^ N = 0` and `N ≤ 2 ^ n`, `newtonSqrtIter h2 x n = nilSqrt h2 hx`. -/
theorem newtonSqrtIter_eq_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x)
    {N n : ℕ} (hxN : x ^ N = 0) (hN : N ≤ 2 ^ n) :
    newtonSqrtIter h2 x n = nilSqrt h2 hx := by
  rcases (newtonSqrtIter_invariant h2 hx n).2.2 with ⟨r, _, hdiff⟩
  rw [pow_eq_zero_of_le hN hxN, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

end NilSqrt

end ExoticS4.NilpotentSquareRoot
