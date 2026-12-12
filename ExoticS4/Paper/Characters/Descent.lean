module

public import ExoticS4.Paper.Characters.GenericOpen
public import ExoticS4.Paper.Characters.JointTorsionPoints
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Descent of the open condition from `(q, Q)` to `(c, C)` (Proposition 3.2)

The explicit coordinates of the proof of Proposition 3.2 use `q, Q` with `c = q + q⁻¹`,
`C = Q + Q⁻¹` (paper line 1169), while the knot data are `(c, h, C, H')`. The paper passes from
one to the other at lines 1232–1235:

> Consequently `J₄²/I³` has degree 36 on a nonempty open set of the four parameters. Replacing
> either `q` or `Q` by its inverse merely changes the conic coordinate. We may require the same
> open tests on both choices by intersecting their translates. These are finitely many conditions
> on `(c, h, C, H')` after taking the finite quotient.

This file proves that step in the following form: for a nonzero polynomial `P` in `q` there is a
nonzero polynomial `R` in `c` such that `R(c) ≠ 0` and `q + q⁻¹ = c` imply `P(q) ≠ 0`. Here `R` is
the norm `P(q) P(q⁻¹)` written as a polynomial in `c = q + q⁻¹`.

* `pow_eq_chebyshev`: if `x² = c x - 1` then `xⁿ = S_{n-1}(c) x - S_{n-2}(c)`.
* `exists_reduce`: every polynomial `P(x)` is `α(c) x + β(c)` modulo `x² = c x - 1`.
* `exists_descend`: the norm `α² + c α β + β²` is nonzero and controls the vanishing of `P`.
* `exists_open_j_degree_descended`: the open condition of
  `ExoticS4.Characters.Generic.exists_open_j_degree` holds on the complement of the zero set of a
  nonzero polynomial in `(c, C, h, H')`.
* `exists_prime_knots_with_j_degree_over_base`: actual characters of distinct prime twists
  meet this open over the given algebraically closed characteristic-zero field, for all
  choices of their meridian eigenvalues.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.Descent

universe u

/-- If `x² = c x - 1` then `xⁿ = S_{n-1}(c) x - S_{n-2}(c)`, where `S_j` are the Chebyshev
polynomials of the paper (lines 1073–1074). -/
theorem pow_eq_chebyshev {B : Type*} [CommRing B] {c x : B} (h : x * x = c * x - 1) (n : ℕ) :
    x ^ n = (Chebyshev.S B ((n : ℤ) - 1)).eval c * x - (Chebyshev.S B ((n : ℤ) - 2)).eval c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := congrArg (Polynomial.eval c) (Chebyshev.S_add_two B ((n : ℤ) - 2))
    simp only [eval_sub, eval_mul, eval_X] at h1
    rw [pow_succ, ih]
    push_cast
    rw [show (n : ℤ) + 1 - 1 = n - 2 + 2 by ring, h1, show (n : ℤ) + 1 - 2 = n - 2 + 1 by ring,
      show (n : ℤ) - 1 = n - 2 + 1 by ring]
    linear_combination (eval c (Chebyshev.S B (n - 2 + 1))) * h

/-- Every polynomial `P(x)` equals `α(c) x + β(c)` modulo `x² = c x - 1`. -/
theorem exists_reduce {D : Type u} [CommRing D] (P : D[X]) :
    ∃ α β : D[X], ∀ (B : Type u) [CommRing B] (φ : D →+* B) (c x : B), x * x = c * x - 1 →
      eval₂ φ x P = eval₂ φ c α * x + eval₂ φ c β := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    exact ⟨a + a', b + b', fun B _ φ c x hx => by
      rw [eval₂_add, h B φ c x hx, h' B φ c x hx, eval₂_add, eval₂_add]; ring⟩
  | monomial n a =>
    refine ⟨C a * Chebyshev.S D (n - 1), -(C a * Chebyshev.S D (n - 2)), fun B _ φ c x hx => ?_⟩
    rw [eval₂_monomial, pow_eq_chebyshev hx, eval₂_neg, eval₂_mul, eval₂_mul, eval₂_C,
      ← Chebyshev.map_S φ, ← Chebyshev.map_S φ, eval_map, eval_map]
    ring

/-- **Descent along `c = x + x⁻¹`** (paper lines 1233–1235). For a nonzero polynomial `P` over a
domain there is a nonzero polynomial `R` such that, at every point of a field, `R(c) ≠ 0` and
`x + x⁻¹ = c` imply `P(x) ≠ 0`. -/
theorem exists_descend {D : Type u} [CommRing D] [IsDomain D] {P : D[X]} (hP : P ≠ 0) :
    ∃ R : D[X], R ≠ 0 ∧ ∀ (K : Type u) [Field K] (φ : D →+* K) (c x : K), x ≠ 0 → x + x⁻¹ = c →
      eval₂ φ c R ≠ 0 → eval₂ φ x P ≠ 0 := by
  obtain ⟨α, β, h⟩ := exists_reduce P
  have key : ∀ (K : Type u) [Field K] (φ : D →+* K) (c x : K), x ≠ 0 → x + x⁻¹ = c →
      eval₂ φ c (α ^ 2 + X * α * β + β ^ 2) = eval₂ φ x P * eval₂ φ x⁻¹ P := by
    intro K _ φ c x hx hc
    have h1 : x * x = c * x - 1 := by rw [← hc]; field_simp; ring
    have h2 : x⁻¹ * x⁻¹ = c * x⁻¹ - 1 := by rw [← hc]; field_simp; ring
    rw [h K φ c x h1, h K φ c x⁻¹ h2]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
    generalize eval₂ φ c α = a
    generalize eval₂ φ c β = b
    rw [← hc]; field_simp; ring
  refine ⟨α ^ 2 + X * α * β + β ^ 2, fun h0 => ?_, fun K _ φ c x hx hc hR hP0 => hR ?_⟩
  · let L := FractionRing D[X]
    let ι : D[X] →+* L := algebraMap D[X] L
    have hι : Function.Injective ι := IsFractionRing.injective D[X] L
    have hX : ι X ≠ 0 := fun h => X_ne_zero (hι (h.trans (map_zero ι).symm))
    have hev : ∀ Q : D[X], eval₂ (ι.comp C) (ι X) Q = ι Q := fun Q => by
      rw [← Polynomial.hom_eval₂, eval₂_C_X]
    have h3 := key L (ι.comp C) _ (ι X) hX rfl
    rw [h0, eval₂_zero] at h3
    rcases mul_eq_zero.mp h3.symm with h4 | h4
    · rw [hev] at h4
      exact hP (hι (h4.trans (map_zero ι).symm))
    · let : Invertible (ι X)⁻¹ := invertibleOfNonzero (inv_ne_zero hX)
      have h5 := (eval₂_reverse_eq_zero_iff (ι.comp C) (ι X)⁻¹ P).mpr h4
      rw [invOf_eq_inv, inv_inv, hev] at h5
      exact hP (reverse_eq_zero.mp (hι (h5.trans (map_zero ι).symm)))
  · rw [key K φ c x hx hc, hP0, zero_mul]

open MvPolynomial in
/-- Evaluation of a polynomial in `n + 1` variables through `MvPolynomial.finSuccEquiv`. -/
theorem aeval_eq_eval₂ {n : ℕ} {K : Type} [CommRing K] (v : Fin (n + 1) → K)
    (Q : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.aeval v Q =
      eval₂ ((MvPolynomial.aeval (Fin.tail v) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K) :
        MvPolynomial (Fin n) ℤ →+* K) (v 0) (finSuccEquiv ℤ n Q) := by
  have : ((MvPolynomial.aeval v : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] K) :
      MvPolynomial (Fin (n + 1)) ℤ →+* K) =
      (Polynomial.eval₂RingHom ((MvPolynomial.aeval (Fin.tail v) :
        MvPolynomial (Fin n) ℤ →ₐ[ℤ] K) : MvPolynomial (Fin n) ℤ →+* K) (v 0)).comp
        ((finSuccEquiv ℤ n).toRingEquiv : MvPolynomial (Fin (n + 1)) ℤ →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ, Fin.tail]
  exact RingHom.congr_fun this Q

open MvPolynomial in
/-- Descent in the first of `n + 1` variables. -/
theorem exists_descend_zero {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℤ} (hP : P ≠ 0) :
    ∃ R : MvPolynomial (Fin (n + 1)) ℤ, R ≠ 0 ∧ ∀ (K : Type) [Field K] (v : Fin (n + 1) → K)
      (x : K), x ≠ 0 → x + x⁻¹ = v 0 → MvPolynomial.aeval v R ≠ 0 →
      MvPolynomial.aeval (Function.update v 0 x) P ≠ 0 := by
  have hP' : finSuccEquiv ℤ n P ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℤ n).injective).mpr hP
  obtain ⟨R, hR, h⟩ := exists_descend hP'
  refine ⟨(finSuccEquiv ℤ n).symm R, (map_ne_zero_iff _ (finSuccEquiv ℤ n).symm.injective).mpr hR,
    fun K _ v x hx hc hne => ?_⟩
  rw [aeval_eq_eval₂, AlgEquiv.apply_symm_apply] at hne
  rw [aeval_eq_eval₂]
  have ht : Fin.tail (Function.update v 0 x) = Fin.tail v := by
    funext j; simp [Fin.tail]
  rw [ht, Function.update_self]
  exact h K _ (v 0) x hx hc hne

/-- **Degree 36 on a nonempty Zariski open set of the knot data** (paper lines 1232–1235). There
is a nonzero polynomial `R ∈ ℤ[c, C, h, H']` such that over every field in which `6 ≠ 0`, at every
point with `R(c, C, h, H') ≠ 0`, and for every choice of `q, Q` with `q + q⁻¹ = c` and
`Q + Q⁻¹ = C`: the parameters are nondegenerate, `4I³ - J₄² ≠ 0`, and the `j`-invariant has
degree 36.

The variables of `R` are ordered `(c, C, h, H')`, as those of the polynomial `P` of
`Generic.exists_open_j_degree` are ordered `(q, Q, h, H')`. -/
theorem exists_open_j_degree_descended :
    ∃ R : MvPolynomial (Fin 4) ℤ, R ≠ 0 ∧
      ∀ (K : Type) [Field K], (6 : K) ≠ 0 → ∀ c C h H' q Q : K, q ≠ 0 → Q ≠ 0 → q + q⁻¹ = c →
        Q + Q⁻¹ = C → MvPolynomial.aeval ![c, C, h, H'] R ≠ 0 →
        (q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ Q ≠ 0 ∧ Q ^ 2 ≠ 1 ∧ h ≠ 0 ∧ H' ≠ 0) ∧
        4 * Certificate.invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H')
            (RatFunc.X : RatFunc K) ^ 3 -
          Certificate.invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 2
            ≠ 0 ∧
        max (External.jInvariant q Q h H').num.natDegree
          (External.jInvariant q Q h H').denom.natDegree = 36 := by
  obtain ⟨P, hP, hopen⟩ := Generic.exists_open_j_degree
  have hP0 : P ≠ 0 := fun h => hP (by rw [h, map_zero])
  obtain ⟨R₁, hR₁, h₁⟩ := exists_descend_zero hP0
  let s : Fin 4 → Fin 4 := Equiv.swap 0 1
  have hs : Function.Injective s := (Equiv.swap (0 : Fin 4) 1).injective
  have hR₁' : MvPolynomial.rename s R₁ ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective s hs)).mpr hR₁
  obtain ⟨R₂, hR₂, h₂⟩ := exists_descend_zero hR₁'
  refine ⟨MvPolynomial.rename s R₂,
    (map_ne_zero_iff _ (MvPolynomial.rename_injective s hs)).mpr hR₂,
    fun K _ h6 c C h H' q Q hq hQ hc hC hne => ?_⟩
  refine hopen K h6 q Q h H' ?_
  rw [MvPolynomial.aeval_rename] at hne
  have e1 := h₂ K (![c, C, h, H'] ∘ s) Q hQ (by simp [s, hC]) hne
  rw [MvPolynomial.aeval_rename] at e1
  have hv1 : Function.update (![c, C, h, H'] ∘ s) 0 Q ∘ s = ![c, Q, h, H'] := by
    funext i; fin_cases i <;> simp [s, Function.update, Equiv.swap_apply_def]
  rw [hv1] at e1
  have e2 := h₁ K ![c, Q, h, H'] q hq (by simp [hc]) e1
  have hv2 : Function.update ![c, Q, h, H'] 0 q = ![q, Q, h, H'] := by
    funext i; fin_cases i <;> simp [Function.update]
  rwa [hv2] at e2

end ExoticS4.Characters.Descent

namespace ExoticS4.Characters.DoubleTwist

/-- The quartic of a peripheral pair has nonzero discriminant and its Jacobian has
degree-36 `j`-invariant, for all choices of the two meridian eigenvalues. -/
def HasDegree36Jacobian {K : Type} [Field K] (z z' : K × K) : Prop :=
  ∀ q Q : K, q ≠ 0 → Q ≠ 0 → q + q⁻¹ = z.1 → Q + Q⁻¹ = z'.1 →
    (q ^ 2 ≠ 1 ∧ Q ^ 2 ≠ 1) ∧
    4 * Certificate.invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C z.2)
        (RatFunc.C z'.2) (RatFunc.X : RatFunc K) ^ 3 -
      Certificate.invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C z.2)
        (RatFunc.C z'.2) RatFunc.X ^ 2 ≠ 0 ∧
    max (External.jInvariant q Q z.2 z'.2).num.natDegree
      (External.jInvariant q Q z.2 z'.2).denom.natDegree = 36

private theorem exists_degree36_condition (k : Type) [Field k] [CharZero k] :
    ∃ R : MvPolynomial (Fin 4) k, R ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (z z' : K × K),
        MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] R ≠ 0 → HasDegree36Jacobian z z' := by
  obtain ⟨R, hR, hopen⟩ := Descent.exists_open_j_degree_descended
  refine ⟨R.map (algebraMap ℤ k),
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hR, ?_⟩
  intro K _ _ _ z z' hnonzero q Q hq hQ he he'
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ k K]
    at hnonzero
  obtain ⟨⟨_, hq1, _, hQ1, _, _⟩, hd, hj⟩ :=
    hopen K (by norm_num) _ _ _ _ q Q hq hQ he he' hnonzero
  exact ⟨⟨hq1, hQ1⟩, hd, hj⟩

/-- **Proposition 3.2(2), degree 36 for prime knots** (X, lines 1208–1235).
There are characters of two distinct prime twists above any given bound for which the
quartic discriminant is nonzero and the matching Jacobian's `j`-invariant has degree 36.
The conclusion holds for either meridian eigenvalue at each knot; such eigenvalues
exist by `IsPeripheralPoint.exists_meridian_eigenvalue`. -/
theorem exists_prime_knots_with_j_degree (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (N : ℕ) (twist power : ℕ → ℤ)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) :
    let K := SpecializationField (SpecializationField k)
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < r ∧
      ∃ z z' : K × K, IsPeripheralPoint (twist p) (power p) z ∧
        IsPeripheralPoint (twist r) (power r) z' ∧ HasDegree36Jacobian z z' := by
  let K := SpecializationField (SpecializationField k)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨R, hR, hopen⟩ := exists_degree36_condition k
  obtain ⟨p, r, hp, hr, hN, hp5, hpr, z, z', hz, hz', hnonzero⟩ :=
    exists_two_prime_peripheralPoints N twist power htwist hpower R hR
  exact ⟨p, r, hp, hr, hN, hp5, hpr, z, z', hz, hz', hopen K z z' hnonzero⟩

/-- **Proposition 3.2(2) over the ground field.** The two prime-knot characters and their
degree-36 matching Jacobian can be chosen over any algebraically closed characteristic-zero
field, in particular over the algebraic closure of the rationals. -/
theorem exists_prime_knots_with_j_degree_over_base (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (N : ℕ) (twist power : ℕ → ℤ)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < r ∧
      ∃ z z' : k × k, IsPeripheralPoint (twist p) (power p) z ∧
        IsPeripheralPoint (twist r) (power r) z' ∧ HasDegree36Jacobian z z' := by
  obtain ⟨R, hR, hopen⟩ := exists_degree36_condition k
  obtain ⟨p, r, hp, hr, hN, hp5, hpr, z, z', hz, hz', hnonzero⟩ :=
    exists_two_prime_peripheralPoints_over_base k N twist power htwist hpower R hR
  exact ⟨p, r, hp, hr, hN, hp5, hpr, z, z', hz, hz', hopen k z z' hnonzero⟩

/-- For Proposition 3.3, the auxiliary prime twists can satisfy a prescribed finite family
of polynomial nonvanishing tests in the peripheral coordinates `(c, C, h, H')`.
Both words have distinct large prime orders and the matching Jacobian has degree 36. -/
theorem exists_periodic_prime_knots_in_open_with_j_degree (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (N B : ℕ) (twist power : ℕ → ℤ)
    (tests : Finset (MvPolynomial (Fin 4) k)) (htests : ∀ F ∈ tests, F ≠ 0)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ max q B < r ∧ r < s ∧
        ∃ (a : PeripheralRepresentation k (twist p) (power p))
          (b : PeripheralRepresentation k (twist q) (power q)),
          a.HasPeriodicWord r ∧ b.HasPeriodicWord s ∧ HasDegree36Jacobian a.point b.point ∧
            ∀ F ∈ tests,
              MvPolynomial.aeval ![a.point.1, b.point.1, a.point.2, b.point.2] F ≠ 0 := by
  classical
  obtain ⟨P, hP, hopen⟩ := exists_degree36_condition k
  let Q := ∏ F ∈ tests, F
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr htests
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, x, y, hx, hy, hxy⟩ :=
    exists_two_prime_genericRepresentations N twist power htwist hpower (P * Q) (mul_ne_zero hP hQ)
  obtain ⟨r, s, hr, hs, hB, hrs, a, b, ha, hb, hab⟩ :=
    exists_joint_periodic_representations x y hx hy (P * Q) hxy (max q B)
  rw [map_mul] at hab
  obtain ⟨haP, haQ⟩ := mul_ne_zero_iff.mp hab
  refine ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, by omega, hrs, a, b, ha, hb,
    hopen k a.point b.point haP, ?_⟩
  simp only [Q, map_prod] at haQ
  exact Finset.prod_ne_zero_iff.mp haQ

/-- Two arbitrarily large prime twists carry ground-field representations with degree-36
matching Jacobian and periodic words. Both word orders are primes larger than both knot
primes and can meet a separate lower bound. -/
theorem exists_periodic_prime_knots_with_j_degree (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (N B : ℕ) (twist power : ℕ → ℤ)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ max q B < r ∧ r < s ∧
        ∃ (a : PeripheralRepresentation k (twist p) (power p))
          (b : PeripheralRepresentation k (twist q) (power q)),
          a.HasPeriodicWord r ∧ b.HasPeriodicWord s ∧ HasDegree36Jacobian a.point b.point := by
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hB, hrs, a, b, ha, hb, hj, _⟩ :=
    exists_periodic_prime_knots_in_open_with_j_degree k N B twist power ∅ (by simp) htwist hpower
  exact ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hB, hrs, a, b, ha, hb, hj⟩

end ExoticS4.Characters.DoubleTwist
