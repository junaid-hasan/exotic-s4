module

public import ExoticS4.Paper.Characters.Generic

/-!
# The degree-36 condition holds on a nonempty Zariski open set (Proposition 3.2)

This file completes the step of the proof of Proposition 3.2 at lines 1220–1222 and 1232:

> These are open conditions, so a single specialization will do. […] Consequently `J₄²/I³` has
> degree 36 on a nonempty open set of the four parameters.

* `disc_spec`: over every field of characteristic zero, the open condition `disc ≠ 0` of
  `ExoticS4.Characters.Generic` holds at `(q, Q, h, H') = (2, 3, 1, 2)`. This is the base change
  of the certificate `ExoticS4.Certificate.certificate_char_zero` from `ℚ`.
* `exists_clear`: clearing denominators in a polynomial expression in the parameters and their
  inverses.
* `exists_open_condition`: there is a polynomial `P ∈ ℤ[q, Q, h, H']`, nonzero at `(2, 3, 1, 2)`,
  such that over every field, `P(q, Q, h, H') ≠ 0` implies that the parameters are
  nondegenerate and `disc ≠ 0`.
* `exists_open_j_degree`: for the same `P`, over every field in which `6 ≠ 0`,
  `P(q, Q, h, H') ≠ 0` implies `4I³ - J₄² ≠ 0` and that the `j`-invariant has degree 36.

The statements are for fields in `Type`, the universe of the pin's field in
`ExoticS4.Paper.MatchedPin`. The open set is in the coordinates `(q, Q, h, H')` with
`c = q + q⁻¹`, `C = Q + Q⁻¹`; the descent of the condition to `(c, h, C, H')` (lines 1233–1235)
is `ExoticS4.Characters.Descent.exists_open_j_degree_descended`.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.Generic

/-! ### The specialisation -/

/-- The open condition holds at `(2, 3, 1, 2)` over `ℚ`, by the certificate. -/
theorem disc_spec_rat : disc (Params.ofField (2 : ℚ) 3 1 2) ≠ 0 := by
  obtain ⟨hI, hJ, hdi, hdj, hc, -⟩ := Certificate.certificate_char_zero
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hi : iPoly (Params.ofField (2 : ℚ) 3 1 2) = Certificate.iQ := by
    apply RatFunc.algebraMap_injective ℚ
    rw [X_pow_mul_invI h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ← hI]
    simp only [map_ofNat, map_one]
  have hj : jPoly (Params.ofField (2 : ℚ) 3 1 2) = Certificate.jQ := by
    apply RatFunc.algebraMap_injective ℚ
    rw [X_pow_mul_invJ h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ← hJ]
    simp only [map_ofNat, map_one]
  have hi0 : Certificate.iQ ≠ 0 := fun h0 => by simp [h0] at hdi
  have hj0 : Certificate.jQ ≠ 0 := fun h0 => by simp [h0] at hdj
  rw [disc, hi, hj]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [← hdi, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hi0
  · rw [← hdj, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hj0
  · have := (resultant_eq_zero_iff (f := Certificate.iQ) (g := Certificate.jQ)).not.mpr
      (fun h => h.2 hc)
    rwa [hdi, hdj] at this

/-- **Base change of the certificate.** Over every field of characteristic zero the open
condition holds at `(2, 3, 1, 2)`. -/
theorem disc_spec (K : Type*) [Field K] [CharZero K] : disc (Params.ofField (2 : K) 3 1 2) ≠ 0 := by
  have e : Params.ofField (2 : K) 3 1 2 =
      (Params.ofField (2 : ℚ) 3 1 2).map (algebraMap ℚ K) := by
    simp [Params.map, Params.ofField, map_inv₀, map_ofNat]
  rw [e, disc_map]
  exact (_root_.map_ne_zero _).mpr disc_spec_rat

/-- **The certificate over any field of characteristic zero**: at `(2, 3, 1, 2)` the
`j`-invariant of the Jacobian of the generic fibre has degree 36, and `4I³ - J₄² ≠ 0`. -/
theorem j_degree_spec (K : Type*) [Field K] [CharZero K] :
    (External.jInvariant (2 : K) 3 1 2).num.natDegree = 36 ∧
    (External.jInvariant (2 : K) 3 1 2).denom.natDegree ≤ 36 :=
  (j_degree_of_disc_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (disc_spec K)).2

/-! ### Clearing denominators -/

/-- Clearing denominators. Let `δ` and `r i` be polynomials in the variables `τ`. Then for every
polynomial `G` in the variables `σ` there are `N` and a polynomial `G'` in the variables `τ` such
that `G(v) δ(w)^N = G'(w)` for all points `w` and all `v` with `v i · δ(w) = r i (w)`. -/
theorem exists_clear {σ τ : Type*} (δ : MvPolynomial τ ℤ) (r : σ → MvPolynomial τ ℤ)
    (G : MvPolynomial σ ℤ) :
    ∃ (N : ℕ) (G' : MvPolynomial τ ℤ), ∀ (K : Type) [Field K] (w : τ → K) (v : σ → K),
      (∀ i, v i * MvPolynomial.aeval w δ = MvPolynomial.aeval w (r i)) → MvPolynomial.aeval v G * MvPolynomial.aeval w δ ^ N = MvPolynomial.aeval w G' := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun K _ w v _ => by simp⟩
  | add G₁ G₂ h₁ h₂ =>
    obtain ⟨N₁, G₁', h₁⟩ := h₁
    obtain ⟨N₂, G₂', h₂⟩ := h₂
    refine ⟨N₁ + N₂, G₁' * δ ^ N₂ + G₂' * δ ^ N₁, fun K _ w v hv => ?_⟩
    simp only [map_add, map_mul, map_pow]
    rw [← h₁ K w v hv, ← h₂ K w v hv]
    ring
  | mul_X G i h =>
    obtain ⟨N, G', h⟩ := h
    refine ⟨N + 1, G' * r i, fun K _ w v hv => ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [← h K w v hv, ← hv i]
    ring

/-! ### The open set -/

section Open

open MvPolynomial (X)

/-- The generic parameters: the ten coordinates of `Params` as independent variables. -/
noncomputable def gen : Params (MvPolynomial (Fin 10) ℤ) :=
  ⟨X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8, X 9⟩

/-- The values of the ten coordinates at a point `(q, Q, h, H')` of a field. -/
def vals {K : Type} [Field K] (q Q h H' : K) : Fin 10 → K :=
  ![q, q⁻¹, (q ^ 2 - 1)⁻¹, h, h⁻¹, Q, Q⁻¹, (Q ^ 2 - 1)⁻¹, H', H'⁻¹]

theorem gen_map {K : Type} [Field K] (q Q h H' : K) :
    gen.map ((MvPolynomial.aeval (vals q Q h H') : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] K) :
      MvPolynomial (Fin 10) ℤ →+* K) = Params.ofField q Q h H' := by
  simp only [gen, Params.map, RingHom.coe_coe, MvPolynomial.aeval_X]
  rfl

/-- The common denominator `q Q h H' (q² - 1)(Q² - 1)`, in the variables
`(q, Q, h, H') = (X 0, X 1, X 2, X 3)`. -/
noncomputable def δ : MvPolynomial (Fin 4) ℤ :=
  X 0 * X 1 * X 2 * X 3 * (X 0 ^ 2 - 1) * (X 1 ^ 2 - 1)

/-- The numerators of the ten coordinates over the common denominator `δ`. -/
noncomputable def num : Fin 10 → MvPolynomial (Fin 4) ℤ :=
  ![X 0 * δ, X 1 * X 2 * X 3 * (X 0 ^ 2 - 1) * (X 1 ^ 2 - 1), X 0 * X 1 * X 2 * X 3 * (X 1 ^ 2 - 1),
    X 2 * δ, X 0 * X 1 * X 3 * (X 0 ^ 2 - 1) * (X 1 ^ 2 - 1),
    X 1 * δ, X 0 * X 2 * X 3 * (X 0 ^ 2 - 1) * (X 1 ^ 2 - 1), X 0 * X 1 * X 2 * X 3 * (X 0 ^ 2 - 1),
    X 3 * δ, X 0 * X 1 * X 2 * (X 0 ^ 2 - 1) * (X 1 ^ 2 - 1)]

theorem aeval_δ {K : Type} [Field K] (q Q h H' : K) :
    MvPolynomial.aeval ![q, Q, h, H'] δ = q * Q * h * H' * (q ^ 2 - 1) * (Q ^ 2 - 1) := by
  simp [δ]

theorem vals_mul_δ {K : Type} [Field K] {q Q h H' : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0)
    (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0) (i : Fin 10) :
    vals q Q h H' i * MvPolynomial.aeval ![q, Q, h, H'] δ = MvPolynomial.aeval ![q, Q, h, H'] (num i) := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  fin_cases i <;> simp [vals, num, aeval_δ] <;> field_simp

/-- **The open condition is a nonempty Zariski open condition** (paper lines 1220–1222, 1232).
There is a polynomial `P ∈ ℤ[q, Q, h, H']`, nonzero at `(2, 3, 1, 2)`, such that over every field
`P(q, Q, h, H') ≠ 0` implies that the parameters are nondegenerate and that `disc ≠ 0`. -/
theorem exists_open_condition :
    ∃ P : MvPolynomial (Fin 4) ℤ, MvPolynomial.aeval (![2, 3, 1, 2] : Fin 4 → ℚ) P ≠ 0 ∧
      ∀ (K : Type) [Field K] (q Q h H' : K), MvPolynomial.aeval ![q, Q, h, H'] P ≠ 0 →
        q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ Q ≠ 0 ∧ Q ^ 2 ≠ 1 ∧ h ≠ 0 ∧ H' ≠ 0 ∧
          disc (Params.ofField q Q h H') ≠ 0 := by
  obtain ⟨N, G', hG⟩ := exists_clear δ num (disc gen)
  have key : ∀ (K : Type) [Field K] (q Q h H' : K), q ≠ 0 → q ^ 2 ≠ 1 → Q ≠ 0 → Q ^ 2 ≠ 1 →
      h ≠ 0 → H' ≠ 0 →
      disc (Params.ofField q Q h H') * MvPolynomial.aeval ![q, Q, h, H'] δ ^ N = MvPolynomial.aeval ![q, Q, h, H'] G' := by
    intro K _ q Q h H' hq hq1 hQ hQ1 hh hH
    rw [← hG K ![q, Q, h, H'] (vals q Q h H') (vals_mul_δ hq hq1 hQ hQ1 hh hH), ← gen_map,
      disc_map]
    rfl
  refine ⟨G' * δ, ?_, ?_⟩
  · rw [map_mul, ← key ℚ 2 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), aeval_δ]
    exact mul_ne_zero (mul_ne_zero disc_spec_rat (pow_ne_zero _ (by norm_num))) (by norm_num)
  · intro K _ q Q h H' hP
    rw [map_mul, aeval_δ] at hP
    have hδ := right_ne_zero_of_mul hP
    have hG' := left_ne_zero_of_mul hP
    have hq : q ≠ 0 := fun h0 => hδ (by rw [h0]; ring)
    have hQ : Q ≠ 0 := fun h0 => hδ (by rw [h0]; ring)
    have hh : h ≠ 0 := fun h0 => hδ (by rw [h0]; ring)
    have hH : H' ≠ 0 := fun h0 => hδ (by rw [h0]; ring)
    have hq1 : q ^ 2 ≠ 1 := fun h0 => hδ (by rw [h0]; ring)
    have hQ1 : Q ^ 2 ≠ 1 := fun h0 => hδ (by rw [h0]; ring)
    refine ⟨hq, hq1, hQ, hQ1, hh, hH, fun h0 => hG' ?_⟩
    rw [← key K q Q h H' hq hq1 hQ hQ1 hh hH, h0, zero_mul]

/-- **Degree 36 on a nonempty Zariski open set** (paper line 1232: "Consequently `J₄²/I³` has
degree 36 on a nonempty open set of the four parameters"). There is a polynomial
`P ∈ ℤ[q, Q, h, H']`, nonzero at `(2, 3, 1, 2)`, such that over every field in which `6 ≠ 0` and
at every point with `P(q, Q, h, H') ≠ 0`: the parameters are nondegenerate, `4I³ - J₄² ≠ 0` (the
generic fibre `(U Z)² = F(U)` has genus one), and the `j`-invariant
`1728 · 4I³/(4I³ - J₄²)` has degree 36. -/
theorem exists_open_j_degree :
    ∃ P : MvPolynomial (Fin 4) ℤ, MvPolynomial.aeval (![2, 3, 1, 2] : Fin 4 → ℚ) P ≠ 0 ∧
      ∀ (K : Type) [Field K], (6 : K) ≠ 0 → ∀ q Q h H' : K, MvPolynomial.aeval ![q, Q, h, H'] P ≠ 0 →
        (q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ Q ≠ 0 ∧ Q ^ 2 ≠ 1 ∧ h ≠ 0 ∧ H' ≠ 0) ∧
        4 * Certificate.invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H')
            (RatFunc.X : RatFunc K) ^ 3 -
          Certificate.invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 2
            ≠ 0 ∧
        max (External.jInvariant q Q h H').num.natDegree
          (External.jInvariant q Q h H').denom.natDegree = 36 := by
  obtain ⟨P, hP, h⟩ := exists_open_condition
  refine ⟨P, hP, fun K _ h6 q Q h' H' hne => ?_⟩
  obtain ⟨hq, hq1, hQ, hQ1, hh, hH, hd⟩ := h K q Q h' H' hne
  obtain ⟨h1, h2, h3⟩ := j_degree_of_disc_ne_zero h6 hq hq1 hQ hQ1 hh hH hd
  exact ⟨⟨hq, hq1, hQ, hQ1, hh, hH⟩, h1, by rw [h2]; exact max_eq_left h3⟩

end Open

end ExoticS4.Characters.Generic
