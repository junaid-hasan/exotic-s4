module

public import ExoticS4.Paper.Characters.Matching
public import ExoticS4.Paper.Characters.External
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The quartic invariants for generic parameters (Proposition 3.2, lines 1218–1235)

The paper asserts (lines 1218–1222):

> The poles of `A, B` have orders at most 2, 1, respectively, at 0 and ∞, and there are no other
> poles. Thus `i = T⁶ I` and `j₄ = T⁹ J₄` are polynomials of degrees at most 12 and 18. We need
> `J₄²/I³ = j₄²/i³` to have degree 36. It suffices that both degree bounds be attained and that
> the two polynomials be coprime. These are open conditions, so a single specialization will do.

and concludes (line 1232) "Consequently `J₄²/I³` has degree 36 on a nonempty open set of the four
parameters." This file proves these statements.

* `iPoly`, `jPoly`: the polynomials `i = T⁶ I`, `j₄ = T⁹ J₄`, over an arbitrary commutative ring,
  as functions of the parameters `q, Q, h, H'` and of the inverses `q⁻¹, (q² - 1)⁻¹, h⁻¹, Q⁻¹,
  (Q² - 1)⁻¹, H'⁻¹`, which are separate arguments so that no division occurs.
* `X_pow_mul_invI`, `X_pow_mul_invJ`: over a field in which `2 ≠ 0`, `T⁶ I = i` and `T⁹ J₄ = j₄`.
* `natDegree_iPoly_le`, `natDegree_jPoly_le`: the degree bounds 12 and 18.
* `disc`: the product of the two leading coefficients and the resultant of `i, j₄`. Its
  nonvanishing is the paper's open condition.
* `j_degree_of_disc_ne_zero`: if `disc ≠ 0` then `j` has degree 36 and `4I³ - J₄² ≠ 0`.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.Generic



noncomputable section Defs

variable {R : Type*} [CommRing R]

/-- The parameters of the two conics together with the inverses needed to write the quartic
without division. In a field, see `Params.ofField`. -/
structure Params (R : Type*) where
  /-- `q`, with `c = q + q⁻¹`. -/
  q : R
  /-- `q⁻¹`. -/
  qi : R
  /-- `(q² - 1)⁻¹`. -/
  e : R
  /-- `h`. -/
  h : R
  /-- `h⁻¹`. -/
  hi : R
  /-- `Q`, with `C = Q + Q⁻¹`. -/
  Q : R
  /-- `Q⁻¹`. -/
  Qi : R
  /-- `(Q² - 1)⁻¹`. -/
  E : R
  /-- `H'`. -/
  H : R
  /-- `H'⁻¹`. -/
  Hi : R

/-- Transport of parameters along a ring homomorphism. -/
def Params.map {S : Type*} [CommRing S] (φ : R →+* S) (p : Params R) : Params S :=
  ⟨φ p.q, φ p.qi, φ p.e, φ p.h, φ p.hi, φ p.Q, φ p.Qi, φ p.E, φ p.H, φ p.Hi⟩

variable (p : Params R)

/-- `x₀ = 2 / (h (4 - c²)) = -2 q² / (h (q² - 1)²)`. -/
def Params.x₀ : R := -2 * p.q ^ 2 * p.e ^ 2 * p.hi

/-- `y₀ = c x₀ / 2`. -/
def Params.y₀ : R := -(p.q + p.qi) * p.q ^ 2 * p.e ^ 2 * p.hi

/-- `b = (x₀ - 2)/h - (x₀² + y₀² + c² - c x₀ y₀ - 4)`. -/
def Params.b : R :=
  (p.x₀ - 2) * p.hi - (p.x₀ ^ 2 + p.y₀ ^ 2 + (p.q + p.qi) ^ 2 - (p.q + p.qi) * p.x₀ * p.y₀ - 4)

/-- `T x` as a polynomial in `T`. -/
def xT : R[X] := C p.x₀ * X - C p.e * X ^ 2 + C (p.q ^ 2 * p.e * p.b)

/-- `T y` as a polynomial in `T`. -/
def yT : R[X] := C p.y₀ * X - C (p.q * p.e) * X ^ 2 + C (p.q * p.e * p.b)

/-- `T² A = T² (x² - 4)` as a polynomial in `T`. -/
def Ap : R[X] := xT p ^ 2 - 4 * X ^ 2

/-- `T B` as a polynomial in `T`. -/
def Bp : R[X] := C p.Hi * (yT p - 2 * X) - C ((p.Q + p.Qi) ^ 2 - 4) * X

/-- `T³ a₂` as a polynomial in `T`. -/
def P₂ : R[X] := C (-2 * p.Q ^ 2 * p.E ^ 2) * Ap p * Bp p - 4 * X * Ap p - 8 * X ^ 3

/-- `i = T⁶ I` as a polynomial in `T` (paper line 1220). -/
def iPoly : R[X] :=
  C (12 * p.Q ^ 4 * p.E ^ 4) * Ap p ^ 2 * Bp p ^ 2 + C (48 * p.Q ^ 2 * p.E ^ 2) * X ^ 5 * Bp p
    + P₂ p ^ 2

/-- `j₄ = T⁹ J₄` as a polynomial in `T` (paper line 1220). -/
def jPoly : R[X] :=
  C (72 * p.Q ^ 4 * p.E ^ 4) * Ap p ^ 2 * Bp p ^ 2 * P₂ p
    + X ^ 5 * (C (-144 * p.Q ^ 2 * p.E ^ 2) * P₂ p * Bp p
      - C (432 * p.Q ^ 2 * p.E ^ 4) * Ap p * Bp p ^ 2
      - C (432 * p.Q ^ 6 * p.E ^ 4) * Ap p * Bp p ^ 2)
    - 2 * P₂ p ^ 3

/-- The paper's open condition (lines 1220–1222): both degree bounds are attained and the
resultant of `i` and `j₄` does not vanish. -/
def disc : R := (iPoly p).coeff 12 * (jPoly p).coeff 18 * resultant (iPoly p) (jPoly p) 12 18

theorem natDegree_xT_le : (xT p).natDegree ≤ 2 := by
  unfold xT; compute_degree

theorem natDegree_yT_le : (yT p).natDegree ≤ 2 := by
  unfold yT; compute_degree

theorem natDegree_Ap_le : (Ap p).natDegree ≤ 4 := by
  unfold Ap xT; compute_degree

theorem natDegree_Bp_le : (Bp p).natDegree ≤ 2 := by
  unfold Bp yT; compute_degree

theorem natDegree_P₂_le : (P₂ p).natDegree ≤ 6 := by
  unfold P₂ Ap Bp xT yT; compute_degree

/-- `i = T⁶ I` has degree at most 12 (paper line 1220). -/
theorem natDegree_iPoly_le : (iPoly p).natDegree ≤ 12 := by
  unfold iPoly P₂ Ap Bp xT yT; compute_degree

/-- `j₄ = T⁹ J₄` has degree at most 18 (paper line 1220). -/
theorem natDegree_jPoly_le : (jPoly p).natDegree ≤ 18 := by
  unfold jPoly P₂ Ap Bp xT yT; compute_degree

end Defs

section Field

variable {F : Type*} [Field F]

/-- The parameters in a field, with their inverses. -/
def Params.ofField (q Q h H' : F) : Params F :=
  ⟨q, q⁻¹, (q ^ 2 - 1)⁻¹, h, h⁻¹, Q, Q⁻¹, (Q ^ 2 - 1)⁻¹, H', H'⁻¹⟩

variable {q Q h H' T : F}

theorem x₀_eq (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) :
    Certificate.x₀ q h = (Params.ofField q Q h H').x₀ := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h3 : 4 - (q + q⁻¹) ^ 2 = -((q ^ 2 - 1) ^ 2 / q ^ 2) := by field_simp; ring
  simp only [Certificate.x₀, Certificate.tr, Params.x₀, Params.ofField, h3]
  field_simp

theorem y₀_eq (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) :
    Certificate.y₀ q h = (Params.ofField q Q h H').y₀ := by
  rw [Certificate.y₀, x₀_eq (Q := Q) (H' := H') hq hq1 hh]
  simp only [Certificate.tr, Params.x₀, Params.y₀, Params.ofField]
  field_simp

theorem b_eq (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) :
    Certificate.b q h = (Params.ofField q Q h H').b := by
  rw [Certificate.b, y₀_eq (Q := Q) (H' := H') h2 hq hq1 hh,
    x₀_eq (Q := Q) (H' := H') hq hq1 hh]
  simp only [Certificate.tr, Params.b, Params.ofField, div_eq_mul_inv]

theorem eval_xT (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hT : T ≠ 0) :
    (xT (Params.ofField q Q h H')).eval T = T * Certificate.x q h T := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [Certificate.x_eq hq hq1, b_eq (Q := Q) (H' := H') h2 hq hq1 hh,
    x₀_eq (Q := Q) (H' := H') hq hq1 hh]
  simp only [xT, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  generalize (Params.ofField q Q h H').b = b
  generalize (Params.ofField q Q h H').x₀ = x0
  simp only [Params.ofField]
  field_simp

theorem eval_yT (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hT : T ≠ 0) :
    (yT (Params.ofField q Q h H')).eval T = T * Certificate.y q h T := by
  have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [Certificate.y_eq hq hq1, b_eq (Q := Q) (H' := H') h2 hq hq1 hh,
    y₀_eq (Q := Q) (H' := H') h2 hq hq1 hh]
  simp only [yT, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  generalize (Params.ofField q Q h H').b = b
  generalize (Params.ofField q Q h H').y₀ = y0
  simp only [Params.ofField]
  field_simp

theorem eval_Ap (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hT : T ≠ 0) :
    (Ap (Params.ofField q Q h H')).eval T = T ^ 2 * Certificate.A q h T := by
  simp only [Ap, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_xT h2 hq hq1 hh hT,
    Certificate.A]
  ring

theorem eval_Bp (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0)
    (hT : T ≠ 0) :
    (Bp (Params.ofField q Q h H')).eval T = T * Certificate.B q Q h H' T := by
  simp only [Bp, eval_sub, eval_mul, eval_C, eval_X, eval_ofNat, eval_yT h2 hq hq1 hh hT,
    Certificate.B, Certificate.tr]
  simp only [Params.ofField]
  field_simp
  ring

/-- `i(T) = T⁶ I` (paper line 1220). -/
theorem eval_iPoly (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0)
    (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0) (hT : T ≠ 0) :
    (iPoly (Params.ofField q Q h H')).eval T = T ^ 6 * Certificate.invI q Q h H' T := by
  have h1 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  have hA : Certificate.A q h T = (Ap (Params.ofField q Q h H')).eval T / T ^ 2 := by
    rw [eval_Ap h2 hq hq1 hh hT]; field_simp
  have hB : Certificate.B q Q h H' T = (Bp (Params.ofField q Q h H')).eval T / T := by
    rw [eval_Bp h2 hq hq1 hh hH hT]; field_simp
  simp only [Certificate.invI, Certificate.quarticI, Certificate.a₄, Certificate.a₃,
    Certificate.a₂, Certificate.a₁, Certificate.a₀, Certificate.α_eq hQ hQ1,
    Certificate.β_eq hQ hQ1, Certificate.γ_eq hQ hQ1, Certificate.ε_eq hQ hQ1, hA, hB]
  simp only [iPoly, P₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  generalize (Ap (Params.ofField q Q h H')).eval T = a
  generalize (Bp (Params.ofField q Q h H')).eval T = b
  simp only [Params.ofField]
  field_simp
  ring

/-- `j₄(T) = T⁹ J₄` (paper line 1220). -/
theorem eval_jPoly (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0)
    (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0) (hT : T ≠ 0) :
    (jPoly (Params.ofField q Q h H')).eval T = T ^ 9 * Certificate.invJ q Q h H' T := by
  have h1 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  have hA : Certificate.A q h T = (Ap (Params.ofField q Q h H')).eval T / T ^ 2 := by
    rw [eval_Ap h2 hq hq1 hh hT]; field_simp
  have hB : Certificate.B q Q h H' T = (Bp (Params.ofField q Q h H')).eval T / T := by
    rw [eval_Bp h2 hq hq1 hh hH hT]; field_simp
  simp only [Certificate.invJ, Certificate.quarticJ, Certificate.a₄, Certificate.a₃,
    Certificate.a₂, Certificate.a₁, Certificate.a₀, Certificate.α_eq hQ hQ1,
    Certificate.β_eq hQ hQ1, Certificate.γ_eq hQ hQ1, Certificate.ε_eq hQ hQ1, hA, hB]
  simp only [jPoly, P₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  generalize (Ap (Params.ofField q Q h H')).eval T = a
  generalize (Bp (Params.ofField q Q h H')).eval T = b
  simp only [Params.ofField]
  field_simp
  ring

/-! ### Naturality -/

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : Params R)

theorem x₀_map : (p.map φ).x₀ = φ p.x₀ := by simp [Params.x₀, Params.map, map_ofNat]

theorem y₀_map : (p.map φ).y₀ = φ p.y₀ := by simp [Params.y₀, Params.map, map_ofNat]

theorem b_map : (p.map φ).b = φ p.b := by
  simp only [Params.b, x₀_map, y₀_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem xT_map : (xT p).map φ = xT (p.map φ) := by
  simp only [xT, x₀_map, b_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem yT_map : (yT p).map φ = yT (p.map φ) := by
  simp only [yT, y₀_map, b_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem Ap_map : (Ap p).map φ = Ap (p.map φ) := by
  simp only [Ap, ← xT_map]; simp [map_ofNat, Polynomial.map_ofNat]

theorem Bp_map : (Bp p).map φ = Bp (p.map φ) := by
  simp only [Bp, ← yT_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem P₂_map : (P₂ p).map φ = P₂ (p.map φ) := by
  simp only [P₂, ← Ap_map, ← Bp_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem iPoly_map : (iPoly p).map φ = iPoly (p.map φ) := by
  simp only [iPoly, ← Ap_map, ← Bp_map, ← P₂_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem jPoly_map : (jPoly p).map φ = jPoly (p.map φ) := by
  simp only [jPoly, ← Ap_map, ← Bp_map, ← P₂_map]; simp [Params.map, map_ofNat, Polynomial.map_ofNat]

theorem disc_map : disc (p.map φ) = φ (disc p) := by
  rw [disc, ← iPoly_map, ← jPoly_map, coeff_map, coeff_map, resultant_map_map, disc, map_mul,
    map_mul]

end Naturality

/-! ### Rational functions -/

theorem eval_map_C_X (P : F[X]) :
    (P.map (RatFunc.C (K := F))).eval RatFunc.X = algebraMap F[X] (RatFunc F) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [← C_mul_X_pow_eq_monomial, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

theorem ofField_map_C (q Q h H' : F) :
    (Params.ofField q Q h H').map (RatFunc.C (K := F)) =
      Params.ofField (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') := by
  simp [Params.map, Params.ofField, map_inv₀]

section RatFunc

variable (h2 : (2 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1)
  (hh : h ≠ 0) (hH : H' ≠ 0)
include h2 hq hq1 hQ hQ1 hh hH

/-- `T⁶ I = i` in `F(T)` (paper line 1220). -/
theorem X_pow_mul_invI :
    algebraMap F[X] (RatFunc F) (iPoly (Params.ofField q Q h H')) =
      RatFunc.X ^ 6 * Certificate.invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H')
        RatFunc.X := by
  have hC : ∀ a : F, a ≠ 0 → RatFunc.C a ≠ 0 := fun a ha =>
    (map_ne_zero (RatFunc.C (K := F))).mpr ha
  have hC1 : ∀ a : F, a ^ 2 ≠ 1 → RatFunc.C a ^ 2 ≠ 1 := fun a ha h => ha (by
    apply RatFunc.C_injective; simpa using h)
  rw [← eval_iPoly (by rw [← map_ofNat (RatFunc.C (K := F)) 2]; exact hC 2 h2) (hC q hq) (hC1 q hq1) (hC Q hQ) (hC1 Q hQ1) (hC h hh)
    (hC H' hH) RatFunc.X_ne_zero, ← ofField_map_C, ← iPoly_map, eval_map_C_X]

/-- `T⁹ J₄ = j₄` in `F(T)` (paper line 1220). -/
theorem X_pow_mul_invJ :
    algebraMap F[X] (RatFunc F) (jPoly (Params.ofField q Q h H')) =
      RatFunc.X ^ 9 * Certificate.invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H')
        RatFunc.X := by
  have hC : ∀ a : F, a ≠ 0 → RatFunc.C a ≠ 0 := fun a ha =>
    (map_ne_zero (RatFunc.C (K := F))).mpr ha
  have hC1 : ∀ a : F, a ^ 2 ≠ 1 → RatFunc.C a ^ 2 ≠ 1 := fun a ha h => ha (by
    apply RatFunc.C_injective; simpa using h)
  rw [← eval_jPoly (by rw [← map_ofNat (RatFunc.C (K := F)) 2]; exact hC 2 h2) (hC q hq) (hC1 q hq1) (hC Q hQ) (hC1 Q hQ1) (hC h hh)
    (hC H' hH) RatFunc.X_ne_zero, ← ofField_map_C, ← jPoly_map, eval_map_C_X]

end RatFunc

/-- If `T⁶ I = i` and `T⁹ J₄ = j₄` with `i, j₄` coprime polynomials of degrees 12 and 18, then
`4I³ - J₄² ≠ 0` and `j = 1728 · 4I³/(4I³ - J₄²)` in lowest terms has numerator of degree 36 and
denominator of degree at most 36 (paper lines 1220–1221, 1239–1240). -/
theorem j_degree_of_coprime (h6 : (6 : F) ≠ 0) {i j : F[X]} {I J : RatFunc F}
    (hI : algebraMap F[X] (RatFunc F) i = RatFunc.X ^ 6 * I)
    (hJ : algebraMap F[X] (RatFunc F) j = RatFunc.X ^ 9 * J)
    (hc : IsCoprime i j) (hdi : i.natDegree = 12) (hdj : j.natDegree = 18) :
    4 * I ^ 3 - J ^ 2 ≠ 0 ∧
    (1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2)).num.natDegree = 36 ∧
    (1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2)).denom.natDegree ≤ 36 := by
  have h2 : (2 : F) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
  have h3 : (3 : F) ≠ 0 := fun h => h6 (by linear_combination 2 * h)
  have h6912 : (6912 : F) ≠ 0 := by
    have : (6912 : F) = 2 ^ 8 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have hX : (RatFunc.X : RatFunc F) ^ 18 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : algebraMap F[X] (RatFunc F) (6912 * i ^ 3) = RatFunc.X ^ 18 * (1728 * (4 * I ^ 3)) := by
    rw [map_mul, map_pow, hI, map_ofNat]; ring
  have e2 : algebraMap F[X] (RatFunc F) (4 * i ^ 3 - j ^ 2) =
      RatFunc.X ^ 18 * (4 * I ^ 3 - J ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_pow, hI, hJ, map_ofNat]; ring
  have hq : 4 * i ^ 3 - j ^ 2 ≠ 0 := by
    intro h0
    have hdvd : i ∣ j ^ 2 := ⟨4 * i ^ 2, by linear_combination -h0⟩
    have hu : IsUnit i := (hc.pow_right (n := 2)).isUnit_of_dvd' dvd_rfl hdvd
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hne : 4 * I ^ 3 - J ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e2
    exact hq ((map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp e2)
  have e : 1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) =
      algebraMap F[X] (RatFunc F) (6912 * i ^ 3) /
        algebraMap F[X] (RatFunc F) (4 * i ^ 3 - j ^ 2) := by
    rw [e1, e2, mul_div_mul_left _ _ hX]
  have hcop : IsCoprime (6912 * i ^ 3) (4 * i ^ 3 - j ^ 2) := by
    have hu : IsUnit (6912 : F[X]) := by
      rw [← C_ofNat]; exact isUnit_C.mpr (IsUnit.mk0 _ h6912)
    rw [isCoprime_mul_unit_left_left hu]
    have h0 : IsCoprime (i ^ 3) (-j ^ 2) := (hc.pow (m := 3) (n := 2)).neg_right
    have := h0.add_mul_left_right 4
    convert this using 1
    ring
  obtain ⟨hn, hd⟩ := Certificate.natDegree_num_denom_of_isCoprime hcop hq
  refine ⟨hne, ?_, ?_⟩
  · rw [e, hn, ← C_ofNat, natDegree_C_mul h6912, natDegree_pow, hdi]
  · rw [e, hd]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 ^ 2 := by norm_num
        rw [this]; exact pow_ne_zero _ h2
      rw [← C_ofNat, natDegree_C_mul h4, natDegree_pow, hdi]
    · rw [natDegree_pow, hdj]

/-- **The open condition suffices** (paper lines 1220–1222). Over a field in which `6 ≠ 0`, if
the parameters are nondegenerate and `disc ≠ 0` (both degree bounds attained and the resultant of
`i, j₄` nonzero), then `4I³ - J₄² ≠ 0` and the `j`-invariant has degree 36. -/
theorem j_degree_of_disc_ne_zero (h6 : (6 : F) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0)
    (hQ1 : Q ^ 2 ≠ 1) (hh : h ≠ 0) (hH : H' ≠ 0) (hd : disc (Params.ofField q Q h H') ≠ 0) :
    4 * Certificate.invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H')
        (RatFunc.X : RatFunc F) ^ 3 -
      Certificate.invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 2
        ≠ 0 ∧
    (External.jInvariant q Q h H').num.natDegree = 36 ∧
    (External.jInvariant q Q h H').denom.natDegree ≤ 36 := by
  have h2 : (2 : F) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
  set p := Params.ofField q Q h H'
  have hi0 : (iPoly p).coeff 12 ≠ 0 := fun h0 => hd (by simp [disc, h0])
  have hj0 : (jPoly p).coeff 18 ≠ 0 := fun h0 => hd (by simp [disc, h0])
  have hr : resultant (iPoly p) (jPoly p) 12 18 ≠ 0 := fun h0 => hd (by simp [disc, h0])
  have hdi : (iPoly p).natDegree = 12 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iPoly_le p) hi0
  have hdj : (jPoly p).natDegree = 18 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jPoly_le p) hj0
  have hc : IsCoprime (iPoly p) (jPoly p) := by
    by_contra hnc
    apply hr
    have := (resultant_eq_zero_iff (f := iPoly p) (g := jPoly p)).mpr
      ⟨Or.inl (fun h0 => by simp [h0] at hdi), hnc⟩
    rwa [hdi, hdj] at this
  exact j_degree_of_coprime h6 (X_pow_mul_invI h2 hq hq1 hQ hQ1 hh hH)
    (X_pow_mul_invJ h2 hq hq1 hQ hQ1 hh hH) hc hdi hdj

end Field

end ExoticS4.Characters.Generic
