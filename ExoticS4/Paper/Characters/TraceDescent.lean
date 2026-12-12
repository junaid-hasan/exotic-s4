module

public import ExoticS4.Paper.Characters.Trace
import ExoticS4.Paper.Characters.RationalSpecialization
public import TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Recovering signed traces on the original parameter curve

At X 1292–1308 the representations live over an algebraic closure, while their
squared traces are regular on an open of the rational parameter line. Once
the two generator signs are fixed, (3.8) gives the product trace in the
original function field. Its square controls regularity even at zeros of the
denominator in that formula.
-/

public section

open TauCeti.RationalSpecialization

namespace ExoticS4.Characters

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

/-- A rational function is regular at a point if its square is regular there. -/
theorem regularAt_of_square {f : RatFunc L} {s : L} (h : (f ^ 2).denom.eval s ≠ 0) :
    f.denom.eval s ≠ 0 := by
  let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C s)
  have he (r : RatFunc L) : r.denom.eval s ≠ 0 ↔ 0 ≤ P.ord r :=
    mem_regularSubring_iff.symm.trans
      (mem_regularSubring_iff_mem_integers.trans P.mem_integers_iff_ord_nonneg)
  apply (he f).mpr
  have H := (he _).mp h
  rw [P.ord_pow] at H
  omega

/-- Descend the signed product trace of two matrices from the generic splitting field.
The recovered function is regular on the whole open and has the prescribed value at
the pin. Only the product of the two signed generator traces at the pin must be nonzero. -/
theorem exists_regular_product_trace (g h : SL₂ E) (g₀ h₀ : SL₂ L)
    (x y p m : RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hx : algebraMap (RatFunc L) E x = tr g) (hy : algebraMap (RatFunc L) E y = tr h)
    (hp : algebraMap (RatFunc L) E p = tr (g * h) ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (g * h⁻¹) ^ 2)
    (hreg : ∀ a ∈ U, x.denom.eval a ≠ 0 ∧ y.denom.eval a ≠ 0 ∧
      p.denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0)
    (hpin : x.eval (RingHom.id L) s = tr g₀ ∧ y.eval (RingHom.id L) s = tr h₀ ∧
      p.eval (RingHom.id L) s = tr (g₀ * h₀) ^ 2 ∧ m.eval (RingHom.id L) s = tr (g₀ * h₀⁻¹) ^ 2)
    (hxy : 2 * tr g₀ * tr h₀ ≠ 0) :
    ∃ z : RatFunc L, algebraMap (RatFunc L) E z = tr (g * h) ∧ z ^ 2 = p ∧
      (∀ a ∈ U, z.denom.eval a ≠ 0) ∧ z.eval (RingHom.id L) s = tr (g₀ * h₀) := by
  let S := regularSubring s
  obtain ⟨rx, ry, rp, rm⟩ := hreg s hs
  let X : S := ⟨x, mem_regularSubring_iff.mpr rx⟩
  let Y : S := ⟨y, mem_regularSubring_iff.mpr ry⟩
  let P : S := ⟨p, mem_regularSubring_iff.mpr rp⟩
  let M : S := ⟨m, mem_regularSubring_iff.mpr rm⟩
  have hd : 2 * x * y ≠ 0 := by
    intro hz
    have H : 2 * X * Y = 0 := Subtype.ext hz
    have H' := congrArg (regularEval s) H
    rw [map_mul, map_mul, map_ofNat, map_zero] at H'
    exact hxy (by simpa only [X, Y, regularEval_apply, hpin.1, hpin.2.1] using H')
  let z := (x ^ 2 * y ^ 2 + p - m) / (2 * x * y)
  have hrel : 2 * x * y * z = x ^ 2 * y ^ 2 + p - m := by
    rw [mul_comm, div_mul_cancel₀ _ hd]
  let φ := algebraMap (RatFunc L) E
  have hz : φ z = tr (g * h) := by
    apply mul_left_cancel₀ ((map_ne_zero φ).mpr hd)
    rw [← map_mul, hrel]
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, φ, hx, hy, hp, hm]
    exact (sq_trace_identity g h).symm
  have hsq : z ^ 2 = p := φ.injective (by rw [map_pow, hz]; exact hp.symm)
  have hzr (a : L) (ha : a ∈ U) : z.denom.eval a ≠ 0 := by
    apply regularAt_of_square
    rw [hsq]
    exact (hreg a ha).2.2.1
  refine ⟨z, hz, hsq, hzr, ?_⟩
  let Z : S := ⟨z, mem_regularSubring_iff.mpr (hzr s hs)⟩
  have H : 2 * X * Y * Z = X ^ 2 * Y ^ 2 + P - M := Subtype.ext hrel
  have H' := congrArg (regularEval s) H
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, regularEval_apply,
    X, Y, P, M, Z, hpin.1, hpin.2.1, hpin.2.2.1, hpin.2.2.2] at H'
  exact mul_left_cancel₀ hxy (H'.trans (sq_trace_identity g₀ h₀).symm)

/-- The signed coordinate on bar 45 descends, specializes with its sign, and satisfies
the third matching equation over the original rational parameter field. -/
theorem exists_regular_bar45_coordinate (g h : SL₂ E) (g₀ h₀ : SL₂ L)
    (X x Y p m : RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hX : algebraMap (RatFunc L) E X = tr g) (hx : algebraMap (RatFunc L) E x = tr h)
    (hY : algebraMap (RatFunc L) E Y = tr (g * h * g⁻¹ * h⁻¹))
    (hp : algebraMap (RatFunc L) E p = tr (g * h) ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (g * h⁻¹) ^ 2)
    (hreg : ∀ a ∈ U, X.denom.eval a ≠ 0 ∧ x.denom.eval a ≠ 0 ∧
      p.denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0)
    (hpin : X.eval (RingHom.id L) s = tr g₀ ∧ x.eval (RingHom.id L) s = tr h₀ ∧
      p.eval (RingHom.id L) s = tr (g₀ * h₀) ^ 2 ∧ m.eval (RingHom.id L) s = tr (g₀ * h₀⁻¹) ^ 2)
    (hXx : 2 * tr g₀ * tr h₀ ≠ 0) :
    ∃ Z : RatFunc L, algebraMap (RatFunc L) E Z = 2 * tr (g * h) - tr g * tr h ∧
      (∀ a ∈ U, Z.denom.eval a ≠ 0) ∧
      Z.eval (RingHom.id L) s = 2 * tr (g₀ * h₀) - tr g₀ * tr h₀ ∧
      Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2) := by
  obtain ⟨z, hz, _, hzr, hzs⟩ := exists_regular_product_trace g h g₀ h₀ X x p m U hs
    hX hx hp hm hreg hpin hXx
  refine ⟨2 * z - X * x, by simp only [map_sub, map_mul, map_ofNat, hz, hX, hx], ?_, ?_, ?_⟩
  · intro a ha
    apply mem_regularSubring_iff.mp
    exact sub_mem (mul_mem (natCast_mem _ 2) (mem_regularSubring_iff.mpr (hzr a ha)))
      (mul_mem (mem_regularSubring_iff.mpr (hreg a ha).1)
        (mem_regularSubring_iff.mpr (hreg a ha).2.1))
  · let z' : regularSubring s := ⟨z, mem_regularSubring_iff.mpr (hzr s hs)⟩
    let X' : regularSubring s := ⟨X, mem_regularSubring_iff.mpr (hreg s hs).1⟩
    let x' : regularSubring s := ⟨x, mem_regularSubring_iff.mpr (hreg s hs).2.1⟩
    have he : ((2 * z' - X' * x' : regularSubring s) : RatFunc L) = 2 * z - X * x := by
      push_cast
      rfl
    rw [← he, ← regularEval_apply]
    simp only [map_sub, map_mul, map_ofNat, regularEval_apply, z', X', x', hzs, hpin.1, hpin.2.1]
  · apply (algebraMap (RatFunc L) E).injective
    simp only [map_pow, map_sub, map_add, map_mul, map_ofNat, hz, hX, hx, hY, trace_commutator]
    ring

/-- On the second knot bar the signed traces of the product and the second meridian
are fixed first. The free basis `(g*h,h⁻¹)` then recovers the first meridian over the
same field, with the same regularity and its prescribed specialization. -/
theorem exists_regular_second_bar_meridian (g h : SL₂ E) (g₀ h₀ : SL₂ L)
    (C Y p m : RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hC : algebraMap (RatFunc L) E C = tr (g * h)) (hY : algebraMap (RatFunc L) E Y = tr h)
    (hp : algebraMap (RatFunc L) E p = tr g ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (g * h * h) ^ 2)
    (hreg : ∀ a ∈ U, C.denom.eval a ≠ 0 ∧ Y.denom.eval a ≠ 0 ∧
      p.denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0)
    (hpin : C.eval (RingHom.id L) s = tr (g₀ * h₀) ∧ Y.eval (RingHom.id L) s = tr h₀ ∧
      p.eval (RingHom.id L) s = tr g₀ ^ 2 ∧ m.eval (RingHom.id L) s = tr (g₀ * h₀ * h₀) ^ 2)
    (hCY : 2 * tr (g₀ * h₀) * tr h₀ ≠ 0) :
    ∃ X : RatFunc L, algebraMap (RatFunc L) E X = tr g ∧ X ^ 2 = p ∧
      (∀ a ∈ U, X.denom.eval a ≠ 0) ∧ X.eval (RingHom.id L) s = tr g₀ := by
  simpa only [mul_inv_cancel_right, tr_inv, inv_inv] using
    (exists_regular_product_trace (g * h) h⁻¹ (g₀ * h₀) h₀⁻¹ C Y p m U hs hC
      (by simpa using hY) (by simpa using hp) (by simpa using hm) hreg
      (by simpa using hpin) (by simpa using hCY))

/-- The four squared traces used in (3.8) and the projective Fricke formula. -/
@[expose] def freePairTraceSquares {K : Type*} [Field K] (g h : SL₂ K) : Fin 4 → K :=
  ![tr g ^ 2, tr h ^ 2, tr (g * h) ^ 2, tr (g * h⁻¹) ^ 2]

private noncomputable def externalTracePolynomial (b : L) : MvPolynomial (Fin 4) L :=
  open MvPolynomial in
  2 + C b * (X 0 + X 1 - 4 + C (2 : L)⁻¹ * (X 2 + X 3 - X 0 * X 1))

private theorem eval_externalTracePolynomial {K : Type*} [Field K] (φ : L →+* K)
    (h2 : (2 : K) ≠ 0) (b : L) (g h : SL₂ K) :
    MvPolynomial.eval₂ φ (freePairTraceSquares g h) (externalTracePolynomial b) =
      2 + φ b * (tr (g * h * g⁻¹ * h⁻¹) - 2) := by
  simp only [externalTracePolynomial, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_ofNat, map_inv₀, map_ofNat, freePairTraceSquares,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply]
  field_simp [h2]
  linear_combination -(φ b) * trace_commutator_sq g h

/-- All three signed external-circle functions are obtained from regular squared traces
before choosing generator signs. For a knot bar take `b` to be its constant longitude
coefficient squared, and for bar 45 take `b = 1`. -/
theorem exists_regular_external_circle_trace (g h : SL₂ E) (g₀ h₀ : SL₂ L) (b : L)
    (h2 : (2 : L) ≠ 0) (r : Fin 4 → RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hr : ∀ i, algebraMap (RatFunc L) E (r i) = freePairTraceSquares g h i)
    (hreg : ∀ a ∈ U, ∀ i, (r i).denom.eval a ≠ 0)
    (hpin : ∀ i, (r i).eval (RingHom.id L) s = freePairTraceSquares g₀ h₀ i) :
    ∃ w : RatFunc L, algebraMap (RatFunc L) E w =
        2 + algebraMap (RatFunc L) E (RatFunc.C b) * (tr (g * h * g⁻¹ * h⁻¹) - 2) ∧
      (∀ a ∈ U, w.denom.eval a ≠ 0) ∧
      w.eval (RingHom.id L) s = 2 + b * (tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) - 2) := by
  let φ := algebraMap (RatFunc L) E
  let P := externalTracePolynomial b
  refine ⟨MvPolynomial.eval₂ RatFunc.C r P, ?_, ?_, ?_⟩
  · have h2' : (2 : E) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using ((φ.comp RatFunc.C).injective.ne h2)
    rw [MvPolynomial.hom_eval₂]
    change MvPolynomial.eval₂ (φ.comp RatFunc.C) (φ ∘ r) P = _
    rw [show φ ∘ r = freePairTraceSquares g h from funext hr]
    exact eval_externalTracePolynomial _ h2' _ _ _
  · intro a ha
    simpa only [RingHom.comp_id, Polynomial.eval₂_id] using
      (eval₂_ratFunc_specialize (RingHom.id L) a r (by simpa using hreg a ha) P).1
  · have H := (eval₂_ratFunc_specialize (RingHom.id L) s r (by simpa using hreg s hs) P).2
    simp only [RingHom.comp_id, hpin] at H
    exact H.trans (eval_externalTracePolynomial (RingHom.id L) h2 b g₀ h₀)

/-- On the first knot bar the signed product equals the prescribed constant once its
square is constant and its sign is fixed at the pin. -/
theorem eq_constant_of_square_and_specialization {z : RatFunc L} {s c : L}
    (hsq : z ^ 2 = RatFunc.C (c ^ 2)) (hpin : z.eval (RingHom.id L) s = c) :
    z = RatFunc.C c := by
  rw [map_pow] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · rw [← map_neg] at h
    rw [h, RatFunc.eval_C, RingHom.id_apply] at hpin
    simpa only [hpin] using h

/-- Identify the polynomially recovered external circle on either knot bar with
the actual commutator with its longitude, using the commuting-matrix decomposition. -/
theorem longitude_external_circle_eq {K : Type*} [Field K] (g h lam : SL₂ K) (α β : K)
    (hlam : lam.val = α • 1 + β • (g.val * h.val)) :
    tr (g * lam * g⁻¹ * lam⁻¹) = 2 + β ^ 2 * (tr (g * h * g⁻¹ * h⁻¹) - 2) := by
  rw [trace_commutator_longitude g h lam α β hlam, trace_commutator]
  ring

end ExoticS4.Characters
