module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Counting usable points on the mod-41 pin slice

The trace tests in X l.1537–1545 discard every value in a proper subfield of the
test field. The degree is measured over the prime field, even when the slice
has been defined over a larger common constant field.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Finset Polynomial

private theorem sum_prime_powers_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (∑ r ∈ range m, p ^ (r + 1)) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ']
    have hmul : 2 * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hp
    omega

open scoped Classical in
private theorem card_prime_frobenius_fixed {p : ℕ} (hp : 2 ≤ p) (E : Type*) [Field E] [Fintype E]
    (r : ℕ) :
    (univ.filter fun a : E ↦ a ^ p ^ (r + 1) = a).card ≤ p ^ (r + 1) := by
  classical
  have hdeg : 1 < p ^ (r + 1) := one_lt_pow₀ (by omega) (by omega)
  refine (card_le_degree_of_subset_roots (p := (X : E[X]) ^ p ^ (r + 1) - X) ?_).trans_eq
    (natDegree_X_pow_sub_X hdeg)
  intro a ha
  simp only [mem_val, mem_filter, mem_univ, true_and] at ha
  simpa [Polynomial.mem_roots (X_pow_sub_X_ne_zero hdeg), IsRoot, sub_eq_zero] using ha

private theorem pow_eq_of_mem_proper_subfield_of_prime {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Fintype E]
    [CharP E p] {N : ℕ} (hE : Fintype.card E = p ^ N) {S : Subfield E}
    (hS : S ≠ ⊤) {a : E} (ha : a ∈ S) :
    ∃ r ∈ range (N / 2), a ^ p ^ (r + 1) = a := by
  let : Fintype S := Fintype.ofFinite S
  let : CharP S p := Subfield.charP S p
  obtain ⟨r, _, hr⟩ := FiniteField.card S p
  have hcardlt : Fintype.card S < Fintype.card E := by
    apply Fintype.card_lt_of_injective_not_surjective S.subtype S.subtype.injective
    intro hsurj
    exact hS (top_unique fun x _ ↦ by
      obtain ⟨y, rfl⟩ := hsurj x
      exact y.property)
  have hcard : Fintype.card E = Fintype.card S ^ Module.finrank S E :=
    Module.card_eq_pow_finrank
  have hdeg : 2 ≤ Module.finrank S E := by
    have hpos : 0 < Module.finrank S E := Module.finrank_pos
    by_contra! h
    have he : Module.finrank S E = 1 := by omega
    rw [he, pow_one] at hcard
    exact hcardlt.ne hcard.symm
  have hN : (r : ℕ) * Module.finrank S E = N := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    change p ^ ((r : ℕ) * Module.finrank S E) = p ^ N
    rw [Nat.pow_mul, ← hr, ← hcard, hE]
  have hbound : 2 * (r : ℕ) ≤ N := by
    rw [← hN, mul_comm 2]
    exact Nat.mul_le_mul_left _ hdeg
  have hrpos : 0 < (r : ℕ) := r.prop
  have hindex : (r : ℕ) - 1 + 1 = (r : ℕ) := by omega
  refine ⟨(r : ℕ) - 1, mem_range.mpr (by omega), ?_⟩
  rw [hindex, ← hr]
  exact congrArg S.subtype (FiniteField.pow_card (⟨a, ha⟩ : S))

open scoped Classical in
/-- The union of all proper subfields of a characteristic-`p` test field has at most
`2√q` elements (X l.1539–1543). This includes subfields that omit the constants of the slice. -/
theorem card_nongenerating_mod_prime_le {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [CharP E p] :
    ((univ.filter fun a : E ↦ Subfield.closure {a} ≠ ⊤).card : ℝ) ≤
      2 * Real.sqrt (Fintype.card E) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨N, _, hN⟩ := FiniteField.card E p
  let fixed (r : ℕ) := univ.filter (fun a : E ↦ a ^ p ^ (r + 1) = a)
  have hsub : (univ.filter fun a : E ↦ Subfield.closure {a} ≠ ⊤) ⊆
      (range ((N : ℕ) / 2)).biUnion fixed := by
    intro a ha
    obtain ⟨r, hr, he⟩ := pow_eq_of_mem_proper_subfield_of_prime (p := p) hN (mem_filter.mp ha).2
      (Subfield.subset_closure (Set.mem_singleton a))
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hcard := (card_le_card hsub).trans
    (card_biUnion_le.trans ((sum_le_sum fun r _ ↦ card_prime_frobenius_fixed hp2 E r).trans
      (sum_prime_powers_le hp2 ((N : ℕ) / 2))))
  have hpower : (p ^ ((N : ℕ) / 2)) ^ 2 ≤ Fintype.card E := by
    rw [← Nat.pow_mul, hN]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsqrt : (p ^ ((N : ℕ) / 2) : ℝ) ≤ Real.sqrt (Fintype.card E) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast hpower
  exact (by exact_mod_cast hcard : _ ≤ (2 : ℝ) * p ^ ((N : ℕ) / 2)).trans
    (mul_le_mul_of_nonneg_left hsqrt (by norm_num))

open scoped Classical in
/-- The union of all proper subfields of a characteristic-41 test field has at most
`2√q` elements (X l.1539–1543). This includes subfields that omit the constants of the slice. -/
theorem card_nongenerating_mod41_le {E : Type*} [Field E] [Fintype E] [CharP E 41] :
    ((univ.filter fun a : E ↦ Subfield.closure {a} ≠ ⊤).card : ℝ) ≤
      2 * Real.sqrt (Fintype.card E) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_nongenerating_mod_prime_le (p := 41)

open scoped Classical in
open scoped TensorProduct in
/-- A finite free trace chart of rank `d` has at most `d` points above any specified trace
value (X l.1539–1541). Base change to the value's field gives the bound even for an
inseparable trace map. -/
theorem card_pin_trace_fiber_le_finrank {B A E : Type*} [Field B] [CommRing A] [Field E]
    [Algebra B A] [Algebra B[X] A] [IsScalarTower B B[X] A] [Module.Free B[X] A]
    [Module.Finite B[X] A] [Algebra B E] (points : Finset (A →ₐ[B] E)) (a : E) :
    (points.filter fun x ↦ x (algebraMap B[X] A X) = a).card ≤ Module.finrank B[X] A := by
  let : Algebra B[X] E := (aeval a : B[X] →ₐ[B] E).toRingHom.toAlgebra
  let toFiber (x : ↥(points.filter fun x ↦ x (algebraMap B[X] A X) = a)) :
      A →ₐ[B[X]] E :=
    { x.val.toRingHom with
      commutes' := fun p ↦ by
        have h : x.val.comp (IsScalarTower.toAlgHom B B[X] A) = aeval a :=
          Polynomial.algHom_ext ((mem_filter.mp x.property).2.trans (aeval_X a).symm)
        exact DFunLike.congr_fun h p }
  have hinj : Function.Injective toFiber := by
    intro x y h
    apply Subtype.ext
    exact AlgHom.ext fun b ↦ DFunLike.congr_fun h b
  have hcard := Nat.card_le_card_of_injective _ ((AlgHom.liftEquiv B[X] E A E).injective.comp hinj)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard.trans ((card_algHom_le_finrank E (E ⊗[B[X]] A) E).trans_eq
    (Module.finrank_baseChange ..))

open scoped Classical in
/-- X l.1537–1545 (for any prime `p`). If the points of the open slice have the Hasse–Weil lower
estimate with genus `g` and boundary loss `R`, the bounded trace fibers give at least `q / 2 + 1`
usable points for all sufficiently large fields. -/
theorem card_usable_pin_points_of_prime {p : ℕ} [Fact p.Prime] {E P : Type*} [Field E] [Fintype E]
    [CharP E p]
    (points : Finset P) (trace : Fin 6 → P → E) (degree : Fin 6 → ℕ) (g R : ℕ)
    (hfiber : ∀ i a, (points.filter fun x ↦ trace i x = a).card ≤ degree i)
    (hcurve : (Fintype.card E : ℝ) + 1 ≤ points.card + R + 2 * g * Real.sqrt (Fintype.card E))
    (hsize : 16 * (2 * (g : ℝ) + 2 * ∑ i, (degree i : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * (R : ℝ) ≤ Fintype.card E) :
    (Fintype.card E : ℝ) / 2 + 1 ≤
      ((points.filter fun x ↦ ∀ i, Subfield.closure {trace i x} = ⊤).card : ℝ) := by
  classical
  let badValues := univ.filter fun a : E ↦ Subfield.closure {a} ≠ ⊤
  let badAt (i : Fin 6) := points.filter fun x ↦ trace i x ∈ badValues
  let good (x : P) := ∀ i, Subfield.closure {trace i x} = ⊤
  have hbadAt (i : Fin 6) : (badAt i).card ≤ degree i * badValues.card := by
    apply card_le_mul_card_image_of_maps_to (f := trace i) (fun x hx ↦ (mem_filter.mp hx).2)
    intro a _
    apply (card_le_card (t := points.filter fun x ↦ trace i x = a) ?_).trans (hfiber i a)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hsub : points.filter (fun x ↦ ¬good x) ⊆ univ.biUnion badAt := by
    intro x hx
    obtain ⟨hxp, hxg⟩ := mem_filter.mp hx
    obtain ⟨i, hi⟩ := not_forall.mp hxg
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hxp, by simp [badValues, hi]⟩⟩
  have hbad : (points.filter fun x ↦ ¬good x).card ≤ (∑ i, degree i) * badValues.card := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ hbadAt i
  have hbadReal : ((points.filter fun x ↦ ¬good x).card : ℝ) ≤
      (∑ i, (degree i : ℝ)) * badValues.card := by
    exact_mod_cast hbad
  have hbadTotal := hbadReal.trans (mul_le_mul_of_nonneg_left
    (card_nongenerating_mod_prime_le (p := p) (E := E)) (by positivity))
  have hpartition : ((points.filter good).card : ℝ) +
      ((points.filter fun x ↦ ¬good x).card : ℝ) = points.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := points) good
  let K : ℝ := 2 * g + 2 * ∑ i, (degree i : ℝ)
  have hK : 4 * K ≤ Real.sqrt (Fintype.card E) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    calc
      (4 * K) ^ 2 = 16 * K ^ 2 := by ring
      _ ≤ (Fintype.card E : ℝ) := hsize
  have hKq : 4 * (K * Real.sqrt (Fintype.card E)) ≤ Fintype.card E := by
    calc
      _ = (4 * K) * Real.sqrt (Fintype.card E) := by ring
      _ ≤ Real.sqrt (Fintype.card E) * Real.sqrt (Fintype.card E) :=
        mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, Real.sq_sqrt (by positivity)]
  change _ ≤ ((points.filter good).card : ℝ)
  dsimp [K] at hKq
  linarith only [hcurve, hboundary, hKq, hpartition, hbadTotal]

open scoped Classical in
/-- X l.1537–1545. If the points of the open slice have the Hasse–Weil lower estimate
with genus `g` and boundary loss `R`, the bounded trace fibers give at least `q / 2 + 1`
usable points for all sufficiently large fields. The same bound therefore applies in odd
degrees over the common model field. -/
theorem card_usable_pin_points {E P : Type*} [Field E] [Fintype E] [CharP E 41]
    (points : Finset P) (trace : Fin 6 → P → E) (degree : Fin 6 → ℕ) (g R : ℕ)
    (hfiber : ∀ i a, (points.filter fun x ↦ trace i x = a).card ≤ degree i)
    (hcurve : (Fintype.card E : ℝ) + 1 ≤ points.card + R + 2 * g * Real.sqrt (Fintype.card E))
    (hsize : 16 * (2 * (g : ℝ) + 2 * ∑ i, (degree i : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * (R : ℝ) ≤ Fintype.card E) :
    (Fintype.card E : ℝ) / 2 + 1 ≤
      ((points.filter fun x ↦ ∀ i, Subfield.closure {trace i x} = ⊤).card : ℝ) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_usable_pin_points_of_prime (p := 41) points trace degree g R hfiber hcurve hsize
    hboundary

end ExoticS4.Characters.Marking
