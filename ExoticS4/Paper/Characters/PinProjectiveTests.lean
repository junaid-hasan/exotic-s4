module

public import ExoticS4.Paper.Characters.PinSliceTests
public import ExoticS4.Paper.Characters.LargeOrderProjectiveImage
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Projective generation at the selected pin evaluations

The test point estimate of X l.1537–1545 gives individual projective
surjectivity in all six zones by retaining the orders of the four shared
meridians. Each zone uses one of the meridians represented by a word in
that zone.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine
open scoped MatrixGroups

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

variable {B A : Type} [Field B] [Finite B] [CharP B 41] [CommRing A] [Algebra B A]

private theorem trace_eq_add_inv_of_unit_root {R : Type*} [CommRing R] [Nontrivial R]
    (m : SL(2, R)) (z : Rˣ) (hz : m.val.charpoly.IsRoot (z : R)) :
    m.val.trace = (z : R) + (↑z⁻¹ : R) := by
  have h : (z : R) ^ 2 - m.val.trace * (z : R) + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, m.property, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hz
  apply z.isUnit.mul_right_cancel
  rw [add_mul, show (↑z⁻¹ : R) * (z : R) = 1 from z.inv_val]
  linear_combination -h

/-- I.24, X l.1537–1552 (for any prime `p ≥ 41`). Once the open residue model supplies its six
representations and their shared split meridian words, there are at least `q/4+1` evaluations
satisfying the primitive trace test, all four split order tests, and individual projective
surjectivity, for every sufficiently large extension degree. -/
theorem card_pin_projective_tests_of_trace_charts_of_prime {p : ℕ} [Fact p.Prime] (hp : 41 ≤ p)
    {B A : Type} [Field B] [Finite B] [CharP B p] [CommRing A] [Algebra B A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E p]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E p),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) := by
  classical
  have meridianChart' (j : Fin 4) : PinTraceChart.{0, 0, 0} B s
      (((eigenvalue j : A) + (↑(eigenvalue j)⁻¹ : A)) ^ 2) := by
    rw [← trace_eq_add_inv_of_unit_root (meridian j) (eigenvalue j) (hEigen j)]
    exact meridianChart j
  obtain ⟨d₀, hd₀⟩ := card_pin_large_order_tests_of_trace_charts_of_prime (p := p) s trace
    eigenvalue chart meridianChart' g R hcount
  refine ⟨d₀, fun E _ _ _ hd ↦ (hd₀ E hd).trans ?_⟩
  let : Finite (Localization.Away s →ₐ[B] E) := (chart 0).finite_points
  let : CharP E p := charP_of_injective_algebraMap (algebraMap B E).injective p
  have hq : 41 ≤ Nat.card E := hp.trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := p)))
  let U := Localization.Away s
  let eta (j : Fin 4) := Units.map (algebraMap A U).toMonoidHom (eigenvalue j)
  let primitive (x : U →ₐ[B] E) := ∀ i, Subfield.closure {x (algebraMap A U (trace i))} = ⊤
  let Good := {x : U →ₐ[B] E // primitive x ∧ ∀ j, (Fintype.card E).sqrt + 1 <
    orderOf (Units.map x.toRingHom.toMonoidHom (eta j) ^ 2)}
  let Image := {x : U →ₐ[B] E // primitive x ∧ (∀ j, (Fintype.card E).sqrt + 1 <
    orderOf (Units.map x.toRingHom.toMonoidHom (eta j) ^ 2)) ∧ ∀ i, Function.Surjective
    (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp (ρ i))}
  let promote (x : Good) : Image := by
    refine ⟨x.val, x.property.1, x.property.2, fun i ↦ ?_⟩
    let σ := (Matrix.SpecialLinearGroup.map x.val.toRingHom).comp (ρ i)
    let z := Units.map x.val.toRingHom.toMonoidHom (eta (shared i))
    let L : Module.End E (Fin 2 → E) := (σ (word i)).val.mulVecLin
    have hval : L.HasEigenvalue (z : E) := by
      apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      change (σ (word i)).val.mulVecLin.charpoly.IsRoot (z : E)
      rw [Matrix.charpoly_mulVecLin]
      change (((ρ i (word i)).val.map x.val.toRingHom).charpoly).IsRoot (z : E)
      rw [Matrix.charpoly_map]
      apply Polynomial.IsRoot.map
      rw [hWord]
      change (((meridian (shared i)).val.map (algebraMap A U)).charpoly).IsRoot
        (algebraMap A U (eigenvalue (shared i) : A))
      rw [Matrix.charpoly_map]
      exact (hEigen (shared i)).map (algebraMap A U)
    obtain ⟨v, hv⟩ := hval.exists_hasEigenvector
    have horder : (Nat.card E).sqrt + 1 < orderOf (z ^ 2) := by
      rw [Nat.card_eq_fintype_card]
      exact x.property.2 (shared i)
    exact surjective_projective_of_large_meridian (p := p) (by omega) hq σ
      (hOpen E x.val i) (word i) z hv.2 hv.apply_eq_smul horder
  have hpromote : Function.Injective promote :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun y : Image ↦ y.val) h)
  change (Nat.card Good : ℝ) ≤ Nat.card Image
  exact_mod_cast Nat.card_le_card_of_injective promote hpromote

/-- I.24, X l.1537–1552. Once the open residue model supplies its six
representations and their shared split meridian words, there are at least
`q/4+1` evaluations satisfying the primitive trace test, all four split
order tests, and individual projective surjectivity, for every sufficiently
large extension degree.
The no-small-orbit hypothesis is the point and pair exclusion on the open. -/
theorem card_pin_projective_tests_of_trace_charts
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) :=
  card_pin_projective_tests_of_trace_charts_of_prime (p := 41) le_rfl s trace eigenvalue chart
    meridian meridianChart ρ word shared hEigen hWord hOpen g R hcount

/-- The order bound at a selected test point makes its retained meridian
eigenvalue regular, as required by the cycle-face test (X l.1567–1577). -/
theorem meridian_root_sq_ne_one_of_large_order {E : Type*} [Field E] (z : Eˣ)
    (h : (Nat.card E).sqrt + 1 < orderOf (z ^ 2)) : (z : E) ^ 2 ≠ 1 := by
  intro he
  have hu : z ^ 2 = 1 := Units.ext he
  rw [hu, orderOf_one] at h
  omega

/-- At the same distinct odd-degree points as the simultaneous prescriptions,
retain the large split orders of all four meridians, for any prime `p ≥ 41`
(X l.1537–1558, 1591–1603). -/
theorem exists_pin_projective_prescriptions_with_meridian_orders_of_prime {p : ℕ} [Fact p.Prime]
    (hp : 41 ≤ p) {B A : Type} [Field B] [Finite B] [CharP B p] [CommRing A] [Algebra B A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E p]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E p),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R)
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B p (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 < orderOf
          (Units.map (x j).toRingHom.toMonoidHom
            (Units.map (algebraMap A (Localization.Away s)).toMonoidHom (eigenvalue k)) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) :=
  let ⟨d₀, hd₀⟩ := card_pin_projective_tests_of_trace_charts_of_prime (p := p) hp s trace eigenvalue
    chart meridian meridianChart ρ word shared hEigen hWord hOpen g R hcount
  let d := max d₀ minDegree
  let degree (j : Fin m) := 2 * (d + j.val) + 1
  let E (j : Fin m) := FiniteField.Extension B p (degree j)
  letI (j : Fin m) : CharP (E j) p :=
    charP_of_injective_algebraMap (algebraMap B (E j)).injective p
  letI (j : Fin m) : NeZero (2 : E j) :=
    NeZero.of_not_dvd (R := E j) (n := 2) (p := p) (fun hdvd => by
      have := Nat.le_of_dvd (by decide) hdvd; omega)
  let test (j : Fin m) :=
    letI := Fintype.ofFinite (E j)
    have hlarge : d₀ ≤ Module.finrank B (E j) :=
      (FiniteField.finrank_extension B p (degree j)).symm ▸
        (le_max_left d₀ minDegree).trans (show d ≤ 2 * (d + j.val) + 1 by omega)
    have hcard := hd₀ (E j) hlarge
    have hpos := (show (0 : ℝ) < (Fintype.card (E j) : ℝ) / 4 + 1 by positivity).trans_le hcard
    (Nat.card_pos_iff.mp (Nat.cast_pos.mp hpos)).left.some
  have hsize (j : Fin m) : 4 ≤ Nat.card (E j) :=
    (by omega : 4 ≤ p).trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := p)))
  have hinj : Function.Injective (fun j ↦ Nat.card (E j)) :=
    fun {j k} h ↦
      have heq := (FiniteField.natCard_extension B p _).symm.trans
        (h.trans (FiniteField.natCard_extension B p _))
      have hdegree : 2 * (d + j.val) + 1 = 2 * (d + k.val) + 1 :=
        Nat.pow_right_injective Finite.one_lt_card heq
      Fin.ext (by omega)
  ⟨d, le_max_right _ _, fun j ↦ (test j).val, fun j ↦ (test j).property.left,
    fun j k ↦ by
      let := Fintype.ofFinite (E j)
      simpa only [Nat.card_eq_fintype_card] using (test j).property.right.left k,
    fun i ↦ surjective_projective_prescriptions_of_distinct_test_fields E hsize hinj
      (fun j ↦ ((projectiveQuotient (E j)).comp
        (Matrix.SpecialLinearGroup.map (test j).val.toRingHom)).comp (ρ i))
      (fun j ↦ (test j).property.right.right i)⟩

/-- At the same distinct odd-degree points as the simultaneous prescriptions,
retain the large split orders of all four meridians (X l.1537–1558, 1591–1603). -/
theorem exists_pin_projective_prescriptions_with_meridian_orders
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R)
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 < orderOf
          (Units.map (x j).toRingHom.toMonoidHom
            (Units.map (algebraMap A (Localization.Away s)).toMonoidHom (eigenvalue k)) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) :=
  exists_pin_projective_prescriptions_with_meridian_orders_of_prime (p := 41) le_rfl s trace
    eigenvalue chart meridian meridianChart ρ word shared hEigen hWord hOpen g R hcount m minDegree

/-- I.24, X l.1537–1558 and 1591–1603. Choose any finite number of tests on the
opened pin, with arbitrarily large, distinct odd degrees over its field of constants.
All six zone traces generate their test fields. For each zone a single word realizes
any tuple of prescribed projective matrices. The odd degrees preserve the square
classes of constants by `isSquare_at_odd_tests_iff`. -/
theorem exists_pin_projective_prescriptions
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] [Nontrivial A] (s : A)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap A (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (g R : ℕ) (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R)
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) :=
  let ⟨d, hd, x, htrace, _, hword⟩ :=
    exists_pin_projective_prescriptions_with_meridian_orders s trace eigenvalue chart
      meridian meridianChart ρ word shared hEigen hWord hOpen g R hcount m minDegree
  ⟨d, hd, x, htrace, hword⟩

end ExoticS4.Characters.Marking
