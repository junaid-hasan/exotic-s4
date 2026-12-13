module

public import ExoticS4.Paper.Characters.ConcreteMatchedPin
public import ExoticS4.Paper.Characters.ConcretePinExternalRigidity
public import ExoticS4.Paper.Characters.CycleFaceEigenbasis
public import ExoticS4.Paper.Characters.CycleFaceOpen
public import ExoticS4.Paper.Characters.DistinctFieldPrescriptions
public import ExoticS4.Paper.Characters.SL2BaseChange
public import ExoticS4.Paper.Characters.UnconditionalPinTests
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst

/-!
# Cycle-face prescriptions, non-square discriminants, and open avoidance

Connect the mod-41 pin-slice specialization theorems (`UnconditionalPinTests`), the concrete rigid
matched pin (`ConcreteMatchedPin`, `ConcretePinExternalRigidity`), and basis-free meridian
diagonalization (`CycleFaceEigenbasis`) for cycle faces (blueprint I.24; paper X, lines
1471–1473, 1523–1603):

1. **Order-to-regularity implication:** a unit whose square has order exceeding `1` (in particular
   exceeding `√|E| + 1`) satisfies `(u : E) ^ 2 ≠ 1`.
2. **Distinct-field cycle-face trace prescriptions** (X l.1552–1577, 1591–1594):
   given the function-field / finite-type trace and unit-defect hypotheses, for any `N : ℕ`, a
   single zone word realizes arbitrary trace pairs `±(s j, t j)` on the two free edges
   `(w⁻¹, μ * w⁻¹)` simultaneously at `N` distinct odd-degree test fields, without requiring
   manual pre-diagonalization of `μ`.
3. **Two-test non-square cycle-face discriminant products** (X l.1552–1603):
   given the geometric function-field and unit-defect hypotheses, over two distinct odd-degree
   test fields, a zone word produces a discriminant product `d * d'` that is a unit at both test
   primes, splits at test 0, fails to split at test 1, and is a non-square in the geometric
   function field `G`, simultaneously across all four shared meridians.
4. **Concrete rigid matched pin cycle-face Zariski-open avoidance** (X l.1471–1473, 1579–1594):
   base-change and conjugation invariance of `SL₂` Zariski density wire
   `MatchedPinData.dense_constituent` directly into `CycleFaceOpen.exists_word_on_cycleFace_open`
   over every algebraically closed extension `L` of the pin field, eliminating manual
   diagonalization of the cycle word `μ`.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine TauCeti
open scoped MatrixGroups Polynomial

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section OrderRegularity

/-- A unit whose square has multiplicative order strictly greater than `1` is regular:
its square differs from `1` (X l.1567–1577). -/
theorem unit_sq_ne_one_of_one_lt_orderOf {R : Type*} [Monoid R] (u : Rˣ)
    (h : 1 < orderOf (u ^ 2)) : (u : R) ^ 2 ≠ 1 := by
  intro he
  have hu : u ^ 2 = 1 := Units.ext he
  rw [hu, orderOf_one] at h
  exact lt_irrefl 1 h

/-- Order-to-regularity bridge: the large-order bound `(Fintype.card E).sqrt + 1 < orderOf (u ^ 2)`
produced by `UnconditionalPinTests` implies `(u : E) ^ 2 ≠ 1` (X l.1545–1551, 1567–1577). -/
theorem unit_sq_ne_one_of_fintypeCard_sqrt_lt_orderOf {E : Type*} [Monoid E] [Fintype E]
    (u : Eˣ) (h : (Fintype.card E).sqrt + 1 < orderOf (u ^ 2)) : (u : E) ^ 2 ≠ 1 :=
  unit_sq_ne_one_of_one_lt_orderOf u (lt_of_le_of_lt (Nat.le_add_left 1 _) h)

end OrderRegularity

section OddExtensionHelpers

private theorem odd_finrank_oddExtension {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) (j : Fin N) :
    Odd (Module.finrank B (FiniteField.Extension B 41 (2 * (d + j.val) + 1))) := by
  rw [FiniteField.finrank_extension B 41 (2 * (d + j.val) + 1)]
  exact ⟨d + j.val, rfl⟩

private theorem four_le_natCard_oddExtension {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) (j : Fin N) :
    4 ≤ Nat.card (FiniteField.Extension B 41 (2 * (d + j.val) + 1)) := by
  let E := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  exact (by decide : 4 ≤ 41).trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := 41)))

private theorem natCard_oddExtension_injective {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) :
    Function.Injective fun j : Fin N ↦
      Nat.card (FiniteField.Extension B 41 (2 * (d + j.val) + 1)) := by
  intro j k h
  have heq := (FiniteField.natCard_extension B 41 (2 * (d + j.val) + 1)).symm.trans
    (h.trans (FiniteField.natCard_extension B 41 (2 * (d + k.val) + 1)))
  have hdeg : 2 * (d + j.val) + 1 = 2 * (d + k.val) + 1 :=
    Nat.pow_right_injective Finite.one_lt_card heq
  exact Fin.ext (by omega)

private theorem surjective_each_of_surjective_pi {Γ ι : Type*}
    {G : ι → Type*} [∀ j, One (G j)] {f : ∀ j, Γ → G j}
    (hf : Function.Surjective fun w j ↦ f j w) (j : ι) :
    Function.Surjective (f j) := by
  classical
  intro g
  obtain ⟨w, hw⟩ := hf (fun k ↦ if h : k = j then h ▸ g else 1)
  exact ⟨w, by simpa using congrFun hw j⟩

private theorem exists_unconditional_pin_evaluations_on_ring {B A F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field F] [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (N minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i w)) := by
  let U := Localization.Away s
  let ι : A →ₐ[B] U := IsScalarTower.toAlgHom B A U
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (SpecialLinearGroup.map ι.toRingHom).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) =
      SpecialLinearGroup.map (algebraMap A U) (meridian (shared i)) := by
    ext a b
    simp [ρU, ι, hWord i]
  have htestU (i : Fin 6) : IsUnit (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
    change IsUnit (squareWordDefect (SpecialLinearGroup.map ι.toRingHom (ρ i (u i)))
      (SpecialLinearGroup.map ι.toRingHom (ρ i (v i))))
    rw [← map_squareWordDefect]
    exact (htest i).map ι.toRingHom
  have hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : U →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (SpecialLinearGroup.map x.toRingHom)).comp
          (ρU i)).range y) := fun E _ _ _ _ x i y ↦
    two_lt_card_orbit_of_isUnit_squareWordDefect 41 (ρU i) (u i) (v i) (htestU i) x.toRingHom y
  obtain ⟨d, hd, xU, hprim, hord, hsurj⟩ :=
    exists_pin_projective_prescriptions_with_meridian_orders_of_functionField
      (B := B) (C := A) (F := F) hF hex s hs trace eigenvalue chart meridian meridianChart
      ρU word shared hEigen hWordU hOpen N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let ev (j : Fin N) : A →ₐ[B] E j := (xU j).comp ι
  refine ⟨d, hd, ev, fun j i ↦ hprim j i, fun j k ↦ ?_, fun i ↦ ?_⟩
  · have hu : Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (xU j).toRingHom.toMonoidHom
          (Units.map (algebraMap A U).toMonoidHom (eigenvalue k)) :=
      Units.ext rfl
    rw [hu]
    exact hord j k
  · have hmap : (fun w j ↦ projectiveQuotient (E j)
        (SpecialLinearGroup.map (ev j).toRingHom (ρ i w))) =
        (fun w j ↦ projectiveQuotient (E j)
          (SpecialLinearGroup.map (xU j).toRingHom (ρU i w))) := by
      funext w j
      congr 1
    rw [hmap]
    exact hsurj i

end OddExtensionHelpers

section CycleFacePrescriptions

/-- Basis-free form of `DistinctFieldPrescriptions.exists_word_on_cycleFace_distinct_tests`
(X l.1552–1577, 1591–1594). The unit eigenvalue `z i` of `ρ i μ` supplies a determinant-one
eigenbasis over `F i` via `exists_SL2_conj_diagonal_of_unit_root`, and trace invariance under
conjugation returns the prescribed free-edge traces `(s i, t i)` up to simultaneous sign at
each test field without pre-diagonalizing `μ`. -/
theorem exists_word_on_cycleFace_distinct_tests_of_unit_root {Γ ι : Type*} [Group Γ] [Finite ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, NeZero (2 : F i)]
    (hsize : ∀ i, 4 ≤ Nat.card (F i))
    (hcard : Function.Injective fun i ↦ Nat.card (F i))
    (ρ : ∀ i, Γ →* SL(2, F i))
    (hρ : ∀ i, Function.Surjective ((projectiveQuotient (F i)).comp (ρ i)))
    (μ : Γ) (z : ∀ i, (F i)ˣ)
    (hz : ∀ i, (ρ i μ).val.charpoly.IsRoot (z i : F i))
    (hreg : ∀ i, (z i : F i) ^ 2 ≠ 1)
    (s t : ∀ i, F i) :
    ∃ w : Γ, ∀ i,
      (SL2.tr (ρ i w⁻¹) = s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = t i) ∨
      (SL2.tr (ρ i w⁻¹) = -s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = -t i) := by
  choose P hP using fun i ↦ exists_SL2_conj_diagonal_of_unit_root (ρ i μ) (z i) (hz i) (hreg i)
  let σ (i : ι) : Γ →* SL(2, F i) := (MulAut.conj (P i)).toMonoidHom.comp (ρ i)
  have hσ (i : ι) : Function.Surjective ((projectiveQuotient (F i)).comp (σ i)) := by
    let π := projectiveQuotient (F i)
    let basis := MulAut.conj (π (P i))
    intro g
    obtain ⟨v, hv⟩ := hρ i (basis.symm g)
    refine ⟨v, ?_⟩
    calc π (σ i v)
        = basis (π (ρ i v)) := by
          simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            map_mul, map_inv, basis]
      _ = g := hv ▸ basis.apply_symm_apply g
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_distinct_tests F hsize hcard σ hσ μ
    (fun i ↦ (z i : F i)) (fun i ↦ (z i).ne_zero) hreg hP s t
  have htr (i : ι) (g : Γ) : SL2.tr (σ i g) = SL2.tr (ρ i g) := SL2.tr_conj _ _
  exact ⟨w, fun i ↦ by simpa only [htr] using hw i⟩

/-- I.24, X l.1552–1577 and 1591–1594. Distinct-field cycle-face trace prescriptions, given a
normal finite-type affine model `A` of a function field `F` over its exact finite field of
constants `B` of characteristic 41 (`hF`, `hex`), trace charts, unit eigenvalues, and unit
squared-word defects (`htest`).

For any `N` and `minDegree`, there exist `d ≥ minDegree` and evaluations `ev` into the `N`
distinct odd-degree extensions `E j = FiniteField.Extension B 41 (2 * (d + j) + 1)` with
primitive zone-trace generation and large meridian orders such that, for every zone `i`,
meridian index `k`, element `μ : Γ i` having `eigenvalue k` as a root of `(ρ i μ).val.charpoly`,
and arbitrary target trace pairs `(s₀ j, t₀ j) : E j × E j`, a single word `w : Γ i` realizes
`(tr(ρ_j(w⁻¹)), tr(ρ_j(μ * w⁻¹))) = ±(s₀ j, t₀ j)` simultaneously at all `N` test fields. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_functionField {B A F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field F] [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (N minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∀ (s₀ t₀ : ∀ j, E j),
            ∃ w : Γ i, ∀ j,
              let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
              (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
              (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ :=
    exists_unconditional_pin_evaluations_on_ring hF hex s hs trace eigenvalue chart meridian
      meridianChart ρ word shared hEigen hWord u v htest N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let (j : Fin N) : CharP (E j) 41 :=
    charP_of_injective_algebraMap (algebraMap B (E j)).injective 41
  let (j : Fin N) : NeZero (2 : E j) :=
    NeZero.of_not_dvd (R := E j) (n := 2) (p := 41) (by decide)
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ s₀ t₀ ↦ ?_⟩
  let ρj (j : Fin N) : Γ i →* SL(2, E j) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
  let zj (j : Fin N) : (E j)ˣ := Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k)
  have hz (j : Fin N) : (ρj j μ).val.charpoly.IsRoot (zj j : E j) := by
    change ((ρ i μ).val.map (ev j).toRingHom).charpoly.IsRoot (ev j (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact hμ.map (ev j).toRingHom
  have hreg (j : Fin N) : (zj j : E j) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (zj j) (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin N) : Function.Surjective ((projectiveQuotient (E j)).comp (ρj j)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_distinct_tests_of_unit_root E
    (four_le_natCard_oddExtension d) (natCard_oddExtension_injective d) ρj hρj μ zj hz hreg s₀ t₀

/-- I.24, X l.1523–1577 and 1591–1594. Distinct-field cycle-face trace prescriptions, given a
finite-type integral domain `A` over `ZMod 41` carrying six transcendental zone traces, four
meridian matrices with unit eigenvalues and transcendental squared traces, and six zone
representations with shared meridian words and unit squared-word defects. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_finiteType
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL(2, A))
    (hmeridian : ∀ k, Transcendental (ZMod 41) ((meridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (N minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ ev : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
            (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
            ∀ (s₀ t₀ : ∀ j, E j),
              ∃ w : Γ i, ∀ j,
                let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
                (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
                (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  obtain ⟨B, _, _, _, hpres⟩ :=
    exists_pin_projective_prescriptions_of_finiteType trace htrace meridian hmeridian
      eigenvalue hEigen ρ word shared hWord u v htest
  refine ⟨B, inferInstance, inferInstance, inferInstance, fun N minDegree ↦ ?_⟩
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ := hpres N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let (j : Fin N) : CharP (E j) 41 :=
    charP_of_injective_algebraMap (algebraMap B (E j)).injective 41
  let (j : Fin N) : NeZero (2 : E j) :=
    NeZero.of_not_dvd (R := E j) (n := 2) (p := 41) (by decide)
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ s₀ t₀ ↦ ?_⟩
  let ρj (j : Fin N) : Γ i →* SL(2, E j) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
  let zj (j : Fin N) : (E j)ˣ := Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k)
  have hz (j : Fin N) : (ρj j μ).val.charpoly.IsRoot (zj j : E j) := by
    change ((ρ i μ).val.map (ev j).toRingHom).charpoly.IsRoot (ev j (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact hμ.map (ev j).toRingHom
  have hreg (j : Fin N) : (zj j : E j) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (zj j) (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin N) : Function.Surjective ((projectiveQuotient (E j)).comp (ρj j)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_distinct_tests_of_unit_root E
    (four_le_natCard_oddExtension d) (natCard_oddExtension_injective d) ρj hρj μ zj hz hreg s₀ t₀

end CycleFacePrescriptions

section CycleFaceNonSquare

/-- I.24, X l.1552–1603. Two-test non-square cycle-face discriminant theorem.
Combines `exists_pin_projective_prescriptions_with_meridian_orders_of_functionField`
(`UnconditionalPinTests`) with `exists_word_on_cycleFace_of_meridian_root`:
given a normal finite-type affine model `A` of a function field `C` over its exact finite field
of constants `B` of characteristic 41 with geometric compositum `G`, six zone groups with unit
`squareWordDefect`, and four shared meridians with unit eigenvalues `eigenvalue : Fin 4 → Aˣ`,
there exist two distinct odd-degree test fields `E j = FiniteField.Extension B 41 (2 * (d + j) + 1)`
and evaluations `ev : ∀ j : Fin 2, A →ₐ[B] E j` such that for every zone `i`, meridian index `k`,
and element `μ : Γ i` having `eigenvalue k` as a root of `(ρ i μ).val.charpoly`, there is a zone
word `w : Γ i` whose cycle-face discriminant product `d₁ * d₂` is a unit at both test primes,
splits on `w⁻¹` at both tests, splits on `μ * w⁻¹` at test 0 and fails to split at test 1, is a
square at `ev 0`, is a non-square at `ev 1`, and is a non-square in the geometric function
field `G`. -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : Γ i,
            let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
            let d₁ := traceDiscriminant (ρ i w⁻¹)
            let d₂ := traceDiscriminant (ρ i (μ * w⁻¹))
            (∀ j,
              let q := RingHom.ker (ev j).toRingHom
              letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
              IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
                IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
            (∀ j, (σ j w⁻¹).val.charpoly.Splits) ∧
            (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
            IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
            ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ :=
    exists_unconditional_pin_evaluations_on_ring (F := C) hF hex s hs trace eigenvalue chart
      meridian meridianChart ρ word shared hEigen hWord u v htest 2 minDegree
  let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  have hchar : ringChar B ≠ 2 := by
    rw [ringChar.eq B 41]
    decide
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ ↦ ?_⟩
  have hreg (j : Fin 2) : ev j (eigenvalue k : A) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k))
      (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin 2) :
      Function.Surjective (((projectiveQuotient (E j)).comp
        (SpecialLinearGroup.map (ev j).toRingHom)).comp (ρ i)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_of_meridian_root hchar hex hgeom E
    (odd_finrank_oddExtension d) (four_le_natCard_oddExtension d)
    (natCard_oddExtension_injective d) ev (ρ i) hρj μ (eigenvalue k) hμ hreg

/-- I.24, X l.1552–1603. Simultaneous two-test non-square cycle-face discriminant theorem across
all four shared meridians: using a single pair of distinct odd-degree test fields `E 0, E 1`
and evaluations `ev 0, ev 1`, choose one zone word `w m : Γ (zone m)` for each shared meridian
`m : Fin 4` whose cycle-face discriminant product `d₁ * d₂` is a unit at both test primes,
splits at test 0, fails to split at test 1, is a square at `ev 0`, is a non-square at `ev 1`,
and is a non-square in the geometric function field `G`. -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants_meridians
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (zone : Fin 4 → Fin 6) (μ : ∀ m, Γ (zone m))
    (hμ : ∀ m, (ρ (zone m) (μ m)).val.charpoly.IsRoot (eigenvalue m : A))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ (ev : ∀ j, A →ₐ[B] E j) (w : ∀ m : Fin 4, Γ (zone m)),
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ m : Fin 4,
          let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ (zone m))
          let d₁ := traceDiscriminant (ρ (zone m) (w m)⁻¹)
          let d₂ := traceDiscriminant (ρ (zone m) (μ m * (w m)⁻¹))
          (∀ j,
            let q := RingHom.ker (ev j).toRingHom
            letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
            IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
              IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
          (∀ j, (σ j (w m)⁻¹).val.charpoly.Splits) ∧
          (σ 0 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
            ¬ (σ 1 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
          IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
          ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨d, hd, ev, hprim, hord, hall⟩ :=
    exists_unconditional_cycleFace_nonsquare_discriminants hF hex hgeom s hs trace eigenvalue
      chart meridian meridianChart ρ word shared hEigen hWord u v htest minDegree
  choose w hw using fun m : Fin 4 ↦ hall (zone m) m (μ m) (hμ m)
  exact ⟨d, hd, ev, w, hprim, hord, hw⟩

end CycleFaceNonSquare

section CycleFaceZariskiOpen

private theorem exists_unit_root_of_trace_sq_ne_four {L : Type*} [Field L] [IsAlgClosed L]
    (M : SL(2, L)) (hreg : SL2.tr M ^ 2 ≠ 4) :
    ∃ z : Lˣ, M.val.charpoly.IsRoot (z : L) ∧ (z : L) ^ 2 ≠ 1 := by
  have hdeg : M.val.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_fin_two, M.property]
    have hd : (Polynomial.X ^ 2 - Polynomial.C M.val.trace * Polynomial.X + Polynomial.C 1 :
        L[X]).degree = 2 := by compute_degree!
    rw [hd]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root M.val.charpoly hdeg
  have h : z ^ 2 - SL2.tr M * z + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, M.property, SL2.tr,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at h
  have hsq : z ^ 2 ≠ 1 := by
    intro h1
    apply hreg
    have htr : SL2.tr M * z = 2 := by linear_combination -h + h1
    have htr2 : SL2.tr M ^ 2 * z ^ 2 = 4 := by
      calc SL2.tr M ^ 2 * z ^ 2 = (SL2.tr M * z) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [htr]
        _ = 4 := by norm_num
    simpa [h1] using htr2
  exact ⟨Units.mk0 z hz0, hz, hsq⟩

/-- Basis-free form of `CycleFaceOpen.exists_word_on_cycleFace_open` (X l.1471–1473, 1579–1594).
Given any Zariski-dense representation `ρ : W →* SL(2, L)` over an algebraically closed field `L`
and an element `μ : W` whose squared trace is transcendental over `k` (hence `tr(ρ μ)² ≠ 4`),
`exists_SL2_conj_diagonal_of_unit_root` automatically diagonalizes `ρ μ` over `L` and produces a
word `w : W` avoiding the zero locus of any nonzero `P : MvPolynomial (Fin 2) (Polynomial k)`. -/
theorem exists_word_on_cycleFace_open_of_dense {k L W : Type*} [Field k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Group W] (ρ : W →* SL(2, L))
    (μ : W) (htr : Transcendental k (SL2.tr (ρ μ) ^ 2))
    (hdense : ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ w, MvPolynomial.eval (fun ij ↦ (ρ w).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0)
    (P : MvPolynomial (Fin 2) (Polynomial k)) (hP : P ≠ 0) :
    ∃ w : W, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρ μ) ^ 2)).toRingHom
      ![SL2.tr (ρ w) ^ 2, SL2.tr (ρ (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  have hreg4 : SL2.tr (ρ μ) ^ 2 ≠ 4 := fun h4 ↦ htr (h4 ▸ isAlgebraic_natCast 4)
  obtain ⟨z, hz, hreg⟩ := exists_unit_root_of_trace_sq_ne_four (ρ μ) hreg4
  obtain ⟨C, hC⟩ := exists_SL2_conj_diagonal_of_unit_root (ρ μ) z hz hreg
  let σ : W →* SL(2, L) := (MulAut.conj C).toMonoidHom.comp ρ
  have htrσ (g : W) : SL2.tr (σ g) = SL2.tr (ρ g) := SL2.tr_conj _ _
  have hsubst (A B G : Matrix (Fin 2) (Fin 2) L) (Q : MvPolynomial (Fin 2 × Fin 2) L) :
      MvPolynomial.eval (fun ij ↦ G ij.1 ij.2) (Matrix.mvPolynomialSubst A B Q) =
        MvPolynomial.eval (fun ij ↦ (A * G * B) ij.1 ij.2) Q := by
    simpa using aeval_mvPolynomialSubst A B G Q (S := L)
  have hdenseσ : ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ w, MvPolynomial.eval (fun ij ↦ (σ w).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
    intro Q hQ M
    have hpull := hdense (Matrix.mvPolynomialSubst C.val C⁻¹.val Q) (fun w ↦ by
      rw [hsubst]
      exact hQ w) (C⁻¹ * M * C)
    have hconj : C.val * (C⁻¹ * M * C).val * C⁻¹.val = M.val :=
      congrArg Subtype.val (show C * (C⁻¹ * M * C) * C⁻¹ = M by group)
    rw [hsubst, hconj] at hpull
    exact hpull
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_open σ z.ne_zero hreg μ hC
    (by rwa [htrσ]) hdenseσ P hP
  exact ⟨w, by simpa only [htrσ] using hw⟩

/-- Cycle-face Zariski-open avoidance on any constituent `(i, j)` (`i ≠ 2 ∨ j = 0`) of a
`MatchedPinData K B` over any algebraically closed characteristic-zero extension `L` of `K`
(paper X, lines 1471–1473, 1579–1594).

Transcendence of `tr(ρ μ)²` over `ℚ` automatically implies regularity `tr(ρ μ)² ≠ 4`, so `ρ μ`
diagonalizes over `L` via `exists_SL2_conj_diagonal_of_unit_root`, and `pin.dense_constituent`
transfers to `L` via `sl2_zariski_dense_extendScalars`. -/
theorem exists_word_on_cycleFace_open_of_matchedPin {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L] {B : BarGroups}
    (pin : MatchedPinData K B) (i j : Fin 3) (hij : i ≠ 2 ∨ j = 0)
    (μ : B.piece i j) (htr : Transcendental ℚ (SL2.tr (pin.ρ i (B.incl i j μ)) ^ 2))
    (P : MvPolynomial (Fin 2) (Polynomial ℚ)) (hP : P ≠ 0) :
    let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp ((pin.ρ i).comp (B.incl i j))
    ∃ w : B.piece i j, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
      ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  let ρK : B.piece i j →* SL(2, K) := (pin.ρ i).comp (B.incl i j)
  let ρL : B.piece i j →* SL(2, L) := (SpecialLinearGroup.map (algebraMap K L)).comp ρK
  have htrL : Transcendental ℚ (SL2.tr (ρL μ) ^ 2) := by
    have hmap : SL2.tr (ρL μ) ^ 2 = algebraMap K L (SL2.tr (ρK μ) ^ 2) := by
      rw [map_pow]
      congr 1
      exact (AddMonoidHom.map_trace (algebraMap K L) (ρK μ).val).symm
    rw [hmap]
    exact (transcendental_algebraMap_iff (algebraMap K L).injective).mpr htr
  have hdenseL := sl2_zariski_dense_extendScalars (L := L) ρK (pin.dense_constituent i j hij)
  exact exists_word_on_cycleFace_open_of_dense ρL μ htrL hdenseL P hP

/-- Direct `K`-valued form of `exists_word_on_cycleFace_open_of_matchedPin` over the pin's own
field `K` (without assuming `[IsAlgClosed K]`), obtained by passing to `AlgebraicClosure K` and
pulling back along the injective algebra map `K → AlgebraicClosure K` (X l.1471–1473,
1579–1594). -/
theorem exists_word_on_cycleFace_open_of_matchedPin_self {K : Type} [Field K] [CharZero K]
    {B : BarGroups} (pin : MatchedPinData K B) (i j : Fin 3) (hij : i ≠ 2 ∨ j = 0)
    (μ : B.piece i j) (htr : Transcendental ℚ (SL2.tr (pin.ρ i (B.incl i j μ)) ^ 2))
    (P : MvPolynomial (Fin 2) (Polynomial ℚ)) (hP : P ≠ 0) :
    let ρK := (pin.ρ i).comp (B.incl i j)
    ∃ w : B.piece i j, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρK μ) ^ 2)).toRingHom
      ![SL2.tr (ρK w) ^ 2, SL2.tr (ρK (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  let L := AlgebraicClosure K
  have : CharZero L := Algebra.charZero_of_charZero K L
  let ρK := (pin.ρ i).comp (B.incl i j)
  let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp ρK
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_open_of_matchedPin (L := L) pin i j hij μ htr P hP
  refine ⟨w, fun h0 ↦ hw ?_⟩
  have hmap (g : B.piece i j) : SL2.tr (ρL g) ^ 2 = algebraMap K L (SL2.tr (ρK g) ^ 2) := by
    rw [map_pow]
    congr 1
    exact (AddMonoidHom.map_trace (algebraMap K L) (ρK g).val).symm
  have haeval : (Polynomial.aeval (SL2.tr (ρL μ) ^ 2) (R := ℚ)).toRingHom =
      (algebraMap K L).comp (Polynomial.aeval (SL2.tr (ρK μ) ^ 2) (R := ℚ)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [IsScalarTower.algebraMap_apply ℚ K L]
    · simp [hmap μ]
  have heval : MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
      ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P =
      algebraMap K L (MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρK μ) ^ 2)).toRingHom
        ![SL2.tr (ρK w) ^ 2, SL2.tr (ρK (μ * w⁻¹)) ^ 2] P) := by
    rw [MvPolynomial.hom_eval₂, ← haeval]
    congr 1
    funext idx
    fin_cases idx
    · exact hmap w
    · exact hmap (μ * w⁻¹)
  rw [heval, h0, map_zero]

/-- **Concrete rigid matched pin with cycle-face Zariski-open avoidance**
(paper X, Proposition 3.2(1)–(2) and lines 1471–1473, 1579–1594; blueprint I.24).

Combines `ConcreteMatchedPin.exists_concrete_rigid_matchedPin`, `ConcretePinExternalRigidity`,
and `exists_word_on_cycleFace_open_of_matchedPin`: there exist distinct primes `5 ≤ p₁ < p₂`,
an algebraically closed characteristic-zero field `K`, and a rigid matched pin
`pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)` such that for every algebraically
closed characteristic-zero extension `L` of `K`, every constituent `(i, j)` (`i ≠ 2 ∨ j = 0`),
every constituent element `μ` with transcendental squared trace over `ℚ`, and every nonzero
principal open polynomial `P : MvPolynomial (Fin 2) (Polynomial ℚ)`, there exists a constituent
word `w` at which `P` is nonzero on `(tr(ρ_L w)², tr(ρ_L (μ * w⁻¹))²)` (and likewise over `K`
itself). -/
theorem exists_concrete_rigid_pin_with_cycleFace_open :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      (∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
        (i j : Fin 3) (_ : i ≠ 2 ∨ j = 0)
        (μ : (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i j),
        Transcendental ℚ
          (SL2.tr (pin.ρ i ((KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).incl i j μ)) ^ 2) →
        ∀ (P : MvPolynomial (Fin 2) (Polynomial ℚ)), P ≠ 0 →
          let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp
            ((pin.ρ i).comp ((KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).incl i j))
          ∃ w : (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i j,
            MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
              ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P ≠ 0) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, pin, hp₁_prime, hp₂_prime, hp₁5, hp12, hrigid⟩ :=
    exists_concrete_rigid_matchedPin
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    hp₁_prime, hp₂_prime, hp₁5, hp12,
    hrigid,
    satellitePin_affineRigid pin hrigid,
    satellitePin_realizable pin,
    fun L _ _ _ _ i j hij μ htr P hP ↦
      exists_word_on_cycleFace_open_of_matchedPin (L := L) pin i j hij μ htr P hP⟩

end CycleFaceZariskiOpen

end ExoticS4.Characters.Marking
