module

public import ExoticS4.Paper.Characters.BombieriLowerBound
public import ExoticS4.Paper.Characters.PinProjectiveTests
public import ExoticS4.Paper.Characters.PinResidueModel
public import ExoticS4.Paper.Characters.PinSliceModel
public import ExoticS4.Paper.Characters.ProjectiveOrbitTraceTest
public import Mathlib.RingTheory.NoetherNormalization

/-!
# Pin-slice test points and projective prescriptions via Bombieri's lower bound

Combine Bombieri's uniform Hasse–Weil lower bound (`BombieriLowerBound`), the
normalized curve model of a pin slice (`PinSliceModel`), the trace-chart test
estimates (`PinSliceTests`, `PinProjectiveTests`), and the squared-word orbit
exclusion (`ProjectiveOrbitTraceTest`) to prove `PinSliceHasseWeilLowerBound`
for normal finite-type models of algebraic function fields over finite fields
(I.24, X l.1523–1558, l.1567–1603).

The final theorems apply `exists_normalized_pin_slice` to a finite-type integral domain over
`ZMod 41` (and specifically `pinResidueAlgebra`), given transcendental zone/meridian traces and
unit squared-word defects, producing simultaneous primitive trace generation, large meridian
orders, and projective surjectivity in all six zones over distinct odd-degree extensions of a
common finite field of constants.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine TauCeti
open scoped MatrixGroups Polynomial

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section FunctionFieldModel

/-- A normal finite-type affine model of an algebraic function field over a field
is a Dedekind domain. -/
theorem isDedekindDomain_of_isFunctionField {B C F : Type*} [Field B]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) : IsDedekindDomain C := by
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  have : Algebra.EssFiniteType B F := hF.essFiniteType
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg B C
  let e : MvPolynomial (Fin n) B →ₐ[B] F := (IsScalarTower.toAlgHom B C F).comp g
  have he : Function.Injective e := (IsFractionRing.injective C F).comp hg
  have hn : n ≤ 1 := by
    have hle := lift_trdeg_le_of_injective e he
    rw [MvPolynomial.trdeg_of_isDomain, isFunctionField_iff_trdeg_eq_one.mp hF,
      Cardinal.mk_fin, Cardinal.lift_lift, Cardinal.lift_natCast, Cardinal.lift_one] at hle
    exact_mod_cast hle
  have hdimR : Ring.DimensionLEOne (MvPolynomial (Fin n) B) := by
    rcases n with _ | _ | n
    · have : Ring.DimensionLEOne B := Ring.DimensionLEOne.principal_ideal_ring B
      exact Ring.DimensionLEOne.of_ringEquiv (MvPolynomial.isEmptyAlgEquiv B (Fin 0)).toRingEquiv
    · have : Ring.DimensionLEOne B[X] := Ring.DimensionLEOne.principal_ideal_ring B[X]
      exact Ring.DimensionLEOne.of_ringEquiv (MvPolynomial.uniqueAlgEquiv B (Fin 1)).toRingEquiv
    · omega
  let : Algebra (MvPolynomial (Fin n) B) C := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) B) C := ⟨hfin.to_isIntegral⟩
  have hdimC : Ring.DimensionLEOne C :=
    Ring.DimensionLEOne.of_isIntegral (MvPolynomial (Fin n) B) C
  exact (isDedekindDomain_iff C F).mpr
    ⟨inferInstance, inferInstance, hdimC, fun {_} ↦ (isIntegrallyClosed_iff F).mp inferInstance⟩

/-- Version of `exists_pinSliceHasseWeilLowerBound_away` for a normal finite-type affine model
`C` of an algebraic function field `F` over its exact finite field of constants `B` (`hF`, `hex`,
`hs`; X l.1537–1545). -/
theorem exists_pinSliceHasseWeilLowerBound_of_functionField {B C F : Type}
    [Field B] [Finite B] [CommRing C] [Algebra B C] [Algebra.FiniteType B C]
    [IsIntegrallyClosed C] [Field F] [Algebra B F] [Algebra C F]
    [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F) {s : C} (hs : s ≠ 0) :
    ∃ g R : ℕ, PinSliceHasseWeilLowerBound B (Localization.Away s) g R := by
  have : IsDedekindDomain C := isDedekindDomain_of_isFunctionField hF
  exact exists_pinSliceHasseWeilLowerBound_away hF hex hs

/-- I.24, X l.1537–1545. Version of `card_pin_tests_of_trace_charts` on a principal open
`Localization.Away s` of a normalized curve model `C` over its exact finite field of constants
`B` of characteristic 41 (discharging `PinSliceHasseWeilLowerBound` via Bombieri's bound). -/
theorem card_pin_tests_of_functionField {B C F : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (s : C) (hs : s ≠ 0) (trace : Fin 6 → C)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 2 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          ∀ i, Subfield.closure {x (algebraMap C (Localization.Away s) (trace i))} = ⊤} : ℝ) := by
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact card_pin_tests_of_trace_charts s trace chart g R hcount

/-- I.24, X l.1537–1551. Version of `card_pin_large_order_tests_of_trace_charts` on a principal
open `Localization.Away s` of a normalized curve model `C` over its exact finite field of
constants `B` of characteristic 41 (discharging `PinSliceHasseWeilLowerBound` via Bombieri's
bound). -/
theorem card_pin_large_order_tests_of_functionField {B C F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (s : C) (hs : s ≠ 0) (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s
      (((eigenvalue i : C) + (↑(eigenvalue i)⁻¹ : C)) ^ 2)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
          ∀ i, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap C (Localization.Away s)).toMonoidHom
                (eigenvalue i)) ^ 2)} : ℝ) := by
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact card_pin_large_order_tests_of_trace_charts s trace eigenvalue chart meridianChart g R hcount

/-- I.24, X l.1537–1552. Version of `card_pin_projective_tests_of_trace_charts` on a principal
open `Localization.Away s` of a normalized curve model `C` over its exact finite field of
constants `B` of characteristic 41 (discharging `PinSliceHasseWeilLowerBound` via Bombieri's
bound). -/
theorem card_pin_projective_tests_of_functionField {B C F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : C) (hs : s ≠ 0)
    (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, C))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : C))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap C (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) := by
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact card_pin_projective_tests_of_trace_charts s trace eigenvalue chart meridian meridianChart
    ρ word shared hEigen hWord hOpen g R hcount

/-- I.24, X l.1537–1552. Version of `card_pin_projective_tests_of_unit_word_defects` on a
principal open `Localization.Away s` of a normalized curve model `C` over its exact finite field
of constants `B` of characteristic 41 (discharging `PinSliceHasseWeilLowerBound` via Bombieri's
bound). -/
theorem card_pin_projective_tests_of_unit_word_defects_of_functionField {B C F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : C) (hs : s ≠ 0)
    (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, C))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : C))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C (Localization.Away s)) (meridian (shared i)))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
          (∀ j, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap C (Localization.Away s)).toMonoidHom
                (eigenvalue j)) ^ 2)) ∧
          ∀ i, Function.Surjective
            (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
              (ρ i))} : ℝ) := by
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact card_pin_projective_tests_of_unit_word_defects s trace eigenvalue chart meridian
    meridianChart ρ word shared hEigen hWord u v htest g R hcount

/-- I.24, X l.1537–1558 and l.1591–1603 (for any prime `p ≥ 41`). Version of
`exists_pin_projective_prescriptions_with_meridian_orders_of_prime` on a normalized curve model `C`
over its exact finite field of constants `B` of characteristic `p`. -/
theorem exists_pin_projective_prescriptions_with_meridian_orders_of_functionField_of_prime
    {p : ℕ} [Fact p.Prime] (hp : 41 ≤ p) {B C F : Type}
    [Field B] [Finite B] [CharP B p]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : C) (hs : s ≠ 0)
    (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, C))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : C))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E p]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E p),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B p (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 < orderOf
          (Units.map (x j).toRingHom.toMonoidHom
            (Units.map (algebraMap C (Localization.Away s)).toMonoidHom (eigenvalue k)) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) := by
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact exists_pin_projective_prescriptions_with_meridian_orders_of_prime (p := p) hp s trace
    eigenvalue chart meridian meridianChart ρ word shared hEigen hWord hOpen g R hcount m minDegree

/-- I.24, X l.1537–1558 and l.1591–1603. Version of
`exists_pin_projective_prescriptions_with_meridian_orders` on a normalized curve model `C` over
its exact finite field of constants `B` of characteristic 41 (discharging
`PinSliceHasseWeilLowerBound` via Bombieri's bound). -/
theorem exists_pin_projective_prescriptions_with_meridian_orders_of_functionField {B C F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : C) (hs : s ≠ 0)
    (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, C))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : C))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 < orderOf
          (Units.map (x j).toRingHom.toMonoidHom
            (Units.map (algebraMap C (Localization.Away s)).toMonoidHom (eigenvalue k)) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) :=
  exists_pin_projective_prescriptions_with_meridian_orders_of_functionField_of_prime (p := 41)
    le_rfl hF hex s hs trace eigenvalue chart meridian meridianChart ρ word shared hEigen hWord
    hOpen m minDegree

/-- I.24, X l.1537–1558 and l.1591–1603. Version of `exists_pin_projective_prescriptions` on a
normalized curve model `C` over its exact finite field of constants `B` of characteristic 41
(discharging `PinSliceHasseWeilLowerBound` via Bombieri's bound). -/
theorem exists_pin_projective_prescriptions_of_functionField {B C F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing C] [Algebra B C] [Algebra.FiniteType B C] [IsIntegrallyClosed C]
    [Field F] [Algebra B F] [Algebra C F] [IsScalarTower B C F] [IsFractionRing C F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : C) (hs : s ≠ 0)
    (trace : Fin 6 → C) (eigenvalue : Fin 4 → Cˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, C))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s ((meridian i).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, Localization.Away s))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : C))
    (hWord : ∀ i, ρ i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C (Localization.Away s)) (meridian (shared i)))
    (hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : Localization.Away s →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρ i)).range y))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, Localization.Away s →ₐ[B] E j,
        (∀ j i, Subfield.closure {x j (algebraMap C (Localization.Away s) (trace i))} = ⊤) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) := by
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  obtain ⟨g, R, hcount⟩ := exists_pinSliceHasseWeilLowerBound_of_functionField hF hex hs
  exact exists_pin_projective_prescriptions s trace eigenvalue chart meridian meridianChart
    ρ word shared hEigen hWord hOpen g R hcount m minDegree

end FunctionFieldModel

section EndToEndPinSlice

private theorem map_trace_sq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : SL(2, R)) :
    (Matrix.SpecialLinearGroup.map f M).val.trace ^ 2 = f (M.val.trace ^ 2) := by
  rw [map_pow]
  congr 1
  exact (AddMonoidHom.map_trace f M.val).symm

private theorem exists_pin_projective_prescriptions_of_slice_model
    {A B C F : Type} [CommRing A] [Algebra (ZMod 41) A]
    [Field B] [Finite B] [CharP B 41]
    [Field F] [Algebra B F]
    [CommRing C] [Algebra B C] [Algebra C F]
    (hCtype : Algebra.FiniteType B C) (hCnormal : IsIntegrallyClosed C)
    (hCfrac : IsFractionRing C F)
    (htower : ∀ b : B, algebraMap B F b = algebraMap C F (algebraMap B C b))
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (σ : A →+* C) (s : C) (hs : s ≠ 0)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (meridian : Fin 4 → SL(2, A)) (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (σ (trace i)))
    (meridianChart : ∀ j, PinTraceChart.{0, 0, 0} B s (σ ((meridian j).val.trace ^ 2)))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
        (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) := by
  have : Algebra.FiniteType B C := hCtype
  have : IsIntegrallyClosed C := hCnormal
  have : IsFractionRing C F := hCfrac
  have : IsScalarTower B C F := .of_algebraMap_eq htower
  let U := Localization.Away s
  let traceC (i : Fin 6) : C := σ (trace i)
  let meridianC (k : Fin 4) : SL(2, C) := Matrix.SpecialLinearGroup.map σ (meridian k)
  let eigenvalueC (k : Fin 4) : Cˣ := Units.map σ.toMonoidHom (eigenvalue k)
  let meridianChart' (k : Fin 4) : PinTraceChart.{0, 0, 0} B s ((meridianC k).val.trace ^ 2) := by
    rw [map_trace_sq σ (meridian k)]
    exact meridianChart k
  have hEigenC (k : Fin 4) : (meridianC k).val.charpoly.IsRoot (eigenvalueC k : C) := by
    change (((meridian k).val.map σ).charpoly).IsRoot (σ (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact (hEigen k).map σ
  let ιU : A →+* U := (algebraMap C U).comp σ
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (Matrix.SpecialLinearGroup.map ιU).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C U) (meridianC (shared i)) := by
    ext a b
    simp [ρU, ιU, meridianC, hWord i]
  have htestU (i : Fin 6) : IsUnit (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
    change IsUnit (squareWordDefect (Matrix.SpecialLinearGroup.map ιU (ρ i (u i)))
      (Matrix.SpecialLinearGroup.map ιU (ρ i (v i))))
    rw [← map_squareWordDefect]
    exact (htest i).map ιU
  have hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : U →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρU i)).range y) := fun E _ _ _ _ x i y ↦
    two_lt_card_orbit_of_isUnit_squareWordDefect 41 (ρU i) (u i) (v i) (htestU i) x.toRingHom y
  obtain ⟨d, hd, xU, hprim, hord, hsurj⟩ :=
    exists_pin_projective_prescriptions_with_meridian_orders_of_functionField
      (B := B) (C := C) (F := F) hF hex s hs traceC eigenvalueC chart meridianC meridianChart'
      ρU word shared hEigenC hWordU hOpen m minDegree
  let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let x (j : Fin m) : A →ₐ[ZMod 41] E j :=
    { toRingHom := (xU j).toRingHom.comp ιU
      commutes' := fun c ↦
        RingHom.congr_fun (Subsingleton.elim
          (((xU j).toRingHom.comp ιU).comp (algebraMap (ZMod 41) A))
          (algebraMap (ZMod 41) (E j))) c }
  refine ⟨d, hd, x, fun j i ↦ hprim j i, fun j k ↦ ?_, fun i ↦ ?_⟩
  · have hu : Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (xU j).toRingHom.toMonoidHom
          (Units.map (algebraMap C U).toMonoidHom (eigenvalueC k)) :=
      Units.ext rfl
    rw [hu]
    exact hord j k
  · have hmap : (fun w j ↦ projectiveQuotient (E j)
        (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w))) =
        (fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (xU j).toRingHom (ρU i w))) := by
      funext w j
      congr 1
    rw [hmap]
    exact hsurj i

private theorem exists_pin_projective_prescriptions_of_slice_model'
    {A B C F : Type} [CommRing A] [Algebra (ZMod 41) A]
    [Field B] [Finite B] [CharP B 41]
    [Field F] [Algebra B F]
    {instC : CommRing C} {instBC : @Algebra B C _ instC.toSemiring}
    {instCF : @Algebra C F instC.toCommSemiring _}
    (hCnormal : @IsIntegrallyClosed C instC)
    (hCtype : @Algebra.FiniteType B C _ instC.toSemiring instBC)
    (hCfrac : @IsFractionRing C instC.toCommSemiring F _ instCF)
    (htower : ∀ b : B, algebraMap B F b = @algebraMap C F instC.toCommSemiring _ instCF
      (@algebraMap B C _ instC.toSemiring instBC b))
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (σ : @RingHom A C _ instC.toNonAssocSemiring) (s : C)
    (hs : s ≠ @OfNat.ofNat C 0 (@Zero.toOfNat0 C instC.toZero))
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (meridian : Fin 4 → SL(2, A)) (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (chart : ∀ i, @PinTraceChart.{0, 0, 0} B C _ instC instBC s (σ (trace i)))
    (meridianChart : ∀ j,
      @PinTraceChart.{0, 0, 0} B C _ instC instBC s (σ ((meridian j).val.trace ^ 2)))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
        (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) :=
  @exists_pin_projective_prescriptions_of_slice_model A B C F _ _ _ _ _ _ _
    instC instBC instCF hCtype hCnormal hCfrac htower hF hex σ s hs Γ _
    trace meridian eigenvalue hEigen chart meridianChart ρ word shared hWord u v htest m minDegree

/-- I.24, X l.1523–1558 and l.1591–1603. Specialization given a finite-type integral domain `A`
over `ZMod 41` carrying six transcendental zone traces, four meridian matrices with unit
eigenvalues and transcendental squared traces, and six zone representations with shared meridian
words and unit squared-word defects.

There is a finite field `B` of characteristic 41 such that for every `m` and
`minDegree`, there exist `d ≥ minDegree` and evaluations into the distinct
odd-degree extensions `E j = FiniteField.Extension B 41 (2 * (d + j) + 1)`
simultaneously achieving:
1. primitive field generation by all six zone traces;
2. meridian squared-eigenvalue order strictly greater than `√|E j| + 1`;
3. simultaneous projective surjectivity onto `∏ j, PSL(2, E j)` in all six zones. -/
theorem exists_pin_projective_prescriptions_of_finiteType
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL(2, A))
    (hmeridian : ∀ j, Transcendental (ZMod 41) ((meridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) := by
  let f : Fin 6 ⊕ Fin 4 → A := Sum.elim trace fun j ↦ (meridian j).val.trace ^ 2
  have hf : ∀ i, Transcendental (ZMod 41) (f i) := Sum.rec htrace hmeridian
  obtain ⟨Q, hQ, j, -, -, hB, hF, hex, hCtype, hCfrac, hCnormal, σ, s, hs, -, hcharts⟩ :=
    exists_normalized_pin_slice.{0, 0, 0, 0} f hf
  let F := FractionRing (A ⧸ Q)
  let B := algebraicClosure (ZMod 41) F
  have : Finite B := hB
  have : CharP B 41 := charP_of_injective_algebraMap (algebraMap (ZMod 41) B).injective 41
  exact ⟨B, inferInstance, hB, inferInstance, fun m minDegree ↦
    exists_pin_projective_prescriptions_of_slice_model' (B := B) (F := F)
      hCnormal hCtype hCfrac (fun _ ↦ rfl) hF hex σ.toRingHom s hs
      trace meridian eigenvalue hEigen
      (fun i ↦ (hcharts (Sum.inl i)).some) (fun k ↦ (hcharts (Sum.inr k)).some)
      ρ word shared hWord u v htest m minDegree⟩

/-- I.24, X l.1523–1558 and l.1591–1603. Specialization of
`exists_pin_projective_prescriptions_of_finiteType` to `pinResidueAlgebra`
(`PinResidueModel`), taking the transcendence and meridian eigenvalue conditions
directly over the ambient field `K` of characteristic 41. -/
theorem exists_pin_projective_prescriptions_of_pinResidueAlgebra
    {K : Type} [Field K] [Algebra (ZMod 41) K] {r n : ℕ}
    (scalar : Fin r → K) (matrix : Fin n → SL(2, K))
    (eigenvalue : Fin 4 → Kˣ) (openFactor : Kˣ)
    (free common : Fin 2 → Fin r) (meridian : Fin 4 → Fin n)
    (hfree : ∀ i, Transcendental (ZMod 41) (scalar (free i)))
    (hcommon : ∀ i, Transcendental (ZMod 41) (scalar (common i)))
    (hmeridian : ∀ j, Transcendental (ZMod 41) (SL2.tr (matrix (meridian j))))
    (hEigen : ∀ j, (matrix (meridian j)).val.charpoly.IsRoot (eigenvalue j : K))
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (ρ : ∀ i, Γ i →* SL(2, pinResidueAlgebra scalar matrix eigenvalue openFactor))
    (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) =
      pinResidueMatrix scalar matrix eigenvalue openFactor (meridian (shared i)))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, pinResidueAlgebra scalar matrix eigenvalue openFactor →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure
            {x j (pinZoneTraceSq
              (fun k ↦ pinResidueScalar scalar matrix eigenvalue openFactor (free k))
              (fun k ↦ pinResidueScalar scalar matrix eigenvalue openFactor (common k)) i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 < orderOf
            (Units.map (x j).toRingHom.toMonoidHom
              (pinResidueEigenvalue scalar matrix eigenvalue openFactor k) ^ 2)) ∧
          ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (Matrix.SpecialLinearGroup.map (x j).toRingHom (ρ i w)) := by
  let A := pinResidueAlgebra scalar matrix eigenvalue openFactor
  let trace := pinZoneTraceSq
    (fun k ↦ pinResidueScalar scalar matrix eigenvalue openFactor (free k))
    (fun k ↦ pinResidueScalar scalar matrix eigenvalue openFactor (common k))
  let meridianA (j : Fin 4) : SL(2, A) :=
    pinResidueMatrix scalar matrix eigenvalue openFactor (meridian j)
  let eigenvalueA (j : Fin 4) : Aˣ :=
    pinResidueEigenvalue scalar matrix eigenvalue openFactor j
  have htrace : ∀ i, Transcendental (ZMod 41) (trace i) := fun i ↦
    transcendental_pinResidueAlgebra_traces scalar matrix eigenvalue openFactor
      free common meridian (ι := Empty) Empty.elim Empty.elim hfree hcommon hmeridian
      (fun e ↦ e.elim) (Sum.inl i)
  have hmeridianA : ∀ j, Transcendental (ZMod 41) ((meridianA j).val.trace ^ 2) := fun j ↦ by
    have htr : Transcendental (ZMod 41) (meridianA j).val.trace := fun h ↦ by
      apply hmeridian j
      have ht := h.algHom A.val
      have heq : A.val (meridianA j).val.trace = SL2.tr (matrix (meridian j)) := by
        simp only [SL2.tr, Matrix.trace, Fin.sum_univ_two]
        rfl
      exact heq ▸ ht
    exact htr.pow (by decide)
  have hEigenA : ∀ j, (meridianA j).val.charpoly.IsRoot (eigenvalueA j : A) := fun j ↦ by
    apply Subtype.val_injective
    change A.val.toRingHom (Polynomial.eval (eigenvalueA j : A) (meridianA j).val.charpoly) =
      A.val.toRingHom 0
    rw [map_zero, ← Polynomial.eval_map_apply, ← Matrix.charpoly_map]
    have hM : (meridianA j).val.map A.val.toRingHom = (matrix (meridian j)).val := by
      ext a b
      rfl
    rw [hM]
    exact hEigen j
  exact exists_pin_projective_prescriptions_of_finiteType trace htrace meridianA hmeridianA
    eigenvalueA hEigenA ρ word shared hWord u v htest

private theorem exists_pin_slice_prescriptions_of_model_of_prime
    {p : ℕ} [Fact p.Prime] (hp : 41 ≤ p)
    {A B C F : Type} [CommRing A]
    [Field B] [Finite B] [CharP B p]
    [Field F] [Algebra B F]
    [CommRing C] [Algebra B C] [Algebra C F]
    (hCtype : Algebra.FiniteType B C) (hCnormal : IsIntegrallyClosed C)
    (hCfrac : IsFractionRing C F)
    (htower : ∀ b : B, algebraMap B F b = algebraMap C F (algebraMap B C b))
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (σ : A →+* C) (s : C) (hs : s ≠ 0)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (meridian : Fin 4 → SL(2, A)) (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (σ (trace i)))
    (meridianChart : ∀ j, PinTraceChart.{0, 0, 0} B s (σ ((meridian j).val.trace ^ 2)))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (m minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin m) := FiniteField.Extension B p (2 * (d + j.val) + 1)
      ∃ xU : ∀ j, Localization.Away s →ₐ[B] E j,
        let x (j : Fin m) : A →+* E j :=
          (xU j).toRingHom.comp ((algebraMap C (Localization.Away s)).comp σ)
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (x j).toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (x j) (ρ i w)) := by
  have : Algebra.FiniteType B C := hCtype
  have : IsIntegrallyClosed C := hCnormal
  have : IsFractionRing C F := hCfrac
  have : IsScalarTower B C F := .of_algebraMap_eq htower
  let U := Localization.Away s
  let traceC (i : Fin 6) : C := σ (trace i)
  let meridianC (k : Fin 4) : SL(2, C) := Matrix.SpecialLinearGroup.map σ (meridian k)
  let eigenvalueC (k : Fin 4) : Cˣ := Units.map σ.toMonoidHom (eigenvalue k)
  let meridianChart' (k : Fin 4) : PinTraceChart.{0, 0, 0} B s ((meridianC k).val.trace ^ 2) := by
    rw [map_trace_sq σ (meridian k)]
    exact meridianChart k
  have hEigenC (k : Fin 4) : (meridianC k).val.charpoly.IsRoot (eigenvalueC k : C) := by
    change (((meridian k).val.map σ).charpoly).IsRoot (σ (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact (hEigen k).map σ
  let ιU : A →+* U := (algebraMap C U).comp σ
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (Matrix.SpecialLinearGroup.map ιU).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) =
      Matrix.SpecialLinearGroup.map (algebraMap C U) (meridianC (shared i)) := by
    ext a b
    simp [ρU, ιU, meridianC, hWord i]
  have htestU (i : Fin 6) : IsUnit (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
    change IsUnit (squareWordDefect (Matrix.SpecialLinearGroup.map ιU (ρ i (u i)))
      (Matrix.SpecialLinearGroup.map ιU (ρ i (v i))))
    rw [← map_squareWordDefect]
    exact (htest i).map ιU
  have hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E p]
      (x : U →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E p),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (Matrix.SpecialLinearGroup.map x.toRingHom)).comp
          (ρU i)).range y) := fun E _ _ _ _ x i y ↦
    two_lt_card_orbit_of_isUnit_squareWordDefect p (ρU i) (u i) (v i) (htestU i) x.toRingHom y
  obtain ⟨d, hd, xU, _, hord, hsurj⟩ :=
    exists_pin_projective_prescriptions_with_meridian_orders_of_functionField_of_prime (p := p) hp
      (B := B) (C := C) (F := F) hF hex s hs traceC eigenvalueC chart meridianC meridianChart'
      ρU word shared hEigenC hWordU hOpen m minDegree
  let E (j : Fin m) := FiniteField.Extension B p (2 * (d + j.val) + 1)
  refine ⟨d, hd, xU, fun j k ↦ ?_, fun i ↦ ?_⟩
  · have hu : Units.map ((xU j).toRingHom.comp ιU).toMonoidHom (eigenvalue k) =
        Units.map (xU j).toRingHom.toMonoidHom
          (Units.map (algebraMap C U).toMonoidHom (eigenvalueC k)) :=
      Units.ext rfl
    rw [hu]
    exact hord j k
  · have hmap : (fun w j ↦ projectiveQuotient (E j)
        (Matrix.SpecialLinearGroup.map ((xU j).toRingHom.comp ιU) (ρ i w))) =
        (fun w j ↦ projectiveQuotient (E j)
          (Matrix.SpecialLinearGroup.map (xU j).toRingHom (ρU i w))) := by
      funext w j
      congr 1
    rw [hmap]
    exact hsurj i

private theorem exists_pin_slice_geometric_prescriptions_of_model_of_prime'
    {p : ℕ} [Fact p.Prime] (hp : 41 ≤ p)
    {A B C F : Type} [CommRing A]
    [Field B] [Finite B] [CharP B p]
    [Field F] [Algebra B F]
    {instC : CommRing C} {instBC : @Algebra B C _ instC.toSemiring}
    {instCF : @Algebra C F instC.toCommSemiring _}
    (hCnormal : @IsIntegrallyClosed C instC)
    (hCtype : @Algebra.FiniteType B C _ instC.toSemiring instBC)
    (hCfrac : @IsFractionRing C instC.toCommSemiring F _ instCF)
    (htower : ∀ b : B, algebraMap B F b = @algebraMap C F instC.toCommSemiring _ instCF
      (@algebraMap B C _ instC.toSemiring instBC b))
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    (σ : @RingHom A C _ instC.toNonAssocSemiring) (s : C)
    (hs : s ≠ @OfNat.ofNat C 0 (@Zero.toOfNat0 C instC.toZero))
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (meridian : Fin 4 → SL(2, A)) (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (htrans : ∀ j, @Transcendental B C _ instC.toRing instBC (σ ((meridian j).val.trace ^ 2)))
    (chart : ∀ i, @PinTraceChart.{0, 0, 0} B C _ instC instBC s (σ (trace i)))
    (meridianChart : ∀ j,
      @PinTraceChart.{0, 0, 0} B C _ instC instBC s (σ ((meridian j).val.trace ^ 2)))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B' C' F' : Type) (_ : Field B') (_ : Finite B') (_ : CharP B' p)
      (_ : CommRing C') (_ : IsDomain C') (_ : Algebra B' C') (_ : IsIntegrallyClosed C')
      (_ : Field F') (_ : Algebra B' F') (_ : Algebra C' F') (_ : IsScalarTower B' C' F')
      (_ : IsFractionRing C' F'),
      IsFunctionField B' F' ∧ IsIntegrallyClosedIn B' F' ∧
      ∃ (σ' : A →+* C') (s' : C'), s' ≠ 0 ∧
        (∀ j, Transcendental B' (σ' ((meridian j).val.trace ^ 2))) ∧
        ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
          let E (j : Fin m) := FiniteField.Extension B' p (2 * (d + j.val) + 1)
          ∃ xU : ∀ j, Localization.Away s' →ₐ[B'] E j,
            let x (j : Fin m) : A →+* E j :=
              (xU j).toRingHom.comp ((algebraMap C' (Localization.Away s')).comp σ')
            (∀ j k, (Nat.card (E j)).sqrt + 1 <
              orderOf (Units.map (x j).toMonoidHom (eigenvalue k) ^ 2)) ∧
            ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
              (Matrix.SpecialLinearGroup.map (x j) (ρ i w)) := by
  let : CommRing C := instC
  let : Algebra B C := instBC
  let : Algebra C F := instCF
  have : IsFractionRing C F := hCfrac
  have : IsDomain C := (IsFractionRing.injective C F).isDomain (algebraMap C F)
  exact ⟨B, C, F, inferInstance, inferInstance, inferInstance, instC, inferInstance, instBC,
    hCnormal, inferInstance, inferInstance, instCF, .of_algebraMap_eq htower, hCfrac, hF, hex,
    σ, s, hs, htrans, fun m minDegree =>
      @exists_pin_slice_prescriptions_of_model_of_prime p _ hp A B C F _ _ _ _ _ _
        instC instBC instCF hCtype hCnormal hCfrac htower hF hex σ s hs Γ _
        trace meridian eigenvalue hEigen chart meridianChart ρ word shared hWord u v htest
        m minDegree⟩

/-- Prime-generalized (`p ≥ 41`) normalized curve slice and simultaneous projective prescriptions
over distinct odd-degree extensions of the exact constant field `B`, exposing the normal affine
coordinate ring `C`, localization element `s ≠ 0`, function field `F`, and evaluation maps
`xU : ∀ j, Localization.Away s →ₐ[B] E j` for geometric-square testing. -/
theorem exists_pin_slice_geometric_prescriptions_of_prime {p : ℕ} [Fact p.Prime] (hp : 41 ≤ p)
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod p) (trace i))
    (meridian : Fin 4 → SL(2, A))
    (hmeridian : ∀ j, Transcendental (ZMod p) ((meridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B C F : Type) (_ : Field B) (_ : Finite B) (_ : CharP B p)
      (_ : CommRing C) (_ : IsDomain C) (_ : Algebra B C) (_ : IsIntegrallyClosed C)
      (_ : Field F) (_ : Algebra B F) (_ : Algebra C F) (_ : IsScalarTower B C F)
      (_ : IsFractionRing C F),
      IsFunctionField B F ∧ IsIntegrallyClosedIn B F ∧
      ∃ (σ : A →+* C) (s : C), s ≠ 0 ∧
        (∀ j, Transcendental B (σ ((meridian j).val.trace ^ 2))) ∧
        ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
          let E (j : Fin m) := FiniteField.Extension B p (2 * (d + j.val) + 1)
          ∃ xU : ∀ j, Localization.Away s →ₐ[B] E j,
            let x (j : Fin m) : A →+* E j :=
              (xU j).toRingHom.comp ((algebraMap C (Localization.Away s)).comp σ)
            (∀ j k, (Nat.card (E j)).sqrt + 1 <
              orderOf (Units.map (x j).toMonoidHom (eigenvalue k) ^ 2)) ∧
            ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
              (Matrix.SpecialLinearGroup.map (x j) (ρ i w)) := by
  let f : Fin 6 ⊕ Fin 4 → A := Sum.elim trace fun j ↦ (meridian j).val.trace ^ 2
  have hf : ∀ i, Transcendental (ZMod p) (f i) := Sum.rec htrace hmeridian
  obtain ⟨Q, hQ, j, -, -, hB, hF, hex, hCtype, hCfrac, hCnormal, σ, s, hs, htrans, hcharts⟩ :=
    exists_normalized_pin_slice.{0, 0, 0, 0} f hf
  let F := FractionRing (A ⧸ Q)
  let B := algebraicClosure (ZMod p) F
  have : Finite B := hB
  have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
  exact exists_pin_slice_geometric_prescriptions_of_model_of_prime' (p := p) hp (B := B) (F := F)
    hCnormal hCtype hCfrac (fun _ => rfl) hF hex σ.toRingHom s hs
    trace meridian eigenvalue hEigen (fun k => htrans (Sum.inr k))
    (fun i => (hcharts (Sum.inl i)).some) (fun k => (hcharts (Sum.inr k)).some)
    ρ word shared hWord u v htest

end EndToEndPinSlice

end ExoticS4.Characters.Marking
