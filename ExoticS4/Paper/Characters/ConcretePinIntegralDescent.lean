module

public import ExoticS4.Paper.Characters.ConcreteMatchedPin
public import ExoticS4.Paper.Characters.RetainedIntegralRealization
public import ExoticS4.Paper.Characters.UnconditionalPinTests

/-!
# Common integral domain descent and mod-41 specialization of the concrete matched pin

This file connects the concrete rigid matched pin (`ConcreteMatchedPin`), common finitely
generated `ℤ`-subalgebra descent for whole-bar representations (`RetainedIntegralRealization`),
and odd-degree projective test prescriptions (`UnconditionalPinTests`)
(paper X, lines 1195–1207, 1397–1405, 1523–1603; `PLAN.md` I.15–I.24):

1. `satelliteBarGroups_wholeBar_fg` certifies finite generation of all three whole-bar groups of
   `satelliteBarGroups p₁ p₂ hp₁ hp₂`.
2. `IntegralMatchedPin` packages an integral realization of all three bar representations together
   with the polygon trace table (`PolygonMatched`) and matching equations (`IsMatched`) over a
   commutative ring `R`, functorial under arbitrary ring homomorphisms (`IntegralMatchedPin.map`).
   `exists_common_domain_of_satellitePin` and `exists_concrete_rigid_pin_common_domain` descend
   any matched pin on `satelliteBarGroups p₁ p₂ hp₁ hp₂` (and in particular the concrete rigid
   pin) to a single finitely generated `ℤ`-subalgebra `A : Subalgebra ℤ K`.
3. Localizing an integral domain `A` at an open factor times the product of six nonzero
   squared-word defects (`sixZoneDefectProduct`) stays a finite-type integral domain and makes all
   six defects units, uniformly excluding short projective orbits at every finite-field evaluation
   and preserving rank-3 matching Jacobians at every field evaluation.
4. `exists_pin_projective_prescriptions_of_nonzero_defects_away` and
   `exists_pin_projective_prescriptions_of_nonzero_defects` weaken the `IsUnit` hypothesis on
   `squareWordDefect` in `UnconditionalPinTests.exists_pin_projective_prescriptions_of_finiteType`
   to `≠ 0` in the integral domain `A` via `Localization.Away`, and
   `IntegralMatchedPin.exists_projective_prescriptions` /
   `IntegralMatchedPin.exists_projective_prescriptions_mod_prime` specialize this directly to
   the six constituent zones and four shared meridians of an integral matched pin.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite ProjectiveLine Marking
open scoped MatrixGroups

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Whole-bar finite generation and common `ℤ`-subalgebra descent -/

section CommonDomainDescent

/-- Each of the three whole-bar groups of `satelliteBarGroups p₁ p₂ hp₁ hp₂`
(`SatelliteBarGroup p₁`, `SatelliteBarGroup p₂`, and `FreeGroup (Fin 2)`) is finitely generated
(paper X, lines 857–888, 956–961, 1195–1207). -/
theorem satelliteBarGroups_wholeBar_fg (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (i : Fin 3) :
    Group.FG ((satelliteBarGroups p₁ p₂ hp₁ hp₂).H i) := by
  fin_cases i
  · change Group.FG (SatelliteBarGroup p₁)
    infer_instance
  · change Group.FG (SatelliteBarGroup p₂)
    infer_instance
  · exact inferInstanceAs (Group.FG (FreeGroup (Fin 2)))

/-- A whole-bar `SL₂` realization of `B : BarGroups` over a commutative ring `R` together with the
polygon trace table `PolygonMatched` and matching equations `IsMatched` (3.6)–(3.7)
(paper X, lines 1128–1146, 1195–1207, 1397–1405). -/
structure IntegralMatchedPin (R : Type) [CommRing R] (B : BarGroups) where
  /-- Whole-bar representations of the three handle bars over `R`. -/
  ρ : ∀ i, B.H i →* SL R
  /-- First knot meridian trace `c = tr(a₀ b₀)`. -/
  c : R
  /-- First knot longitude parameter `h`. -/
  h : R
  /-- Second knot meridian trace `C = tr(a₁ b₁)`. -/
  C : R
  /-- Second knot longitude parameter `H'`. -/
  H' : R
  /-- The four polygon traces `![x, y, X, Y]`. -/
  t : Fin 4 → R
  /-- Discriminant trace coordinate `Z = 2 tr(g₁ g₂) - X x` on bar `45`. -/
  Z : R
  /-- The polygon trace matching table over `R`. -/
  matched : PolygonMatched B (fun i g => (ρ i g).val.trace) t
  /-- The matching equations (3.6)–(3.7) over `R`. -/
  isMatched : IsMatched c h C H' (t 0) (t 1) (t 2) (t 3) Z
  /-- First knot meridian trace `tr(a₀ b₀) = c`. -/
  tr_c : (ρ 0 (B.selfA 0 * B.selfB 0)).val.trace = c
  /-- Second knot meridian trace `tr(a₁ b₁) = C`. -/
  tr_C : (ρ 1 (B.selfA 1 * B.selfB 1)).val.trace = C
  /-- Cleared-denominator definition of `h` from the first knot longitude trace. -/
  h_def : h * (c ^ 2 - 4) = (ρ 0 (B.long 0)).val.trace ^ 2 - 4
  /-- Cleared-denominator definition of `H'` from the second knot longitude trace. -/
  H'_def : H' * (C ^ 2 - 4) = (ρ 1 (B.long 1)).val.trace ^ 2 - 4
  /-- Discriminant coordinate identity on bar `45`. -/
  Z_def : Z = 2 * (ρ 2 (B.selfA 2 * B.selfB 2)).val.trace - t 2 * t 0

namespace IntegralMatchedPin

/-- Product of the seven explicit triangular minor factors certifying rank 3 for every
column-deleted `matchingJacobian` (paper X, lines 1158–1160; `matchingJacobian_rank_three`). -/
def jacobianFactor {R : Type} [CommRing R] {B : BarGroups} (M : IntegralMatchedPin R B) : R :=
  (2 * M.Z) * M.h * M.H' * (2 * M.t 1 - M.c * M.t 0) *
    (1 - M.h * (2 * M.t 0 - M.c * M.t 1)) *
    (2 * M.t 2 - M.C * M.t 3) * (2 * M.t 3 - M.C * M.t 2)

/-- Push forward an integral matched pin along any commutative ring homomorphism `φ : R →+* S`,
preserving `PolygonMatched`, `IsMatched`, and all peripheral trace relations
(paper X, lines 1195–1207, 1397–1405). -/
def map {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) : IntegralMatchedPin S B where
  ρ i := (SLmap φ).comp (M.ρ i)
  c := φ M.c
  h := φ M.h
  C := φ M.C
  H' := φ M.H'
  t := φ ∘ M.t
  Z := φ M.Z
  matched := by
    have htr (i : Fin 3) (g : B.H i) :
        ((SLmap φ (M.ρ i g)).val).trace = φ ((M.ρ i g).val.trace) :=
      (AddMonoidHom.map_trace φ (M.ρ i g).val).symm
    exact
      { p0 := ⟨(htr 0 _).trans (congrArg φ M.matched.p0.1),
          (htr 2 _).trans (congrArg φ M.matched.p0.2.1),
          (htr 0 _).trans (congrArg φ M.matched.p0.2.2)⟩
        p1 := ⟨(htr 0 _).trans (congrArg φ M.matched.p1.1),
          (htr 1 _).trans (congrArg φ M.matched.p1.2)⟩
        p2 := ⟨(htr 1 _).trans (congrArg φ M.matched.p2.1),
          (htr 2 _).trans (congrArg φ M.matched.p2.2)⟩
        p3 := ⟨(htr 1 _).trans (congrArg φ M.matched.p3.1),
          (htr 2 _).trans (congrArg φ M.matched.p3.2)⟩ }
  isMatched :=
    { first := by
        have h1 := congrArg φ M.isMatched.first
        simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using h1
      second := by
        have h2 := congrArg φ M.isMatched.second
        simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using h2
      third := by
        have h3 := congrArg φ M.isMatched.third
        simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using h3 }
  tr_c := by
    have htr : ((SLmap φ (M.ρ 0 (B.selfA 0 * B.selfB 0))).val).trace =
        φ ((M.ρ 0 (B.selfA 0 * B.selfB 0)).val.trace) :=
      (AddMonoidHom.map_trace φ _).symm
    exact htr.trans (congrArg φ M.tr_c)
  tr_C := by
    have htr : ((SLmap φ (M.ρ 1 (B.selfA 1 * B.selfB 1))).val).trace =
        φ ((M.ρ 1 (B.selfA 1 * B.selfB 1)).val.trace) :=
      (AddMonoidHom.map_trace φ _).symm
    exact htr.trans (congrArg φ M.tr_C)
  h_def := by
    have htr : ((SLmap φ (M.ρ 0 (B.long 0))).val).trace = φ ((M.ρ 0 (B.long 0)).val.trace) :=
      (AddMonoidHom.map_trace φ _).symm
    change φ M.h * (φ M.c ^ 2 - 4) = ((SLmap φ (M.ρ 0 (B.long 0))).val).trace ^ 2 - 4
    rw [htr]
    have h0 := congrArg φ M.h_def
    simpa [map_sub, map_mul, map_pow, map_ofNat] using h0
  H'_def := by
    have htr : ((SLmap φ (M.ρ 1 (B.long 1))).val).trace = φ ((M.ρ 1 (B.long 1)).val.trace) :=
      (AddMonoidHom.map_trace φ _).symm
    change φ M.H' * (φ M.C ^ 2 - 4) = ((SLmap φ (M.ρ 1 (B.long 1))).val).trace ^ 2 - 4
    rw [htr]
    have h1 := congrArg φ M.H'_def
    simpa [map_sub, map_mul, map_pow, map_ofNat] using h1
  Z_def := by
    have htr : ((SLmap φ (M.ρ 2 (B.selfA 2 * B.selfB 2))).val).trace =
        φ ((M.ρ 2 (B.selfA 2 * B.selfB 2)).val.trace) :=
      (AddMonoidHom.map_trace φ _).symm
    change φ M.Z = 2 * ((SLmap φ (M.ρ 2 (B.selfA 2 * B.selfB 2))).val).trace - φ (M.t 2) * φ (M.t 0)
    rw [htr]
    have h2 := congrArg φ M.Z_def
    simpa [map_sub, map_mul, map_ofNat] using h2

@[simp] theorem map_ρ {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) (i : Fin 3) :
    (M.map φ).ρ i = (SLmap φ).comp (M.ρ i) := rfl

theorem map_trace {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) (i : Fin 3) (g : B.H i) :
    tr ((M.map φ).ρ i g) = φ (tr (M.ρ i g)) :=
  (AddMonoidHom.map_trace φ (M.ρ i g).val).symm

theorem map_piece_trace {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) (i j : Fin 3) (g : B.piece i j) :
    tr ((M.map φ).ρ i (B.incl i j g)) = φ (tr (M.ρ i (B.incl i j g))) :=
  M.map_trace φ i (B.incl i j g)

theorem map_commutator_trace {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) (i : Fin 3) (u v : B.H i) :
    tr ((M.map φ).ρ i u * (M.map φ).ρ i v * ((M.map φ).ρ i u)⁻¹ * ((M.map φ).ρ i v)⁻¹) =
      φ (tr (M.ρ i u * M.ρ i v * (M.ρ i u)⁻¹ * (M.ρ i v)⁻¹)) := by
  have h : (M.map φ).ρ i u * (M.map φ).ρ i v * ((M.map φ).ρ i u)⁻¹ * ((M.map φ).ρ i v)⁻¹ =
      (M.map φ).ρ i (u * v * u⁻¹ * v⁻¹) := by
    simp only [map_mul, map_inv]
  rw [h, M.map_trace]
  simp only [map_mul, map_inv]

theorem map_squareWordDefect {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) (i : Fin 3) (u v : B.H i) :
    squareWordDefect ((M.map φ).ρ i u) ((M.map φ).ρ i v) =
      φ (squareWordDefect (M.ρ i u) (M.ρ i v)) :=
  (ProjectiveLine.map_squareWordDefect φ (M.ρ i u) (M.ρ i v)).symm

@[simp] theorem map_jacobianFactor {R S : Type} [CommRing R] [CommRing S] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* S) :
    (M.map φ).jacobianFactor = φ M.jacobianFactor := by
  simp [jacobianFactor, map, map_mul, map_sub, map_one, map_ofNat]

/-- Any field specialization `φ : R →+* F` at which `φ M.jacobianFactor ≠ 0` preserves rank 3
for all four column-deleted matching Jacobians (paper X, lines 1158–1160). -/
theorem matchingJacobian_rank_three_of_map {R F : Type} [CommRing R] [Field F] {B : BarGroups}
    (M : IntegralMatchedPin R B) (φ : R →+* F) (hjac : φ M.jacobianFactor ≠ 0) :
    ∀ v : Fin 4,
      ((matchingJacobian (M.map φ).c (M.map φ).h (M.map φ).C (M.map φ).H'
        ((M.map φ).t 0) ((M.map φ).t 1) ((M.map φ).t 2) ((M.map φ).t 3) (M.map φ).Z).submatrix
          id (Fin.succAbove v.castSucc)).rank = 3 := by
  rw [← M.map_jacobianFactor φ] at hjac
  dsimp only [jacobianFactor] at hjac
  exact matchingJacobian_rank_three
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hjac))))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hjac))))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hjac)))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hjac))))
    (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hjac)))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hjac))
    (right_ne_zero_of_mul hjac)

end IntegralMatchedPin

private theorem adjoin_finite_subalgebra_finiteType {K : Type} [Field K]
    (A₀ : Subalgebra ℤ K) [Algebra.FiniteType ℤ A₀] (extra : Set K) (hextra : extra.Finite) :
    ∃ A : Subalgebra ℤ K, A₀ ≤ A ∧ extra ⊆ A ∧ Algebra.FiniteType ℤ A := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := A₀)
  let T : Set K := (Subtype.val '' (S : Set A₀)) ∪ extra
  have hT : T.Finite := (S.finite_toSet.image Subtype.val).union hextra
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ T
  have hle : A₀ ≤ A := by
    intro x hx
    have hmem : (⟨x, hx⟩ : A₀) ∈ Algebra.adjoin ℤ (S : Set A₀) := hS.symm ▸ trivial
    have hmap : A₀.val ⟨x, hx⟩ ∈ Subalgebra.map A₀.val (Algebra.adjoin ℤ (S : Set A₀)) :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    exact Algebra.adjoin_mono Set.subset_union_left hmap
  exact ⟨A, hle, Set.subset_union_right.trans Algebra.subset_adjoin,
    Algebra.FiniteType.adjoin_of_finite hT⟩

/-- Every `MatchedPinData K B` on finitely generated bar groups descends simultaneously on all
three whole bars (including every mixed word), together with its knot parameters, polygon trace
table, and matching equations, to a single finitely generated `ℤ`-subalgebra `A : Subalgebra ℤ K`
(paper X, lines 1195–1207, 1397–1405). -/
theorem exists_common_domain_of_matchedPin {K : Type} [Field K] [CharZero K] {B : BarGroups}
    (fg : ∀ i, Group.FG (B.H i)) (pin : MatchedPinData K B) :
    ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A) (M : IntegralMatchedPin A B),
      (∀ i, (SLmap A.val.toRingHom).comp (M.ρ i) = pin.ρ i) ∧
      (∀ k, (M.t k : K) = ![pin.x, pin.y, pin.X, pin.Y] k) ∧
      (M.c : K) = pin.c ∧ (M.h : K) = pin.h ∧ (M.C : K) = pin.C ∧
      (M.H' : K) = pin.H' ∧ (M.Z : K) = pin.Z := by
  obtain ⟨A₀, hA₀ft, R₀, hR₀⟩ := exists_common_bar_coefficient_domain fg pin.ρ
  have : Algebra.FiniteType ℤ A₀ := hA₀ft
  obtain ⟨A, hle, hextra, hAft⟩ :=
    adjoin_finite_subalgebra_finiteType A₀ {pin.h, pin.H'} ((Set.finite_singleton _).insert _)
  let incl : A₀ →+* A := (Subalgebra.inclusion hle).toRingHom
  let R (i : Fin 3) : B.H i →* SL A := (SLmap incl).comp (R₀ i)
  have hR (i : Fin 3) : (SLmap A.val.toRingHom).comp (R i) = pin.ρ i := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    ext a b
    exact congrArg (fun f => (f g).val a b) (hR₀ i)
  have htr_eq (i : Fin 3) (g : B.H i) : A.val ((R i g).val.trace) = (pin.ρ i g).val.trace := by
    have h2 : SLmap A.val.toRingHom (R i g) = pin.ρ i g := DFunLike.congr_fun (hR i) g
    rw [← h2]
    exact AddMonoidHom.map_trace A.val.toRingHom (R i g).val
  let cA : A := (R 0 (B.selfA 0 * B.selfB 0)).val.trace
  let CA : A := (R 1 (B.selfA 1 * B.selfB 1)).val.trace
  let hA : A := ⟨pin.h, hextra (Set.mem_insert pin.h {pin.H'})⟩
  let H'A : A := ⟨pin.H', hextra (Set.mem_insert_of_mem pin.h rfl)⟩
  let tA : Fin 4 → A :=
    ![(R 0 (B.selfA 0)).val.trace, (R 0 (B.selfB 0)).val.trace,
      (R 1 (B.selfA 1)).val.trace, (R 1 (B.selfB 1)).val.trace]
  let ZA : A := 2 * (R 2 (B.selfA 2 * B.selfB 2)).val.trace - tA 2 * tA 0
  have hcA : A.val cA = pin.c := (htr_eq 0 _).trans pin.tr_c
  have hCA : A.val CA = pin.C := (htr_eq 1 _).trans pin.tr_C
  have ht0 : A.val (tA 0) = pin.x := (htr_eq 0 (B.selfA 0)).trans pin.matched.p0.1
  have ht1 : A.val (tA 1) = pin.y := (htr_eq 0 (B.selfB 0)).trans pin.matched.p1.1
  have ht2 : A.val (tA 2) = pin.X := (htr_eq 1 (B.selfA 1)).trans pin.matched.p2.1
  have ht3 : A.val (tA 3) = pin.Y := (htr_eq 1 (B.selfB 1)).trans pin.matched.p3.1
  have htA : ∀ k, (tA k : K) = ![pin.x, pin.y, pin.X, pin.Y] k := by
    intro k
    fin_cases k
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
  have hZA : A.val ZA = pin.Z := by
    have hmul : A.val ZA = 2 * A.val (R 2 (B.selfA 2 * B.selfB 2)).val.trace -
        A.val (tA 2) * A.val (tA 0) := by
      simp only [ZA, map_sub, map_mul, map_ofNat]
    rw [hmul, htr_eq 2 _, ht2, ht0]
    exact pin.Z_def.symm
  let M : IntegralMatchedPin A B :=
    { ρ := R
      c := cA
      h := hA
      C := CA
      H' := H'A
      t := tA
      Z := ZA
      matched :=
        { p0 := ⟨rfl, Subtype.val_injective ((htr_eq 2 _).trans
              (pin.matched.p0.2.1.trans ht0.symm)),
            Subtype.val_injective ((htr_eq 0 _).trans
              (pin.matched.p0.2.2.trans ht0.symm))⟩
          p1 := ⟨rfl, Subtype.val_injective ((htr_eq 1 _).trans
              (pin.matched.p1.2.trans ht1.symm))⟩
          p2 := ⟨rfl, Subtype.val_injective ((htr_eq 2 _).trans
              (pin.matched.p2.2.trans ht2.symm))⟩
          p3 := ⟨rfl, Subtype.val_injective ((htr_eq 2 _).trans
              (pin.matched.p3.2.trans ht3.symm))⟩ }
      isMatched :=
        { first := Subtype.val_injective (by
            change A.val (tA 0 - 2) =
              A.val (hA * (tA 0 ^ 2 + tA 1 ^ 2 + cA ^ 2 - cA * tA 0 * tA 1 - 4))
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ht0, ht1, hcA]
            exact pin.eqs.first)
          second := Subtype.val_injective (by
            change A.val (tA 1 - 2) =
              A.val (H'A * (tA 2 ^ 2 + tA 3 ^ 2 + CA ^ 2 - CA * tA 2 * tA 3 - 4))
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ht1, ht2, ht3, hCA]
            exact pin.eqs.second)
          third := Subtype.val_injective (by
            change A.val (ZA ^ 2) =
              A.val ((tA 2 ^ 2 - 4) * (tA 0 ^ 2 - 4) + 4 * (tA 3 - 2))
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ht0, ht2, ht3, hZA]
            exact pin.eqs.fricke) }
      tr_c := rfl
      tr_C := rfl
      h_def := Subtype.val_injective (by
        change A.val (hA * (cA ^ 2 - 4)) = A.val ((R 0 (B.long 0)).val.trace ^ 2 - 4)
        simp only [map_sub, map_mul, map_pow, map_ofNat, hcA, htr_eq 0 (B.long 0)]
        exact pin.h_def)
      H'_def := Subtype.val_injective (by
        change A.val (H'A * (CA ^ 2 - 4)) = A.val ((R 1 (B.long 1)).val.trace ^ 2 - 4)
        simp only [map_sub, map_mul, map_pow, map_ofNat, hCA, htr_eq 1 (B.long 1)]
        exact pin.H'_def)
      Z_def := rfl }
  exact ⟨A, hAft, M, hR, htA, hcA, rfl, hCA, rfl, hZA⟩

/-- Common finitely generated `ℤ`-subalgebra descent for any matched pin on the concrete
satellite bar groups `satelliteBarGroups p₁ p₂ hp₁ hp₂` (paper X, lines 1195–1207, 1397–1405). -/
theorem exists_common_domain_of_satellitePin {K : Type} [Field K] [CharZero K]
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)) :
    ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A)
      (M : IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      (∀ i, (SLmap A.val.toRingHom).comp (M.ρ i) = pin.ρ i) ∧
      (∀ k, (M.t k : K) = ![pin.x, pin.y, pin.X, pin.Y] k) ∧
      (M.c : K) = pin.c ∧ (M.h : K) = pin.h ∧ (M.C : K) = pin.C ∧
      (M.H' : K) = pin.H' ∧ (M.Z : K) = pin.Z :=
  exists_common_domain_of_matchedPin (satelliteBarGroups_wholeBar_fg p₁ p₂ hp₁ hp₂) pin

/-- Existence of a concrete rigid matched pin together with its common finitely generated
`ℤ`-subalgebra integral model `IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂)`
(paper X, Proposition 3.2(1)–(2), lines 1117–1313, 1397–1405). -/
theorem exists_concrete_rigid_pin_common_domain :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂))
      (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A)
      (M : IntegralMatchedPin A (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧ pin.Rigid ∧
      (∀ i, (SLmap A.val.toRingHom).comp (M.ρ i) = pin.ρ i) ∧
      (∀ k, (M.t k : K) = ![pin.x, pin.y, pin.X, pin.Y] k) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, pin, hp₁_p, hp₂_p, hp₁5, hp12, hrigid⟩ :=
    exists_concrete_rigid_matchedPin
  obtain ⟨A, hAft, M, hR, ht, -, -, -, -, -⟩ := exists_common_domain_of_satellitePin pin
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    A, hAft, M, hp₁_p, hp₂_p, hp₁5, hp12, hrigid, hR, ht⟩

end CommonDomainDescent

/-! ### 2. Principal-open localization, uniform non-degeneracy, and mod-41 reduction -/

section LocalizationAndReduction

/-- The product of the six squared-word commutator defects across the six zones
(paper X, lines 1537–1552). -/
def sixZoneDefectProduct {A : Type*} [CommRing A] {Γ : Fin 6 → Type*} [∀ i, Group (Γ i)]
    (ρ : ∀ i, Γ i →* SL A) (u v : ∀ i, Γ i) : A :=
  ∏ i : Fin 6, squareWordDefect (ρ i (u i)) (ρ i (v i))

theorem sixZoneDefectProduct_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {Γ : Fin 6 → Type*} [∀ i, Group (Γ i)] (ρ : ∀ i, Γ i →* SL A) (u v : ∀ i, Γ i)
    (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0) :
    sixZoneDefectProduct ρ u v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => htest i

/-- Localizing an integral domain `A` away from a nonzero element `s` yields an integral domain
into which `A` embeds injectively. -/
theorem isDomain_localizationAway {A : Type*} [CommRing A] [IsDomain A] {s : A} (hs : s ≠ 0) :
    IsDomain (Localization.Away s) ∧ Function.Injective (algebraMap A (Localization.Away s)) := by
  have hle : Submonoid.powers s ≤ nonZeroDivisors A := by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs)
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away s) hle,
    IsLocalization.injective (Localization.Away s) hle⟩

private theorem finiteType_self_localizationAway {A : Type*} [CommRing A] (s : A) :
    Algebra.FiniteType A (Localization.Away s) := by
  refine ⟨⟨{IsLocalization.Away.invSelf s}, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s) z
  have hmul : z = algebraMap A (Localization.Away s) a * (IsLocalization.Away.invSelf s) ^ n := by
    have hinv : algebraMap A (Localization.Away s) (s ^ n) *
        (IsLocalization.Away.invSelf s) ^ n = 1 := by
      rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    calc z = z * (algebraMap A (Localization.Away s) (s ^ n) *
            (IsLocalization.Away.invSelf s) ^ n) := by rw [hinv, mul_one]
      _ = (z * algebraMap A (Localization.Away s) (s ^ n)) *
            (IsLocalization.Away.invSelf s) ^ n := by rw [mul_assoc]
      _ = algebraMap A (Localization.Away s) a * (IsLocalization.Away.invSelf s) ^ n := by
            rw [hz]
  rw [hmul]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n

/-- Localizing a finitely generated `R`-algebra `A` away from `s : A` remains of finite type over
`R`. -/
theorem finiteType_localizationAway {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (s : A) :
    Algebra.FiniteType R (Localization.Away s) :=
  Algebra.FiniteType.trans (R := R) (S := A) (A := Localization.Away s)
    inferInstance (finiteType_self_localizationAway s)

/-- Inverting `openFactor * sixZoneDefectProduct ρ u v` makes both `openFactor` and every
individual zone's `squareWordDefect` a unit in `Localization.Away`. -/
theorem isUnit_open_and_defects_localizationAway {A : Type*} [CommRing A]
    {Γ : Fin 6 → Type*} [∀ i, Group (Γ i)] (ρ : ∀ i, Γ i →* SL A) (u v : ∀ i, Γ i)
    (openFactor : A) :
    let s := openFactor * sixZoneDefectProduct ρ u v
    let U := Localization.Away s
    let ι := algebraMap A U
    IsUnit (ι openFactor) ∧
      ∀ i : Fin 6, IsUnit (squareWordDefect ((SLmap ι).comp (ρ i) (u i))
        ((SLmap ι).comp (ρ i) (v i))) := by
  intro s U ι
  have hs : IsUnit (ι s) := IsLocalization.Away.algebraMap_isUnit s
  have hs' : IsUnit (ι openFactor * ι (sixZoneDefectProduct ρ u v)) := by
    simpa only [s, map_mul] using hs
  refine ⟨isUnit_of_mul_isUnit_left hs', fun i => ?_⟩
  have hprod : IsUnit (∏ j : Fin 6, ι (squareWordDefect (ρ j (u j)) (ρ j (v j)))) := by
    simpa only [sixZoneDefectProduct, map_prod] using isUnit_of_mul_isUnit_right hs'
  have hi : IsUnit (ι (squareWordDefect (ρ i (u i)) (ρ i (v i)))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hprod
    exact isUnit_of_mul_isUnit_left hprod
  simpa only [MonoidHom.comp_apply, ← ProjectiveLine.map_squareWordDefect] using hi

/-- On the principal open `Localization.Away (openFactor * sixZoneDefectProduct ρ u v)`,
short projective orbits (of size 1 or 2) are excluded uniformly at every finite-field evaluation
in every zone (paper X, lines 1537–1552). -/
theorem two_lt_card_orbit_of_localizationAway {A : Type*} [CommRing A]
    {Γ : Fin 6 → Type*} [∀ i, Group (Γ i)] (ρ : ∀ i, Γ i →* SL A) (u v : ∀ i, Γ i)
    (openFactor : A) (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [CharP F p]
    (ψ : Localization.Away (openFactor * sixZoneDefectProduct ρ u v) →+* F)
    (i : Fin 6) (y : QuadraticLine F p) :
    2 < Nat.card (MulAction.orbit
      (((projectiveQuotient F).comp (SLmap ψ)).comp
        ((SLmap (algebraMap A _)).comp (ρ i))).range y) := by
  have hunit := (isUnit_open_and_defects_localizationAway ρ u v openFactor).2 i
  exact two_lt_card_orbit_of_isUnit_squareWordDefect p
    ((SLmap (algebraMap A _)).comp (ρ i)) (u i) (v i) hunit ψ y

/-- On `Localization.Away (M.jacobianFactor * r)`, every field specialization of an integral
matched pin retains rank 3 for all four column-deleted matching Jacobians
(paper X, lines 1158–1160). -/
theorem IntegralMatchedPin.matchingJacobian_rank_three_of_localizationAway
    {A F : Type} [CommRing A] [Field F] {B : BarGroups}
    (M : IntegralMatchedPin A B) (r : A)
    (ψ : Localization.Away (M.jacobianFactor * r) →+* F) :
    let φ := ψ.comp (algebraMap A (Localization.Away (M.jacobianFactor * r)))
    ∀ v : Fin 4,
      ((matchingJacobian (M.map φ).c (M.map φ).h (M.map φ).C (M.map φ).H'
        ((M.map φ).t 0) ((M.map φ).t 1) ((M.map φ).t 2) ((M.map φ).t 3) (M.map φ).Z).submatrix
          id (Fin.succAbove v.castSucc)).rank = 3 := by
  intro φ
  have hs : IsUnit (algebraMap A (Localization.Away (M.jacobianFactor * r))
      (M.jacobianFactor * r)) :=
    IsLocalization.Away.algebraMap_isUnit (M.jacobianFactor * r)
  rw [map_mul] at hs
  have hjac : IsUnit (φ M.jacobianFactor) := (isUnit_of_mul_isUnit_left hs).map ψ
  exact M.matchingJacobian_rank_three_of_map φ hjac.ne_zero

/-- The quotient of a commutative ring `A` by a prime ideal `P` containing `41` has
characteristic `41`. -/
theorem charP_quotient_of_mem_prime {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (h41 : (41 : A) ∈ P) : CharP (A ⧸ P) 41 := by
  have h0 : ((41 : ℕ) : A ⧸ P) = 0 := by
    change (Ideal.Quotient.mk P (41 : A)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h41
  have hdvd : ringChar (A ⧸ P) ∣ 41 := ringChar.dvd h0
  rcases (by decide : Nat.Prime 41).eq_one_or_self_of_dvd _ hdvd with h1 | h41'
  · exfalso
    have h10 : ((1 : ℕ) : A ⧸ P) = 0 := by
      rw [← h1]
      exact ringChar.Nat.cast_ringChar
    simp at h10
  · rw [← h41']
    exact ringChar.charP (A ⧸ P)

/-- Reducing a finitely generated `ℤ`-algebra `A` modulo a prime ideal `P` equipped with a
`ZMod 41`-algebra structure (for instance `ZMod.algebra (A ⧸ P) 41` whenever `(41 : A) ∈ P`)
yields a finitely generated `ZMod 41`-algebra. -/
theorem finiteType_zmod41_quotient_of_int {A : Type*} [CommRing A] [Algebra.FiniteType ℤ A]
    (P : Ideal A) [Algebra (ZMod 41) (A ⧸ P)] :
    Algebra.FiniteType (ZMod 41) (A ⧸ P) := by
  have : Algebra.FiniteType ℤ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ P) Ideal.Quotient.mk_surjective
  exact Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod 41) (A ⧸ P)

end LocalizationAndReduction

/-! ### 3. Bridge to `UnconditionalPinTests` via principal-open localization -/

section UnconditionalPinTestsBridge

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem transcendental_of_injective_algHom {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f)
    {a : A} (ha : Transcendental R a) : Transcendental R (f a) := by
  rintro ⟨p, hp, hpe⟩
  apply ha
  refine ⟨p, hp, hf ?_⟩
  rw [← Polynomial.aeval_algHom_apply, hpe, map_zero]

/-- I.24, paper X lines 1523–1558 and 1591–1603. Specialization of
`exists_pin_projective_prescriptions_of_finiteType` removing the `IsUnit` hypothesis on
`squareWordDefect`: over a finite-type integral domain `A` over `ZMod 41`, mere nonvanishing
`squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0` (together with any nonzero `openFactor : A`)
suffices after passing to `Localization.Away (openFactor * sixZoneDefectProduct ρ u v)`. -/
theorem exists_pin_projective_prescriptions_of_nonzero_defects_away
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL A)
    (hmeridian : ∀ j, Transcendental (ZMod 41) ((meridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (ρ : ∀ i, Γ i →* SL A) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap (x j).toRingHom (ρ i w))) ∧
          (∀ j, x j openFactor ≠ 0) ∧
          (∀ j i, squareWordDefect (SLmap (x j).toRingHom (ρ i (u i)))
            (SLmap (x j).toRingHom (ρ i (v i))) ≠ 0) := by
  let s : A := openFactor * sixZoneDefectProduct ρ u v
  have hs : s ≠ 0 := mul_ne_zero hopen (sixZoneDefectProduct_ne_zero ρ u v htest)
  let U := Localization.Away s
  obtain ⟨hUdom, hUinj⟩ := isDomain_localizationAway hs
  have : IsDomain U := hUdom
  have : Algebra.FiniteType (ZMod 41) U := finiteType_localizationAway s
  let ιAlg : A →ₐ[ZMod 41] U := IsScalarTower.toAlgHom (ZMod 41) A U
  let ι : A →+* U := algebraMap A U
  let traceU (i : Fin 6) : U := ι (trace i)
  have htraceU (i : Fin 6) : Transcendental (ZMod 41) (traceU i) :=
    transcendental_of_injective_algHom ιAlg hUinj (htrace i)
  let meridianU (k : Fin 4) : SL U := SLmap ι (meridian k)
  have hmeridianU (k : Fin 4) : Transcendental (ZMod 41) ((meridianU k).val.trace ^ 2) := by
    have htr : (meridianU k).val.trace ^ 2 = ι ((meridian k).val.trace ^ 2) := by
      rw [map_pow]
      congr 1
      exact (AddMonoidHom.map_trace ι (meridian k).val).symm
    rw [htr]
    exact transcendental_of_injective_algHom ιAlg hUinj (hmeridian k)
  let eigenvalueU (k : Fin 4) : Uˣ := Units.map ι.toMonoidHom (eigenvalue k)
  have hEigenU (k : Fin 4) : (meridianU k).val.charpoly.IsRoot (eigenvalueU k : U) := by
    change (((meridian k).val.map ι).charpoly).IsRoot (ι (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact (hEigen k).map ι
  let ρU (i : Fin 6) : Γ i →* SL U := (SLmap ι).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) = meridianU (shared i) := by
    ext a b
    simp [ρU, meridianU, hWord i]
  obtain ⟨hopenU, htestU⟩ := isUnit_open_and_defects_localizationAway ρ u v openFactor
  obtain ⟨B, hBf, hBfin, hBchar, hpresc⟩ :=
    exists_pin_projective_prescriptions_of_finiteType (A := U)
      traceU htraceU meridianU hmeridianU eigenvalueU hEigenU ρU word shared hWordU u v htestU
  refine ⟨B, hBf, hBfin, hBchar, fun m minDegree => ?_⟩
  obtain ⟨d, hd, xU, hprim, hord, hsurj⟩ := hpresc m minDegree
  let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let x (j : Fin m) : A →ₐ[ZMod 41] E j := (xU j).comp ιAlg
  refine ⟨d, hd, x, fun j i => hprim j i, fun j k => ?_, fun i => ?_, fun j => ?_, fun j i => ?_⟩
  · have hu : Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (xU j).toRingHom.toMonoidHom (eigenvalueU k) :=
      Units.ext rfl
    rw [hu]
    exact hord j k
  · have hmap : (fun w j ↦ projectiveQuotient (E j) (SLmap (x j).toRingHom (ρ i w))) =
        (fun w j ↦ projectiveQuotient (E j) (SLmap (xU j).toRingHom (ρU i w))) := by
      funext w j
      congr 1
    rw [hmap]
    exact hsurj i
  · exact (hopenU.map (xU j).toRingHom).ne_zero
  · have hdef : squareWordDefect (SLmap (x j).toRingHom (ρ i (u i)))
        (SLmap (x j).toRingHom (ρ i (v i))) =
        (xU j).toRingHom (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
      rw [ProjectiveLine.map_squareWordDefect]
      rfl
    rw [hdef]
    exact ((htestU i).map (xU j).toRingHom).ne_zero

/-- I.24, paper X lines 1523–1558 and 1591–1603. Direct drop-in strengthening of
`exists_pin_projective_prescriptions_of_finiteType` requiring only nonzero (rather than unit)
`squareWordDefect` in the finite-type `ZMod 41`-domain `A`. -/
theorem exists_pin_projective_prescriptions_of_nonzero_defects
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL A)
    (hmeridian : ∀ j, Transcendental (ZMod 41) ((meridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (meridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (ρ : ∀ i, Γ i →* SL A) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, squareWordDefect (ρ i (u i)) (ρ i (v i)) ≠ 0) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap (x j).toRingHom (ρ i w)) := by
  obtain ⟨B, hBf, hBfin, hBchar, hpresc⟩ :=
    exists_pin_projective_prescriptions_of_nonzero_defects_away
      trace htrace meridian hmeridian eigenvalue hEigen ρ word shared hWord u v htest 1 one_ne_zero
  exact ⟨B, hBf, hBfin, hBchar, fun m minDegree => by
    obtain ⟨d, hd, x, hprim, hord, hsurj, -, -⟩ := hpresc m minDegree
    exact ⟨d, hd, x, hprim, hord, hsurj⟩⟩

/-- Bar index `0, 0, 0, 1, 1, 1` for the six constituent zones of the two knot bars
(paper X, lines 1529–1545). -/
def pinZoneBar : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨_ + 5, _⟩ => 1

/-- Piece index `0, 1, 2, 0, 1, 2` (free pair, link, companion) for the six constituent zones of
the two knot bars (paper X, lines 1529–1545). -/
def pinZonePiece : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨_ + 5, _⟩ => 2

/-- The six constituent zone groups of `B : BarGroups`, ordered by knot bar and then free pair,
link, companion. -/
def pinZoneGroup (B : BarGroups) (i : Fin 6) : Type :=
  B.piece (pinZoneBar i) (pinZonePiece i)

instance pinZoneGroupGroup (B : BarGroups) (i : Fin 6) : Group (pinZoneGroup B i) :=
  inferInstanceAs (Group (B.piece (pinZoneBar i) (pinZonePiece i)))

/-- Restriction of an integral matched pin `M` to each of the six knot-bar constituent zones. -/
def IntegralMatchedPin.zoneRep {R : Type} [CommRing R] {B : BarGroups}
    (M : IntegralMatchedPin R B) (i : Fin 6) : pinZoneGroup B i →* SL R :=
  (M.ρ (pinZoneBar i)).comp (B.incl (pinZoneBar i) (pinZonePiece i))

/-- The four shared meridians of the two knot bars: `a₀ b₀`, `W₀`, `a₁ b₁`, `W₁`
(paper X, lines 1525–1536). -/
def IntegralMatchedPin.sharedMeridian {R : Type} [CommRing R] {B : BarGroups}
    (M : IntegralMatchedPin R B) : Fin 4 → SL R :=
  ![M.ρ 0 (B.selfA 0 * B.selfB 0), M.ρ 0 (B.gluingMeridian 0),
    M.ρ 1 (B.selfA 1 * B.selfB 1), M.ρ 1 (B.gluingMeridian 1)]

theorem exists_zone_shared_words (B : BarGroups) :
    ∃ (word : ∀ i : Fin 6, pinZoneGroup B i) (shared : Fin 6 → Fin 4),
      ∀ {R : Type} [CommRing R] (M : IntegralMatchedPin R B) (i : Fin 6),
        M.zoneRep i (word i) = M.sharedMeridian (shared i) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := B.self_mem 0
  obtain ⟨⟨lJ₀, hlJ₀⟩, ⟨μT₀, hμT₀⟩⟩ := B.gluingMeridian_mem 0
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := B.self_mem 1
  obtain ⟨⟨lJ₁, hlJ₁⟩, ⟨μT₁, hμT₁⟩⟩ := B.gluingMeridian_mem 1
  let word : ∀ i : Fin 6, pinZoneGroup B i
    | ⟨0, _⟩ => a₀ * b₀
    | ⟨1, _⟩ => lJ₀
    | ⟨2, _⟩ => μT₀
    | ⟨3, _⟩ => a₁ * b₁
    | ⟨4, _⟩ => lJ₁
    | ⟨_ + 5, _⟩ => μT₁
  refine ⟨word, ![0, 1, 1, 2, 3, 3], fun {R} _ M i => ?_⟩
  fin_cases i
  · change M.ρ 0 (B.incl 0 0 (a₀ * b₀)) = M.ρ 0 (B.selfA 0 * B.selfB 0)
    rw [map_mul, ha₀, hb₀]
  · exact congrArg (M.ρ 0) hlJ₀
  · exact congrArg (M.ρ 0) hμT₀
  · change M.ρ 1 (B.incl 1 0 (a₁ * b₁)) = M.ρ 1 (B.selfA 1 * B.selfB 1)
    rw [map_mul, ha₁, hb₁]
  · exact congrArg (M.ρ 1) hlJ₁
  · exact congrArg (M.ρ 1) hμT₁

/-- I.24, paper X lines 1523–1603. Specialization of an `IntegralMatchedPin A B` over a
finite-type integral domain `A` over `ZMod 41`: given six transcendental zone traces, unit
eigenvalues with transcendental squared traces on the four shared meridians, six pairs of zone
words with nonzero `squareWordDefect`, and a nonzero `openFactor : A`, there is a finite field
`B₀` of characteristic `41` supplying simultaneous odd-degree evaluations `x j : A →ₐ[ZMod 41] E j`
with primitive trace generation, large meridian orders, simultaneous projective surjectivity in
all six constituent zones, and nonvanishing `x j openFactor ≠ 0`. -/
theorem IntegralMatchedPin.exists_projective_prescriptions
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (hmeridian : ∀ j, Transcendental (ZMod 41) ((M.sharedMeridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ j, (M.sharedMeridian j).val.charpoly.IsRoot (eigenvalue j : A))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i)) ≠ 0)
    (openFactor : A) (hopen : openFactor ≠ 0) :
    ∃ (B₀ : Type) (_ : Field B₀) (_ : Finite B₀) (_ : CharP B₀ 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap (x j).toRingHom (M.zoneRep i w))) ∧
          (∀ j, x j openFactor ≠ 0) := by
  obtain ⟨word, shared, hWord⟩ := exists_zone_shared_words B
  obtain ⟨B₀, hBf, hBfin, hBchar, hpresc⟩ :=
    exists_pin_projective_prescriptions_of_nonzero_defects_away
      trace htrace M.sharedMeridian hmeridian eigenvalue hEigen
      M.zoneRep word shared (hWord M) u v htest openFactor hopen
  exact ⟨B₀, hBf, hBfin, hBchar, fun m minDegree => by
    obtain ⟨d, hd, x, hprim, hord, hsurj, hop, -⟩ := hpresc m minDegree
    exact ⟨d, hd, x, hprim, hord, hsurj, hop⟩⟩

/-- Reduction of an `IntegralMatchedPin A B` over a finitely generated `ℤ`-algebra `A` modulo a
prime ideal `P` (with a `ZMod 41`-algebra structure on `A ⧸ P`, such as `ZMod.algebra (A ⧸ P) 41`
from `charP_quotient_of_mem_prime` when `(41 : A) ∈ P`), wired directly into
`IntegralMatchedPin.exists_projective_prescriptions` (paper X, lines 1397–1405, 1523–1603). -/
theorem IntegralMatchedPin.exists_projective_prescriptions_mod_prime
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (P : Ideal A) [P.IsPrime] [Algebra (ZMod 41) (A ⧸ P)]
    (trace : Fin 6 → A)
    (htrace : ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mk P (trace i)))
    (hmeridian : ∀ j, Transcendental (ZMod 41)
      (((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → (A ⧸ P)ˣ)
    (hEigen : ∀ j,
      ((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.charpoly.IsRoot
        (eigenvalue j : A ⧸ P))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i,
      Ideal.Quotient.mk P (squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i))) ≠ 0)
    (openFactor : A) (hopen : Ideal.Quotient.mk P openFactor ≠ 0) :
    ∃ (B₀ : Type) (_ : Field B₀) (_ : Finite B₀) (_ : CharP B₀ 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A ⧸ P →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (Ideal.Quotient.mk P (trace i))} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap ((x j).toRingHom.comp (Ideal.Quotient.mk P)) (M.zoneRep i w))) ∧
          (∀ j, x j (Ideal.Quotient.mk P openFactor) ≠ 0) := by
  have : Algebra.FiniteType (ZMod 41) (A ⧸ P) := finiteType_zmod41_quotient_of_int P
  let q := Ideal.Quotient.mk P
  let Mq := M.map q
  have htestQ (i : Fin 6) : squareWordDefect (Mq.zoneRep i (u i)) (Mq.zoneRep i (v i)) ≠ 0 := by
    change squareWordDefect (SLmap q (M.zoneRep i (u i))) (SLmap q (M.zoneRep i (v i))) ≠ 0
    rw [← ProjectiveLine.map_squareWordDefect]
    exact htest i
  obtain ⟨B₀, hBf, hBfin, hBchar, hpresc⟩ :=
    Mq.exists_projective_prescriptions (fun i => q (trace i)) htrace hmeridian
      eigenvalue hEigen u v htestQ (q openFactor) hopen
  refine ⟨B₀, hBf, hBfin, hBchar, fun m minDegree => ?_⟩
  obtain ⟨d, hd, x, hprim, hord, hsurj, hop⟩ := hpresc m minDegree
  refine ⟨d, hd, x, hprim, hord, fun i => ?_, hop⟩
  have hmap : (fun w j ↦ projectiveQuotient (FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1))
        (SLmap ((x j).toRingHom.comp q) (M.zoneRep i w))) =
      (fun w j ↦ projectiveQuotient (FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1))
        (SLmap (x j).toRingHom (Mq.zoneRep i w))) := by
    funext w j
    congr 1
  rw [hmap]
  exact hsurj i

end UnconditionalPinTestsBridge

end ExoticS4.Characters
