module

public import ExoticS4.Paper.Characters.Marking
public import ExoticS4.Paper.Characters.PinCurveCount
public import TauCeti.FieldTheory.Finite.EulerCriterion
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Independent projective prescriptions over distinct finite fields

In X l.1537–1558 choose a separate sufficiently large field for each test point.
Different field orders exclude graph linkages between the simple projective images.
The mod-41 curve count supplies test points once the slice bounds are given.
Odd extension degrees over the field of definition preserve the constant square classes
compared in X l.1595–1603.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix

open scoped Classical in
/-- I.24, X l.1523–1545 (for any prime `p`). The points supplied to this theorem are evaluations of
the full residue algebra, so their images retain all cycle coordinates. -/
theorem card_pin_tests_of_curve_count_of_prime {p : ℕ} [Fact p.Prime] {B A : Type}
    [Field B] [Finite B] [CharP B p]
    [CommRing A] [Algebra B A] (zoneTrace : Fin 6 → A) (degree : Fin 6 → ℕ) (g R : ℕ)
    (points : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], Finset (A →ₐ[B] E))
    (hfiber : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 6) (a : E),
      ((points E).filter fun x ↦ x (zoneTrace i) = a).card ≤ degree i)
    (hcurve : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E],
      (Fintype.card E : ℝ) + 1 ≤ (points E).card + R + 2 * g * Real.sqrt (Fintype.card E)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 2 + 1 ≤
        (((points E).filter fun x ↦ ∀ i, Subfield.closure {x (zoneTrace i)} = ⊤).card : ℝ) := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt
    (max (16 * (2 * (g : ℝ) + 2 * ∑ i, (degree i : ℝ)) ^ 2) (4 * (R : ℝ)))
  refine ⟨d₀, fun E _ _ _ hd ↦ ?_⟩
  let : Fintype B := Fintype.ofFinite B
  have : CharP E p := charP_of_injective_algebraMap (algebraMap B E).injective p
  have hcard : Module.finrank B E ≤ Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := B)]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left Fintype.one_lt_card _)
  have hsize := hd₀.le.trans (show (d₀ : ℝ) ≤ Fintype.card E by exact_mod_cast hd.trans hcard)
  exact card_usable_pin_points_of_prime (p := p) (points E) (fun i x ↦ x (zoneTrace i)) degree g R
    (hfiber E) (hcurve E) ((le_max_left _ _).trans hsize) ((le_max_right _ _).trans hsize)

open scoped Classical in
/-- I.24, X l.1523–1545. The points supplied to this theorem are evaluations of the
full residue algebra, so their images retain all cycle coordinates. The six
distinguished elements are the zone trace squares. The two input bounds describe
the chosen open slice and are uniform over extensions of its field of definition. -/
theorem card_pin_tests_of_curve_count {B A : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] (zoneTrace : Fin 6 → A) (degree : Fin 6 → ℕ) (g R : ℕ)
    (points : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], Finset (A →ₐ[B] E))
    (hfiber : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 6) (a : E),
      ((points E).filter fun x ↦ x (zoneTrace i) = a).card ≤ degree i)
    (hcurve : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E],
      (Fintype.card E : ℝ) + 1 ≤ (points E).card + R + 2 * g * Real.sqrt (Fintype.card E)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 2 + 1 ≤
        (((points E).filter fun x ↦ ∀ i, Subfield.closure {x (zoneTrace i)} = ⊤).card : ℝ) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_pin_tests_of_curve_count_of_prime (p := 41) zoneTrace degree g R points hfiber hcurve


private theorem twice_card_projective (F : Type*) [Field F] [NeZero (2 : F)] :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) * 2 =
      Nat.card F * (Nat.card F ^ 2 - 1) := by
  simpa only [SpecialLinearGroup.card_center_eq_two_of_neZero, TauCeti.natCard_SL_fin_two]
    using (Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (SpecialLinearGroup (Fin 2) F))).symm

private theorem projective_card_lt {F E : Type*} [Field F] [Field E]
    [NeZero (2 : F)] [NeZero (2 : E)] (hF : 4 ≤ Nat.card F) (hlt : Nat.card F < Nat.card E) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) <
      Nat.card (ProjectiveSpecialLinearGroup (Fin 2) E) := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2)
  simpa only [twice_card_projective] using
    Nat.mul_lt_mul_of_lt_of_le' hlt (Nat.sub_le_sub_right (Nat.pow_le_pow_left hlt.le 2) 1)
      (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 4 ^ 2) (Nat.pow_le_pow_left hF 2)))

/-- The simultaneous prescription in X l.1552–1558 over test fields of different
cardinalities. Each individual projective specialization must be surjective. -/
theorem eq_top_of_distinct_test_fields {ι : Type*} [Finite ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, NeZero (2 : F i)]
    (hsize : ∀ i, 4 ≤ Nat.card (F i)) (hinj : Function.Injective fun i ↦ Nat.card (F i))
    (H : Subgroup (∀ i, ProjectiveSpecialLinearGroup (Fin 2) (F i)))
    (hsub : ∀ i a, ∃ g ∈ H, g i = a) : H = ⊤ :=
  letI (i : ι) : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (F i)) :=
    ProjectiveSpecialLinearGroup.rank_two_simple (hsize i)
  letI (i : ι) : Group.IsPerfect (SpecialLinearGroup (Fin 2) (F i)) :=
    ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (hsize i)⟩
  Classical.byContradiction fun hH ↦
    let ⟨i, j, hij, e, _⟩ := exists_linked_factors
      (fun i ↦ Group.IsPerfect.not_isMulCommutative
        (ProjectiveSpecialLinearGroup (Fin 2) (F i))) H hsub hH
    have hc := Nat.card_congr e.toEquiv
    (lt_or_gt_of_ne (hinj.ne hij)).elim
      (fun h ↦ (projective_card_lt (hsize i) h).ne hc)
      (fun h ↦ (projective_card_lt (hsize j) h).ne hc.symm)

/-- A single word realizes a tuple of projective prescriptions at tests of distinct
field orders (X l.1552–1558 and 1591–1594). -/
theorem surjective_projective_prescriptions_of_distinct_test_fields {ι Γ : Type*}
    [Finite ι] [Group Γ] (F : ι → Type*) [∀ i, Field (F i)] [∀ i, NeZero (2 : F i)]
    (hsize : ∀ i, 4 ≤ Nat.card (F i)) (hinj : Function.Injective fun i ↦ Nat.card (F i))
    (ρ : ∀ i, Γ →* ProjectiveSpecialLinearGroup (Fin 2) (F i))
    (hρ : ∀ i, Function.Surjective (ρ i)) :
    Function.Surjective (fun w i ↦ ρ i w) :=
  let f := MonoidHom.pi ρ
  MonoidHom.range_eq_top.mp <|
    eq_top_of_distinct_test_fields F hsize hinj f.range fun i a ↦
      let ⟨w, hw⟩ := hρ i a
      ⟨f w, ⟨w, rfl⟩, hw⟩

/-- A correction by a constant has the same square class at two tests of odd degrees
over their common field of definition (X l.1595–1603). -/
theorem isSquare_at_odd_tests_iff {B F E : Type*} [Field B] [Field F] [Field E]
    [Finite F] [Finite E] [Algebra B F] [Algebra B E]
    (hF : Odd (Module.finrank B F)) (hE : Odd (Module.finrank B E)) (c : B) :
    IsSquare (algebraMap B F c) ↔ IsSquare (algebraMap B E c) := by
  simp only [TauCeti.FiniteField.isSquare_algebraMap_iff, Nat.not_even_iff_odd.mpr hF,
    Nat.not_even_iff_odd.mpr hE, or_false]

end ExoticS4.Characters.Marking
