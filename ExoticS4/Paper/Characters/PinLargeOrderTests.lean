module

public import ExoticS4.Paper.Characters.MarkingTestFields
public import ExoticS4.Paper.Characters.PinLargeOrderCount

/-!
# Test points with four large-order meridians

The large-order test of X l.1537–1551 keeps the six primitive zone traces and
removes the points where one of the four split meridians has short order.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Finset

open scoped Classical in
/-- I.24, X l.1537–1551 (for any prime `p`). The six zone trace charts and four meridian trace
charts, together with the point lower bound, give at least `q/4 + 1` simultaneously usable
evaluations in every sufficiently large extension. -/
theorem card_pin_large_order_tests_of_curve_count_of_prime {p : ℕ} [Fact p.Prime] {B A : Type}
    [Field B] [Finite B] [CharP B p]
    [CommRing A] [Algebra B A] (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (zoneDegree : Fin 6 → ℕ) (meridianDegree : Fin 4 → ℕ) (g R : ℕ)
    (points : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], Finset (A →ₐ[B] E))
    (hfiber : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 6) (a : E),
      ((points E).filter fun x ↦ x (trace i) = a).card ≤ zoneDegree i)
    (hmeridian : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 4) (a : E),
      ((points E).filter fun x ↦ x (((eigenvalue i : A) + (↑(eigenvalue i)⁻¹ : A)) ^ 2) = a).card
        ≤ meridianDegree i)
    (hcurve : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E],
      (Fintype.card E : ℝ) + 1 ≤ (points E).card + R + 2 * g * Real.sqrt (Fintype.card E)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤ (((points E).filter fun x ↦
        (∀ i, Subfield.closure {x (trace i)} = ⊤) ∧
        ∀ i, (Fintype.card E).sqrt + 1 <
          orderOf (Units.map x.toRingHom.toMonoidHom (eigenvalue i) ^ 2)).card : ℝ) := by
  classical
  obtain ⟨d₁, hd₁⟩ :=
    card_pin_tests_of_curve_count_of_prime (p := p) trace zoneDegree g R points hfiber hcurve
  let C : ℝ := (∑ i, (meridianDegree i : ℝ)) * (2 * 4 ^ 16)
  obtain ⟨d₂, hd₂⟩ := exists_nat_gt ((4 * C) ^ 4)
  refine ⟨max d₁ d₂, fun E _ _ _ hd ↦ ?_⟩
  let q := Fintype.card E
  let root := Real.sqrt (Real.sqrt q)
  let primitive := (points E).filter fun x ↦ ∀ i, Subfield.closure {x (trace i)} = ⊤
  let z (i : Fin 4) (x : A →ₐ[B] E) := Units.map x.toRingHom.toMonoidHom (eigenvalue i)
  let good (x : A →ₐ[B] E) := ∀ i, q.sqrt + 1 < orderOf (z i x ^ 2)
  have hprim : (q : ℝ) / 2 + 1 ≤ primitive.card := hd₁ E ((le_max_left _ _).trans hd)
  have hshort : ((primitive.filter fun x ↦ ¬good x).card : ℝ) ≤ C * root ^ 3 := by
    simp only [good, not_forall, not_lt]
    refine card_pin_points_failing_large_order primitive z meridianDegree fun i a ↦ ?_
    have hf := hmeridian E i a
    simp only [map_pow, map_add] at hf
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hf
  let : Fintype B := Fintype.ofFinite B
  have hq : Module.finrank B E ≤ q := by
    rw [show q = Fintype.card E from rfl, Module.card_eq_pow_finrank (K := B)]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left Fintype.one_lt_card _)
  have hroot : root ^ 4 = q := calc
    _ = (root ^ 2) ^ 2 := by ring
    _ = q := by dsimp [root]; rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hsize : (4 * C) ^ 4 ≤ q := hd₂.le.trans (by
    exact_mod_cast (le_max_right d₁ d₂).trans (hd.trans hq))
  have hC : 4 * C ≤ root :=
    (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)).mp
      (by rw [hroot]; exact hsize)
  have hloss : 4 * (C * root ^ 3) ≤ q := calc
    _ = (4 * C) * root ^ 3 := by ring
    _ ≤ root * root ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = q := by rw [← pow_succ', hroot]
  have hpartition : ((primitive.filter good).card : ℝ) +
      ((primitive.filter fun x ↦ ¬good x).card : ℝ) = primitive.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := primitive) good
  rw [← filter_filter]
  change (q : ℝ) / 4 + 1 ≤ ((primitive.filter good).card : ℝ)
  linarith only [hprim, hshort, hloss, hpartition]

open scoped Classical in
/-- I.24, X l.1537–1551. The six zone trace charts and four meridian trace
charts, together with the point lower bound, give at least `q/4 + 1`
simultaneously usable evaluations in every sufficiently large extension.
The order thresholds are integer floors of `√q + 1`. -/
theorem card_pin_large_order_tests_of_curve_count {B A : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (zoneDegree : Fin 6 → ℕ) (meridianDegree : Fin 4 → ℕ) (g R : ℕ)
    (points : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], Finset (A →ₐ[B] E))
    (hfiber : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 6) (a : E),
      ((points E).filter fun x ↦ x (trace i) = a).card ≤ zoneDegree i)
    (hmeridian : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] (i : Fin 4) (a : E),
      ((points E).filter fun x ↦ x (((eigenvalue i : A) + (↑(eigenvalue i)⁻¹ : A)) ^ 2) = a).card
        ≤ meridianDegree i)
    (hcurve : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E],
      (Fintype.card E : ℝ) + 1 ≤ (points E).card + R + 2 * g * Real.sqrt (Fintype.card E)) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤ (((points E).filter fun x ↦
        (∀ i, Subfield.closure {x (trace i)} = ⊤) ∧
        ∀ i, (Fintype.card E).sqrt + 1 <
          orderOf (Units.map x.toRingHom.toMonoidHom (eigenvalue i) ^ 2)).card : ℝ) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_pin_large_order_tests_of_curve_count_of_prime (p := 41) trace eigenvalue zoneDegree
    meridianDegree g R points hfiber hmeridian hcurve

end ExoticS4.Characters.Marking
