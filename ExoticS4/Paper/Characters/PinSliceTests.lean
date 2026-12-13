module

public import ExoticS4.Paper.Characters.PinTraceCharts
public import ExoticS4.Paper.Characters.PinCurveCount
public import ExoticS4.Paper.Characters.MarkingTestFields
public import ExoticS4.Paper.Characters.PinLargeOrderTests
public import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Test points of the full pin slice

The finite charts supply all six fiber estimates in X l.1537–1545. The analytic
input is only the lower count on the chosen common open over its finite constants.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Polynomial

universe u v w

variable {B : Type u} {A : Type v} [Field B] [CommRing A] [Algebra B A] {s f : A}

/-- The rank over the trace coordinate, counting inseparable degree as well
(X l.1539–1541). -/
noncomputable def PinTraceChart.degree (c : PinTraceChart B s f) : ℕ :=
  letI := (aeval c.coordinate : B[X] →ₐ[B] c.ring).toRingHom.toAlgebra
  Module.finrank B[X] c.ring

open scoped Classical in
/-- Every fiber on the common open is bounded by the rank of its trace chart at
all field-valued trace values, even if the trace is inseparable (X l.1539–1541). -/
theorem PinTraceChart.card_fiber_le (c : PinTraceChart.{u, v, w} B s f) {E : Type w} [Field E]
    [Algebra B E] (points : Finset (Localization.Away s →ₐ[B] E)) (a : E) :
    (points.filter (fun x ↦ x (algebraMap A (Localization.Away s) f) = a)).card ≤ c.degree := by
  let : Algebra B[X] c.ring := (aeval c.coordinate : B[X] →ₐ[B] c.ring).toRingHom.toAlgebra
  have : IsScalarTower B B[X] c.ring :=
    .of_algebraMap_eq fun b ↦ ((aeval c.coordinate).commutes b).symm
  have hfin : Module.Finite B[X] c.ring := c.finite_free.1
  have hfree : Module.Free B[X] c.ring := c.finite_free.2
  let e : (Localization.Away s →ₐ[B] E) ↪ (c.ring →ₐ[B] E) :=
    ⟨fun x ↦ x.comp ((IsScalarTower.toAlgHom B A (Localization.Away s)).comp c.ring.val),
    c.restrict_injective⟩
  rw [← Finset.card_map e]
  apply (Finset.card_le_card ?_).trans (card_pin_trace_fiber_le_finrank (points.map e) a)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨hx, htrace⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
  change x (algebraMap A (Localization.Away s) ((aeval c.coordinate X : c.ring) : A)) = a
  rwa [aeval_X, c.coordinate_eq]

/-- An injective restriction to a finite-type trace chart makes the set of
evaluations of the common open finite (X l.1537–1545). -/
theorem PinTraceChart.finite_points (c : PinTraceChart.{u, v, w} B s f) {E : Type w}
    [Field E] [Finite E] [Algebra B E] : Finite (Localization.Away s →ₐ[B] E) := by
  let : Algebra B[X] c.ring := (aeval c.coordinate : B[X] →ₐ[B] c.ring).toRingHom.toAlgebra
  have : IsScalarTower B B[X] c.ring :=
    .of_algebraMap_eq fun b ↦ ((aeval c.coordinate).commutes b).symm
  have : Module.Finite B[X] c.ring := c.finite_free.1
  have : Algebra.FiniteType B c.ring := .trans (S := B[X]) inferInstance inferInstance
  exact Finite.of_injective _ c.restrict_injective

/-- The remaining Hasse–Weil input for X l.1537–1545, stated on the chosen affine
open `U`. The integers `g` and `R` are fixed across finite extensions of `B`.
For the projective normalization they are its genus and the number of geometric
points removed in forming `U`. -/
def PinSliceHasseWeilLowerBound (B U : Type) [Field B] [CommRing U] [Algebra B U]
    (g R : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra B E],
    (Fintype.card E : ℝ) + 1 ≤ Nat.card (U →ₐ[B] E) + R + 2 * g * Real.sqrt (Fintype.card E)

/-- I.24, X l.1537–1545 (for any prime `p`). On a slice with the six trace charts, the named lower
bound gives `q/2+1` usable points once the extension degree is sufficiently large. -/
theorem card_pin_tests_of_trace_charts_of_prime {p : ℕ} [Fact p.Prime] {B A : Type}
    [Field B] [Finite B] [CharP B p]
    [CommRing A] [Algebra B A] (s : A) (trace : Fin 6 → A)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i)) (g R : ℕ)
    (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 2 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          ∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤} : ℝ) := by
  classical
  let U := Localization.Away s
  let z (i : Fin 6) := algebraMap A U (trace i)
  have finitePoints (E : Type) [Field E] [Fintype E] [Algebra B E] : Finite (U →ₐ[B] E) :=
    (chart 0).finite_points
  let points (E : Type) [Field E] [Fintype E] [Algebra B E] : Finset (U →ₐ[B] E) :=
    letI := finitePoints E
    letI := Fintype.ofFinite (U →ₐ[B] E)
    Finset.univ
  have hcard (E : Type) [Field E] [Fintype E] [Algebra B E] :
      (points E).card = Nat.card (U →ₐ[B] E) := by
    let : Finite (U →ₐ[B] E) := finitePoints E
    let : Fintype (U →ₐ[B] E) := Fintype.ofFinite (U →ₐ[B] E)
    simp [points, Nat.card_eq_fintype_card]
  obtain ⟨d₀, hd₀⟩ := card_pin_tests_of_curve_count_of_prime (p := p) z (fun i ↦ (chart i).degree)
    g R points
    (fun E _ _ _ i a ↦ (chart i).card_fiber_le (points E) a)
    (fun E _ _ _ ↦ by simpa only [hcard] using hcount E)
  refine ⟨d₀, fun E _ _ _ hd ↦ ?_⟩
  let : Finite (U →ₐ[B] E) := finitePoints E
  let : Fintype (U →ₐ[B] E) := Fintype.ofFinite (U →ₐ[B] E)
  simpa [points, Nat.card_eq_fintype_card, Fintype.card_subtype, z] using hd₀ E hd

/-- I.24, X l.1537–1545. On a slice with the six trace charts, the named lower
bound gives `q/2+1` usable points once the extension degree is sufficiently large.
The points are evaluations of the whole slice open, so they retain the matrix
and cycle coordinates of the original pin under the specialization map. -/
theorem card_pin_tests_of_trace_charts {B A : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] (s : A) (trace : Fin 6 → A)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i)) (g R : ℕ)
    (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 2 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          ∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤} : ℝ) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_pin_tests_of_trace_charts_of_prime (p := 41) s trace chart g R hcount

/-- I.24, X l.1537–1551 (for any prime `p`). The original six trace charts and four shared split
meridian trace charts retain at least `q/4 + 1` usable points, with each meridian ratio of order
greater than `√q + 1`. -/
theorem card_pin_large_order_tests_of_trace_charts_of_prime {p : ℕ} [Fact p.Prime] {B A : Type}
    [Field B] [Finite B] [CharP B p]
    [CommRing A] [Algebra B A] (s : A) (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s
      (((eigenvalue i : A) + (↑(eigenvalue i)⁻¹ : A)) ^ 2)) (g R : ℕ)
    (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          ∀ i, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue i)) ^ 2)} : ℝ) := by
  classical
  let U := Localization.Away s
  let z (i : Fin 6) := algebraMap A U (trace i)
  let eta (i : Fin 4) := Units.map (algebraMap A U).toMonoidHom (eigenvalue i)
  let points (E : Type) [Field E] [Fintype E] [Algebra B E] : Finset (U →ₐ[B] E) :=
    letI : Finite (U →ₐ[B] E) := (chart 0).finite_points
    letI := Fintype.ofFinite (U →ₐ[B] E)
    Finset.univ
  have hcard (E : Type) [Field E] [Fintype E] [Algebra B E] :
      (points E).card = Nat.card (U →ₐ[B] E) := by
    let : Finite (U →ₐ[B] E) := (chart 0).finite_points
    let : Fintype (U →ₐ[B] E) := Fintype.ofFinite _
    simp [points, Nat.card_eq_fintype_card]
  obtain ⟨d₀, hd₀⟩ := card_pin_large_order_tests_of_curve_count_of_prime (p := p) z eta
    (fun i ↦ (chart i).degree) (fun i ↦ (meridianChart i).degree) g R points
    (fun E _ _ _ i a ↦ (chart i).card_fiber_le (points E) a)
    (fun E _ _ _ i a ↦ by
      simpa [eta, map_pow, map_add] using (meridianChart i).card_fiber_le (points E) a)
    (fun E _ _ _ ↦ by simpa only [hcard] using hcount E)
  refine ⟨d₀, fun E _ _ _ hd ↦ ?_⟩
  let : Finite (U →ₐ[B] E) := (chart 0).finite_points
  let : Fintype (U →ₐ[B] E) := Fintype.ofFinite _
  simpa [points, Nat.card_eq_fintype_card, Fintype.card_subtype, z, eta]
    using hd₀ E hd

/-- I.24, X l.1537–1551. The original six trace charts and four shared split
meridian trace charts retain at least `q/4 + 1` usable points, with each
meridian ratio of order greater than `√q + 1`. The lower estimate is on the
same common open and is uniform in the extension, including odd degrees. -/
theorem card_pin_large_order_tests_of_trace_charts {B A : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] (s : A) (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridianChart : ∀ i, PinTraceChart.{0, 0, 0} B s
      (((eigenvalue i : A) + (↑(eigenvalue i)⁻¹ : A)) ^ 2)) (g R : ℕ)
    (hcount : PinSliceHasseWeilLowerBound B (Localization.Away s) g R) :
    ∃ d₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra B E], d₀ ≤ Module.finrank B E →
      (Fintype.card E : ℝ) / 4 + 1 ≤
        (Nat.card {x : Localization.Away s →ₐ[B] E //
          (∀ i, Subfield.closure {x (algebraMap A (Localization.Away s) (trace i))} = ⊤) ∧
          ∀ i, (Fintype.card E).sqrt + 1 < orderOf
            (Units.map x.toRingHom.toMonoidHom
              (Units.map (algebraMap A (Localization.Away s)).toMonoidHom
                (eigenvalue i)) ^ 2)} : ℝ) := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact card_pin_large_order_tests_of_trace_charts_of_prime (p := 41) s trace eigenvalue chart
    meridianChart g R hcount

end ExoticS4.Characters.Marking
