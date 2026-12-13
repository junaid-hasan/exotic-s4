module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph
public import Mathlib.Logic.Equiv.Fintype

/-!
# Cut surfaces under partial-boundary sewing

Sew specified regular intervals and circles of two distinct cut surfaces.
The selected intervals are identified with opposite induced orientations
(BHPW l.601–603). Both original boundary permutations are retained.
At a sewn interval the boundary continues on the opposite surface. All
unsewn segments, including binding sides ending on the external boundary,
remain in the boundary permutation. Original facets not meeting the common
web remain separate components. This is the general incidence construction
needed for BHPW l.458–487, 597–627 and F l.1213–1219.

The nonnegative integral genus is constructed conditional on the exact
componentwise Euler upper bound and parity. These conditions are stated on
the computed boundary circles, rather than on supplied composite surfaces.
Their unconditional proof for general sewing is not asserted here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (i : E ↪ X) (j : E ↪ Y)

open Classical in
/-- Exchange just the two occurrences of each sewn regular interval.
Every other boundary segment stays on its original surface
(BHPW l.458–487, 597–613). -/
def exchange : Equiv.Perm (X ⊕ Y) :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.sumComm E E) (i.sumMap j)

/-- Traverse the old cut boundary, crossing to the second
surface whenever a sewn regular interval is reached. The sewn interval
symbols are retained as subdivisions of the resulting boundary circles
(BHPW l.458–487, 597–627; F l.1213–1219). -/
def next : Equiv.Perm (X ⊕ Y) :=
  (exchange i j).trans (Equiv.sumCongr p q)

omit [Fintype X] [Fintype Y] in
open Classical in
/-- A sewn interval continues on the second surface (BHPW l.597–613). -/
@[simp] theorem exchange_left (e : E) : exchange i j (.inl (i e)) = .inr (j e) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image
    (Equiv.sumComm E E) (i.sumMap j) (.inl e)

omit [Fintype X] [Fintype Y] in
open Classical in
/-- The second sewn interval returns to the first surface (BHPW l.597–613). -/
@[simp] theorem exchange_right (e : E) : exchange i j (.inr (j e)) = .inl (i e) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image
    (Equiv.sumComm E E) (i.sumMap j) (.inr e)

omit [Fintype X] [Fintype Y] in
open Classical in
/-- Any label agreeing on both occurrences of every sewn interval is
preserved by crossing those intervals (BHPW l.458–487, 597–613). -/
theorem exchange_preserves {M : Type*} (l : X ⊕ Y → M)
    (h : ∀ e, l (.inl (i e)) = l (.inr (j e))) (a : X ⊕ Y) :
    l (exchange i j a) = l a := by
  by_cases ha : a ∈ Set.range (i.sumMap j)
  · obtain ⟨e | e, rfl⟩ := ha
    · rw [show (i.sumMap j) (.inl e) = Sum.inl (i e) from rfl, exchange_left]
      exact (h e).symm
    · rw [show (i.sumMap j) (.inr e) = Sum.inr (j e) from rfl, exchange_right]
      exact h e
  · exact congrArg l
      (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range (Equiv.sumComm E E) (i.sumMap j) ha)

variable {p q}

/-- A finite boundary permutation has finitely many circles (BHPW l.458–487). -/
instance boundaryCyclesFintype {A : Type} [Finite A] (r : Equiv.Perm A)
    : Fintype (BoundaryCycles r) :=
  Fintype.ofFinite _

variable (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q)))

/-- Original facets incident to each sewn interval or circle. The
index distinguishes intervals, whose Euler characteristic is one, from
circles, whose Euler characteristic is zero (BHPW (2.18), l.597–613). -/
def leftFacet : E ⊕ C → S.Component :=
  Sum.elim (fun e => S.boundary (.inr (.inr ⟦i e⟧)))
    (fun c => S.boundary (.inr (.inl c)))

/-- Second-side facets incident to the same regular sewing components
(BHPW l.458–487, 597–613). -/
def rightFacet : E ⊕ C → T.Component :=
  Sum.elim (fun e => T.boundary (.inr (.inr ⟦j e⟧)))
    (fun c => T.boundary (.inr (.inl c)))

/-- Actual connected facets under only the selected identifications.
Unsewn boundary components do not identify facets
(BHPW l.458–487, 597–627). -/
abbrev Component := FacetGraph.Component (leftFacet i S) (rightFacet j T)

/-- Partial sewing retains finitely many connected facets (BHPW l.458–487). -/
instance componentFintype : Fintype (Component i j S T) := Fintype.ofFinite _

/-- The image of each original facet, including facets disjoint from
the selected common web (BHPW l.458–487, 597–627). -/
def component : S.Component ⊕ T.Component → Component i j S T :=
  FacetGraph.component _ _

/-- The original cut facet of every boundary segment, after the
selected identifications (BHPW l.458–487, 597–627). -/
def segmentFacet : X ⊕ Y → Component i j S T :=
  Sum.elim (fun x => component i j S T (.inl (S.boundary (.inr (.inr ⟦x⟧)))))
    (fun y => component i j S T (.inr (T.boundary (.inr (.inr ⟦y⟧)))))

omit [Fintype E] in
/-- A segment and its successor on the original surface have the
same attached facet (BHPW l.458–487). -/
theorem segmentFacet_oldNext (a : X ⊕ Y) :
    segmentFacet i j S T ((Equiv.sumCongr p q) a) = segmentFacet i j S T a :=
  match a with
  | .inl x => congrArg (fun c => component i j S T (.inl (S.boundary (.inr (.inr c)))))
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := x)))
  | .inr y => congrArg (fun c => component i j S T (.inr (T.boundary (.inr (.inr c)))))
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := q) (x := y)))

/-- Crossing a sewn interval identifies its two original incident
facets and changes no other attachment (BHPW l.458–487, 597–613). -/
theorem segmentFacet_exchange (a : X ⊕ Y) :
    segmentFacet i j S T (exchange i j a) = segmentFacet i j S T a :=
  exchange_preserves i j (segmentFacet i j S T)
    (fun e => FacetGraph.component_circle (leftFacet i S) (rightFacet j T) (.inl e)) a

/-- Every step of the partially sewn boundary stays on its actual
connected facet (BHPW l.458–487, 597–627). -/
theorem segmentFacet_next (a : X ⊕ Y) :
    segmentFacet i j S T (next p q i j a) = segmentFacet i j S T a :=
  (segmentFacet_oldNext i j S T (exchange i j a)).trans
    (segmentFacet_exchange i j S T a)

/-- A computed boundary cycle attaches to a unique actual sewn facet
(BHPW l.458–487, 597–627, 728–740). -/
def cycleFacet : BoundaryCycles (next p q i j) → Component i j S T :=
  BoundaryCycles.lift (next p q i j) (segmentFacet i j S T) (segmentFacet_next i j S T)

/-- All boundary circles after partial sewing: old unsewn circles and
the actual new cycles of binding sides and unsewn regular intervals.
This retains boundary components meeting the unglued web
(BHPW l.458–487, 597–627; F l.1213–1219). -/
abbrev Boundary := (B ⊕ D) ⊕ BoundaryCycles (next p q i j)

/-- The attachment of every remaining boundary circle, with no
composite attachment supplied as input (BHPW l.458–487, 597–627). -/
def boundary : Boundary (p := p) (q := q) i j (B := B) (D := D) → Component i j S T :=
  Sum.elim (Sum.elim (fun b => component i j S T (.inl (S.boundary (.inl b))))
    (fun d => component i j S T (.inr (T.boundary (.inl d))))) (cycleFacet i j S T)

/-- The boundary count on each actual facet uses precisely the
computed partial-boundary circles (BHPW l.458–487, 597–627, 728–740). -/
def boundaryCount (K : Component i j S T) : ℕ :=
  Nat.card {b // boundary i j S T b = K}

open Classical in
/-- Original genera, dots and Euler characteristics can be added over
each actual component, retaining untouched facets (BHPW l.597–613). -/
def facetSum {M : Type*} [AddCommMonoid M] (f : S.Component → M) (g : T.Component → M)
    (K : Component i j S T) : M :=
  ∑ v : {v // component i j S T v = K}, Sum.elim f g v.val

omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
omit [Fintype E] in
open Classical in
/-- Partial gluing retains every additive facet decoration, including
dots (BHPW l.458–464, 597–613). -/
theorem sum_facetSum {M : Type*} [AddCommMonoid M] (f : S.Component → M) (g : T.Component → M) :
    ∑ K, facetSum i j S T f g K = ∑ a, f a + ∑ b, g b := by
  exact (Fintype.sum_fiberwise (component i j S T) (Sum.elim f g)).trans
    (Fintype.sum_sum_type (Sum.elim f g))

/-- Each sewn regular interval contributes exactly one to the Euler
correction, on its actual facet. Regular circles contribute zero
(BHPW (2.18), l.597–613). -/
def intervalCount (K : Component i j S T) : ℕ :=
  Nat.card {e : E // component i j S T (.inl (leftFacet i S (.inl e))) = K}

omit [Fintype E] in
open Classical in
/-- Every selected regular interval contributes once to the total
Euler correction (BHPW (2.18), l.597–613). -/
theorem sum_intervalCount [Finite E] : ∑ K, intervalCount i j S T K = Nat.card E := by
  let _ : Fintype E := Fintype.ofFinite _
  simpa only [intervalCount, Nat.card_eq_fintype_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] using
    Fintype.sum_fiberwise (fun e => component i j S T (.inl (leftFacet i S (.inl e))))
      (fun _ => (1 : ℕ))

/-- The Euler characteristic prescribed by general partial gluing
(BHPW (2.18), l.597–613; F l.1213–1219). -/
def eulerChar (K : Component i j S T) : ℤ :=
  facetSum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar K - intervalCount i j S T K

omit [Fintype E] in
/-- Total Euler characteristic adds the original cut-surface Euler
characteristics and subtracts precisely the sewn intervals; sewing
regular circles contributes zero (BHPW (2.18), l.597–613). -/
theorem sum_eulerChar [Finite E] : ∑ K, eulerChar i j S T K =
    (∑ a : S.Component, S.toNilPreFoam.eulerChar a) +
      (∑ b : T.Component, T.toNilPreFoam.eulerChar b) - Nat.card E := by
  simp only [eulerChar, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_intervalCount]
  exact congrArg (fun z : ℤ => z - Nat.card E)
    (sum_facetSum i j S T S.toNilPreFoam.eulerChar T.toNilPreFoam.eulerChar)

/-- Exact componentwise genus conditions for general partial-boundary
composition: the computed Euler characteristic plus the computed number
of remaining boundary circles is even and at most two. No genus or
candidate composite is supplied (BHPW l.458–487, 597–627, 728–740). -/
def GenusConditions : Prop := ∀ K : Component i j S T,
  eulerChar i j S T K + boundaryCount i j S T K ≤ 2 ∧
    Even (eulerChar i j S T K + boundaryCount i j S T K)

/-- The two general genus conditions are exactly the obstruction to
a unique nonnegative genus on every computed partial composite facet
(BHPW l.458–487, 597–627, 728–740). -/
theorem existsUnique_genus_iff (K : Component i j S T) :
    (∃! g : ℕ, eulerChar i j S T K = 2 - 2 * (g : ℤ) - boundaryCount i j S T K) ↔
      eulerChar i j S T K + boundaryCount i j S T K ≤ 2 ∧
        Even (eulerChar i j S T K + boundaryCount i j S T K) :=
  FacetSurface.existsUnique_genus_iff _ _

/-- Conditional construction of the partially sewn cut surface on its
actual components and remaining boundary circles. The supplied conditions
are consumed solely to construct the unique genus; their general proof
remains necessary (BHPW l.458–487, 597–627, 728–740). -/
def surface (h : GenusConditions i j S T) :
    FacetSurface (Boundary (p := p) (q := q) i j (B := B) (D := D)) where
  Component := Component i j S T
  genus K := ((existsUnique_genus_iff i j S T K).mpr (h K)).exists.choose
  boundary := boundary i j S T

/-- The constructed surface realizes precisely the interval Euler
correction, without discarding the input facet genera
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem surface_eulerChar (h : GenusConditions i j S T) (K : Component i j S T) :
    (surface i j S T h).toNilPreFoam.eulerChar K = eulerChar i j S T K :=
  ((surface i j S T h).toNilPreFoam_eulerChar K).trans
    (((existsUnique_genus_iff i j S T K).mpr (h K)).exists.choose_spec.symm)

end ExoticS4.Gl2.Blanchet.PartialSewing
