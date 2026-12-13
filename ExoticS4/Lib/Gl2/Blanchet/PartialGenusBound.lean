module

public import ExoticS4.Lib.Gl2.Blanchet.PartialGenusParity

/-!
# Euler upper bound for general partial sewing

The boundary permutation gives a ribbon graph on the original boundary
circles. Its connected components and the selected regular circles form
an incidence graph with the original facets. Connectedness of this graph
provides the remaining upper bound for genus existence
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialSewing

variable {X Y E C B D : Type} [Fintype X] [Fintype Y] [Fintype E]
  [Fintype C] [Fintype B] [Fintype D]
  {p : Equiv.Perm X} {q : Equiv.Perm Y} (i : E ↪ X) (j : E ↪ Y)
  (S : FacetSurface (B ⊕ (C ⊕ BoundaryCycles p)))
  (T : FacetSurface (D ⊕ (C ⊕ BoundaryCycles q)))

namespace Incidence

/-- Original connected facets in the specified sewn facet. -/
abbrev Original (K : Component i j S T) :=
  FacetGraph.Vertex (leftFacet i S) (rightFacet j T) K

/-- Boundary segments in the specified sewn facet. -/
abbrev Segment (K : Component i j S T) := {a // segmentFacet i j S T a = K}

/-- The original boundary permutation on one sewn facet. -/
abbrev rotation (K : Component i j S T) : Equiv.Perm (Segment i j S T K) :=
  BoundaryCycles.onFiber (oldNext (p := p) (q := q)) (segmentFacet i j S T)
    (segmentFacet_oldNext i j S T) K

/-- Selected intervals on one sewn facet. -/
abbrev Interval (K : Component i j S T) :=
  IntervalExchange.Fiber (i.sumMap j) (segmentFacet i j S T) K

open Classical in
/-- The exchange of selected interval occurrences on this facet. -/
abbrev crossing (K : Component i j S T) : Equiv.Perm (Segment i j S T K) :=
  IntervalExchange.exchange (IntervalExchange.fiberEmbedding (i.sumMap j)
    (segmentFacet i j S T) (segmentFacet_pair i j S T) K)

/-- Connected components of original boundary circles joined by selected
regular intervals, before boundary circles on the same original facet
are identified (BHPW l.458–487, 597–627). -/
abbrev BoundaryComponent (K : Component i j S T) :=
  MulAction.orbitRel.Quotient (Subgroup.closure {crossing i j S T K, rotation i j S T K})
    (Segment i j S T K)

/-- The connected boundary component containing one segment. -/
abbrev boundaryClass {K : Component i j S T} (a : Segment i j S T K) :
    BoundaryComponent i j S T K := Quotient.mk _ a

/-- Regular sewing circles on the specified sewn facet. -/
abbrev Circle (K : Component i j S T) :=
  {c : C // component i j S T (.inl (leftFacet i S (.inr c))) = K}

/-- The original facet containing a boundary segment. -/
abbrev originalSegment : X ⊕ Y → S.Component ⊕ T.Component :=
  Sum.elim (fun x => .inl (S.boundary (.inr (.inr ⟦x⟧))))
    (fun y => .inr (T.boundary (.inr (.inr ⟦y⟧))))

omit [Fintype E] in
/-- The original facet maps to the computed sewn facet of the segment. -/
theorem component_originalSegment (a : X ⊕ Y) :
    component i j S T (originalSegment S T a) = segmentFacet i j S T a := by
  cases a <;> rfl

/-- The original facet of a segment on the specified sewn facet. -/
abbrev segmentOriginal {K : Component i j S T} (a : Segment i j S T K) :
    Original i j S T K :=
  ⟨originalSegment S T a.val, (component_originalSegment i j S T a.val).trans a.property⟩

/-- An original boundary step stays on its original facet. -/
theorem originalSegment_rotation (a : X ⊕ Y) :
    originalSegment S T (oldNext (p := p) (q := q) a) = originalSegment S T a :=
  match a with
  | .inl x => congrArg (fun c => Sum.inl (S.boundary (.inr (.inr c))))
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := x)))
  | .inr y => congrArg (fun c => Sum.inr (T.boundary (.inr (.inr c))))
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.symm_apply_left (f := q) (x := y)))

omit [Fintype E] in
/-- The restricted original rotation preserves its original facet. -/
theorem segmentOriginal_rotation {K : Component i j S T} (a : Segment i j S T K) :
    segmentOriginal i j S T (rotation i j S T K a) = segmentOriginal i j S T a := by
  apply Subtype.ext
  exact originalSegment_rotation S T a.val

/-- Rotation does not change the connected boundary component. -/
theorem boundaryClass_rotation {K : Component i j S T} (a : Segment i j S T K) :
    boundaryClass i j S T (rotation i j S T K a) = boundaryClass i j S T a :=
  Quotient.sound ⟨⟨rotation i j S T K, Subgroup.subset_closure (by simp)⟩, rfl⟩

/-- Crossing a selected interval does not change the boundary component. -/
theorem boundaryClass_crossing {K : Component i j S T} (a : Segment i j S T K) :
    boundaryClass i j S T (crossing i j S T K a) = boundaryClass i j S T a :=
  Quotient.sound ⟨⟨crossing i j S T K, Subgroup.subset_closure (by simp)⟩, rfl⟩

/-- Original facet incident to an original boundary cycle. -/
def cycleOriginal (K : Component i j S T) :
    BoundaryCycles (rotation i j S T K) → Original i j S T K :=
  BoundaryCycles.lift _ (segmentOriginal i j S T) (segmentOriginal_rotation i j S T)

/-- Connected boundary component containing an original boundary cycle. -/
def cycleBoundary (K : Component i j S T) :
    BoundaryCycles (rotation i j S T K) → BoundaryComponent i j S T K :=
  BoundaryCycles.lift _ (boundaryClass i j S T) (boundaryClass_rotation i j S T)

/-- The first original facet at a selected regular circle. -/
abbrev circleLeft {K : Component i j S T} (c : Circle i j S T K) : Original i j S T K :=
  ⟨.inl (S.boundary (.inr (.inl c.val))), c.property⟩

/-- The second original facet at the same regular circle. -/
abbrev circleRight {K : Component i j S T} (c : Circle i j S T K) : Original i j S T K :=
  ⟨.inr (T.boundary (.inr (.inl c.val))),
    (FacetGraph.component_circle (leftFacet i S) (rightFacet j T) (.inr c.val)).symm.trans
      c.property⟩

/-- Incidence edges are the original corner-boundary cycles and both
occurrences of each selected circle (BHPW l.458–487, 597–627). -/
abbrev Edge (K : Component i j S T) :=
  BoundaryCycles (rotation i j S T K) ⊕ (Circle i j S T K ⊕ Circle i j S T K)

/-- The other incidence vertices are the connected sewn boundary
components and the selected regular circles (BHPW l.458–487, 597–627). -/
abbrev BoundaryVertex (K : Component i j S T) :=
  BoundaryComponent i j S T K ⊕ Circle i j S T K

/-- Original-facet endpoint of every incidence edge. -/
def originalEnd (K : Component i j S T) : Edge i j S T K → Original i j S T K :=
  Sum.elim (cycleOriginal i j S T K) (Sum.elim (circleLeft i j S T) (circleRight i j S T))

/-- Boundary-component or regular-circle endpoint of each incidence edge. -/
def boundaryEnd (K : Component i j S T) : Edge i j S T K → BoundaryVertex i j S T K :=
  Sum.elim (fun c => .inl (cycleBoundary i j S T K c))
    (Sum.elim Sum.inr Sum.inr)

/-- Components of the bipartite incidence graph on one sewn facet. -/
abbrev GraphComponent (K : Component i j S T) :=
  FacetGraph.Component (originalEnd i j S T K) (boundaryEnd i j S T K)

/-- Incidence component of an original facet. -/
abbrev originalClass {K : Component i j S T} (v : Original i j S T K) :
    GraphComponent i j S T K :=
  FacetGraph.component _ _ (.inl v)

/-- Incidence component of a connected sewn boundary. -/
abbrev sewnBoundaryClass {K : Component i j S T} (b : BoundaryComponent i j S T K) :
    GraphComponent i j S T K :=
  FacetGraph.component _ _ (.inr (.inl b))

/-- Incidence component of a selected regular circle. -/
abbrev circleClass {K : Component i j S T} (c : Circle i j S T K) :
    GraphComponent i j S T K :=
  FacetGraph.component _ _ (.inr (.inr c))

/-- A segment connects its original facet to its sewn boundary component. -/
theorem originalClass_segment {K : Component i j S T} (a : Segment i j S T K) :
    originalClass i j S T (segmentOriginal i j S T a) =
      sewnBoundaryClass i j S T (boundaryClass i j S T a) :=
  FacetGraph.component_circle (originalEnd i j S T K) (boundaryEnd i j S T K) (.inl ⟦a⟧)

/-- The first occurrence of a sewing circle joins its original facet
to the circle vertex. -/
theorem originalClass_circleLeft {K : Component i j S T} (c : Circle i j S T K) :
    originalClass i j S T (circleLeft i j S T c) = circleClass i j S T c :=
  FacetGraph.component_circle (originalEnd i j S T K) (boundaryEnd i j S T K) (.inr (.inl c))

/-- The second occurrence of the circle joins its other original facet
to the same circle vertex. -/
theorem originalClass_circleRight {K : Component i j S T} (c : Circle i j S T K) :
    originalClass i j S T (circleRight i j S T c) = circleClass i j S T c :=
  FacetGraph.component_circle (originalEnd i j S T K) (boundaryEnd i j S T K) (.inr (.inr c))

/-- Crossing an interval identifies the incidence classes of its
original incident facets. -/
theorem originalClass_crossing {K : Component i j S T} (a : Segment i j S T K) :
    originalClass i j S T (segmentOriginal i j S T (crossing i j S T K a)) =
      originalClass i j S T (segmentOriginal i j S T a) :=
  (originalClass_segment i j S T _).trans
    ((congrArg (sewnBoundaryClass i j S T) (boundaryClass_crossing i j S T a)).trans
      (originalClass_segment i j S T a).symm)

open Classical in
/-- The reflected occurrence of a selected interval crosses to its
first occurrence on the same facet. -/
theorem crossing_intervalRight {K : Component i j S T} (e : Interval i j S T K) :
    crossing i j S T K (IntervalExchange.fiberEmbedding (i.sumMap j)
      (segmentFacet i j S T) (segmentFacet_pair i j S T) K (.inr e)) =
    IntervalExchange.fiberEmbedding (i.sumMap j) (segmentFacet i j S T)
      (segmentFacet_pair i j S T) K (.inl e) := by
  let : DecidableEq (Segment i j S T K) := Classical.decEq _
  simp only [crossing, IntervalExchange.exchange,
    Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.sumComm_apply, Sum.swap_inr]

/-- The first original facet at any selected interval or circle. -/
abbrev sewingLeft {K : Component i j S T}
    (e : FacetGraph.Circle (leftFacet i S) (rightFacet j T) K) : Original i j S T K :=
  ⟨.inl (leftFacet i S e.val), e.property⟩

/-- The second original facet at the same selected interval or circle. -/
abbrev sewingRight {K : Component i j S T}
    (e : FacetGraph.Circle (leftFacet i S) (rightFacet j T) K) : Original i j S T K :=
  ⟨.inr (rightFacet j T e.val),
    (FacetGraph.component_circle (leftFacet i S) (rightFacet j T) e.val).symm.trans e.property⟩

/-- Every selected identification connects its incident original
facets in the bipartite incidence graph. -/
theorem originalClass_identification {K : Component i j S T}
    (e : FacetGraph.Circle (leftFacet i S) (rightFacet j T) K) :
    originalClass i j S T (sewingLeft i j S T e) =
      originalClass i j S T (sewingRight i j S T e) := by
  rcases e with ⟨e | c, he⟩
  · have h := originalClass_crossing i j S T
      (IntervalExchange.fiberEmbedding (i.sumMap j) (segmentFacet i j S T)
        (segmentFacet_pair i j S T) K (.inr ⟨e, he⟩))
    rw [crossing_intervalRight] at h
    simpa [segmentOriginal, IntervalExchange.fiberEmbedding, originalSegment,
      sewingLeft, sewingRight, leftFacet, rightFacet] using h
  · exact (originalClass_circleLeft i j S T ⟨c, he⟩).trans
      (originalClass_circleRight i j S T ⟨c, he⟩).symm

/-- Adjacent original facets lie in the same incidence component. -/
theorem originalClass_adj {K : Component i j S T} {v w : Original i j S T K}
    (h : (FacetGraph.graph (leftFacet i S) (rightFacet j T) K).Adj v w) :
    originalClass i j S T v = originalClass i j S T w := by
  rcases h.2 with ⟨e, hv, hw⟩ | ⟨e, hw, hv⟩
  · let eK : FacetGraph.Circle (leftFacet i S) (rightFacet j T) K := ⟨e, hv ▸ v.property⟩
    exact (congrArg (originalClass i j S T)
      (show v = sewingLeft i j S T eK from Subtype.ext hv)).trans
        ((originalClass_identification i j S T eK).trans
          (congrArg (originalClass i j S T)
            (show sewingRight i j S T eK = w from Subtype.ext hw.symm)))
  · let eK : FacetGraph.Circle (leftFacet i S) (rightFacet j T) K := ⟨e, hw ▸ w.property⟩
    exact ((congrArg (originalClass i j S T)
      (show w = sewingLeft i j S T eK from Subtype.ext hw)).trans
        ((originalClass_identification i j S T eK).trans
          (congrArg (originalClass i j S T)
            (show sewingRight i j S T eK = v from Subtype.ext hv.symm)))).symm

/-- All original facets of the specified sewn facet belong to one
incidence component (BHPW l.458–487, 597–627). -/
theorem originalClass_eq {K : Component i j S T} (v w : Original i j S T K) :
    originalClass i j S T v = originalClass i j S T w := by
  obtain ⟨walk⟩ := (FacetGraph.connected (leftFacet i S) (rightFacet j T) K).preconnected v w
  induction walk with
  | nil => rfl
  | cons h walk ih => exact (originalClass_adj i j S T h).trans ih

/-- Every incidence component is the component of any chosen original
facet. Each boundary component has a segment representative, and each
circle is incident to its original facets. -/
theorem class_eq_original {K : Component i j S T} (v : Original i j S T K)
    (z : GraphComponent i j S T K) : z = originalClass i j S T v :=
  Quot.ind (β := fun z => z = originalClass i j S T v) (fun x => match x with
    | .inl w => originalClass_eq i j S T w v
    | .inr (.inl b) => Quotient.inductionOn b (fun a =>
        (originalClass_segment i j S T a).symm.trans
          (originalClass_eq i j S T (segmentOriginal i j S T a) v))
    | .inr (.inr c) => (originalClass_circleLeft i j S T c).symm.trans
        (originalClass_eq i j S T (circleLeft i j S T c) v)) z

/-- The original facets in a sewn facet are nonempty. -/
instance originalNonempty (K : Component i j S T) : Nonempty (Original i j S T K) :=
  (FacetGraph.connected (leftFacet i S) (rightFacet j T) K).nonempty

open Classical in
/-- The incidence graph on each actual sewn facet is connected
(BHPW l.458–487, 597–627, 728–740). -/
instance graphComponentSubsingleton (K : Component i j S T) :
    Subsingleton (GraphComponent i j S T K) :=
  ⟨fun a b => (class_eq_original i j S T (Classical.choice inferInstance) a).trans
    (class_eq_original i j S T (Classical.choice inferInstance) b).symm⟩

open Classical in
/-- Connectedness of the incidence graph bounds its vertices by its
edges plus one. Both occurrences of a selected circle count as edges
(BHPW l.458–487, 597–627, 728–740). -/
theorem card_bound (K : Component i j S T) :
    Nat.card (Original i j S T K) + Nat.card (BoundaryComponent i j S T K) ≤
      TauCeti.orbitCount (rotation i j S T K) + Nat.card (Circle i j S T K) + 1 := by
  let z : GraphComponent i j S T K :=
    originalClass i j S T (Classical.choice inferInstance)
  have hb := FacetGraph.card_vertex_le_card_circle_add_one
    (originalEnd i j S T K) (boundaryEnd i j S T K) z
  have hv : Nat.card (FacetGraph.Vertex (originalEnd i j S T K) (boundaryEnd i j S T K) z) =
      Nat.card (Original i j S T K ⊕ BoundaryVertex i j S T K) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _))
  have he : Nat.card (FacetGraph.Circle (originalEnd i j S T K) (boundaryEnd i j S T K) z) =
      Nat.card (Edge i j S T K) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _))
  rw [hv, he] at hb
  simp only [Nat.card_sum, ← TauCeti.orbitCount_def] at hb
  omega

omit [Fintype E] in
/-- The original cycle count is the cycle count of the rotation on
this facet (BHPW l.458–487, 728–740). -/
theorem oldCycleCount_eq (K : Component i j S T) :
    oldCycleCount i j S T K = TauCeti.orbitCount (rotation i j S T K) :=
  BoundaryCycles.card_fiber (oldNext (p := p) (q := q)) (segmentFacet i j S T)
    (segmentFacet_oldNext i j S T) K

open Classical in
/-- Restriction of the sewn boundary permutation is rotation after
interval exchange on the specified facet (BHPW l.458–487, 597–627). -/
theorem restricted_next (K : Component i j S T) :
    BoundaryCycles.onFiber (next p q i j) (segmentFacet i j S T)
      (segmentFacet_next i j S T) K = rotation i j S T K * crossing i j S T K :=
  (BoundaryCycles.onFiber_congr (next p q i j) (segmentFacet i j S T)
    (segmentFacet_next i j S T)
    (oldNext (p := p) (q := q) * IntervalExchange.exchange (i.sumMap j))
    (fun a => (segmentFacet_oldNext i j S T _).trans
      (IntervalExchange.preserves (i.sumMap j) (segmentFacet i j S T)
        (segmentFacet_pair i j S T) a)) (next_eq_mul i j) K).trans
    ((BoundaryCycles.onFiber_mul (oldNext (p := p) (q := q)) (segmentFacet i j S T)
      (segmentFacet_oldNext i j S T) (IntervalExchange.exchange (i.sumMap j))
      (IntervalExchange.preserves (i.sumMap j) (segmentFacet i j S T)
        (segmentFacet_pair i j S T)) K).trans
      (congrArg (fun r => rotation i j S T K * r)
        (IntervalExchange.onFiber_exchange (i.sumMap j) (segmentFacet i j S T)
          (segmentFacet_pair i j S T) K)))

/-- The computed new cycles are exactly the cycles of rotation after
crossing the selected intervals (BHPW l.458–487, 597–627). -/
theorem newCycleCount_eq (K : Component i j S T) :
    newCycleCount i j S T K = TauCeti.orbitCount (rotation i j S T K * crossing i j S T K) :=
  (BoundaryCycles.card_fiber (next p q i j) (segmentFacet i j S T)
    (segmentFacet_next i j S T) K).trans (congrArg TauCeti.orbitCount (restricted_next i j S T K))

end Incidence

open Classical in
/-- The Euler characteristic plus the computed remaining boundary
count is at most two on every actual facet of arbitrary partial
sewing. All original genera and boundary circles are retained
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem eulerChar_add_boundaryCount_le_two (K : Component i j S T) :
    eulerChar i j S T K + boundaryCount i j S T K ≤ 2 := by
  have hb := IntervalExchange.cycle_bound (Incidence.rotation i j S T K)
    (IntervalExchange.fiberEmbedding (i.sumMap j) (segmentFacet i j S T)
      (segmentFacet_pair i j S T) K)
  have hg := Incidence.card_bound i j S T K
  change (TauCeti.orbitCount (Incidence.rotation i j S T K) : ℤ) +
    TauCeti.orbitCount (Incidence.rotation i j S T K * Incidence.crossing i j S T K) -
      intervalCount i j S T K ≤ 2 * Nat.card (Incidence.BoundaryComponent i j S T K) at hb
  change originalComponentCount i j S T K + Nat.card (Incidence.BoundaryComponent i j S T K) ≤
    TauCeti.orbitCount (Incidence.rotation i j S T K) + circleCount i j S T K + 1 at hg
  rw [← Incidence.oldCycleCount_eq i j S T K] at hb hg
  rw [← Incidence.newCycleCount_eq i j S T K] at hb
  rw [eulerChar_add_boundaryCount_eq]
  omega

/-- Both genus conditions hold for arbitrary partial-boundary sewing
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem genusConditions : GenusConditions i j S T := fun K =>
  ⟨eulerChar_add_boundaryCount_le_two i j S T K,
    even_eulerChar_add_boundaryCount i j S T K⟩

/-- Unconditional partial sewing of the original cut surfaces, with
all computed remaining boundary circles and original genera retained
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def sew : FacetSurface (Boundary (p := p) (q := q) i j (B := B) (D := D)) :=
  surface i j S T (genusConditions i j S T)

/-- Unconditional partial sewing realizes the exact componentwise
Euler formula (BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem sew_eulerChar (K : Component i j S T) :
    (sew i j S T).toNilPreFoam.eulerChar K = eulerChar i j S T K :=
  surface_eulerChar i j S T (genusConditions i j S T) K

end ExoticS4.Gl2.Blanchet.PartialSewing
