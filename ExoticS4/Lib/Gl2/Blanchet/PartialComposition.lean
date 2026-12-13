module

public import ExoticS4.Lib.Gl2.Blanchet.PartialSewing
public import ExoticS4.Lib.Gl2.Blanchet.WebEmbedding
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing

/-!
# General partial-boundary composition of abstract prefoams

Two distinct prefoams may be sewn along a selected common web. The rest
of each boundary is retained, and bindings may run between the common
web and the external boundary. We construct the cut-facet identifications,
boundary circles, their attachments and dot counts. The exact genus
conditions and their conditional constructors are
explicit here. `PartialCompositionGenus` proves those conditions and
provides unconditional cut surfaces. Conversion to a web prefoam,
associative composition and closing-evaluation compatibility remain
to be proved (BHPW l.458–487, 597–627, 728–740, 759–774;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam

variable {W V : BicoloredWeb} (F : WebPrefoam V) (ι : W.Embedding V)

/-- The ordered binding sides form a finite type (BHPW Figure 1, l.478–487). -/
local instance partialFacetSideFintype (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- The original cut-boundary segments form a finite type (BHPW l.458–487). -/
local instance partialOriginalSegmentFintype (red : Bool)
    : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

/-- Old circular binding sides and external regular circles remain
unsewn. No binding interval is required to have both endpoints in the
common web (BHPW l.458–487, 597–627). -/
abbrev UnsewnCircle (red : Bool) :=
  (F.BindingCircle × FacetSide red) ⊕
    {c : V.CircleOf red // c ∉ Set.range (ι.circleOf red)}

/-- The retained original circles form a finite type (BHPW l.458–487). -/
local instance partialUnsewnCircleFintype (red : Bool)
    : Fintype (F.UnsewnCircle ι red) := Fintype.ofFinite _

/-- Reorder the original boundary circles to separate only the selected
regular circles, retaining every original corner cycle
(BHPW l.458–487, 597–627). -/
def partialBoundaryEquiv (red : Bool) :
    F.UnsewnCircle ι red ⊕ (W.CircleOf red ⊕ (F.corners red).Circle) ≃
      (F.corners red).Boundary F.BindingCircle :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
        (Equiv.sumCongr (ι.circlePartition red) (Equiv.refl _)))))

/-- The original cut surface with just the selected circle boundaries
separated. The genera are unchanged (BHPW l.458–487, 597–627). -/
def partialCutSurface (red : Bool) :
    FacetSurface (F.UnsewnCircle ι red ⊕ (W.CircleOf red ⊕ (F.corners red).Circle)) :=
  (F.surface red).reindexBoundary (F.partialBoundaryEquiv ι red)

/-- Selected regular intervals occur as distinct original boundary
segments, so they can be sewn individually rather than sewing the
whole corner-boundary circles (BHPW l.458–487, 597–627). -/
def partialEdge (red : Bool) : {e : W.Edge // W.redEdge e = red} ↪ F.intervals.Segment red :=
  (ι.edgeOf red).trans Function.Embedding.inr

/-- The red side of the interval incident at a vertex lies on the
facet of the distinguished red web edge. The endpoint orientation
selects the initial or terminal corner (BHPW Figure 1, l.478–487). -/
theorem segmentFacet_red_at (v : V.Vertex) :
    F.segmentFacet true (.inl (F.intervals.intervalAt v, ())) =
      F.regularFacet true (.inl (V.redEdgeAt v)) := by
  cases h : F.intervals.terminalAt v with
  | false =>
    have hv : F.intervals.endpoint (F.intervals.intervalAt v, false) = v := by
      simpa only [h] using F.intervals.endpoint_at v
    simpa only [BindingIntervals.vertex, Bool.true_xor, Bool.not_true, hv] using
      F.segmentFacet_red_terminal (.inl (F.intervals.intervalAt v, ()))
  | true =>
    have hv : F.intervals.endpoint (F.intervals.intervalAt v, true) = v := by
      simpa only [h] using F.intervals.endpoint_at v
    simpa only [BindingIntervals.vertex, Bool.false_xor, hv] using
      F.segmentFacet_red_initial (.inl (F.intervals.intervalAt v, ()))

end WebPrefoam

namespace PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- The first prefoam has finitely many boundary segments (BHPW l.458–487). -/
local instance leftPartialSegmentFintype (F : WebPrefoam V) (red : Bool)
    : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
/-- The second prefoam has finitely many boundary segments (BHPW l.458–487). -/
local instance rightPartialSegmentFintype (G : WebPrefoam U) (red : Bool)
    : Fintype (G.intervals.Segment red) :=
  Fintype.ofFinite _
/-- The first prefoam has finitely many unsewn circles (BHPW l.458–487). -/
local instance leftPartialCircleFintype (red : Bool)
    : Fintype (F.UnsewnCircle ι red) := Fintype.ofFinite _
/-- The second prefoam has finitely many unsewn circles (BHPW l.458–487). -/
local instance rightPartialCircleFintype (red : Bool)
    : Fintype (G.UnsewnCircle κ red) := Fintype.ofFinite _

/-- The actual partial-composite cut facets. All interval and circle
identifications are along the selected common web, with no restriction
on original genera, dots, binding intervals or external boundaries
(BHPW l.458–487, 597–627; F l.1213–1219). -/
abbrev Facet (red : Bool) := PartialSewing.Component (F.partialEdge ι red) (G.partialEdge κ red)
  (F.partialCutSurface ι red) (G.partialCutSurface κ red)

/-- The full boundary permutation after sewing the common web. At a
selected edge it crosses to the other foam; other boundary segments
stay on their original cut boundary (BHPW l.458–487, 597–627). -/
def next (red : Bool) : Equiv.Perm (F.intervals.Segment red ⊕ G.intervals.Segment red) :=
  PartialSewing.next (F.corners red).next (G.corners red).next
    (F.partialEdge ι red) (G.partialEdge κ red)

/-- Recognize the original binding sides among the boundary segments.
Their subdivisions remain present under partial gluing
(BHPW Figure 1, l.478–487). -/
def isBinding (red : Bool) : F.intervals.Segment red ⊕ G.intervals.Segment red → Bool :=
  Sum.elim Sum.isLeft Sum.isLeft

/-- Reversing a cut boundary still alternates binding sides and regular
edges (BHPW Figure 1, l.478–487). -/
private theorem symm_next_alternates (red : Bool) (a : G.intervals.Segment red) :
    ((G.corners red).next.symm a).isLeft = !a.isLeft := by
  simpa only [Equiv.apply_symm_apply, Bool.not_not] using
    (congrArg Bool.not ((G.corners red).next_alternates ((G.corners red).next.symm a))).symm

/-- Crossing a regular sewing interval preserves the distinction
between binding sides and regular edges (BHPW l.458–487, 597–627). -/
private theorem exchange_isBinding (red : Bool)
    (a : F.intervals.Segment red ⊕ G.intervals.Segment red) :
    isBinding F G red
      (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) a) =
        isBinding F G red a :=
  PartialSewing.exchange_preserves (F.partialEdge ι red) (G.partialEdge κ red)
    (isBinding F G red) (fun _ => rfl) a

private theorem oldNext_alternates (red : Bool)
    (a : F.intervals.Segment red ⊕ G.intervals.Segment red) :
    isBinding F G red ((Equiv.sumCongr (F.corners red).next (G.corners red).next.symm) a) =
      !isBinding F G red a :=
  match a with
  | .inl a => (F.corners red).next_alternates a
  | .inr a => symm_next_alternates G red a

/-- With the sewn intervals retained as subdivisions, every new cut
boundary still alternates binding sides and regular segment symbols
(BHPW Figure 1, l.478–487, 597–627). -/
theorem next_alternates (red : Bool)
    (a : F.intervals.Segment red ⊕ G.intervals.Segment red) :
    isBinding F G red (next F G ι κ red a) = !isBinding F G red a :=
  (oldNext_alternates F G red
    (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) a)).trans
      (congrArg Bool.not (exchange_isBinding F G ι κ red a))

/-- Every computed cut-boundary circle has a retained binding side.
There are no circles consisting solely of sewn regular-edge symbols
(BHPW l.458–487, 597–627). -/
theorem cycle_has_binding (red : Bool) (c : BoundaryCycles (next F G ι κ red)) :
    ∃ a, isBinding F G red a = true ∧ (⟦a⟧ : BoundaryCycles (next F G ι κ red)) = c := by
  induction c using Quotient.inductionOn with
  | h a =>
    cases ha : isBinding F G red a with
    | false => exact ⟨next F G ι κ red a,
        (next_alternates F G ι κ red a).trans (congrArg Bool.not ha),
        Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := a))⟩
    | true => exact ⟨a, ha, rfl⟩

/-- Actual cut-boundary circles of the partial composite, including all
external regular boundary and all old circular binding sides
(BHPW l.458–487, 597–627, 728–740). -/
abbrev Boundary (red : Bool) :=
  (F.UnsewnCircle ι red ⊕ G.UnsewnCircle κ red) ⊕ BoundaryCycles (next F G ι κ red)

/-- The original facets map to the actual partial composite components
(BHPW l.458–487, 597–627). -/
def facetClass (red : Bool) : (F.surface red).Component ⊕ (G.surface red).Component →
    Facet F G ι κ red :=
  PartialSewing.component (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red)

/-- Sewing a selected regular edge identifies precisely its two
incident cut facets (BHPW l.458–487, 597–613). -/
theorem facetClass_edge (red : Bool) (e : {e : W.Edge // W.redEdge e = red}) :
    facetClass F G ι κ red (.inl (F.regularFacet red (.inl (ι.edgeOf red e)))) =
      facetClass F G ι κ red (.inr (G.regularFacet red (.inl (κ.edgeOf red e)))) :=
  FacetGraph.component_circle
    (PartialSewing.leftFacet (F.partialEdge ι red) (F.partialCutSurface ι red))
    (PartialSewing.rightFacet (G.partialEdge κ red) (G.partialCutSurface κ red)) (.inl e)

/-- The same assertion holds for every selected vertex-free circle
(BHPW l.458–487, 597–613). -/
theorem facetClass_circle (red : Bool) (c : W.CircleOf red) :
    facetClass F G ι κ red (.inl (F.regularFacet red (.inr (ι.circleOf red c)))) =
      facetClass F G ι κ red (.inr (G.regularFacet red (.inr (κ.circleOf red c)))) :=
  FacetGraph.component_circle
    (PartialSewing.leftFacet (F.partialEdge ι red) (F.partialCutSurface ι red))
    (PartialSewing.rightFacet (G.partialEdge κ red) (G.partialCutSurface κ red)) (.inr c)

/-- Compatible ordered blue sides meet the same selected regular edge
at each vertex of the common web. Binding intervals themselves may
continue to external vertices (BHPW Figure 1, l.478–487). -/
def Compatible : Prop := ∀ v s, ∃ e : W.BlueEdge,
  F.blueEdgeAt (ι.vertex v) s = ι.edgeOf false e ∧
    G.blueEdgeAt (κ.vertex v) s = κ.edgeOf false e

/-- At an identified vertex the positive and negative binding sides
retain the same actual glued blue facet, even when their intervals
continue outside the common web (BHPW Figure 1, l.478–487). -/
theorem blueSide_at (h : Compatible F G ι κ) (v : W.Vertex) (s : Fin 2) :
    facetClass F G ι κ false
      (.inl (F.segmentFacet false (.inl (F.intervals.intervalAt (ι.vertex v), s)))) =
    facetClass F G ι κ false
      (.inr (G.segmentFacet false (.inl (G.intervals.intervalAt (κ.vertex v), s)))) := by
  obtain ⟨e, he, he'⟩ := h v s
  rw [F.segmentFacet_blueEdgeAt, G.segmentFacet_blueEdgeAt, he, he']
  exact facetClass_edge F G ι κ false e

/-- Red binding sides agree at common vertices without an additional
compatibility condition, since the red edge is distinguished
(BHPW Figure 1, l.478–487). -/
theorem redSide_at (v : W.Vertex) :
    facetClass F G ι κ true
      (.inl (F.segmentFacet true (.inl (F.intervals.intervalAt (ι.vertex v), ())))) =
    facetClass F G ι κ true
      (.inr (G.segmentFacet true (.inl (G.intervals.intervalAt (κ.vertex v), ())))) := by
  rw [F.segmentFacet_red_at, G.segmentFacet_red_at, ← ι.redEdgeAt, ← κ.redEdgeAt]
  exact facetClass_edge F G ι κ true (W.redEdgeAt v)

/-- Original interval bindings continue through just the common web
vertices. Intervals ending on external boundary vertices are retained
(BHPW l.458–487, 597–627). -/
def BindingIdentification (a b : F.intervals.Interval ⊕ G.intervals.Interval) : Prop :=
  ∃ v : W.Vertex, a = .inl (F.intervals.intervalAt (ι.vertex v)) ∧
    b = .inr (G.intervals.intervalAt (κ.vertex v))

/-- Connected binding curves obtained by partial gluing. A component
may remain an interval or close to a circle; that distinction is not
assumed when taking the quotient (BHPW l.458–487, 597–627). -/
abbrev ContinuedBinding := Quot (BindingIdentification F G ι κ)

/-- Old circular bindings and the continued original intervals account
for every binding component of the partial composite
(BHPW l.458–487, 597–627). -/
abbrev Binding := F.BindingCircle ⊕ (G.BindingCircle ⊕ ContinuedBinding F G ι κ)

/-- The attachment of a prescribed side of any original interval to
its actual partial-composite cut facet (BHPW Figure 1, l.478–487). -/
def intervalFacet (red : Bool) (s : FacetSide red) :
    F.intervals.Interval ⊕ G.intervals.Interval → Facet F G ι κ red :=
  Sum.elim (fun i => facetClass F G ι κ red (.inl (F.segmentFacet red (.inl (i, s)))))
    (fun j => facetClass F G ι κ red (.inr (G.segmentFacet red (.inl (j, s)))))

/-- Every continued binding side attaches to one actual cut facet.
This consumes the local blue compatibility at the common web, without
assuming any bound on genera or on the number of external endpoints
(BHPW Figure 1, l.478–487, 597–627). -/
def continuedAttachment (h : Compatible F G ι κ) (red : Bool) (s : FacetSide red) :
    ContinuedBinding F G ι κ → Facet F G ι κ red :=
  Quot.lift (intervalFacet F G ι κ red s) (fun _ _ ⟨v, ha, hb⟩ =>
    ha ▸ hb ▸ match red, s with
    | false, s => blueSide_at F G ι κ h v s
    | true, () => redSide_at F G ι κ v)

/-- The positive, negative and red attachments on every old or
continued binding are constructed from their original facet incidences
(BHPW Figure 1, l.478–487, 728–740). -/
def bindingAttachment (h : Compatible F G ι κ) (red : Bool) :
    Binding F G ι κ × FacetSide red → Facet F G ι κ red := fun (b, s) =>
  match b with
  | .inl k => facetClass F G ι κ red (.inl ((F.surface red).boundary (.inl (k, s))))
  | .inr (.inl k) => facetClass F G ι κ red (.inr ((G.surface red).boundary (.inl (k, s))))
  | .inr (.inr c) => continuedAttachment F G ι κ h red s c

/-- The vertices left on the external boundary. The two original
boundaries may be different, and neither has to be empty
(BHPW l.458–487, 597–627; F l.1213–1219). -/
abbrev ExternalVertex :=
  {v : V.Vertex // v ∉ Set.range ι.vertex} ⊕ {v : U.Vertex // v ∉ Set.range κ.vertex}

/-- Each external vertex remains attached to its actual continued
binding component (BHPW l.458–487, 597–627). -/
def externalBinding : ExternalVertex ι κ → ContinuedBinding F G ι κ :=
  Sum.elim (fun v => Quot.mk _ (.inl (F.intervals.intervalAt v.val)))
    (fun v => Quot.mk _ (.inr (G.intervals.intervalAt v.val)))

/-- The actual attachment of every computed cut-boundary circle
(BHPW l.458–487, 597–627, 728–740). -/
def boundary (red : Bool) : Boundary F G ι κ red → Facet F G ι κ red :=
  PartialSewing.boundary (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red)

/-- Each first-side interval binding has its prescribed side attached
to the actual boundary cycle containing that side
(BHPW Figure 1, l.478–487, 597–627). -/
theorem boundary_interval_left (h : Compatible F G ι κ) (red : Bool)
    (i : F.intervals.Interval) (s : FacetSide red) :
    boundary F G ι κ red (.inr ⟦Sum.inl (Sum.inl (i, s))⟧) =
      bindingAttachment F G ι κ h red
        (.inr (.inr (Quot.mk _ (.inl i))), s) := rfl

/-- The same attachment assertion holds for every reflected second-side
binding interval (BHPW Figure 1, l.478–487, 597–627). -/
theorem boundary_interval_right (h : Compatible F G ι κ) (red : Bool)
    (j : G.intervals.Interval) (s : FacetSide red) :
    boundary F G ι κ red (.inr ⟦Sum.inr (Sum.inl (j, s))⟧) =
      bindingAttachment F G ι κ h red
        (.inr (.inr (Quot.mk _ (.inr j))), s) := rfl

/-- Componentwise Euler characteristic for general composition along
part of the boundary, retaining all original cut-facet genera
(BHPW (2.18), l.597–613; F l.1213–1219). -/
def eulerChar (red : Bool) : Facet F G ι κ red → ℤ :=
  PartialSewing.eulerChar (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red)

/-- The total Euler formula for general partial-boundary gluing,
including arbitrary input genera and all components disjoint from the
common web (BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem sum_eulerChar (red : Bool) : ∑ K, eulerChar F G ι κ red K =
    (∑ a : (F.surface red).Component, (F.surface red).toNilPreFoam.eulerChar a) +
      (∑ b : (G.surface red).Component, (G.surface red).toNilPreFoam.eulerChar b) -
        Nat.card {e : W.Edge // W.redEdge e = red} := by
  have hF : (F.partialCutSurface ι red).toNilPreFoam.eulerChar =
      (F.surface red).toNilPreFoam.eulerChar :=
    funext ((F.surface red).reindexBoundary_eulerChar (F.partialBoundaryEquiv ι red))
  have hG : (G.partialCutSurface κ red).toNilPreFoam.eulerChar =
      (G.surface red).toNilPreFoam.eulerChar :=
    funext ((G.surface red).reindexBoundary_eulerChar (G.partialBoundaryEquiv κ red))
  have he := PartialSewing.sum_eulerChar (F.partialEdge ι red) (G.partialEdge κ red)
    (F.partialCutSurface ι red) (G.partialCutSurface κ red)
  rw [hF, hG] at he
  exact he

/-- Count the actual remaining cut-boundary circles, rather than
assuming a proposed composite surface (BHPW l.458–487, 728–740). -/
def boundaryCount (red : Bool) (K : Facet F G ι κ red) : ℕ :=
  Nat.card {b // boundary F G ι κ red b = K}

/-- General componentwise conditions for the unique nonnegative genera
of a partial composite of distinct prefoams. No double or vertex-free
hypothesis is imposed (BHPW l.458–487, 597–627, 728–740). -/
def GenusConditions : Prop := ∀ red K,
  eulerChar F G ι κ red K + boundaryCount F G ι κ red K ≤ 2 ∧
    Even (eulerChar F G ι κ red K + boundaryCount F G ι κ red K)

/-- The dots on each partial-composite blue facet are exactly those on
its original facets (BHPW l.458–464, 597–613). -/
def dots : Facet F G ι κ false → ℕ :=
  PartialSewing.facetSum (F.partialEdge ι false) (G.partialEdge κ false)
    (F.partialCutSurface ι false) (G.partialCutSurface κ false) F.dots G.dots

/-- General composition preserves the total dot count even when only
part of the boundary is sewn (BHPW l.458–464, 597–613). -/
theorem sum_dots : ∑ K, dots F G ι κ K = ∑ a, F.dots a + ∑ b, G.dots b :=
  PartialSewing.sum_facetSum (F.partialEdge ι false) (G.partialEdge κ false)
    (F.partialCutSurface ι false) (G.partialCutSurface κ false) F.dots G.dots

/-- The general partial composite cut-surface data: all facets,
boundary circles, attachments and dots have already been constructed;
this supplies exactly their genera with the required Euler equation.
The genus conditions are proved for arbitrary inputs in
`PartialCompositionGenus`
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
structure CutComposite where
  /-- The genus on each actual glued facet of each color. -/
  genus : (red : Bool) → Facet F G ι κ red → ℕ
  /-- The genus retains every original facet and the interval correction. -/
  genus_euler : ∀ red K, eulerChar F G ι κ red K =
    2 - 2 * (genus red K : ℤ) - boundaryCount F G ι κ red K

/-- General partial cut-surface composition, conditional on the precise
componentwise genus conditions, and using the existing genus criterion
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def composeOfGenusConditions (h : GenusConditions F G ι κ) : CutComposite F G ι κ where
  genus red K := ((FacetSurface.existsUnique_genus_iff _ _).mpr (h red K)).exists.choose
  genus_euler red K := ((FacetSurface.existsUnique_genus_iff _ _).mpr (h red K)).exists.choose_spec

/-- The cut surfaces of a general partial composite, with the already
computed components and all remaining boundary attachments
(BHPW l.458–487, 597–627, 728–740). -/
def CutComposite.surface (c : CutComposite F G ι κ) (red : Bool) :
    FacetSurface (Boundary F G ι κ red) where
  Component := Facet F G ι κ red
  genus := c.genus red
  boundary := boundary F G ι κ red

/-- Every partial composite realizes the exact general Euler formula
(BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem CutComposite.surface_eulerChar (c : CutComposite F G ι κ)
    (red : Bool) (K : Facet F G ι κ red) :
    (CutComposite.surface F G ι κ c red).toNilPreFoam.eulerChar K = eulerChar F G ι κ red K :=
  ((CutComposite.surface F G ι κ c red).toNilPreFoam_eulerChar K).trans (c.genus_euler red K).symm

/-- The genus of a partial composite is uniquely forced by the original
genera, selected regular intervals and computed boundary circles
(BHPW l.458–487, 597–627, 728–740). -/
theorem CutComposite.genus_unique (c : CutComposite F G ι κ) (red : Bool)
    (K : Facet F G ι κ red) (g : ℕ)
    (hg : eulerChar F G ι κ red K = 2 - 2 * (g : ℤ) - boundaryCount F G ι κ red K) :
    g = c.genus red K := by
  have hc := c.genus_euler red K
  omega

/-- Precise numerical existence criterion for the general cut
composite: its existence is equivalent to the componentwise genus
upper bound and parity on the computed partial-boundary circles.
This theorem does not assume a candidate composite
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
theorem nonempty_cutComposite_iff :
    Nonempty (CutComposite F G ι κ) ↔ GenusConditions F G ι κ :=
  ⟨fun ⟨c⟩ red K => (FacetSurface.existsUnique_genus_iff _ _).mp
      ⟨c.genus red K, c.genus_euler red K, CutComposite.genus_unique F G ι κ c red K⟩,
    fun h => ⟨composeOfGenusConditions F G ι κ h⟩⟩

/-- The general partially composed cut surfaces, conditional only on
the explicit genus conditions. Their unconditional proof and the
constructor `compose` are in `PartialCompositionGenus`
(BHPW l.458–487, 597–627, 728–740; F l.1213–1219). -/
def surfaceOfGenusConditions (h : GenusConditions F G ι κ) (red : Bool) :
    FacetSurface (Boundary F G ι κ red) :=
  CutComposite.surface F G ι κ (composeOfGenusConditions F G ι κ h) red

/-- The conditional composite cut surfaces realize the exact general
Euler correction (BHPW (2.18), l.597–613; F l.1213–1219). -/
theorem surfaceOfGenusConditions_eulerChar (h : GenusConditions F G ι κ)
    (red : Bool) (K : Facet F G ι κ red) :
    (surfaceOfGenusConditions F G ι κ h red).toNilPreFoam.eulerChar K = eulerChar F G ι κ red K :=
  CutComposite.surface_eulerChar F G ι κ (composeOfGenusConditions F G ι κ h) red K

/-- The general facet quotient recovers the existing whole-boundary
construction when the selected web is the whole boundary. This is an
identification of the definitions, not an additional gluing special case
(BHPW l.458–487, 597–627). -/
def wholeFacetEquiv {A : BicoloredWeb} (P Q : WebPrefoam A) (red : Bool) :
    Facet P Q (.refl A) (.refl A) red ≃ P.GluedFacet Q red := Equiv.refl _

/-- Both facet constructions send every original facet to the same
quotient class (BHPW l.458–487, 597–627). -/
@[simp] theorem wholeFacetEquiv_class {A : BicoloredWeb} (P Q : WebPrefoam A) (red : Bool)
    (v : (P.surface red).Component ⊕ (Q.surface red).Component) :
    wholeFacetEquiv P Q red (facetClass P Q (.refl A) (.refl A) red v) =
      P.facetClass Q red v := rfl

/-- Whole-boundary compatibility is exactly the existing local corner
condition; partial composition does not introduce a replacement for it
(BHPW Figure 1, l.478–487). -/
theorem compatible_whole_iff {A : BicoloredWeb} (P Q : WebPrefoam A) :
    Compatible P Q (.refl A) (.refl A) ↔ P.BlueCornersCompatible Q :=
  ⟨fun h v s => (h v s).choose_spec.1.trans (h v s).choose_spec.2.symm,
    fun h v s => ⟨P.blueEdgeAt v s, rfl, (h v s).symm⟩⟩

end PartialComposition

end ExoticS4.Gl2.Blanchet
