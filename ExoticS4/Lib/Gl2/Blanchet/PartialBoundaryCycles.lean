module

public import ExoticS4.Lib.Gl2.Blanchet.ExternalWeb
public import ExoticS4.Lib.Gl2.Blanchet.BoundarySubdivision
public import ExoticS4.Lib.Gl2.Blanchet.PartialCompositionGenus

/-!
# Binding sides on partially sewn boundary circles

The local blue compatibility identifies the boundary cycles containing
corresponding ordered binding sides, not only their attached facets.
The alternating-subdivision equivalence then suppresses every regular
segment symbol and reindexes the unconditional cut surfaces. Original
binding intervals still subdivide the continued bindings: identification
with the boundary of an output web prefoam remains separate
(BHPW Figure 1, l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section


namespace ExoticS4.Gl2.Blanchet.FacetCorners

/-- A red binding side ends at the distinguished red regular edge
(BHPW Figure 1, l.478–487). -/
theorem red_edgeAfter {A : BicoloredWeb} {I : BindingIntervals A}
    (C : FacetCorners A I true) (i : I.Interval) :
    C.edgeAfter (i, ()) = A.redEdgeAt (I.endpoint (i, false)) :=
  (A.redEdgeAt_incident (C.edgeAfter (i, ())) false).symm.trans
    (congrArg A.redEdgeAt (C.edgeAfter_vertex (i, ())))

/-- A red binding side starts at the distinguished red regular edge
(BHPW Figure 1, l.478–487). -/
theorem red_edgeBefore {A : BicoloredWeb} {I : BindingIntervals A}
    (C : FacetCorners A I true) (i : I.Interval) :
    C.edgeBefore (i, ()) = A.redEdgeAt (I.endpoint (i, true)) :=
  (A.redEdgeAt_incident (C.edgeBefore (i, ())) true).symm.trans
    (congrArg A.redEdgeAt (C.edgeBefore_vertex (i, ())))

end ExoticS4.Gl2.Blanchet.FacetCorners

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)

/-- Original boundary segments are finite (BHPW l.458–487). -/
local instance boundarySegmentFintype {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    Fintype (P.intervals.Segment red) := Fintype.ofFinite _

/-- Classical equality on the finite original segment set (BHPW l.458–487). -/
local instance segmentDecEq {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    DecidableEq (P.intervals.Segment red) := Classical.decEq _

/-- The selected regular edges of each color are finite (BHPW l.458–487). -/
local instance edgeFintype (red : Bool) : Fintype {e : W.Edge // W.redEdge e = red} :=
  Fintype.ofFinite _

/-- The cycle of each original boundary segment, retaining subdivisions
(BHPW l.458–487, 597–627). -/
def segmentCycle (red : Bool) : F.intervals.Segment red ⊕ G.intervals.Segment red →
    BoundaryCycles (next F G ι κ red) := Quotient.mk _

/-- One sewn-boundary step preserves the boundary circle
(BHPW l.458–487, 597–627). -/
theorem segmentCycle_next (red : Bool)
    (a : F.intervals.Segment red ⊕ G.intervals.Segment red) :
    segmentCycle F G ι κ red (next F G ι κ red a) = segmentCycle F G ι κ red a :=
  Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (x := a))

/-- An original binding side is never a regular sewing segment
(BHPW Figure 1, l.478–487). -/
theorem exchange_binding_left (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) (.inl (.inl s)) =
      .inl (.inl s) := by
  unfold PartialSewing.exchange
  refine @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ _ _ _ _ _ ?_
  simp [Function.Embedding.sumMap, WebPrefoam.partialEdge]

/-- Second-side binding sides also remain fixed by the sewing exchange
(BHPW Figure 1, l.478–487). -/
theorem exchange_binding_right (red : Bool) (s : G.intervals.Interval × FacetSide red) :
    PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) (.inr (.inl s)) =
      .inr (.inl s) := by
  simpa only [PartialSewing.exchange] using
    (@Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ _ _
      (Equiv.sumComm _ _) ((F.partialEdge ι red).sumMap (G.partialEdge κ red))
      (.inr (.inl s)) (by simp [Function.Embedding.sumMap, WebPrefoam.partialEdge]))

/-- On a first-side binding segment the next step is the old corner
step (BHPW l.458–487, 597–627). -/
theorem next_binding_left (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    next F G ι κ red (.inl (.inl s)) = .inl ((F.corners red).next (.inl s)) := by
  simp only [next, PartialSewing.next, Equiv.trans_apply, exchange_binding_left,
    Equiv.sumCongr_apply, Sum.map_inl]

/-- On a second-side binding segment the old corner step is retained
(BHPW l.458–487, 597–627). -/
theorem next_binding_right (red : Bool) (s : G.intervals.Interval × FacetSide red) :
    next F G ι κ red (.inr (.inl s)) = .inr ((G.corners red).next (.inl s)) := by
  simp only [next, PartialSewing.next, Equiv.trans_apply, exchange_binding_right,
    Equiv.sumCongr_apply, Sum.map_inr]

/-- A sewn regular edge crosses to the second boundary
(BHPW l.458–487, 597–627). -/
theorem next_edge_left (red : Bool) (e : {e : W.Edge // W.redEdge e = red}) :
    next F G ι κ red (.inl (.inr (ι.edgeOf red e))) =
      .inr ((G.corners red).next (.inr (κ.edgeOf red e))) := by
  change (Equiv.sumCongr (F.corners red).next (G.corners red).next)
    (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red)
      (.inl (F.partialEdge ι red e))) = _
  simp only [PartialSewing.exchange_left, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

/-- The second sewn regular edge returns to the first boundary
(BHPW l.458–487, 597–627). -/
theorem next_edge_right (red : Bool) (e : {e : W.Edge // W.redEdge e = red}) :
    next F G ι κ red (.inr (.inr (κ.edgeOf red e))) =
      .inl ((F.corners red).next (.inr (ι.edgeOf red e))) := by
  change (Equiv.sumCongr (F.corners red).next (G.corners red).next)
    (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red)
      (.inr (G.partialEdge κ red e))) = _
  simp only [PartialSewing.exchange_right, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- Opposite induced corners join the actual boundary cycles on the
same prescribed side (BHPW Figure 1, l.478–487, 597–627). -/
theorem next_next_side_after (red : Bool)
    (a : F.intervals.Interval × FacetSide red) (b : G.intervals.Interval × FacetSide red)
    (e : {e : W.Edge // W.redEdge e = red})
    (ha : (F.corners red).edgeAfter a = ι.edgeOf red e)
    (hb : (G.corners red).edgeBefore b = κ.edgeOf red e) :
    next F G ι κ red (next F G ι κ red (.inl (.inl a))) = .inr (.inl b) := by
  simp only [next_binding_left, (F.corners red).next_edgeAfter, ha, next_edge_left,
    ← hb, (G.corners red).next_edgeBefore b]

/-- The other opposite induced corners give the reverse traversal
(BHPW Figure 1, l.478–487, 597–627). -/
theorem next_next_side_before (red : Bool)
    (a : F.intervals.Interval × FacetSide red) (b : G.intervals.Interval × FacetSide red)
    (e : {e : W.Edge // W.redEdge e = red})
    (ha : (F.corners red).edgeBefore a = ι.edgeOf red e)
    (hb : (G.corners red).edgeAfter b = κ.edgeOf red e) :
    next F G ι κ red (next F G ι κ red (.inr (.inl b))) = .inl (.inl a) := by
  rw [next_binding_right, (G.corners red).next_edgeAfter, hb, next_edge_right,
    ← ha, (F.corners red).next_edgeBefore]

/-- Two subdivision steps remain on the same actual boundary circle
(BHPW l.458–487, 597–627). -/
theorem segmentCycle_next_next (red : Bool)
    (a : F.intervals.Segment red ⊕ G.intervals.Segment red) :
    segmentCycle F G ι κ red (next F G ι κ red (next F G ι κ red a)) =
      segmentCycle F G ι κ red a :=
  (segmentCycle_next F G ι κ red _).trans (segmentCycle_next F G ι κ red a)

/-- Terminal-side matching identifies boundary circles themselves
(BHPW Figure 1, l.478–487, 597–627). -/
theorem segmentCycle_side_after (red : Bool)
    (a : F.intervals.Interval × FacetSide red) (b : G.intervals.Interval × FacetSide red)
    (e : {e : W.Edge // W.redEdge e = red})
    (ha : (F.corners red).edgeAfter a = ι.edgeOf red e)
    (hb : (G.corners red).edgeBefore b = κ.edgeOf red e) :
    segmentCycle F G ι κ red (.inl (.inl a)) =
      segmentCycle F G ι κ red (.inr (.inl b)) :=
  ((congrArg (segmentCycle F G ι κ red)
    (next_next_side_after F G ι κ red a b e ha hb)).symm.trans
      (segmentCycle_next_next F G ι κ red _)).symm

/-- Initial-side matching identifies boundary circles themselves
(BHPW Figure 1, l.478–487, 597–627). -/
theorem segmentCycle_side_before (red : Bool)
    (a : F.intervals.Interval × FacetSide red) (b : G.intervals.Interval × FacetSide red)
    (e : {e : W.Edge // W.redEdge e = red})
    (ha : (F.corners red).edgeBefore a = ι.edgeOf red e)
    (hb : (G.corners red).edgeAfter b = κ.edgeOf red e) :
    segmentCycle F G ι κ red (.inl (.inl a)) =
      segmentCycle F G ι κ red (.inr (.inl b)) :=
  (congrArg (segmentCycle F G ι κ red)
    (next_next_side_before F G ι κ red a b e ha hb)).symm.trans
      (segmentCycle_next_next F G ι κ red _)

/-- Compatibility preserves each ordered blue side on its actual
boundary circle at every common vertex (BHPW Figure 1, l.478–487). -/
theorem segmentCycle_blue_common (h : Compatible F G ι κ) (v : W.Vertex) (s : Fin 2) :
    segmentCycle F G ι κ false (.inl (.inl (F.intervals.intervalAt (ι.vertex v), s))) =
      segmentCycle F G ι κ false (.inr (.inl (G.intervals.intervalAt (κ.vertex v), s))) := by
  obtain ⟨e, he, he'⟩ := h v s
  cases ht : F.intervals.terminalAt (ι.vertex v)
  all_goals simp only [WebPrefoam.blueEdgeAt, terminalAt_common_right F G ι κ v, ht,
    Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true] at he he'
  all_goals first
    | exact segmentCycle_side_before F G ι κ false _ _ e he he'
    | exact segmentCycle_side_after F G ι κ false _ _ e he he'

/-- The red side stays on the same actual boundary circle across a
common vertex, without a blue compatibility hypothesis
(BHPW Figure 1, l.478–487, 597–627). -/
theorem segmentCycle_red_common (v : W.Vertex) :
    segmentCycle F G ι κ true (.inl (.inl (F.intervals.intervalAt (ι.vertex v), ()))) =
      segmentCycle F G ι κ true (.inr (.inl (G.intervals.intervalAt (κ.vertex v), ()))) := by
  cases ht : F.intervals.terminalAt (ι.vertex v)
  · apply segmentCycle_side_after F G ι κ true _ _ (W.redEdgeAt v)
    · simp only [FacetCorners.red_edgeAfter, ι.redEdgeAt, ← ht,
        BindingIntervals.endpoint_at]
    · simpa only [FacetCorners.red_edgeBefore, BicoloredWeb.reverse_redEdgeAt] using
        (congrArg U.redEdgeAt (by simpa only [terminalAt_common_right F G ι κ v,
          ht, Bool.not_false] using G.intervals.endpoint_at (κ.vertex v))).trans
            (κ.redEdgeAt v).symm
  · apply segmentCycle_side_before F G ι κ true _ _ (W.redEdgeAt v)
    · simp only [FacetCorners.red_edgeBefore, ι.redEdgeAt, ← ht,
        BindingIntervals.endpoint_at]
    · simpa only [FacetCorners.red_edgeAfter, BicoloredWeb.reverse_redEdgeAt] using
        (congrArg U.redEdgeAt (by simpa only [terminalAt_common_right F G ι κ v,
          ht, Bool.not_true] using G.intervals.endpoint_at (κ.vertex v))).trans (κ.redEdgeAt v).symm

/-- The actual cut-boundary circle containing a side of an original
interval (BHPW Figure 1, l.478–487, 597–627). -/
def intervalCycle (red : Bool) (s : FacetSide red) :
    F.intervals.Interval ⊕ G.intervals.Interval → BoundaryCycles (next F G ι κ red) :=
  Sum.elim (fun i => segmentCycle F G ι κ red (.inl (.inl (i, s))))
    (fun j => segmentCycle F G ι κ red (.inr (.inl (j, s))))

/-- Corresponding red and ordered blue interval sides have the same
actual boundary circle at a common vertex (BHPW Figure 1, l.478–487). -/
theorem intervalCycle_common (h : Compatible F G ι κ) (red : Bool) (s : FacetSide red)
    (v : W.Vertex) :
    intervalCycle F G ι κ red s (.inl (F.intervals.intervalAt (ι.vertex v))) =
      intervalCycle F G ι κ red s (.inr (G.intervals.intervalAt (κ.vertex v))) :=
  match red, s with
  | false, s => segmentCycle_blue_common F G ι κ h v s
  | true, () => segmentCycle_red_common F G ι κ v

/-- Every continued binding side has an actual computed boundary
circle. The equivalence relation identifies circles, rather than only
facet attachments (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def continuedCycle (h : Compatible F G ι κ) (red : Bool) (s : FacetSide red) :
    ContinuedBinding F G ι κ → BoundaryCycles (next F G ι κ red) :=
  Quot.lift (intervalCycle F G ι κ red s) (fun _ _ ⟨v, ha, hb⟩ =>
    ha ▸ hb ▸ intervalCycle_common F G ι κ h red s v)

/-- The circle of a continued binding side retains precisely its
previously constructed facet attachment (BHPW l.478–487, 728–740). -/
theorem boundary_continuedCycle (h : Compatible F G ι κ) (red : Bool)
    (s : FacetSide red) (c : ContinuedBinding F G ι κ) :
    boundary F G ι κ red (.inr (continuedCycle F G ι κ h red s c)) =
      continuedAttachment F G ι κ h red s c := by
  induction c using Quot.inductionOn with
  | h a => cases a <;> rfl

/-- Every actual new cut-boundary circle contains a continued binding
side. No extra circle can consist solely of sewing subdivisions
(BHPW l.458–487, 597–627). -/
theorem continuedCycle_surjective (h : Compatible F G ι κ) (red : Bool) :
    Function.Surjective (fun x : ContinuedBinding F G ι κ × FacetSide red =>
      continuedCycle F G ι κ h red x.2 x.1) := by
  intro c
  obtain ⟨a, ha, hc⟩ := cycle_has_binding F G ι κ red c
  rcases a with (⟨i, s⟩ | e) | (⟨j, s⟩ | e)
  · exact ⟨(bindingClass F G ι κ (.inl i), s), hc⟩
  · exact Bool.noConfusion ha
  · exact ⟨(bindingClass F G ι κ (.inr j), s), hc⟩
  · exact Bool.noConfusion ha

/-- The marked segments are exactly the original ordered binding sides
(BHPW Figure 1, l.478–487, 597–627). -/
abbrev BindingSegment (red : Bool) :=
  {a : F.intervals.Segment red ⊕ G.intervals.Segment red // isBinding F G red a = true}

/-- Skip every regular-segment symbol, including sewn subdivisions,
and traverse from one original binding side to the next
(BHPW l.458–487, 597–627). -/
def bindingNext (red : Bool) : Equiv.Perm (BindingSegment F G red) :=
  BoundarySubdivision.next (next F G ι κ red) (isBinding F G red) (next_alternates F G ι κ red)

/-- Suppressing the regular symbols preserves the actual cut-boundary
circles bijectively (BHPW l.458–487, 597–627). -/
def bindingCycleEquiv (red : Bool) :
    BoundaryCycles (next F G ι κ red) ≃ BoundaryCycles (bindingNext F G ι κ red) :=
  BoundarySubdivision.circleEquiv (next F G ι κ red) (isBinding F G red)
    (next_alternates F G ι κ red)

/-- All retained cut boundaries in the presentation using only original
binding-side segments and untouched circles (BHPW l.458–487, 728–740). -/
abbrev BindingBoundary (red : Bool) :=
  (F.UnsewnCircle ι red ⊕ G.UnsewnCircle κ red) ⊕ BoundaryCycles (bindingNext F G ι κ red)

/-- Untouched binding and regular circles form a finite set (BHPW l.458–487). -/
local instance boundaryUnsewnFintype {A Z : BicoloredWeb} (P : WebPrefoam A)
    (e : Z.Embedding A) (red : Bool) : Fintype (P.UnsewnCircle e red) := Fintype.ofFinite _

/-- Suppression retains a finite boundary set (BHPW l.458–487, 728–740). -/
local instance bindingBoundaryFintype (red : Bool) : Fintype (BindingBoundary F G ι κ red) :=
  Fintype.ofFinite _

/-- The complete boundary equivalence suppressing regular-segment
symbols, retaining old binding sides and regular circles
(BHPW l.458–487, 597–627, 728–740). -/
def bindingBoundaryEquiv (red : Bool) : Boundary F G ι κ red ≃ BindingBoundary F G ι κ red :=
  Equiv.sumCongr (Equiv.refl _) (bindingCycleEquiv F G ι κ red)

/-- The unconditional cut surface with regular subdivision symbols
suppressed. Components, genera and dot coordinates are unchanged
(BHPW l.458–487, 597–627, 728–740). -/
def bindingSurface (red : Bool) : FacetSurface (BindingBoundary F G ι κ red) :=
  (surface F G ι κ red).reindexBoundary (bindingBoundaryEquiv F G ι κ red).symm

/-- The surface comparison preserves the componentwise Euler formula
(BHPW (2.18), l.597–613). -/
theorem bindingSurface_eulerChar (red : Bool) (K : Facet F G ι κ red) :
    (bindingSurface F G ι κ red).toNilPreFoam.eulerChar K = eulerChar F G ι κ red K :=
  ((surface F G ι κ red).reindexBoundary_eulerChar
    (bindingBoundaryEquiv F G ι κ red).symm K).trans (surface_eulerChar F G ι κ red K)

/-- A continued binding side has the same actual facet attachment after
suppressing every regular-segment subdivision
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
theorem bindingSurface_continuedCycle (h : Compatible F G ι κ) (red : Bool)
    (s : FacetSide red) (c : ContinuedBinding F G ι κ) :
    (bindingSurface F G ι κ red).boundary
      (.inr (bindingCycleEquiv F G ι κ red (continuedCycle F G ι κ h red s c))) =
        continuedAttachment F G ι κ h red s c := by
  change boundary F G ι κ red
    (.inr ((bindingCycleEquiv F G ι κ red).symm
      (bindingCycleEquiv F G ι κ red (continuedCycle F G ι κ h red s c)))) = _
  simp only [Equiv.symm_apply_apply, boundary_continuedCycle]

/-- Every boundary circle in the presentation without regular symbols
still contains an actual continued binding side
(BHPW l.458–487, 597–627). -/
theorem bindingCycleEquiv_continuedCycle_surjective (h : Compatible F G ι κ) (red : Bool) :
    Function.Surjective (fun x : ContinuedBinding F G ι κ × FacetSide red =>
      bindingCycleEquiv F G ι κ red (continuedCycle F G ι κ h red x.2 x.1)) :=
  (bindingCycleEquiv F G ι κ red).surjective.comp (continuedCycle_surjective F G ι κ h red)

/-- Suppression preserves the boundary count on each actual facet,
not only the total number of circles (BHPW l.458–487, 728–740). -/
theorem bindingSurface_boundaryCount (red : Bool) (K : Facet F G ι κ red) :
    (bindingSurface F G ι κ red).boundaryCount K = boundaryCount F G ι κ red K :=
  (surface F G ι κ red).reindexBoundary_boundaryCount
    (bindingBoundaryEquiv F G ι κ red).symm K

end ExoticS4.Gl2.Blanchet.PartialComposition
