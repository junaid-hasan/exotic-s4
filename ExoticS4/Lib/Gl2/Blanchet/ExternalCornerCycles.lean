module

public import ExoticS4.Lib.Gl2.Blanchet.ExternalCorners

/-!
# External corner cycles and sewn boundary cycles

Contracting continued binding intervals compares the actual external corner
cycles with the cycles of the sewn cut boundary containing unselected
regular edges (BHPW Figure 1, l.458–487, 597–627, 728–740;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.Embedding U)

/-- Classical equality on the original cut-boundary segments (BHPW l.458–487). -/
local instance {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    DecidableEq (P.intervals.Segment red) := Classical.decEq _
/-- The first original cut boundary has finitely many segments (BHPW l.458–487). -/
local instance (red : Bool) : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- The second original cut boundary has finitely many segments (BHPW l.458–487). -/
local instance (red : Bool) : Fintype (G.intervals.Segment red) := Fintype.ofFinite _
/-- The selected regular edges of each color are finite (BHPW l.458–487). -/
local instance (red : Bool) : Fintype {e : W.Edge // W.redEdge e = red} := Fintype.ofFinite _

/-- An unselected edge retains the first original corner step
(BHPW l.458–487, 597–627). -/
theorem next_external_left (red : Bool) (e : {e : V.Edge // V.redEdge e = red})
    (he : e.val ∉ Set.range ι.edge) :
    next F G ι κ red (.inl (.inr e)) = .inl ((F.corners red).next (.inr e)) := by
  classical
  change (Equiv.sumCongr (F.corners red).next (G.corners red).next.symm)
    (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) (.inl (.inr e))) = _
  have hx : PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red)
      (.inl (.inr e)) = .inl (.inr e) := by
    unfold PartialSewing.exchange
    apply @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ _ _ _ _ _
    rintro ⟨a | a, ha⟩
    · have hh : ι.edge a.val = e.val := congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj ha))
      exact he ⟨a.val, hh⟩
    · cases ha
  rw [hx]
  rfl

/-- An unselected edge retains the reversed second corner step
(BHPW l.458–487, 597–627). -/
theorem next_external_right (red : Bool) (e : {e : U.Edge // U.redEdge e = red})
    (he : e.val ∉ Set.range κ.edge) :
    next F G ι κ red (.inr (.inr e)) = .inr ((G.corners red).next.symm (.inr e)) := by
  classical
  change (Equiv.sumCongr (F.corners red).next (G.corners red).next.symm)
    (PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red) (.inr (.inr e))) = _
  have hx : PartialSewing.exchange (F.partialEdge ι red) (G.partialEdge κ red)
      (.inr (.inr e)) = .inr (.inr e) := by
    unfold PartialSewing.exchange
    apply @Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ _ _ _ _ _
    rintro ⟨a | a, ha⟩
    · cases ha
    · have hh : κ.edge a.val = e.val := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj ha))
      exact he ⟨a.val, hh⟩
  rw [hx]
  rfl

/-- A function on continued ordered sides descends to reduced sewn
cycles if it respects the two ends of every external regular edge.
At common vertices compatibility supplies precisely the other equations
(BHPW Figure 1, l.478–487, 597–627). -/
theorem bindingSide_label_next {X : Type} (h : Compatible F G ι κ) (red : Bool)
    (l : ContinuedBinding F G ι κ × FacetSide red → X)
    (hl : ∀ a b : F.intervals.Interval × FacetSide red,
      (F.corners red).edgeAfter a = (F.corners red).edgeBefore b →
      ((F.corners red).edgeAfter a).val ∉ Set.range ι.edge →
      l (bindingClass F G ι κ (.inl b.1), b.2) =
        l (bindingClass F G ι κ (.inl a.1), a.2))
    (hr : ∀ a b : G.intervals.Interval × FacetSide red,
      (G.corners red).edgeBefore a = (G.corners red).edgeAfter b →
      ((G.corners red).edgeBefore a).val ∉ Set.range κ.edge →
      l (bindingClass F G ι κ (.inr b.1), b.2) =
        l (bindingClass F G ι κ (.inr a.1), a.2))
    (a : BindingSegment F G red) :
    l (bindingSegmentSide F G ι κ red (bindingNext F G ι κ red a)) =
      l (bindingSegmentSide F G ι κ red a) := by
  classical
  rcases a with ⟨((⟨i, s⟩ | e) | (⟨j, s⟩ | e)), ha⟩
  · by_cases hv : F.intervals.endpoint (i, !red) ∈ Set.range ι.vertex
    · obtain ⟨v, hv⟩ := hv
      have hi : F.intervals.intervalAt (ι.vertex v) = i := by
        rw [hv, BindingIntervals.intervalAt_endpoint]
      have hn := next_next_common_left F G ι κ h red v s
        (by rw [hv, BindingIntervals.terminalAt_endpoint])
      have heq : bindingNext F G ι κ red ⟨.inl (.inl (i, s)), ha⟩ =
          ⟨.inr (.inl (G.intervals.intervalAt (κ.vertex v), s)), rfl⟩ := by
        apply Subtype.ext
        change next F G ι κ red (next F G ι κ red (.inl (.inl (i, s)))) = _
        simpa only [hi] using hn
      rw [heq]
      exact congrArg l (Prod.ext (by simpa only [bindingSegmentSide, hi] using
        (bindingClass_common F G ι κ v).symm) rfl)
    · have he := (F.corners red).edgeAfter_not_selected ι i s hv
      have hn : next F G ι κ red (next F G ι κ red (.inl (.inl (i, s)))) =
          .inl (.inl ((F.corners red).sideAfter ((F.corners red).edgeAfter (i, s)))) := by
        rw [next_binding_left, (F.corners red).next_edgeAfter, next_external_left F G ι κ red _ he,
          (F.corners red).next_sideAfter]
      have heq : bindingNext F G ι κ red ⟨.inl (.inl (i, s)), ha⟩ =
          ⟨.inl (.inl ((F.corners red).sideAfter ((F.corners red).edgeAfter (i, s)))), rfl⟩ :=
        Subtype.ext hn
      rw [heq]
      exact hl _ _ ((F.corners red).edgeBeforeEquiv.apply_symm_apply _).symm he
  · cases ha
  · by_cases hv : G.intervals.endpoint (j, red) ∈ Set.range κ.vertex
    · obtain ⟨v, hv⟩ := hv
      have hj : G.intervals.intervalAt (κ.vertex v) = j := by
        rw [hv, BindingIntervals.intervalAt_endpoint]
      have hn := next_next_common_right F G ι κ h red v s
        (by rw [terminalAt_common F G ι κ, hv, BindingIntervals.terminalAt_endpoint])
      have heq : bindingNext F G ι κ red ⟨.inr (.inl (j, s)), ha⟩ =
          ⟨.inl (.inl (F.intervals.intervalAt (ι.vertex v), s)), rfl⟩ := by
        apply Subtype.ext
        change next F G ι κ red (next F G ι κ red (.inr (.inl (j, s)))) = _
        simpa only [hj] using hn
      rw [heq]
      exact congrArg l (Prod.ext (by simpa only [bindingSegmentSide, hj] using
        (bindingClass_common F G ι κ v)) rfl)
    · have he := (G.corners red).edgeBefore_not_selected κ j s hv
      have hbefore : (G.corners red).next.symm (.inl (j, s)) =
          .inr ((G.corners red).edgeBefore (j, s)) := by
        rw [← (G.corners red).next_edgeBefore (j, s), Equiv.symm_apply_apply]
      have hafter : (G.corners red).next.symm (.inr ((G.corners red).edgeBefore (j, s))) =
          .inl ((G.corners red).sideBefore ((G.corners red).edgeBefore (j, s))) := by
        rw [← (G.corners red).next_sideBefore ((G.corners red).edgeBefore (j, s)),
          Equiv.symm_apply_apply]
      have hn : next F G ι κ red (next F G ι κ red (.inr (.inl (j, s)))) =
          .inr (.inl ((G.corners red).sideBefore ((G.corners red).edgeBefore (j, s)))) := by
        rw [next_binding_right, hbefore, next_external_right F G ι κ red _ he, hafter]
      have heq : bindingNext F G ι κ red ⟨.inr (.inl (j, s)), ha⟩ =
          ⟨.inr (.inl ((G.corners red).sideBefore ((G.corners red).edgeBefore (j, s)))), rfl⟩ :=
        Subtype.ext hn
      rw [heq]
      exact hr _ _ ((G.corners red).edgeAfterEquiv.apply_symm_apply _).symm he
  · cases ha

/-- Boundary cycles after contracting the original binding intervals:
newly closed ordered sides and actual external corner cycles
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
abbrev ContractedBoundaryCycle (red : Bool) :=
  (ClosedContinuedBinding F G ι κ × FacetSide red) ⊕ (externalCorners F G ι κ red).Circle

open Classical in
/-- A continued side lies on a closed binding circle or an external
corner cycle (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def continuedSideCycle (red : Bool) (x : ContinuedBinding F G ι κ × FacetSide red) :
    ContractedBoundaryCycle F G ι κ red :=
  if hc : externalEndpointCount F G ι κ x.1 = 0 then .inl (⟨x.1, hc⟩, x.2)
  else .inr ⟦Sum.inl (⟨x.1, (externalEndpointCount_eq_two_iff F G ι κ x.1).mpr hc⟩, x.2)⟧

/-- An open side retains its prescribed external corner cycle
(BHPW Figure 1, l.478–487, 597–627). -/
theorem continuedSideCycle_open (red : Bool) (c : OpenContinuedBinding F G ι κ)
    (s : FacetSide red) :
    continuedSideCycle F G ι κ red (c.val, s) = .inr ⟦Sum.inl (c, s)⟧ := by
  simp only [continuedSideCycle, c.property, Nat.reduceEqDiff, ↓reduceDIte]

/-- A closed side retains its closed binding and ordered side
(BHPW Figure 1, l.478–487, 728–740). -/
theorem continuedSideCycle_closed (red : Bool) (c : ClosedContinuedBinding F G ι κ)
    (s : FacetSide red) :
    continuedSideCycle F G ι κ red (c.val, s) = .inl (c, s) := by
  simp only [continuedSideCycle, c.property, ↓reduceDIte]

/-- The continued component and side at an original external endpoint
(BHPW Figure 1, l.478–487, 597–627). -/
def originalContinuedSide (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    ContinuedBinding F G ι κ × FacetSide red :=
  match x with
  | .inl s => (bindingClass F G ι κ (.inl s.val.1), s.val.2)
  | .inr s => (bindingClass F G ι κ (.inr s.val.1), s.val.2)

/-- Passing from an original external side to its open continued
binding preserves its component and order (BHPW Figure 1, l.478–487). -/
theorem externalSideAt_component (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    ((externalSideAt F G ι κ red terminal x).1.val,
      (externalSideAt F G ι κ red terminal x).2) =
        originalContinuedSide F G ι κ red terminal x := by
  cases x <;> simp only [externalSideAt, originalSideEndpoint, openBindingAt,
    externalBinding, Sum.elim_inl, Sum.elim_inr, BindingIntervals.intervalAt_endpoint,
    originalSideOrder, originalContinuedSide, bindingClass]

/-- Original external sides lie on their actual external corner cycles
(BHPW Figure 1, l.478–487, 597–627). -/
theorem continuedSideCycle_external (red terminal : Bool)
    (x : ExternalOriginalSide F G ι κ red terminal) :
    continuedSideCycle F G ι κ red (originalContinuedSide F G ι κ red terminal x) =
      .inr ⟦Sum.inl (externalSideAt F G ι κ red terminal x)⟧ := by
  rw [← externalSideAt_component]
  exact continuedSideCycle_open F G ι κ red _ _

/-- Contracting original binding intervals preserves every step of the
reduced sewn boundary, including steps along external regular edges
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
theorem continuedSideCycle_next (h : Compatible F G ι κ) (red : Bool)
    (a : BindingSegment F G red) :
    continuedSideCycle F G ι κ red
      (bindingSegmentSide F G ι κ red (bindingNext F G ι κ red a)) =
    continuedSideCycle F G ι κ red (bindingSegmentSide F G ι κ red a) := by
  apply bindingSide_label_next F G ι κ h red (continuedSideCycle F G ι κ red) ?_ ?_ a
  · intro a b hab he
    have ha : F.intervals.endpoint (a.1, true ^^ red) ∉ Set.range ι.vertex := by
      rw [← (F.corners red).edgeAtEquiv_vertex true a, ι.incident_mem_range_iff]
      exact he
    have hb : F.intervals.endpoint (b.1, false ^^ red) ∉ Set.range ι.vertex := by
      rw [← (F.corners red).edgeAtEquiv_vertex false b, ι.incident_mem_range_iff]
      change ((F.corners red).edgeBefore b).val ∉ Set.range ι.edge
      rw [← hab]
      exact he
    let x : ExternalOriginalSide F G ι κ red true := .inl ⟨a, ha⟩
    let y : ExternalOriginalSide F G ι κ red false := .inl ⟨b, hb⟩
    have hh : externalEdgeEquiv F G ι κ red true (externalSideAt F G ι κ red true x) =
        externalEdgeEquiv F G ι κ red false (externalSideAt F G ι κ red false y) := by
      rw [externalEdgeEquiv_sideAt, externalEdgeEquiv_sideAt]
      apply Subtype.ext
      change Sum.inl (⟨((F.corners red).edgeAfter a).val, _⟩ :
        {e : V.Edge // e ∉ Set.range ι.edge}) =
          Sum.inl ⟨((F.corners red).edgeBefore b).val, _⟩
      exact congrArg Sum.inl (Subtype.ext
        (congrArg (fun e : {e : V.Edge // V.redEdge e = red} => e.val) hab))
    have hx := continuedSideCycle_external F G ι κ red true x
    have hy := continuedSideCycle_external F G ι κ red false y
    exact hy.trans ((congrArg Sum.inr
      (externalCorners_circle_eq F G ι κ red _ _ hh)).symm.trans hx.symm)
  · intro a b hab he
    have ha : G.intervals.endpoint (a.1, false ^^ red) ∉ Set.range κ.vertex := by
      rw [← (G.corners red).edgeAtEquiv_vertex false a, κ.incident_mem_range_iff]
      exact he
    have hb : G.intervals.endpoint (b.1, true ^^ red) ∉ Set.range κ.vertex := by
      rw [← (G.corners red).edgeAtEquiv_vertex true b, κ.incident_mem_range_iff]
      change ((G.corners red).edgeAfter b).val ∉ Set.range κ.edge
      rw [← hab]
      exact he
    let x : ExternalOriginalSide F G ι κ red true := .inr ⟨a, ha⟩
    let y : ExternalOriginalSide F G ι κ red false := .inr ⟨b, hb⟩
    have hh : externalEdgeEquiv F G ι κ red true (externalSideAt F G ι κ red true x) =
        externalEdgeEquiv F G ι κ red false (externalSideAt F G ι κ red false y) := by
      rw [externalEdgeEquiv_sideAt, externalEdgeEquiv_sideAt]
      apply Subtype.ext
      change Sum.inr (⟨((G.corners red).edgeBefore a).val, _⟩ :
        {e : U.Edge // e ∉ Set.range κ.edge}) =
          Sum.inr ⟨((G.corners red).edgeAfter b).val, _⟩
      exact congrArg Sum.inr (Subtype.ext
        (congrArg (fun e : {e : U.Edge // U.redEdge e = red} => e.val) hab))
    have hx := continuedSideCycle_external F G ι κ red true x
    have hy := continuedSideCycle_external F G ι κ red false y
    exact hy.trans ((congrArg Sum.inr
      (externalCorners_circle_eq F G ι κ red _ _ hh)).symm.trans hx.symm)

/-- Contract the original interval subdivisions on every actual sewn
boundary circle (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def contractBindingCycle (h : Compatible F G ι κ) (red : Bool) :
    BoundaryCycles (bindingNext F G ι κ red) → ContractedBoundaryCycle F G ι κ red :=
  BoundaryCycles.lift (bindingNext F G ι κ red)
    (fun a => continuedSideCycle F G ι κ red (bindingSegmentSide F G ι κ red a))
    (continuedSideCycle_next F G ι κ h red)

/-- Contraction retains the circle assigned to each actual continued
ordered side (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
theorem contractBindingCycle_continued (h : Compatible F G ι κ) (red : Bool)
    (c : ContinuedBinding F G ι κ) (s : FacetSide red) :
    contractBindingCycle F G ι κ h red
      (bindingCycleEquiv F G ι κ red (continuedCycle F G ι κ h red s c)) =
        continuedSideCycle F G ι κ red (c, s) := by
  induction c using Quot.inductionOn with
  | h i =>
    change contractBindingCycle F G ι κ h red
      (bindingCycleEquiv F G ι κ red
        (continuedCycle F G ι κ h red s (bindingClass F G ι κ i))) = _
    rw [bindingCycleEquiv_original]
    change continuedSideCycle F G ι κ red
      (bindingSegmentSide F G ι κ red (originalBindingSegment F G red i s)) = _
    rw [bindingSegmentSide_original]
    rfl

/-- Insert an external edge as its original unsewn boundary segment
(BHPW l.458–487, 597–627). -/
def externalSegment (red : Bool)
    (e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red}) :
    F.intervals.Segment red ⊕ G.intervals.Segment red :=
  match e with
  | ⟨.inl e, he⟩ => .inl (.inr ⟨e.val, he⟩)
  | ⟨.inr e, he⟩ => .inr (.inr ⟨e.val, he⟩)

/-- The external segment is an actual unsewn regular edge
(BHPW l.458–487, 597–627). -/
theorem externalSegment_isExternal (red : Bool)
    (e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red}) :
    IsExternalRegular F G ι κ red (externalSegment F G ι κ red e) := by
  rcases e with ⟨e | e, he⟩ <;> exact e.property

/-- Both original corners of an unsewn edge have the sewn cycle of
the adjacent continued side, with the second boundary reflected
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalEdgeEquiv_segmentCycle (h : Compatible F G ι κ) (red terminal : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    segmentCycle F G ι κ red
      (externalSegment F G ι κ red (externalEdgeEquiv F G ι κ red terminal s)) =
        continuedCycle F G ι κ h red s.2 s.1.val := by
  obtain ⟨x, rfl⟩ := (externalSideAt_bijective F G ι κ red terminal).surjective s
  rw [externalEdgeEquiv_sideAt]
  rcases x with x | x <;> cases terminal
  all_goals simp only [externalSideAt, originalSideEndpoint, openBindingAt, externalBinding,
    Sum.elim_inl, Sum.elim_inr, BindingIntervals.intervalAt_endpoint, originalSideOrder]
  · change segmentCycle F G ι κ red
      (.inl (.inr ((F.corners red).edgeBefore x.val))) =
        continuedCycle F G ι κ h red x.val.2 (bindingClass F G ι κ (.inl x.val.1))
    have he : ((F.corners red).edgeBefore x.val).val ∉ Set.range ι.edge :=
      ((F.corners red).externalEdgeAtEquiv ι false x).property
    have hn := segmentCycle_next F G ι κ red
      (.inl (.inr ((F.corners red).edgeBefore x.val)))
    rw [next_external_left F G ι κ red _ he, (F.corners red).next_edgeBefore] at hn
    exact hn.symm
  · change segmentCycle F G ι κ red
      (.inl (.inr ((F.corners red).edgeAfter x.val))) =
        continuedCycle F G ι κ h red x.val.2 (bindingClass F G ι κ (.inl x.val.1))
    exact segmentCycle_edgeAfter_left F G ι κ h red _ _
  · change segmentCycle F G ι κ red
      (.inr (.inr ((G.corners red).edgeAfter x.val))) =
        continuedCycle F G ι κ h red x.val.2 (bindingClass F G ι κ (.inr x.val.1))
    have he : ((G.corners red).edgeAfter x.val).val ∉ Set.range κ.edge :=
      ((G.corners red).externalEdgeAtEquiv κ true x).property
    have hn := segmentCycle_next F G ι κ red
      (.inr (.inr ((G.corners red).edgeAfter x.val)))
    rw [next_external_right F G ι κ red _ he, ← (G.corners red).next_edgeAfter x.val,
      Equiv.symm_apply_apply] at hn
    rw [(G.corners red).next_edgeAfter] at hn
    exact hn.symm
  · change segmentCycle F G ι κ red
      (.inr (.inr ((G.corners red).edgeBefore x.val))) =
        continuedCycle F G ι κ h red x.val.2 (bindingClass F G ι κ (.inr x.val.1))
    exact segmentCycle_edgeBefore_right F G ι κ h red _ _

/-- The original sewn cycle attached to each external segment or side
(BHPW Figure 1, l.478–487, 597–627). -/
def externalCornerSegmentCycle (h : Compatible F G ι κ) (red : Bool) :
    (externalIntervals F G ι κ).Segment red → BoundaryCycles (next F G ι κ red) :=
  Sum.elim (fun s => continuedCycle F G ι κ h red s.2 s.1.val)
    (fun e => segmentCycle F G ι κ red (externalSegment F G ι κ red e))

/-- External corners follow the actual sewn boundary cycles
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCornerSegmentCycle_next (h : Compatible F G ι κ) (red : Bool)
    (a : (externalIntervals F G ι κ).Segment red) :
    externalCornerSegmentCycle F G ι κ h red ((externalCorners F G ι κ red).next a) =
      externalCornerSegmentCycle F G ι κ h red a := by
  cases a with
  | inl s => exact externalEdgeEquiv_segmentCycle F G ι κ h red true s
  | inr e =>
    have hh := externalEdgeEquiv_segmentCycle F G ι κ h red false
      ((externalEdgeEquiv F G ι κ red false).symm e)
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm

/-- Expand an actual external corner cycle to its sewn boundary cycle
(BHPW Figure 1, l.478–487, 597–627; F l.1213–1219). -/
def externalCornerToSewn (h : Compatible F G ι κ) (red : Bool) :
    (externalCorners F G ι κ red).Circle → BoundaryCycles (next F G ι κ red) :=
  BoundaryCycles.lift (externalCorners F G ι κ red).next
    (externalCornerSegmentCycle F G ι κ h red)
    (externalCornerSegmentCycle_next F G ι κ h red)

/-- The expansion preserves each ordered continued binding side
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCornerToSewn_side (h : Compatible F G ι κ) (red : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    externalCornerToSewn F G ι κ h red ⟦Sum.inl s⟧ =
      continuedCycle F G ι κ h red s.2 s.1.val := rfl

/-- Every external corner cycle contains an actual continued binding
side (BHPW Figure 1, l.478–487). -/
theorem externalCorner_side_surjective (red : Bool) :
    Function.Surjective (fun s : OpenContinuedBinding F G ι κ × FacetSide red =>
      (⟦Sum.inl s⟧ : (externalCorners F G ι κ red).Circle)) := by
  intro c
  induction c using Quotient.inductionOn with
  | h a =>
    cases a with
    | inl s => exact ⟨s, rfl⟩
    | inr e =>
      refine ⟨(externalEdgeEquiv F G ι κ red false).symm e, ?_⟩
      exact (externalCorners F G ι κ red).circle_next (.inr e)

/-- Expanding and contracting an external corner cycle returns that
same cycle, so contraction does not identify distinct external cycles
(BHPW Figure 1, l.478–487, 597–627). -/
theorem contractBindingCycle_externalCornerToSewn (h : Compatible F G ι κ) (red : Bool)
    (c : (externalCorners F G ι κ red).Circle) :
    contractBindingCycle F G ι κ h red
      (bindingCycleEquiv F G ι κ red (externalCornerToSewn F G ι κ h red c)) = .inr c := by
  obtain ⟨s, rfl⟩ := externalCorner_side_surjective F G ι κ red c
  rw [externalCornerToSewn_side, contractBindingCycle_continued, continuedSideCycle_open]
  rfl

/-- External corner cycles expand injectively to sewn cycles
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCornerToSewn_injective (h : Compatible F G ι κ) (red : Bool) :
    Function.Injective (externalCornerToSewn F G ι κ h red) := by
  intro c d hcd
  apply Sum.inr.inj
  rw [← contractBindingCycle_externalCornerToSewn F G ι κ h red c,
    ← contractBindingCycle_externalCornerToSewn F G ι κ h red d, hcd]

/-- The expansion meets an actual unselected regular edge
(BHPW Figure 1, l.478–487, 597–627). -/
theorem externalCornerToSewn_external (h : Compatible F G ι κ) (red : Bool)
    (c : (externalCorners F G ι κ red).Circle) :
    ∃ a, IsExternalRegular F G ι κ red a ∧
      segmentCycle F G ι κ red a = externalCornerToSewn F G ι κ h red c := by
  obtain ⟨s, rfl⟩ := externalCorner_side_surjective F G ι κ red c
  exact openBindingCycle_has_external F G ι κ h red s.1 s.2

/-- The corner-contraction comparison: actual external corner cycles
are exactly the sewn cycles containing an unselected regular edge.
No candidate output or additional cycle equivalence is assumed
(BHPW Figure 1, l.458–487, 597–627, 728–740; F l.1213–1219). -/
def externalCornerCycleEquiv (h : Compatible F G ι κ) (red : Bool) :
    (externalCorners F G ι κ red).Circle ≃ ExternalBoundaryCycle F G ι κ red :=
  Equiv.ofBijective
    (fun c => ⟨externalCornerToSewn F G ι κ h red c,
      externalCornerToSewn_external F G ι κ h red c⟩)
    ⟨fun _ _ hcd => externalCornerToSewn_injective F G ι κ h red
        (congrArg Subtype.val hcd), by
      intro c
      obtain ⟨s, hs⟩ := (openBindingCycle_iff_external F G ι κ h red c.val).mpr c.property
      exact ⟨⟦Sum.inl s⟧, Subtype.ext hs⟩⟩

end ExoticS4.Gl2.Blanchet.PartialComposition
