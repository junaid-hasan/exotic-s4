module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryExpansion

/-!
# Actual output incidences in the original boundary expansion

The expanded alternating components are the actual output corners and
regular circles, together with the actual newly closed ordered binding
sides. Every expanded original occurrence retains its sewn facet
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Reindex the expanded components by the actual output corner
segments, actual regular circles and newly closed ordered binding sides
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def expansionOutputBase : D.ExpansionBase red ≃
    D.outputIntervals.Segment red ⊕
      (D.outputWeb.CircleOf red ⊕ (D.ClosedContinuedBinding × FacetSide red)) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (D.outputEdgeEquiv red).symm)
    (Equiv.sumCongr (D.outputCircleEquiv red).symm (Equiv.refl _))

/-- The expanded component permutation is exactly the actual output
corner permutation, with its regular circles and newly closed binding
sides kept separately (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem expansionOutputBase_next (a : D.ExpansionBase red) :
    D.expansionOutputBase red (D.expansionBaseNext red a) =
      (Equiv.sumCongr (D.outputCorners red).next (Equiv.refl _))
        (D.expansionOutputBase red a) := by
  rcases a with (s | a) | (c | s)
  all_goals simp [expansionOutputBase, expansionBaseNext, AlternatingBoundary.next,
    outputCorners, outputEdgeAfterEquiv, outputEdgeBeforeEquiv]

/-- The sewn facet of each actual expanded output component
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def expansionFacet (h : D.Compatible) : D.ExpansionBase red → (D.sewing red).Facet
  | .inl (.inl s) => D.continuedAttachment h red s.2 s.1.val
  | .inl (.inr a) => (D.sewing red).remainingFacet a.val.val
  | .inr (.inl c) => (D.sewing red).regularCircleFacet c
  | .inr (.inr s) => D.continuedAttachment h red s.2 s.1.val

/-- Every original remaining occurrence, including every interior
binding-side occurrence, retains the sewn facet of its actual output
component (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem boundaryExpansion_facet (h : D.Compatible)
    (x : RegularSubdivision.Segment (D.expansionCount red h)) :
    (D.sewing red).remainingFacet (D.boundaryExpansion red h x) =
      D.expansionFacet red h x.1 := by
  rcases x with ⟨(s | a) | (c | s), i⟩
  · exact D.bindingSubdivision_interval_facet red h s
      (finCongr (Nat.sub_add_cancel (D.bindingIntervalLength_pos red s)) i)
  · exact RegularContinuation.subdivision_interval_preserves _ _
      (D.sewing red).remainingFacet (D.sewing red).remainingFacet_next a i
  · exact RegularContinuation.subdivision_circle_preserves _ _
      (D.sewing red).remainingFacet (D.sewing red).remainingFacet_next c i
  · exact D.bindingSubdivision_circle_facet red h s
      (finCongr (Nat.sub_add_cancel (D.bindingCircleLength_pos red h s)) i)

/-- The actual output cut-boundary circle of each expanded component.
Old circular bindings are separate and unaffected by this expansion
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def expansionOutputBoundary : D.ExpansionBase red →
    (D.outputCorners red).Boundary D.CompositeBindingCircle
  | .inl (.inl s) => .inr (.inr ⟦.inl s⟧)
  | .inl (.inr a) => .inr (.inr ⟦.inr ((D.outputEdgeEquiv red).symm a)⟧)
  | .inr (.inl c) => .inr (.inl ((D.outputCircleEquiv red).symm c))
  | .inr (.inr s) => .inl (.inr (.inr s.1), s.2)

/-- Use the actual output cut-boundary indexing (BHPW l.478–487, 728–740). -/
local instance expansionOutputBoundaryFintype :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite D.CompositeBindingCircle

/-- Every expanded component has the actual cut-facet attachment of
its output corner circle, regular circle or closed ordered binding
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem expansionOutputBoundary_facet (h : D.Compatible) (a : D.ExpansionBase red) :
    (D.outputSurface red h).boundary (D.expansionOutputBoundary red a) =
      D.expansionFacet red h a := by
  rcases a with (s | a) | (c | s)
  · exact D.outputSurface_cornerSide h red s.1 s.2
  · simpa only [Equiv.apply_symm_apply, expansionOutputBoundary, expansionFacet] using
      D.outputSurface_cornerEdge h red ((D.outputEdgeEquiv red).symm a)
  · simpa only [Equiv.apply_symm_apply, expansionOutputBoundary, expansionFacet] using
      D.outputSurface_regularCircle h red ((D.outputCircleEquiv red).symm c)
  · exact D.outputSurface_bindingClosed h red s.1 s.2

/-- Every original remaining occurrence, including an interior binding
piece or a piece on a newly closed binding, has exactly the attachment
of the constructed actual output boundary circle on which it lies
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem boundaryExpansion_outputFacet (h : D.Compatible)
    (x : RegularSubdivision.Segment (D.expansionCount red h)) :
    (D.sewing red).remainingFacet (D.boundaryExpansion red h x) =
      (D.outputSurface red h).boundary (D.expansionOutputBoundary red x.1) :=
  (D.boundaryExpansion_facet red h x).trans (D.expansionOutputBoundary_facet red h x.1).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
