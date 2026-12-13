module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedUntouchedAttachments
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRestrictedSelections

/-!
# Whole-circle selections on the actual open composite

Untouched original circles are actual output circles, with their original
facet attachments. Selecting any subfamily restricts the constructed
output marking on all remaining regular components
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The untouched original circles occur as actual circles of the
continued output web (BHPW (2.19), l.616–620). -/
def outputUntouchedCircles (red : Bool) :
    (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle ↪
      D.outputWeb.CircleOf red :=
  (D.sewing red).untouchedCircles.trans (D.outputCircleEquiv red).symm.toEmbedding

/-- Select a specified subfamily of untouched original circles for the
next sewing, in the actual output web (BHPW (2.19), l.616–620). -/
def outputCircleSelection (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle) :
    T ↪ D.outputWeb.CircleOf red := κ.trans (D.outputUntouchedCircles red)

/-- The empty whole-circle selection used in the original constructed
output marking is contained in every next selection (BHPW l.616–620). -/
theorem subdivisionCircle_subset (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle) :
    Set.range (D.subdivisionCircle red) ⊆ Set.range (D.outputCircleSelection red κ) := by
  rintro _ ⟨e, _⟩
  exact Empty.elim e

/-- Restrict the actual output marking after removing precisely the
specified untouched whole circles (BHPW (2.19), l.616–620). -/
def outputCircleMarks (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle) :
    Regular red (D.outputCircleSelection red κ) → ℕ :=
  restrictedMarks red (D.subdivisionCircle red) (D.outputCircleSelection red κ)
    (D.subdivisionCircle_subset red κ) (D.subdivisionMarks red)

/-- Output ordered sides are finite (BHPW Figure 1, l.478–487). -/
local instance outputCircleSideFintype (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Output original corner segments are finite (BHPW l.616–620). -/
local instance outputCircleCornerFintype (h : D.Compatible) (red : Bool) :
    Fintype ((D.webPrefoam h).intervals.Segment red) := Fintype.ofFinite _

/-- Actual continued circular bindings are finite (BHPW l.478–487). -/
local instance outputCircleBindingFintype : Fintype D.CompositeBindingCircle := Fintype.ofFinite _
/-- Use the continued boundary indexing (BHPW l.616–620). -/
local instance outputCircleContinuedBoundaryFintype (red : Bool) :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite D.CompositeBindingCircle

/-- Use the actual output prefoam boundary indexing (BHPW l.616–620). -/
local instance outputCircleBoundaryFintype (h : D.Compatible) (red : Bool) :
    Fintype (((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle) :=
  ((D.webPrefoam h).corners red).instFintypeBoundaryOfFinite (D.webPrefoam h).BindingCircle

/-- The actual cut-facet attachment of every transported whole circle
is the original attachment in the sewn facet quotient
(BHPW l.616–620, 728–740). -/
theorem outputCircleSelection_facet (h : D.Compatible) (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle) (t : T) :
    ((D.webPrefoam h).surface red).boundary (.inr (.inl (D.outputCircleSelection red κ t))) =
      (D.sewing red).untouchedFacet (κ t) := by
  change (D.outputSurface red h).boundary (.inr (.inl (D.outputCircleSelection red κ t))) = _
  refine (D.outputSurface_regularCircle h red _).trans ?_
  exact ((congrArg (D.sewing red).regularCircleFacet
    ((D.outputCircleEquiv red).apply_symm_apply _)).trans
      ((D.sewing red).untouchedCircles_facet (κ t)))

/-- Each output piece on a regular circle has an actual retained
closed regular representative on that circle (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_on_circle (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red))
    (c : UnselectedCircle red (D.subdivisionCircle red))
    (hx : (regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
      (D.subdivisionMarks red) x).1 = .inr c) :
    ∃ u : (RegularContinuation.suppressionNext
        (D.sewing red).remainingNext (D.sewing red).IsRegular).traceLoop,
      D.retainedSubdivision h red x = u.val ∧
        (⟦u⟧ : (D.sewing red).RegularCircle) = D.outputCircleEquiv red c.val := by
  rcases x with ⟨⟨((s | e) | d), j⟩, hr⟩
  · exact False.elim hr
  · cases hx
  · have hd : d = c := Sum.inr.inj hx
    subst d
    refine ⟨BoundaryCycles.piece _ (D.outputCircleEquiv red c.val)
      (RegularContinuation.circlePosition _ _ _ j), rfl, ?_⟩
    exact BoundaryCycles.piece_class _ _ _

/-- A retained interval avoids the next whole-circle selection when
it lies on none of that selection's actual original circle pieces
(BHPW (2.19), l.616–620). -/
def AvoidsUntouched (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (x : RegularContinuation.Piece (D.sewing red).IsRegular) : Prop :=
  ∀ t a, (D.sewing red).untouchedCycleEquiv ⟦a⟧ = κ t →
    (D.sewing red).untouchedPiece a ≠ x

/-- Original disjointness from untouched whole-circle pieces implies
actual output disjointness from the transported circle selection
(BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_avoids (h : D.Compatible) (red : Bool) {T : Type}
    (κ : T ↪ (D.sewing red).UntouchedLeftCircle ⊕ (D.sewing red).UntouchedRightCircle)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red))
    (hx : D.AvoidsUntouched red κ (D.retainedSubdivision h red x)) :
    AvoidsCircles (D.webPrefoam h) red (D.subdivisionCircle red)
      (D.outputCircleSelection red κ) (D.subdivisionMarks red) x := by
  intro c hc
  rintro ⟨t, ht⟩
  obtain ⟨u, hu, hc'⟩ := D.retainedSubdivision_on_circle h red x c hc
  have hclass : (⟦u⟧ : (D.sewing red).RegularCircle) =
      (D.sewing red).untouchedCircles (κ t) := by
    rw [hc', ← ht]
    exact (D.outputCircleEquiv red).apply_symm_apply _
  obtain ⟨a, ha, he⟩ := RegularContinuation.embeddedCircles_piece
    (D.sewing red).untouchedNext (D.sewing red).remainingNext (D.sewing red).IsRegular
    (D.sewing red).untouchedPiece (D.sewing red).untouchedPiece_next
    ((D.sewing red).untouchedCycleEquiv.symm (κ t)) u hclass
  exact hx t a ((congrArg (D.sewing red).untouchedCycleEquiv ha).trans
    ((D.sewing red).untouchedCycleEquiv.apply_symm_apply _))
      ((congrArg Subtype.val he).trans hu.symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
