module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCircles
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleReplacement

/-!
# Actual complementary boundary markings with the whole circles selected

Select the constructed whole complementary circles on the actual
reflected exterior and actual closing prefoam. Restore the first sewing's
whole circles as unselected regular components, preserving their actual
facet attachments. These markings still retain the original internal
marks; contraction of the maximal complementary intervals is separate
(BHPW l.430–432, 597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Existing markings on the actual exterior after selecting precisely
the whole complementary circles; the first sewing's whole circles
return without marks (BHPW l.430–432, 616–627, 774). -/
def complementaryExteriorMarks : Regular red (D.complementaryExteriorCircle red) → ℕ :=
  replacementMarks red (D.sewing red).circleRight (D.complementaryExteriorCircle red)
    (D.sewing red).marksRight

/-- The actual closing-test marking after selecting its whole
complementary circles (BHPW l.430–432, 616–627, 774). -/
def complementaryClosingMarks : Regular red (D.complementaryClosingCircle h H red) → ℕ :=
  replacementMarks red (D.subdivisionCircle red) (D.complementaryClosingCircle h H red)
    (D.subdivisionMarks red)

/-- The first sewing's whole circles are actual unselected regular
pieces of the reflected exterior's new marking (BHPW l.430–432, 621–627, 774). -/
def complementaryRestoredCirclePiece : (D.sewing red).Circle ↪
    RegularPiece G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorMarks red) :=
  replacedCirclePiece G.reverse red (D.sewing red).circleRight
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_disjoint red)
    (D.sewing red).marksRight

/-- The restored original whole circles are closed components of the
actual marking (BHPW l.430–432, 621–627, 774). -/
theorem complementaryRestoredCirclePiece_next (c : (D.sewing red).Circle) :
    next G.reverse red (D.complementaryExteriorCircle red) (D.complementaryExteriorMarks red)
        (D.complementaryRestoredCirclePiece red c).val =
      (D.complementaryRestoredCirclePiece red c).val :=
  replacedCirclePiece_next G.reverse red (D.sewing red).circleRight
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_disjoint red)
    (D.sewing red).marksRight c

/-- Restored whole circles contribute no trivalent flags or selected
regular ports (BHPW l.430–432, 621–627, 774). -/
@[simp] theorem complementaryRestoredCirclePiece_endpoint (c : (D.sewing red).Circle) (b : Bool) :
    endpoint G.reverse red (D.complementaryExteriorCircle red) (D.complementaryExteriorMarks red)
      (D.complementaryRestoredCirclePiece red c) b = none :=
  replacedCirclePiece_endpoint G.reverse red (D.sewing red).circleRight
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_disjoint red)
    (D.sewing red).marksRight c b

/-- Finite complementary whole circles (BHPW l.430–432, 616–627). -/
local instance complementaryBoundaryCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance complementaryBoundarySideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite exterior corner segments (BHPW l.616–627). -/
local instance complementaryBoundaryExteriorFintype :
    Fintype (G.intervals.Segment red) := Fintype.ofFinite _
/-- Finite actual closing-test corner segments (BHPW l.616–627). -/
local instance complementaryBoundaryTestFintype :
    Fintype (H.intervals.Segment red) := Fintype.ofFinite _

/-- The actual reflected exterior surface at the new whole-circle
selection. All original facets and genera are retained
(BHPW l.616–627, 728–740). -/
def complementaryExteriorMarkedSurface :=
  surface G.reverse red (D.complementaryExteriorCircle red) (D.complementaryExteriorMarks red)

/-- The actual closing-test surface at its constructed whole-circle
selection (BHPW l.616–627, 728–740). -/
def complementaryClosingMarkedSurface :=
  surface H red (D.complementaryClosingCircle h H red) (D.complementaryClosingMarks h H red)

/-- Use the actual reflected prefoam boundary indexing
(BHPW l.478–487, 621–627). -/
local instance complementaryBoundaryReverseFintype :
    Fintype ((G.reverse.corners red).Boundary G.reverse.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite G.reverse.BindingCircle
/-- Use the actual closing prefoam boundary indexing
(BHPW l.478–487, 616–627). -/
local instance complementaryBoundaryClosingFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- Every exterior facet genus is retained in the actual new marking
(BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryExteriorMarkedSurface_genus (K : (G.surface red).Component) :
    (D.complementaryExteriorMarkedSurface red).genus K = (G.surface red).genus K := rfl

/-- Every actual closing-test facet genus is retained in the new
marking (BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryClosingMarkedSurface_genus (K : (H.surface red).Component) :
    (D.complementaryClosingMarkedSurface h H red).genus K = (H.surface red).genus K := rfl

/-- Restoring the first sewing's whole circles retains their actual
original attachments in the reflected exterior (BHPW l.478–487, 621–627, 728–740). -/
theorem complementaryRestoredCirclePiece_facet (c : (D.sewing red).Circle) :
    (D.complementaryExteriorMarkedSurface red).boundary
        (.inr (.inr ⟦(D.complementaryRestoredCirclePiece red c).val⟧)) =
      (G.reverse.surface red).boundary (.inr (.inl ((D.sewing red).circleRight c))) :=
  replacedCirclePiece_facet G.reverse red (D.sewing red).circleRight
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_disjoint red)
    (D.sewing red).marksRight c

/-- Whole-circle attachments agree between the already constructed
contracted cut surface and the actual new exterior marking
(BHPW l.478–487, 621–627, 728–740). -/
theorem complementaryExteriorMarkedSurface_circle (c : D.ComplementaryCircle red) :
    (D.complementaryExteriorMarkedSurface red).boundary (.inr (.inl c)) =
      (D.complementaryLeftSurface red).boundary (.inr (.inl c)) :=
  (D.complementaryExteriorCircle_facet red c).symm

/-- Whole-circle attachments agree with the actual closing-test
marking (BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryClosingMarkedSurface_circle (c : D.ComplementaryCircle red) :
    (D.complementaryClosingMarkedSurface h H red).boundary (.inr (.inl c)) =
      (D.complementaryRightSurface h H red).boundary (.inr (.inl c)) :=
  (D.complementaryClosingCircle_facet h H red c).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
