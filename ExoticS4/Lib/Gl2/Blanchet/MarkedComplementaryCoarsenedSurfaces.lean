module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementarySelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedAttachments

/-!
# Coarsened actual surfaces and complementary cut-surface attachments

All selected interval and whole-circle attachments agree with the
contracted complementary presentations. Original ordered circular-binding
sides and all original genera are preserved. The identification of the
full boundary permutations and common trivalent flags is separate
(BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Finite whole complementary circles (BHPW l.430–432, 616–627). -/
local instance coarsenedSurfaceCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance coarsenedSurfaceSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite exterior corner segments (BHPW l.616–627). -/
local instance coarsenedSurfaceExteriorFintype : Fintype (G.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite arbitrary closing corner segments (BHPW l.616–627). -/
local instance coarsenedSurfaceClosingFintype : Fintype (H.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Actual reflected exterior boundary indexing (BHPW l.478–487, 621–627). -/
local instance coarsenedSurfaceReverseBoundaryFintype :
    Fintype ((G.reverse.corners red).Boundary G.reverse.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite G.reverse.BindingCircle
/-- Actual closing prefoam boundary indexing (BHPW l.478–487, 616–627). -/
local instance coarsenedSurfaceClosingBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- The actual reflected exterior surface after all interval
contractions, retaining every original facet and genus
(BHPW l.616–627, 728–740). -/
def complementaryExteriorCoarsenedSurface :=
  surface G.reverse red (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCoarsenedMarks red)

/-- The actual arbitrary closing surface after all interval
contractions (BHPW l.616–627, 728–740). -/
def complementaryClosingCoarsenedSurface :=
  surface H red (D.complementaryClosingCircle h H red)
    (D.complementaryClosingCoarsenedMarks h H red)

/-- Every coarsened exterior interval has the facet attachment of its
original complementary interval, despite reflection exchanging its two
ends (BHPW l.478–487, 616–627, 728–740, 774). -/
theorem complementaryExteriorSelection_original_facet (a : D.ComplementaryInterval red) :
    (D.complementaryExteriorCoarsenedSurface red).boundary
        (.inr (.inr ⟦(D.complementaryExteriorSelection red a).val⟧)) =
      (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
        (.inr (.inr ⟦a.val.val⟧)) := by
  have hp := congrArg (fun c =>
    (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary (.inr (.inr c)))
    (Quotient.sound (path_sameCycle (D.complementaryInputNext red) (D.ComplementaryRegular red)
      (endpoints_path _ _ a)))
  exact (coarsenedIntervalSelection_facet G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) (D.complementaryReverseIntervalEquiv red a)).trans
    ((reverseSegment_facet G red (D.sewing red).circleRight (D.sewing red).marksRight
      (endpoints _ _ a).val.val).trans hp.symm)

/-- The actual coarsened exterior and the contracted presentation
agree on every selected interval attachment (BHPW l.616–627, 728–740, 774). -/
theorem complementaryExteriorSelection_facet (a : D.ComplementaryInterval red) :
    (D.complementaryExteriorCoarsenedSurface red).boundary
        (.inr (.inr ⟦(D.complementaryExteriorSelection red a).val⟧)) =
      (D.complementaryLeftSurface red).boundary
        (.inr (.inr ⟦D.complementaryLeftSelection red a⟧)) :=
  (D.complementaryExteriorSelection_original_facet red a).trans
    (D.complementaryLeftSurface_interval red a).symm

/-- The actual coarsened arbitrary closing surface and the contracted
presentation agree on every selected interval attachment
(BHPW l.616–627, 728–740, 774). -/
theorem complementaryClosingSelection_facet (a : D.ComplementaryInterval red) :
    (D.complementaryClosingCoarsenedSurface h H red).boundary
        (.inr (.inr ⟦(D.complementaryClosingSelection h H red a).val⟧)) =
      (D.complementaryRightSurface h H red).boundary
        (.inr (.inr ⟦D.complementaryRightSelection h H red a⟧)) :=
  (coarsenedIntervalSelection_facet H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) _).trans
    (D.complementaryRightSurface_interval h H red a).symm

/-- Coarsening retains every selected exterior whole-circle attachment
in the contracted cut surface (BHPW l.430–432, 616–627, 728–740). -/
theorem complementaryExteriorCoarsenedSurface_circle (c : D.ComplementaryCircle red) :
    (D.complementaryExteriorCoarsenedSurface red).boundary (.inr (.inl c)) =
      (D.complementaryLeftSurface red).boundary (.inr (.inl c)) :=
  (D.complementaryExteriorCircle_facet red c).symm

/-- Coarsening retains every selected closing whole-circle attachment
in the contracted cut surface (BHPW l.430–432, 616–627, 728–740). -/
theorem complementaryClosingCoarsenedSurface_circle (c : D.ComplementaryCircle red) :
    (D.complementaryClosingCoarsenedSurface h H red).boundary (.inr (.inl c)) =
      (D.complementaryRightSurface h H red).boundary (.inr (.inl c)) :=
  (D.complementaryClosingCircle_facet h H red c).symm

/-- All original exterior genera survive every interval contraction
(BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryExteriorCoarsenedSurface_genus (K : (G.surface red).Component) :
    (D.complementaryExteriorCoarsenedSurface red).genus K = (G.surface red).genus K := rfl

/-- All original closing genera survive every interval contraction
(BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryClosingCoarsenedSurface_genus (K : (H.surface red).Component) :
    (D.complementaryClosingCoarsenedSurface h H red).genus K = (H.surface red).genus K := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
