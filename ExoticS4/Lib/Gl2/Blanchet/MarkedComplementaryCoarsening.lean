module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryWholeCircleSupport

/-!
# Actual coarsened complementary markings

Contract intervals on both original edges and partially selected circles
of the reflected exterior and arbitrary closing prefoam. The original
whole-circle selections are restored with one unselected piece
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Actual exterior marks after coarsening every original component
(BHPW l.616–627, 774). -/
def complementaryExteriorCoarsenedMarks :=
  coarsenedMarks G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red)

/-- Actual closing marks after coarsening every original component,
for arbitrary closing bindings and genera (BHPW l.616–627, 774). -/
def complementaryClosingCoarsenedMarks :=
  coarsenedMarks H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)

/-- Select actual maximal intervals on any partially selected exterior
circle in its actual coarsened marking (BHPW l.616–627, 774). -/
def complementaryExteriorCoarsenedCircleSelection
    (c : UnselectedCircle red (D.sewing red).circleRight)
    (hc : c ∉ Set.range (regularCircleEmbedding G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red))) :=
  coarsenedCircleSelection G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red) c hc

/-- Select actual maximal intervals on any partially selected closing
circle in its actual coarsened marking (BHPW l.616–627, 774). -/
def complementaryClosingCoarsenedCircleSelection
    (c : UnselectedCircle red (D.subdivisionCircle red))
    (hc : c ∉ Set.range (regularCircleEmbedding H red (D.subdivisionCircle red)
      (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
      (D.complementaryTest_regular h H red))) :=
  coarsenedCircleSelection H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) c hc

/-- The actual exterior circle selections are separated, including
cyclic wraparound; all cut conditions have been proved
(BHPW l.616–627, 774). -/
theorem complementaryExteriorCoarsenedCircleSelection_separated
    (c : UnselectedCircle red (D.sewing red).circleRight)
    (hc : c ∉ Set.range (regularCircleEmbedding G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red)))
    (a b : CircleInterval G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.ComplementaryReverseRegular red) c) :
    next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorCoarsenedCircleSelection red c hc a).val ≠
      (D.complementaryExteriorCoarsenedCircleSelection red c hc b).val :=
  coarsenedCircleSelection_separated G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) c hc a b

/-- The actual closing circle selections are separated, for every
actual closing prefoam (BHPW l.616–627, 774). -/
theorem complementaryClosingCoarsenedCircleSelection_separated
    (c : UnselectedCircle red (D.subdivisionCircle red))
    (hc : c ∉ Set.range (regularCircleEmbedding H red (D.subdivisionCircle red)
      (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
      (D.complementaryTest_regular h H red)))
    (a b : CircleInterval H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) c) :
    next H red (D.complementaryClosingCircle h H red) (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingCoarsenedCircleSelection h H red c hc a).val ≠
      (D.complementaryClosingCoarsenedCircleSelection h H red c hc b).val :=
  coarsenedCircleSelection_separated H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) c hc a b

/-- The first sewing's exterior whole circles remain actual single
unselected pieces after all interval contractions (BHPW l.430–432, 616–627, 774). -/
def complementaryExteriorCoarsenedRestoredPiece :=
  coarsenedRestoredPiece G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red)

/-- Each restored circle stays a whole closed component for the actual
coarsened successor (BHPW l.430–432, 616–627, 774). -/
theorem complementaryExteriorCoarsenedRestoredPiece_next (c : (D.sewing red).Circle) :
    next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorCoarsenedRestoredPiece red c).val =
      (D.complementaryExteriorCoarsenedRestoredPiece red c).val :=
  coarsenedRestoredPiece_next G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red) c

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
