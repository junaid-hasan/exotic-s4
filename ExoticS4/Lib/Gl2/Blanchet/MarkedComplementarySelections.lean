module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCoarsening
public import ExoticS4.Lib.Gl2.Blanchet.MarkedCoarsenedSelections

/-!
# Common complete interval selections for complementary sewing

Both actual coarsened prefoam boundaries are indexed by the entire
original complementary interval family. An original exterior-edge
interval may lie on a closing circle, or conversely. The construction
includes both cases and proves separation across every original
component family (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Select every complementary interval once in the actual coarsened
reflected exterior boundary (BHPW l.616–627, 774). -/
def complementaryExteriorSelection : D.ComplementaryInterval red ↪
    RegularPiece G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red) :=
  (D.complementaryReverseIntervalEquiv red).toEmbedding.trans
    (coarsenedIntervalSelection G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
      (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red))

/-- Select the same complete family in the actual arbitrary closing
prefoam, including intervals on original closing circles
(BHPW l.430–432, 616–627, 774). -/
def complementaryClosingSelection : D.ComplementaryInterval red ↪
    RegularPiece H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red) :=
  (D.complementaryTestIntervalEquiv h H red).toEmbedding.trans
    (coarsenedIntervalSelection H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
      (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red))

/-- All actual exterior selections have disjoint closed endpoints;
separation across different edges and circles is derived
(BHPW l.616–627, 774). -/
theorem complementaryExteriorSelection_separated (a b : D.ComplementaryInterval red) :
    next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorSelection red a).val ≠
      (D.complementaryExteriorSelection red b).val :=
  coarsenedIntervalSelection_separated G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) _ _

/-- All actual closing selections have disjoint closed endpoints,
including across original component families (BHPW l.616–627, 774). -/
theorem complementaryClosingSelection_separated (a b : D.ComplementaryInterval red) :
    next H red (D.complementaryClosingCircle h H red) (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingSelection h H red a).val ≠
      (D.complementaryClosingSelection h H red b).val :=
  coarsenedIntervalSelection_separated H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) _ _

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
