module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryBoundary
public import ExoticS4.Lib.Gl2.Blanchet.MarkedEdgeIntervalContraction

/-!
# Actual coarsened complementary selections on original web edges

Construct the complementary edge interval selections in the actual
reflected exterior and actual closing prefoam. Maximality proves the
required disjointness, and suppression constructs the actual markings.
The partially selected original circles still require coherent cuts and
their analogous interval construction (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Contract maximal complementary intervals on each actual reflected
exterior edge. Whole circles use the constructed new whole-circle
selection, with the first sewing's circles restored (BHPW l.616–627, 774). -/
def complementaryExteriorEdgeMarks : Regular red (D.complementaryExteriorCircle red) → ℕ
  | .inl e => edgeContractedMarks G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) e
  | .inr c => D.complementaryExteriorMarks red (.inr c)

/-- Contract maximal complementary intervals on each actual closing
edge, retaining the independently constructed closing prefoam and its
whole-circle selection (BHPW l.616–627, 774). -/
def complementaryClosingEdgeMarks : Regular red (D.complementaryClosingCircle h H red) → ℕ
  | .inl e => edgeContractedMarks H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red) e
  | .inr c => D.complementaryClosingMarks h H red (.inr c)

/-- The actual maximal exterior complementary intervals lying on the
specified original edge (BHPW l.616–627, 774). -/
abbrev ComplementaryExteriorEdgeInterval (e : {e : V.Edge // V.redEdge e = red}) :=
  EdgeInterval G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) e

/-- Select every maximal complementary interval on the given original
exterior edge as an actual single marked piece (BHPW l.616–627, 774). -/
def complementaryExteriorEdgeSelection (e : {e : V.Edge // V.redEdge e = red}) :
    D.ComplementaryExteriorEdgeInterval red e ↪
      RegularPiece G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorEdgeMarks red) :=
  edgeMarkedSelectionOn G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red) e
    G.reverse (D.complementaryExteriorCircle red) (D.complementaryExteriorEdgeMarks red) rfl

/-- Exterior selections are separated for their actual new marked
boundary successor; separation is derived from maximality
(BHPW l.616–627, 774). -/
theorem complementaryExteriorEdgeSelection_separated
    (e : {e : V.Edge // V.redEdge e = red}) (a b : D.ComplementaryExteriorEdgeInterval red e) :
    next G.reverse red (D.complementaryExteriorCircle red) (D.complementaryExteriorEdgeMarks red)
        (D.complementaryExteriorEdgeSelection red e a).val ≠
      (D.complementaryExteriorEdgeSelection red e b).val :=
  edgeMarkedSelectionOn_separated G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) e G.reverse (D.complementaryExteriorCircle red)
    (D.complementaryExteriorEdgeMarks red) rfl a b

/-- The actual maximal closing-test complementary intervals lying on
the specified original output edge (BHPW l.616–627, 774). -/
abbrev ComplementaryClosingEdgeInterval
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :=
  EdgeInterval H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) e

/-- Select the maximal complementary intervals on each actual closing
edge as actual single marked pieces (BHPW l.616–627, 774). -/
def complementaryClosingEdgeSelection
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :
    D.ComplementaryClosingEdgeInterval h H red e ↪
      RegularPiece H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingEdgeMarks h H red) :=
  edgeMarkedSelectionOn H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red) e
    H (D.complementaryClosingCircle h H red) (D.complementaryClosingEdgeMarks h H red) rfl

/-- The actual coarsened closing-edge selection is separated, with no
condition on the closing prefoam's binding matching or genera
(BHPW l.616–627, 774). -/
theorem complementaryClosingEdgeSelection_separated
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red})
    (a b : D.ComplementaryClosingEdgeInterval h H red e) :
    next H red (D.complementaryClosingCircle h H red) (D.complementaryClosingEdgeMarks h H red)
        (D.complementaryClosingEdgeSelection h H red e a).val ≠
      (D.complementaryClosingEdgeSelection h H red e b).val :=
  edgeMarkedSelectionOn_separated H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red) e
    H (D.complementaryClosingCircle h H red) (D.complementaryClosingEdgeMarks h H red) rfl a b

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
