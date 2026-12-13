module

public import ExoticS4.Lib.Gl2.Blanchet.CompletedMarkedBoundary
public import ExoticS4.Lib.Gl2.Blanchet.RegularFixedCircles
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularContinuation

/-!
# Complete recovery of complementary regular components

Compare the actual second sewing with an actual completed marking of
the original input boundary. All regular adjacencies and restored whole
circles are retained. This gives the complete original vertex-free
circle family (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The complete actual original marking and the second complementary
sewing have exactly the same regular pieces, including all old whole
circles (BHPW l.430–432, 616–627, 774). -/
def complementaryCompletedPieceEquiv :
    RegularPiece F red (completedCircle (W := W) red)
        (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft) ≃
      Piece (D.complementaryMarkedSewing h H red).IsRegular :=
  (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm.trans
    (D.complementaryInputPieceEquiv h H red)

/-- Completing the original boundary does not change the recovered
actual occurrence of any original piece or whole circle
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryCompletedPieceEquiv_apply
    (x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft ⊕
      (D.sewing red).Circle) :
    D.complementaryCompletedPieceEquiv h H red
        (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft x) =
      D.complementaryInputPieceEquiv h H red x :=
  congrArg (D.complementaryInputPieceEquiv h H red)
    ((completedPieceEquiv F red (D.sewing red).circleLeft
      (D.sewing red).marksLeft).symm_apply_apply x)

/-- All adjacencies of the actual completed original boundary agree
with the actual second sewing, including each restored whole circle
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryCompletedPiece_adjacency
    (x y : RegularPiece F red (completedCircle (W := W) red)
      (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft)) :
    next F red (completedCircle (W := W) red)
        (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft) x.val = y.val ↔
      (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryCompletedPieceEquiv h H red x).val =
      (D.complementaryCompletedPieceEquiv h H red y).val := by
  obtain ⟨x, rfl⟩ :=
    (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft).surjective x
  obtain ⟨y, rfl⟩ :=
    (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft).surjective y
  rw [D.complementaryCompletedPieceEquiv_apply, D.complementaryCompletedPieceEquiv_apply]
  exact adjacency_sum_fixed _ _ _ _
    (completedPieceEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (D.complementaryInputPieceEquiv h H red)
    (fun a b => (completedPieceEquiv_adjacency F red (D.sewing red).circleLeft
      (D.sewing red).marksLeft a b).trans (D.complementaryInputPiece_adjacency h H red a b))
    (completedPieceEquiv_circle_next F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
    (D.complementaryCircle_next h H red) x y

/-- All original vertex-free circles are exactly the regular circle
components of the second actual complementary sewing
(BHPW l.430–432, 616–627, 774). -/
def complementaryRegularCircleEquiv : W.CircleOf red ≃
    (D.complementaryMarkedSewing h H red).RegularCircle :=
  (completedRegularCircleEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm.trans
    (componentCircleEquiv
      (next F red (completedCircle (W := W) red)
        (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
      (D.complementaryMarkedSewing h H red).remainingNext
      (IsRegular F red (completedCircle (W := W) red)
        (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
      (D.complementaryMarkedSewing h H red).IsRegular
      (D.complementaryCompletedPieceEquiv h H red)
      (D.complementaryCompletedPiece_adjacency h H red))

/-- The second complementary output recovers the entire original
colored circle family (BHPW l.430–432, 616–627, 774). -/
def complementaryOutputCircleEquiv : W.CircleOf red ≃
    (D.complementaryMarkedWebSewing h H).outputWeb.CircleOf red :=
  (D.complementaryRegularCircleEquiv h H red).trans
    ((D.complementaryMarkedWebSewing h H).outputCircleEquiv red).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
