module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularCircles

/-!
# Both original ends of each recovered complementary edge

Transport actual maximal regular intervals from the completed original
boundary, retaining their original first and last flag pieces. Thus both
ends belong to the same recovered edge, rather than two independently
chosen edge bijections (BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The completed original flag and its original marked flag recover
the same actual complementary piece (BHPW l.478–487, 616–627, 774). -/
theorem complementaryCompletedPiece_flagPiece
    (e : {e : W.Edge // W.redEdge e = red}) (b : Bool) :
    D.complementaryCompletedPieceEquiv h H red
        (flagPiece F red (completedCircle (W := W) red)
          (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft) e b) =
      D.complementaryInputPieceEquiv h H red
        (.inl (flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e b)) :=
  (congrArg (D.complementaryCompletedPieceEquiv h H red)
    (completedPieceEquiv_flagPiece F red (D.sewing red).circleLeft
      (D.sewing red).marksLeft e b)).symm.trans
        (D.complementaryCompletedPieceEquiv_apply h H red _)

/-- The initial edge bijection and full regular transport identify
the same actual maximal interval (BHPW l.478–487, 616–627, 774). -/
theorem complementaryCompletedInitial_original (e : {e : W.Edge // W.redEdge e = red}) :
    initialEquiv
        (next F red (completedCircle (W := W) red)
          (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
        (D.complementaryMarkedSewing h H red).remainingNext
        (IsRegular F red (completedCircle (W := W) red)
          (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
        (D.complementaryMarkedSewing h H red).IsRegular
        (D.complementaryCompletedPieceEquiv h H red)
        (D.complementaryCompletedPiece_adjacency h H red)
        (originalInitialEquiv F red (completedCircle (W := W) red)
          (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft) e) =
      D.complementaryInitialEquiv h H red
        (originalInitialEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft e) :=
  Subtype.ext (D.complementaryCompletedPiece_flagPiece h H red e false)

/-- The recovered edge ends at its original terminal flag piece.
This compares both ends of that same actual maximal regular interval
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryRegularEndpoints_original (e : {e : W.Edge // W.redEdge e = red}) :
    ((D.complementaryMarkedSewing h H red).regularEndpoints
      (D.complementaryInitialEquiv h H red
        (originalInitialEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft e))).val =
      D.complementaryInputPieceEquiv h H red
        (.inl (flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e true)) := by
  have he := endpoints_transport
    (next F red (completedCircle (W := W) red)
      (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
    (D.complementaryMarkedSewing h H red).remainingNext
    (IsRegular F red (completedCircle (W := W) red)
      (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft))
    (D.complementaryMarkedSewing h H red).IsRegular
    (D.complementaryCompletedPieceEquiv h H red) (D.complementaryCompletedPiece_adjacency h H red)
    (originalInitialEquiv F red (completedCircle (W := W) red)
      (completedMarks F red (D.sewing red).circleLeft (D.sewing red).marksLeft) e)
  rw [originalInitial_endpoints, D.complementaryCompletedInitial_original] at he
  exact (congrArg (fun t : (D.complementaryMarkedSewing h H red).RegularTerminal => t.val)
    he).symm.trans (D.complementaryCompletedPiece_flagPiece h H red e true)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
