module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularPieces

/-!
# Adjacency within each side of complementary sewing

Recover original adjacency between first-input residual pieces, exclude
adjacency between selected interval occurrences, and retain every
restored whole circle as a separate regular component
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The actual complementary closing sewing preserves and reflects
original adjacency between two residual first-input pieces
(BHPW l.616–627, 774). -/
theorem complementaryResidual_adjacency (x y : D.InputResidual red) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl x.val)).val =
      (D.complementaryInputPieceEquiv h H red (.inl y.val)).val ↔
        next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val.val = y.val.val := by
  rw [D.complementaryInputPieceEquiv_residual, D.complementaryInputPieceEquiv_residual]
  exact ((D.complementaryMarkedSewing h H red).residualRight_adjacency _ _).trans
    ((coarsenedRetainedPiece_adjacency H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
      (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)
      (D.closingResidualEquiv h H red x) (D.closingResidualEquiv h H red y)).trans
        (D.closingInputResidual_adjacency h H red x y).symm)

/-- Restored original whole circles are fixed by the actual retained
successor, so remain distinct closed regular components
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryCircle_next (c : (D.sewing red).Circle) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inr c)).val =
      (D.complementaryInputPieceEquiv h H red (.inr c)).val := by
  rw [D.complementaryInputPieceEquiv_circle]
  exact ((D.complementaryMarkedSewing h H red).residualLeft_adjacency _ _).mpr
    (coarsenedRestoredPiece_next G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
      (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red) c)

/-- Two original selected intervals do not become consecutive on the
same side in the second complementary sewing (BHPW l.616–627, 774). -/
theorem complementarySelected_not_adjacent (a b : (D.sewing red).Interval) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val ≠
      (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft b))).val := by
  rw [D.complementaryInputPieceEquiv_selected, D.complementaryInputPieceEquiv_selected]
  intro he
  have hp := (coarsenedRetainedPiece_adjacency G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red)
    (D.complementaryReflectedSelectedEquiv red a) (D.complementaryReflectedSelectedEquiv red b)).mp
      (((D.complementaryMarkedSewing h H red).residualLeft_adjacency _ _).mp he)
  have ho := (reversePiece_adjacency G red (D.sewing red).circleRight (D.sewing red).marksRight
    ((D.sewing red).intervalRight a) ((D.sewing red).intervalRight b)).mpr hp
  exact (D.sewing red).separatedRight b a
    ((Equiv.symm_apply_eq (next G red (D.sewing red).circleRight (D.sewing red).marksRight)).mp
      ho).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
