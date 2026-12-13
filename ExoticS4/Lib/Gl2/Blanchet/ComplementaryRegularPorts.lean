module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularOccurrences

/-!
# Continuation through complementary regular ports

The original selected intervals and original first-input residual pieces
join through the actual coarsened complementary selections. Both original
marked occurrences and all maximal-interval terminal pieces are retained
(BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The actual second sewing joins an original selected interval to
an original residual piece whenever their common complementary interval
has the specified original terminal occurrences
(BHPW l.616–627, 774). -/
theorem complementarySelected_next_residual_of_interval
    (a : (D.sewing red).Interval) (y : D.InputResidual red) (b : D.ComplementaryInterval red)
    (hb : D.complementaryInputNext red
      (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) b).val.val =
        (D.sewing red).rightPiece a)
    (hy : D.complementaryTestNext H red
      (endpoints (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
        (D.complementaryTestIntervalEquiv h H red b)).val.val =
          (D.closingInputResidual h H red y).val) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val =
      (D.complementaryInputPieceEquiv h H red (.inl y.val)).val := by
  rw [D.complementaryInputPieceEquiv_selected, D.complementaryInputPieceEquiv_residual]
  exact (D.complementaryMarkedSewing h H red).residualLeft_next_right _ _ b
    (D.complementaryExteriorResidual_next_selection red a b hb)
    (D.complementaryClosingSelection_next_residual h H red b y hy)

/-- A regular initial end of an original selected exterior interval
has a preceding maximal complementary interval
(BHPW l.616–627, 774). -/
theorem complementaryInterval_before_selected (a : (D.sewing red).Interval)
    (ha : (D.sewing red).endpointRight a true = none) :
    ∃ b : D.ComplementaryInterval red,
      D.complementaryInputNext red
        (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) b).val.val =
          (D.sewing red).rightPiece a := by
  have hr : IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
      ((D.complementaryInputNext red).symm ((D.sewing red).rightPiece a)) :=
    (prev_regular_iff G red _ _ ((D.sewing red).intervalRight a)).mpr ha
  have hs : (D.complementaryInputNext red).symm ((D.sewing red).rightPiece a) ∉
      Set.range (D.sewing red).rightPiece :=
    fun ⟨b, hb⟩ => (D.sewing red).separatedRight b a
      ((congrArg (D.complementaryInputNext red) hb).trans
        ((D.complementaryInputNext red).apply_symm_apply _))
  let t : Terminal (D.complementaryInputNext red) (D.ComplementaryRegular red) :=
    ⟨⟨(D.complementaryInputNext red).symm ((D.sewing red).rightPiece a), hr, hs⟩,
      fun hx => D.originalSelected_not_complementary red a
        ((congrArg (D.ComplementaryRegular red)
          ((D.complementaryInputNext red).apply_symm_apply _)).mp hx)⟩
  exact ⟨(endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm t,
    (congrArg (fun t : Terminal (D.complementaryInputNext red) (D.ComplementaryRegular red) =>
      D.complementaryInputNext red t.val.val)
      ((endpoints (D.complementaryInputNext red)
        (D.ComplementaryRegular red)).apply_symm_apply t)).trans
        ((D.complementaryInputNext red).apply_symm_apply _)⟩

/-- The actual complementary continuation restores every original
step from a selected interval to a first-input residual piece. The
complementary interval is constructed, with no interval witness assumed
(BHPW l.616–627, 774). -/
theorem complementarySelected_next_residual
    (a : (D.sewing red).Interval) (y : D.InputResidual red)
    (hy : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      ((D.sewing red).leftPiece a) = y.val.val) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val =
      (D.complementaryInputPieceEquiv h H red (.inl y.val)).val := by
  have hl : (D.sewing red).endpointLeft a true = none :=
    (next_regular_iff F red _ _ ((D.sewing red).intervalLeft a)).mp
      ((congrArg (IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft) hy).mpr
        y.val.property)
  obtain ⟨b, hb⟩ := D.complementaryInterval_before_selected red a
    ((D.endpoint_none_iff red a true).mp hl)
  exact D.complementarySelected_next_residual_of_interval h H red a y b hb
    ((congrArg (D.complementaryTestNext H red)
      (D.complementaryTestInterval_terminal h H red b)).trans
      (D.complementaryTest_next_inputResidual h H red
        (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) b).val y a hb hy))

/-- A regular terminal end of an original selected exterior interval
has a following maximal complementary interval
(BHPW l.616–627, 774). -/
theorem complementaryInterval_after_selected (a : (D.sewing red).Interval)
    (ha : (D.sewing red).endpointRight a false = none) :
    ∃ b : D.ComplementaryInterval red,
      D.complementaryInputNext red ((D.sewing red).rightPiece a) = b.val.val := by
  have hr : IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryInputNext red ((D.sewing red).rightPiece a)) :=
    (next_regular_iff G red _ _ ((D.sewing red).intervalRight a)).mpr ha
  let b : D.ComplementaryInterval red :=
    ⟨⟨D.complementaryInputNext red ((D.sewing red).rightPiece a), hr,
      fun ⟨c, hc⟩ => (D.sewing red).separatedRight a c hc.symm⟩,
      fun hx => D.originalSelected_not_complementary red a
        ((congrArg (D.ComplementaryRegular red)
          ((D.complementaryInputNext red).symm_apply_apply _)).mp hx)⟩
  exact ⟨b, rfl⟩

/-- The second complementary sewing restores every original step
from a residual first-input piece to a selected interval
(BHPW l.616–627, 774). -/
theorem complementaryResidual_next_selected
    (x : D.InputResidual red) (a : (D.sewing red).Interval)
    (hx : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      x.val.val = (D.sewing red).leftPiece a) :
    (D.complementaryMarkedSewing h H red).remainingNext
        (D.complementaryInputPieceEquiv h H red (.inl x.val)).val =
      (D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a))).val := by
  have hl : (D.sewing red).endpointLeft a false = none :=
    (prev_regular_iff F red _ _ ((D.sewing red).intervalLeft a)).mp
      ((congrArg (IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft)
        ((Equiv.eq_symm_apply
          (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft)).mpr hx)).mp
          x.val.property)
  obtain ⟨b, hb⟩ := D.complementaryInterval_after_selected red a
    ((D.endpoint_none_iff red a false).mp hl)
  rw [D.complementaryInputPieceEquiv_residual, D.complementaryInputPieceEquiv_selected]
  exact (D.complementaryMarkedSewing h H red).residualRight_next_left _ _ b
    (D.complementaryClosingResidual_next_selection h H red x b
      ((D.inputResidual_next_complementaryTest h H red x b.val a hx hb).trans
        (D.complementaryTestInterval_initial h H red b).symm))
    (D.complementaryExteriorSelection_next_residual red b a hb)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
