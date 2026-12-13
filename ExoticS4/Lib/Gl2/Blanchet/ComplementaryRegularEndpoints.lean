module

public import ExoticS4.Lib.Gl2.Blanchet.CoarsenedRegularEndpoints
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularAdjacency
public import ExoticS4.Lib.Gl2.Blanchet.MarkedTransportPorts

/-!
# Original regular ports in complementary sewing

Both coarsened complementary boundaries preserve exactly which endpoints
are regular marked points. Together with the complete piece partition,
this compares regular predecessors and successors before and after the
second sewing (BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Closing-side recovery preserves both original regular endpoint
conditions for every surviving first-input piece
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryClosingResidual_endpoint_none_iff (x : D.InputResidual red) (b : Bool) :
    endpoint H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingResidualEquiv h H red x).val b = none ↔
      endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val b = none :=
  (congrArg (· = none)
    (coarsenedRetainedPiece_endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
      (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)
      (D.closingResidualEquiv h H red x) b)).to_iff.trans
    ((congrArg (· = none) (regularFillingEquiv_endpoint (D.webPrefoam h) H red
      (D.subdivisionCircle red) (D.subdivisionMarks red) _ b)).to_iff.trans
        (D.residualLeft_endpoint_none_iff h red x b))

/-- Exterior-side recovery retains the complete reflected endpoint of
each originally selected interval (BHPW l.478–487, 616–627, 774). -/
theorem complementaryExteriorResidual_endpoint (a : (D.sewing red).Interval) (b : Bool) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorResidualEquiv red (.inl a)).val b =
      (endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight a) (!b)).map (fun e => (e.1, !e.2)) :=
  (coarsenedRetainedPiece_endpoint G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) (D.complementaryReflectedSelectedEquiv red a) b).trans
      (reversePiece_endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight a) b)

/-- Both exterior endpoint conditions agree with those of the
original selected first-input interval, using the original matching of
common vertices and ports (BHPW l.478–487, 616–627, 774). -/
theorem complementaryExteriorResidual_endpoint_none_iff
    (a : (D.sewing red).Interval) (b : Bool) :
    endpoint G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorResidualEquiv red (.inl a)).val b = none ↔
      endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        ((D.sewing red).intervalLeft a) b = none := by
  rw [D.complementaryExteriorResidual_endpoint, Option.map_eq_none_iff]
  exact (D.endpoint_none_iff red a b).symm

/-- The second sewing has a regular predecessor at an original
first-input piece exactly when the original marked boundary did
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryInputPiece_prev_regular_iff
    (x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :
    (D.complementaryMarkedSewing h H red).IsRegular
        ((D.complementaryMarkedSewing h H red).remainingNext.symm
          (D.complementaryInputPieceEquiv h H red (.inl x)).val) ↔
      IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        ((next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm x.val) := by
  by_cases hx : x ∈ Set.range (D.sewing red).intervalLeft
  · obtain ⟨a, rfl⟩ := hx
    rw [D.complementaryInputPieceEquiv_selected]
    exact ((D.complementaryMarkedWebSewing h H).residualLeft_prev_regular red _).trans
      ((prev_regular_iff G.reverse red _ _ _).trans
        ((D.complementaryExteriorResidual_endpoint_none_iff red a false).trans
          (prev_regular_iff F red _ _ _).symm))
  · rw [D.complementaryInputPieceEquiv_residual h H red ⟨x, hx⟩]
    exact ((D.complementaryMarkedWebSewing h H).residualRight_prev_regular red _).trans
      ((prev_regular_iff H red _ _ _).trans
        ((D.complementaryClosingResidual_endpoint_none_iff h H red ⟨x, hx⟩ false).trans
          (prev_regular_iff F red _ _ _).symm))

/-- The second sewing has a regular successor at an original
first-input piece exactly when the original marked boundary did
(BHPW l.478–487, 616–627, 774). -/
theorem complementaryInputPiece_next_regular_iff
    (x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :
    (D.complementaryMarkedSewing h H red).IsRegular
        ((D.complementaryMarkedSewing h H red).remainingNext
          (D.complementaryInputPieceEquiv h H red (.inl x)).val) ↔
      IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val) := by
  by_cases hx : x ∈ Set.range (D.sewing red).intervalLeft
  · obtain ⟨a, rfl⟩ := hx
    rw [D.complementaryInputPieceEquiv_selected]
    exact ((D.complementaryMarkedWebSewing h H).residualLeft_next_regular red _).trans
      ((next_regular_iff G.reverse red _ _ _).trans
        ((D.complementaryExteriorResidual_endpoint_none_iff red a true).trans
          (next_regular_iff F red _ _ _).symm))
  · rw [D.complementaryInputPieceEquiv_residual h H red ⟨x, hx⟩]
    exact ((D.complementaryMarkedWebSewing h H).residualRight_next_regular red _).trans
      ((next_regular_iff H red _ _ _).trans
        ((D.complementaryClosingResidual_endpoint_none_iff h H red ⟨x, hx⟩ true).trans
          (next_regular_iff F red _ _ _).symm))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
