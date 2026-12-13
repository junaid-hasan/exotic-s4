module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualIntervals

/-!
# Original regular interfaces of residual marked pieces

A retained piece has a regular predecessor or successor after sewing
exactly when it had one originally. The matching of trivalent flags and
ports is used when a boundary step crosses a sewing interval
(BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Retained left-input successors are regular precisely at original
regular endpoints (BHPW (2.19), l.616–620). -/
theorem residualLeft_next_regular
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft}) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext ((D.sewing red).residualLeft x).val) ↔
      IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val.val) := by
  by_cases hs : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val.val ∈
      Set.range (D.sewing red).leftPiece
  · obtain ⟨e, he⟩ := hs
    have hp : ((D.sewing red).residualLeft x).val = (D.sewing red).portBeforeRemaining e false :=
      Subtype.ext (congrArg Sum.inl
        ((Equiv.eq_symm_apply (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft)).mpr
          he.symm))
    have hr : (D.sewing red).endpointLeft e false = none :=
      (prev_regular_iff F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        ((D.sewing red).intervalLeft e)).mp (by
          change IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
            ((next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm ((D.sewing
              red).leftPiece e))
          rw [he, Equiv.symm_apply_apply]
          exact x.val.property)
    have hl := (D.endpoint_none_iff red e false).mp hr
    have hreg := (D.sewing red).port_regular e false hr hl
    rw [hp, (D.sewing red).remainingNext_port]
    exact iff_of_true hreg.2 (by
      rw [← he]
      exact ((D.sewing red).intervalLeft e).property)
  · have hn : (D.sewing red).remainingNext ((D.sewing red).residualLeft x).val =
        (D.sewing red).residualLeftSegment
          (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val.val) hs :=
      (D.sewing red).remainingNext_of_sewnNext ((D.sewing red).sewnNext_remaining ((D.sewing
        red).residualLeft x).val)
    rw [hn]
    rfl

/-- Retained right-input successors are regular precisely at original
regular endpoints (BHPW (2.19), l.616–620). -/
theorem residualRight_next_regular
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight}) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext ((D.sewing red).residualRight x).val) ↔
      IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
        (next G red (D.sewing red).circleRight (D.sewing red).marksRight x.val.val) := by
  by_cases hs : next G red (D.sewing red).circleRight (D.sewing red).marksRight x.val.val ∈
      Set.range (D.sewing red).rightPiece
  · obtain ⟨e, he⟩ := hs
    have hp : ((D.sewing red).residualRight x).val = (D.sewing red).portBeforeRemaining e true :=
      Subtype.ext (congrArg Sum.inr
        ((Equiv.eq_symm_apply (next G red (D.sewing red).circleRight (D.sewing red).marksRight)).mpr
          he.symm))
    have hr : (D.sewing red).endpointRight e true = none :=
      (prev_regular_iff G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight e)).mp (by
          change IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
            ((next G red (D.sewing red).circleRight (D.sewing red).marksRight).symm ((D.sewing
              red).rightPiece e))
          rw [he, Equiv.symm_apply_apply]
          exact x.val.property)
    have hl := (D.endpoint_none_iff red e true).mpr hr
    have hreg := (D.sewing red).port_regular e true hl hr
    rw [hp, (D.sewing red).remainingNext_port]
    exact iff_of_true hreg.2 (by
      rw [← he]
      exact ((D.sewing red).intervalRight e).property)
  · have hn : (D.sewing red).remainingNext ((D.sewing red).residualRight x).val =
        (D.sewing red).residualRightSegment
          (next G red (D.sewing red).circleRight (D.sewing red).marksRight x.val.val) hs :=
      (D.sewing red).remainingNext_of_sewnNext ((D.sewing red).sewnNext_remaining ((D.sewing
        red).residualRight x).val)
    rw [hn]
    rfl

/-- Retained left-input predecessors are regular precisely at original
regular endpoints (BHPW (2.19), l.616–620). -/
theorem residualLeft_prev_regular
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft}) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm ((D.sewing red).residualLeft x).val)
      ↔
      IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        ((next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm x.val.val) := by
  by_cases hs : (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm x.val.val ∈
      Set.range (D.sewing red).leftPiece
  · obtain ⟨e, he⟩ := hs
    have hp : ((D.sewing red).residualLeft x).val = (D.sewing red).portAfterRemaining e true := by
      apply Subtype.ext
      change Sum.inl x.val.val = (D.sewing red).portAfter e true
      rw [MarkedSewing.portAfter_true]
      rw [he, Equiv.apply_symm_apply]
    have hr : (D.sewing red).endpointLeft e true = none :=
      (next_regular_iff F red (D.sewing red).circleLeft (D.sewing red).marksLeft
        ((D.sewing red).intervalLeft e)).mp (by
          change IsRegular F red (D.sewing red).circleLeft (D.sewing red).marksLeft
            (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft ((D.sewing red).leftPiece
              e))
          rw [he, Equiv.apply_symm_apply]
          exact x.val.property)
    have hl := (D.endpoint_none_iff red e true).mp hr
    have hreg := (D.sewing red).port_regular e true hr hl
    rw [hp, show (D.sewing red).remainingNext.symm ((D.sewing red).portAfterRemaining e true) =
      (D.sewing red).portBeforeRemaining e true from
        (Equiv.symm_apply_eq _).mpr ((D.sewing red).remainingNext_port e true).symm]
    exact iff_of_true hreg.1 (by
      rw [← he]
      exact ((D.sewing red).intervalLeft e).property)
  · have hn : (D.sewing red).remainingNext
        ((D.sewing red).residualLeftSegment
          ((next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm x.val.val) hs) =
        ((D.sewing red).residualLeft x).val := by
      apply (D.sewing red).remainingNext_of_sewnNext
      rw [(D.sewing red).sewnNext_remaining]
      change Sum.inl
        (next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
          ((next F red (D.sewing red).circleLeft (D.sewing red).marksLeft).symm x.val.val)) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [show (D.sewing red).remainingNext.symm ((D.sewing red).residualLeft x).val = _ from
      (Equiv.symm_apply_eq _).mpr hn.symm]
    rfl

/-- Retained right-input predecessors are regular precisely at original
regular endpoints (BHPW (2.19), l.616–620). -/
theorem residualRight_prev_regular
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight}) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm ((D.sewing red).residualRight
      x).val) ↔
      IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((next G red (D.sewing red).circleRight (D.sewing red).marksRight).symm x.val.val) := by
  by_cases hs : (next G red (D.sewing red).circleRight (D.sewing red).marksRight).symm x.val.val ∈
      Set.range (D.sewing red).rightPiece
  · obtain ⟨e, he⟩ := hs
    have hp : ((D.sewing red).residualRight x).val = (D.sewing red).portAfterRemaining e false := by
      apply Subtype.ext
      change Sum.inr x.val.val = (D.sewing red).portAfter e false
      rw [MarkedSewing.portAfter_false]
      rw [he, Equiv.apply_symm_apply]
    have hr : (D.sewing red).endpointRight e false = none :=
      (next_regular_iff G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight e)).mp (by
          change IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight
            (next G red (D.sewing red).circleRight (D.sewing red).marksRight ((D.sewing
              red).rightPiece e))
          rw [he, Equiv.apply_symm_apply]
          exact x.val.property)
    have hl := (D.endpoint_none_iff red e false).mpr hr
    have hreg := (D.sewing red).port_regular e false hl hr
    rw [hp, show (D.sewing red).remainingNext.symm ((D.sewing red).portAfterRemaining e false) =
      (D.sewing red).portBeforeRemaining e false from
        (Equiv.symm_apply_eq _).mpr ((D.sewing red).remainingNext_port e false).symm]
    exact iff_of_true hreg.1 (by
      rw [← he]
      exact ((D.sewing red).intervalRight e).property)
  · have hn : (D.sewing red).remainingNext
        ((D.sewing red).residualRightSegment
          ((next G red (D.sewing red).circleRight (D.sewing red).marksRight).symm x.val.val) hs) =
        ((D.sewing red).residualRight x).val := by
      apply (D.sewing red).remainingNext_of_sewnNext
      rw [(D.sewing red).sewnNext_remaining]
      change Sum.inr
        (next G red (D.sewing red).circleRight (D.sewing red).marksRight
          ((next G red (D.sewing red).circleRight (D.sewing red).marksRight).symm x.val.val)) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [show (D.sewing red).remainingNext.symm ((D.sewing red).residualRight x).val = _ from
      (Equiv.symm_apply_eq _).mpr hn.symm]
    rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
