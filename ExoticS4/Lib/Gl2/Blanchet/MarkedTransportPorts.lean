module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedTransportRegularity
public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualRegularity

/-!
# Original regular ports in actual output subdivisions

Transport of a retained input piece preserves exactly which of its
oriented endpoints are regular boundary points. The original common
trivalent/port matching is consumed in crossing sewing intervals
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- An actual transported first-input endpoint is a regular boundary
point exactly when its original endpoint was regular. No new trivalent
vertex appears at an old regular port (BHPW (2.19), l.616–620). -/
theorem residualLeft_endpoint_none_iff (h : D.Compatible) (red : Bool)
    (x : {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
      x ∉ Set.range (D.sewing red).intervalLeft}) (b : Bool) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x)) b = none ↔
      endpoint F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val b = none := by
  cases b
  · have ht := D.retainedSubdivision_initial_none_iff h red
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x))
    rw [Equiv.apply_symm_apply] at ht
    exact ht.trans ((D.residualLeft_prev_regular red x).trans
      (prev_regular_iff F red _ _ x.val))
  · have ht := D.retainedSubdivision_terminal_none_iff h red
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x))
    rw [Equiv.apply_symm_apply] at ht
    exact ht.trans ((D.residualLeft_next_regular red x).trans
      (next_regular_iff F red _ _ x.val))

/-- The second-input transported endpoints retain the same original
regular boundary-point incidence, in both oriented directions
(BHPW (2.19), l.616–620). -/
theorem residualRight_endpoint_none_iff (h : D.Compatible) (red : Bool)
    (x : {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
      x ∉ Set.range (D.sewing red).intervalRight}) (b : Bool) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x)) b = none ↔
      endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight x.val b = none := by
  cases b
  · have ht := D.retainedSubdivision_initial_none_iff h red
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x))
    rw [Equiv.apply_symm_apply] at ht
    exact ht.trans ((D.residualRight_prev_regular red x).trans
      (prev_regular_iff G red _ _ x.val))
  · have ht := D.retainedSubdivision_terminal_none_iff h red
      ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x))
    rw [Equiv.apply_symm_apply] at ht
    exact ht.trans ((D.residualRight_next_regular red x).trans
      (next_regular_iff G red _ _ x.val))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
