module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionAdjacency

/-!
# Regularity of both interfaces under output subdivision transport

Subdivision transport detects whether each endpoint is a regular marked
point. Both predecessors and successors are actual oriented boundary
steps (BHPW (2.19), l.616–620; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- The actual output successor is regular exactly when its retained
original successor is regular (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_next_regular_iff (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x.val) ↔
      (D.sewing red).IsRegular ((D.sewing red).remainingNext
        (D.retainedSubdivision h red x).val) := by
  refine ⟨fun hx => ?_, D.next_regular_of_retainedSubdivision h red x⟩
  exact (D.retainedSubdivision_next h red x hx) ▸
    (D.retainedSubdivision h red ⟨_, hx⟩).property

/-- The same equivalence holds for the actual oriented predecessor;
no choice of an origin on an output circle enters this statement
(BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_prev_regular_iff (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ((next (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red)).symm x.val) ↔
      (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm
        (D.retainedSubdivision h red x).val) := by
  constructor
  · intro hx
    let y : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
      ⟨_, hx⟩
    have hy := (D.retainedSubdivision_adjacency h red y x).mp
      (Equiv.apply_symm_apply _ x.val)
    exact ((Equiv.symm_apply_eq _).mpr hy.symm) ▸ (D.retainedSubdivision h red y).property
  · intro hx
    let y : RegularContinuation.Piece (D.sewing red).IsRegular := ⟨_, hx⟩
    let z := (D.retainedSubdivision h red).symm y
    have hy : (D.sewing red).remainingNext (D.retainedSubdivision h red z).val =
        (D.retainedSubdivision h red x).val := by
      rw [Equiv.apply_symm_apply]
      exact (D.sewing red).remainingNext.apply_symm_apply _
    have hz := (D.retainedSubdivision_adjacency h red z x).mpr hy
    exact ((Equiv.symm_apply_eq _).mpr hz.symm) ▸ z.property

/-- The terminal endpoint remains a regular marked point precisely
when the retained successor is regular (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_terminal_none_iff (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x true = none ↔
      (D.sewing red).IsRegular ((D.sewing red).remainingNext
        (D.retainedSubdivision h red x).val) :=
  (next_regular_iff (D.webPrefoam h) red _ _ x).symm.trans
    (D.retainedSubdivision_next_regular_iff h red x)

/-- The initial endpoint remains a regular marked point precisely
when the retained predecessor is regular (BHPW (2.19), l.616–620). -/
theorem retainedSubdivision_initial_none_iff (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        x false = none ↔
      (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm
        (D.retainedSubdivision h red x).val) :=
  (prev_regular_iff (D.webPrefoam h) red _ _ x).symm.trans
    (D.retainedSubdivision_prev_regular_iff h red x)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
