module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalSubdivision

/-!
# Actual pieces at external oriented web ends

Identify the first or last regular piece of each continued output edge
with its original external flag. This retains the original vertex and
cyclic slot on either input (BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- The actual retained regular piece at an external oriented end
(BHPW l.478–487, 616–627, 774). -/
def externalEndPiece (b : Bool) :
    D.ExternalEnd red b → RegularContinuation.Piece (D.sewing red).IsRegular
  | .inl e => (D.sewing red).residualLeft
      ⟨flagPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft e.val b,
        fun hx => e.property ((D.selectedLeft_iff red
          (endpoint_flagPiece F red _ _ e.val b)).mp hx)⟩
  | .inr e => (D.sewing red).residualRight
      ⟨flagPiece G red (D.sewing red).circleRight (D.sewing red).marksRight e.val b,
        fun hx => e.property ((D.selectedRight_iff red
          (endpoint_flagPiece G red _ _ e.val b)).mp hx)⟩

/-- At an external outgoing end the actual initial piece is its
original external flag piece (BHPW l.478–487, 616–627, 774). -/
theorem regularEndEquiv_initial_piece (e : D.ExternalEnd red false) :
    (D.regularEndEquiv red false e).val = D.externalEndPiece red false e := by
  obtain ⟨s, rfl⟩ := (D.externalEndSideEquiv red false).surjective e
  have he : D.regularEndEquiv red false (D.externalEndSideEquiv red false s) =
      D.regularInitialEquiv red s :=
    congrArg (D.regularInitialEquiv red) ((D.externalEndSideEquiv red false).symm_apply_apply s)
  rw [he]
  rcases s with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact D.regularInitialEquiv_left red s (by simpa only [Bool.not_false, Bool.true_xor] using hs)
  · exact D.regularInitialEquiv_right red s (by simpa only [Bool.not_false, Bool.true_xor] using hs)

/-- At an external incoming end the actual terminal piece is its
original external flag piece (BHPW l.478–487, 616–627, 774). -/
theorem regularEndEquiv_terminal_piece (e : D.ExternalEnd red true) :
    ((D.sewing red).regularEndpoints (D.regularEndEquiv red true e)).val =
      D.externalEndPiece red true e := by
  obtain ⟨s, rfl⟩ := (D.externalEndSideEquiv red true).surjective e
  have he : (D.sewing red).regularEndpoints
      (D.regularEndEquiv red true (D.externalEndSideEquiv red true s)) =
        D.regularTerminalEquiv red s :=
    (congrArg (D.sewing red).regularEndpoints
      (congrArg (fun t => (D.sewing red).regularEndpoints.symm
        (D.regularTerminalEquiv red t))
        ((D.externalEndSideEquiv red true).symm_apply_apply s))).trans
          ((D.sewing red).regularEndpoints.apply_symm_apply _)
  rw [he]
  rcases s with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact D.regularTerminalEquiv_left red s (by simpa only [Bool.not_true, Bool.false_xor] using hs)
  · exact D.regularTerminalEquiv_right red s
      (by simpa only [Bool.not_true, Bool.false_xor] using hs)

/-- The actual output marked flag piece is exactly its original
external regular piece on either input (BHPW l.478–487, 616–627, 774). -/
theorem retainedSubdivision_externalEndPiece (h : D.Compatible) (b : Bool)
    (e : D.ExternalEnd red b) :
    D.retainedSubdivision h red
      (flagPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨⟨red, D.regularEndEquiv red b e⟩, rfl⟩ b) = D.externalEndPiece red b e := by
  cases b
  · exact (D.retainedSubdivision_flagPiece red h false e).trans
      (D.regularEndEquiv_initial_piece red e)
  · exact (D.retainedSubdivision_flagPiece red h true e).trans
      (D.regularEndEquiv_terminal_piece red e)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
