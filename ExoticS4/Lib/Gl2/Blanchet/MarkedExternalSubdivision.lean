module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOriginalOutputSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlagPieces

/-!
# Subdivision at the original ordered external flags

Compare the actual first and last retained pieces with their original
external binding sides. These equalities determine trivalent flags,
including their positions in the cyclic order, rather than only detecting
regular ports (BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- An external first-side outgoing interface is its original residual
first regular piece (BHPW Figure 1, l.478–487, 616–620). -/
theorem regularInitialEquiv_left (s : F.intervals.Interval × FacetSide red)
    (hs : F.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexLeft) :
    (D.regularInitialEquiv red (.inl ⟨s, by simpa only [Bool.true_xor] using hs⟩)).val =
      (D.sewing red).residualLeft
        ⟨afterBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s,
          (D.afterBindingLeft_unselected red s).mpr hs⟩ := by
  apply Subtype.ext
  exact D.remainingNext_bindingLeft red s hs

/-- The second-side outgoing interface is its original residual piece
(BHPW Figure 1, l.478–487, 616–620). -/
theorem regularInitialEquiv_right (s : G.intervals.Interval × FacetSide red)
    (hs : G.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexRight) :
    (D.regularInitialEquiv red
      (.inr ⟨s, by simpa only [Bool.true_xor] using hs⟩)).val =
      (D.sewing red).residualRight
        ⟨afterBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s,
          (D.afterBindingRight_unselected red s).mpr hs⟩ :=
  Subtype.ext (D.remainingNext_bindingRight red s hs)

/-- The first-side incoming interface is its original residual last
regular piece (BHPW Figure 1, l.478–487, 616–620). -/
theorem regularTerminalEquiv_left (s : F.intervals.Interval × FacetSide red)
    (hs : F.intervals.endpoint (s.1, red) ∉ Set.range D.vertexLeft) :
    (D.regularTerminalEquiv red
      (.inl ⟨s, by simpa only [Bool.false_xor] using hs⟩)).val =
      (D.sewing red).residualLeft
        ⟨beforeBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s,
          (D.beforeBindingLeft_unselected red s).mpr hs⟩ :=
  Subtype.ext (D.remainingPrev_bindingLeft red s hs)

/-- The second-side incoming interface is its original residual last
piece (BHPW Figure 1, l.478–487, 616–620). -/
theorem regularTerminalEquiv_right (s : G.intervals.Interval × FacetSide red)
    (hs : G.intervals.endpoint (s.1, red) ∉ Set.range D.vertexRight) :
    (D.regularTerminalEquiv red
      (.inr ⟨s, by simpa only [Bool.false_xor] using hs⟩)).val =
      (D.sewing red).residualRight
        ⟨beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s,
          (D.beforeBindingRight_unselected red s).mpr hs⟩ :=
  Subtype.ext (D.remainingPrev_bindingRight red s hs)

/-- Every ordered external flag has its actual continued edge and
original direction, with no permutation of the three cyclic positions
(BHPW Figure 1, l.478–487, 616–620). -/
theorem output_ends_external (b : Bool) (e : D.ExternalEnd red b) :
    D.outputWeb.ends (D.externalFlagEquiv.symm ⟨red, b, e⟩) =
      (⟨red, D.regularEndEquiv red b e⟩, b) := by
  simp only [outputWeb, regularEnds, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.sigmaCongrRight_apply, coloredEndEquiv, Equiv.coe_fn_mk]

/-- Output flag pieces represent their actual initial or terminal
retained interfaces (BHPW Figure 1, l.478–487, 616–620). -/
theorem retainedSubdivision_flagPiece (h : D.Compatible) (b : Bool)
    (e : D.ExternalEnd red b) :
    D.retainedSubdivision h red
      (flagPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨⟨red, D.regularEndEquiv red b e⟩, rfl⟩ b) =
      if b then
        ((D.sewing red).regularEndpoints (D.regularEndEquiv red b e)).val
      else (D.regularEndEquiv red b e).val := by
  cases b
  · exact D.retainedSubdivision_initial h red _
  · exact D.retainedSubdivision_terminal h red _

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
