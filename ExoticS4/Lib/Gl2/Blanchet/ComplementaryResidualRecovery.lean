module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualPieces
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryTests

/-!
# Recovering original first-input pieces in the closing boundary

The arbitrary closing prefoam contains exactly the first-input residual
pieces and the complementary exterior pieces, at their actual marked
positions. The former are precisely the regular pieces outside the
complementary selection (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every original first-input piece that survived the first sewing
(BHPW l.616–627, 774). -/
abbrev InputResidual :=
  {x : RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft //
    x ∉ Set.range (D.sewing red).intervalLeft}

/-- The two original regular-piece families partition the actual
closing boundary, with all marked positions retained
(BHPW l.616–627, 774). -/
def closingRegularPiecesEquiv : D.InputResidual red ⊕ Piece (D.ComplementaryRegular red) ≃
    RegularPiece H red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  (Equiv.sumCongr (Equiv.refl _) (D.complementaryInputEquiv red)).trans
    (((D.sewing red).residualPiecesEquiv).trans
      ((D.retainedSubdivision h red).symm.trans
        (regularFillingEquiv (D.webPrefoam h) H red
          (D.subdivisionCircle red) (D.subdivisionMarks red))))

/-- The exterior summand is exactly the actual complementary test
piece, independently of the closing binding matching
(BHPW l.616–627, 774). -/
@[simp] theorem closingRegularPiecesEquiv_exterior (x : Piece (D.ComplementaryRegular red)) :
    D.closingRegularPiecesEquiv h H red (.inr x) = D.complementaryTestPiece h H red x := rfl

/-- Actual positions of the first-input residual pieces in any closing
prefoam (BHPW l.616–627, 774). -/
def closingInputResidual : D.InputResidual red ↪
    RegularPiece H red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  Function.Embedding.inl.trans (D.closingRegularPiecesEquiv h H red).toEmbedding

/-- No first-input residual piece is in the complementary exterior
support (BHPW l.616–627, 774). -/
theorem closingInputResidual_not_complementary (x : D.InputResidual red) :
    ¬ D.ComplementaryTestRegular h H red (D.closingInputResidual h H red x).val := by
  rintro ⟨y, hy⟩
  exact Sum.inr_ne_inl ((D.closingRegularPiecesEquiv h H red).injective (Subtype.ext hy))

/-- Every closing regular piece outside the complementary support is
an original first-input residual piece (BHPW l.616–627, 774). -/
theorem closingInputResidual_surjective (x : RegularPiece H red
    (D.subdivisionCircle red) (D.subdivisionMarks red))
    (hx : ¬ D.ComplementaryTestRegular h H red x.val) :
    ∃ y, D.closingInputResidual h H red y = x := by
  obtain ⟨y | y, rfl⟩ := (D.closingRegularPiecesEquiv h H red).surjective x
  · exact ⟨y, rfl⟩
  · exact False.elim (hx ⟨y, rfl⟩)

/-- The regular pieces left for complementary sewing are exactly the
original first-input residual pieces (BHPW l.616–627, 774). -/
def closingResidualEquiv : D.InputResidual red ≃
    {x : RegularPiece H red (D.subdivisionCircle red) (D.subdivisionMarks red) //
      ¬ D.ComplementaryTestRegular h H red x.val} :=
  Equiv.ofBijective
    (fun x => ⟨D.closingInputResidual h H red x,
      D.closingInputResidual_not_complementary h H red x⟩)
    ⟨fun _ _ he => (D.closingInputResidual h H red).injective (congrArg Subtype.val he),
      fun x => (D.closingInputResidual_surjective h H red x.val x.property).elim
        (fun y hy => ⟨y, Subtype.ext hy⟩)⟩

/-- The actual closing position of a recovered original residual
piece (BHPW l.616–627, 774). -/
@[simp] theorem closingResidualEquiv_val (x : D.InputResidual red) :
    (D.closingResidualEquiv h H red x).val = D.closingInputResidual h H red x := rfl

/-- Adjacency of two first-input residual pieces is recovered in every
closing filling. Its proof uses both directions of actual subdivision
adjacency (BHPW l.616–627, 774). -/
theorem closingInputResidual_adjacency (x y : D.InputResidual red) :
    next F red (D.sewing red).circleLeft (D.sewing red).marksLeft x.val.val = y.val.val ↔
      next H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.closingInputResidual h H red x).val = (D.closingInputResidual h H red y).val := by
  have hs := D.retainedSubdivision_adjacency h red
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x))
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft y))
  simp only [Equiv.apply_symm_apply] at hs
  exact ((D.sewing red).residualLeft_adjacency x y).symm.trans
    (hs.symm.trans (regularFillingEquiv_adjacency (D.webPrefoam h) H red
      (D.subdivisionCircle red) (D.subdivisionMarks red) _ _))

/-- A crossing from an exterior residual piece through an original
selected interval to a first-input residual piece occurs at the same
actual positions in every closing prefoam (BHPW l.616–627, 774). -/
theorem complementaryTest_next_inputResidual (x : Piece (D.ComplementaryRegular red))
    (y : D.InputResidual red) (a : (D.sewing red).Interval)
    (hx : D.complementaryInputNext red x.val = (D.sewing red).rightPiece a)
    (hy : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      ((D.sewing red).leftPiece a) = y.val.val) :
    D.complementaryTestNext H red (D.complementaryTestPiece h H red x).val =
      (D.closingInputResidual h H red y).val := by
  apply (regularFillingEquiv_adjacency (D.webPrefoam h) H red
    (D.subdivisionCircle red) (D.subdivisionMarks red) _ _).mp
  change next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
    ((D.retainedSubdivision h red).symm
      ((D.sewing red).residualRight (D.complementaryInputEquiv red x))).val =
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft y)).val
  apply (D.retainedSubdivision_adjacency h red _ _).mpr
  simpa only [Equiv.apply_symm_apply] using
    (D.sewing red).residualRight_next_left (D.complementaryInputEquiv red x) y a hx hy

/-- The crossing from a first-input residual piece to an exterior
residual piece is also retained in every actual closing boundary
(BHPW l.616–627, 774). -/
theorem inputResidual_next_complementaryTest (x : D.InputResidual red)
    (y : Piece (D.ComplementaryRegular red)) (a : (D.sewing red).Interval)
    (hx : next F red (D.sewing red).circleLeft (D.sewing red).marksLeft
      x.val.val = (D.sewing red).leftPiece a)
    (hy : D.complementaryInputNext red ((D.sewing red).rightPiece a) = y.val) :
    D.complementaryTestNext H red (D.closingInputResidual h H red x).val =
      (D.complementaryTestPiece h H red y).val := by
  apply (regularFillingEquiv_adjacency (D.webPrefoam h) H red
    (D.subdivisionCircle red) (D.subdivisionMarks red) _ _).mp
  change next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualLeft x)).val =
    ((D.retainedSubdivision h red).symm
      ((D.sewing red).residualRight (D.complementaryInputEquiv red y))).val
  apply (D.retainedSubdivision_adjacency h red _ _).mpr
  simpa only [Equiv.apply_symm_apply] using
    (D.sewing red).residualLeft_next_right x (D.complementaryInputEquiv red y) a hx hy

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
