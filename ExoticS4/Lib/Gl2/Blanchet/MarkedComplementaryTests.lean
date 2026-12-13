module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryComponents
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRegularFillingTransport

/-!
# Complementary components in arbitrary closing prefoams

Transport the complementary regular part to any actual prefoam on the
marked composite's output web. No equality of binding matchings, facet
genera, dots or attachments is required (BHPW l.616–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- The complementary regular piece at the same oriented boundary
position of an arbitrary closing prefoam (BHPW l.616–627, 774). -/
def complementaryTestPiece (x : Piece (D.ComplementaryRegular red)) :
    RegularPiece H red (D.subdivisionCircle red) (D.subdivisionMarks red) :=
  regularFillingEquiv (D.webPrefoam h) H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    ⟨(D.complementaryPieceEquiv h red x).val,
      D.complementaryOutput_regular h red (D.complementaryPieceEquiv h red x)⟩

/-- Include every original complementary regular piece in the actual
closing test, with no proposed selection assumed (BHPW l.616–627, 774). -/
def complementaryTestInclusion : Piece (D.ComplementaryRegular red) ↪
    Segment H red (D.subdivisionCircle red) (D.subdivisionMarks red) where
  toFun x := (D.complementaryTestPiece h H red x).val
  inj' _ _ hh := (D.complementaryPieceEquiv h red).injective
    (Subtype.ext (congrArg (fun z : RegularPiece (D.webPrefoam h) red
      (D.subdivisionCircle red) (D.subdivisionMarks red) => z.val)
      ((regularFillingEquiv (D.webPrefoam h) H red (D.subdivisionCircle red)
        (D.subdivisionMarks red)).injective (Subtype.ext hh))))

/-- The complete complementary support in the actual closing test
(BHPW l.616–627, 774). -/
def ComplementaryTestRegular :
    Segment H red (D.subdivisionCircle red) (D.subdivisionMarks red) → Prop :=
  fun x => x ∈ Set.range (D.complementaryTestInclusion h H red)

/-- Every original complementary piece occurs exactly once in the
actual closing test (BHPW l.616–627, 774). -/
def complementaryTestEquiv :
    Piece (D.ComplementaryRegular red) ≃ Piece (D.ComplementaryTestRegular h H red) :=
  Equiv.ofInjective (D.complementaryTestInclusion h H red)
    (D.complementaryTestInclusion h H red).injective

/-- The complementary test bijection uses the actual original position
(BHPW l.616–627, 774). -/
@[simp] theorem complementaryTestEquiv_val (x : Piece (D.ComplementaryRegular red)) :
    (D.complementaryTestEquiv h H red x).val =
      (D.complementaryTestPiece h H red x).val :=
  congrArg Subtype.val (Equiv.ofInjective_apply (D.complementaryTestInclusion h H red)
    (D.complementaryTestInclusion h H red).injective x)

/-- The actual closing test retains every complementary regular
adjacency, regardless of its binding matching (BHPW l.616–627, 774). -/
theorem complementaryTestEquiv_adjacency (x y : Piece (D.ComplementaryRegular red)) :
    D.complementaryInputNext red x.val = y.val ↔
      next H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.complementaryTestEquiv h H red x).val = (D.complementaryTestEquiv h H red y).val := by
  rw [D.complementaryTestEquiv_val, D.complementaryTestEquiv_val]
  exact (D.complementaryPieceEquiv_adjacency h red x y).trans
    (regularFillingEquiv_adjacency (D.webPrefoam h) H red (D.subdivisionCircle red)
      (D.subdivisionMarks red)
      ⟨(D.complementaryPieceEquiv h red x).val,
        D.complementaryOutput_regular h red (D.complementaryPieceEquiv h red x)⟩
      ⟨(D.complementaryPieceEquiv h red y).val,
        D.complementaryOutput_regular h red (D.complementaryPieceEquiv h red y)⟩)

/-- The actual closing test boundary successor (BHPW l.616–627). -/
abbrev complementaryTestNext :=
  next H red (D.subdivisionCircle red) (D.subdivisionMarks red)

/-- Maximal complementary intervals are constructed in the actual
closing test, with all internal original marks retained in their support
(BHPW l.616–627, 774). -/
def complementaryTestIntervalEquiv :
    Initial (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      Initial (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) :=
  initialEquiv _ _ _ _ (D.complementaryTestEquiv h H red)
    (D.complementaryTestEquiv_adjacency h H red)

/-- Every complementary whole circle is constructed in the arbitrary
actual closing test (BHPW l.430–432, 616–627, 774). -/
def complementaryTestCircleEquiv :
    Circle (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      Circle (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) :=
  componentCircleEquiv _ _ _ _ (D.complementaryTestEquiv h H red)
    (D.complementaryTestEquiv_adjacency h H red)

/-- The actual closing-test piece has exactly the same original web
endpoints as its occurrence in the marked composite (BHPW l.616–627, 774). -/
theorem complementaryTestPiece_endpoint (x : Piece (D.ComplementaryRegular red)) (b : Bool) :
    endpoint H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.complementaryTestPiece h H red x) b =
      endpoint (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        ⟨(D.complementaryPieceEquiv h red x).val,
          D.complementaryOutput_regular h red (D.complementaryPieceEquiv h red x)⟩ b :=
  regularFillingEquiv_endpoint (D.webPrefoam h) H red (D.subdivisionCircle red)
    (D.subdivisionMarks red) _ b

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
