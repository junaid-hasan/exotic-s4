module

public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport
public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualIntervals

/-!
# Maximal complementary intervals and circles in a marked sewing

The unselected regular part of the second input and its actual image in
the marked output have the same maximal oriented intervals and closed
components. Consecutive unselected pieces are included; they are not
assumed separated. This constructs the components needed before reflection
and complementary sewing (BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible) (red : Bool)

/-- All retained second-input regular pieces, with their actual original
positions (BHPW (2.19), l.616–620). -/
abbrev ComplementaryPiece :=
  {x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight //
    x ∉ Set.range (D.sewing red).intervalRight}

/-- The complementary part excludes binding sides and all intervals
already sewn. No condition on adjacency is imposed (BHPW l.616–620, 774). -/
def ComplementaryRegular
    (x : Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) : Prop :=
  IsRegular G red (D.sewing red).circleRight (D.sewing red).marksRight x ∧
    x ∉ Set.range (D.sewing red).rightPiece

/-- The complementary support has exactly the unselected regular pieces
of the original exterior (BHPW l.616–620, 774). -/
def complementaryInputEquiv : Piece (D.ComplementaryRegular red) ≃ D.ComplementaryPiece red where
  toFun x := ⟨⟨x.val, x.property.1⟩,
    fun ⟨a, ha⟩ => x.property.2 ⟨a, congrArg Subtype.val ha⟩⟩
  invFun x := ⟨x.val.val, x.val.property,
    fun ⟨a, ha⟩ => x.property ⟨a, Subtype.ext ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Include every complementary original piece in the actual marked
composite, retaining its oriented position (BHPW l.616–620, 774). -/
def complementaryOutputInclusion : D.ComplementaryPiece red ↪
    Segment (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) where
  toFun x := ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight x)).val
  inj' _ _ hh := (D.sewing red).residualRight.injective
    ((D.retainedSubdivision h red).symm.injective (Subtype.ext hh))

/-- The actual complementary support in the marked output is the image
of all original unselected exterior pieces (BHPW l.616–620, 774). -/
def ComplementaryOutputRegular :
    Segment (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) → Prop :=
  fun x => x ∈ Set.range (D.complementaryOutputInclusion h red)

/-- The complete complementary piece bijection onto the actual marked
output support. Neither a candidate selection nor surjectivity is assumed
(BHPW l.616–620, 774). -/
def complementaryPieceEquiv :
    Piece (D.ComplementaryRegular red) ≃ Piece (D.ComplementaryOutputRegular h red) where
  toFun x := ⟨D.complementaryOutputInclusion h red (D.complementaryInputEquiv red x),
    D.complementaryInputEquiv red x, rfl⟩
  invFun y := (D.complementaryInputEquiv red).symm
    ((Equiv.ofInjective (D.complementaryOutputInclusion h red)
      (D.complementaryOutputInclusion h red).injective).symm y)
  left_inv x := (congrArg (D.complementaryInputEquiv red).symm
    (Equiv.ofInjective_symm_apply (D.complementaryOutputInclusion h red).injective
      (D.complementaryInputEquiv red x))).trans
        ((D.complementaryInputEquiv red).symm_apply_apply x)
  right_inv y := Subtype.ext ((congrArg (D.complementaryOutputInclusion h red)
    ((D.complementaryInputEquiv red).apply_symm_apply
      ((Equiv.ofInjective (D.complementaryOutputInclusion h red)
        (D.complementaryOutputInclusion h red).injective).symm y))).trans
          (Equiv.apply_ofInjective_symm (D.complementaryOutputInclusion h red).injective y))

/-- The complementary support in the output consists only of actual
regular pieces, never binding sides (BHPW Figure 1, l.478–487, 616–620). -/
theorem complementaryOutput_regular
    (x : Piece (D.ComplementaryOutputRegular h red)) :
    IsRegular (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) x.val :=
  x.property.elim (fun y hy => hy ▸
    ((D.retainedSubdivision h red).symm ((D.sewing red).residualRight y)).property)

/-- Complementary adjacency is preserved and reflected in the actual
marked output, including circle wraparound and crossings of sewn ports
(BHPW (2.19), l.616–620, 774). -/
theorem complementaryPieceEquiv_adjacency (x y : Piece (D.ComplementaryRegular red)) :
    next G red (D.sewing red).circleRight (D.sewing red).marksRight x.val = y.val ↔
      next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.complementaryPieceEquiv h red x).val = (D.complementaryPieceEquiv h red y).val := by
  change next G red (D.sewing red).circleRight (D.sewing red).marksRight x.val = y.val ↔
    next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)
      ((D.retainedSubdivision h red).symm
        ((D.sewing red).residualRight (D.complementaryInputEquiv red x))).val =
      ((D.retainedSubdivision h red).symm
        ((D.sewing red).residualRight (D.complementaryInputEquiv red y))).val
  exact ((D.sewing red).residualRight_adjacency
    (D.complementaryInputEquiv red x) (D.complementaryInputEquiv red y)).symm.trans
    (by simpa only [Equiv.apply_symm_apply] using
      (D.retainedSubdivision_adjacency h red
        ((D.retainedSubdivision h red).symm
          ((D.sewing red).residualRight (D.complementaryInputEquiv red x)))
        ((D.retainedSubdivision h red).symm
          ((D.sewing red).residualRight (D.complementaryInputEquiv red y)))).symm)

/-- The original exterior boundary successor (BHPW l.616–620). -/
abbrev complementaryInputNext :=
  next G red (D.sewing red).circleRight (D.sewing red).marksRight

/-- The actual marked composite boundary successor (BHPW l.616–620). -/
abbrev complementaryOutputNext :=
  next (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)

/-- Maximal complementary intervals have the same actual initial pieces
on the exterior and the composite (BHPW l.616–620, 774). -/
def complementaryIntervalEquiv :
    Initial (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      Initial (D.complementaryOutputNext h red) (D.ComplementaryOutputRegular h red) :=
  initialEquiv _ _ _ _ (D.complementaryPieceEquiv h red)
    (D.complementaryPieceEquiv_adjacency h red)

/-- Their actual terminal pieces correspond as well (BHPW l.616–620). -/
def complementaryTerminalEquiv :
    Terminal (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      Terminal (D.complementaryOutputNext h red) (D.ComplementaryOutputRegular h red) :=
  terminalEquiv _ _ _ _ (D.complementaryPieceEquiv h red)
    (D.complementaryPieceEquiv_adjacency h red)

/-- Complementary interval continuation commutes with its transport to
the actual marked composite (BHPW l.616–620, 774). -/
theorem complementary_endpoints (a) :
    D.complementaryTerminalEquiv h red
        (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) a) =
      endpoints (D.complementaryOutputNext h red) (D.ComplementaryOutputRegular h red)
        (D.complementaryIntervalEquiv h red a) :=
  endpoints_transport _ _ _ _ (D.complementaryPieceEquiv h red)
    (D.complementaryPieceEquiv_adjacency h red) a

/-- The number of actual original pieces in each complementary interval
is retained (BHPW l.616–620, 774). -/
theorem complementary_intervalLength (a) :
    intervalLength (D.complementaryInputNext red) (D.ComplementaryRegular red) a =
      intervalLength (D.complementaryOutputNext h red) (D.ComplementaryOutputRegular h red)
        (D.complementaryIntervalEquiv h red a) :=
  intervalLength_transport _ _ _ _ (D.complementaryPieceEquiv h red)
    (D.complementaryPieceEquiv_adjacency h red) a

/-- Every whole complementary circle is retained, including an untouched
original vertex-free circle (BHPW l.430–432, 616–620, 774). -/
def complementaryCircleEquiv :
    Circle (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      Circle (D.complementaryOutputNext h red) (D.ComplementaryOutputRegular h red) :=
  componentCircleEquiv _ _ _ _ (D.complementaryPieceEquiv h red)
    (D.complementaryPieceEquiv_adjacency h red)

/-- Finite ordered sides (BHPW l.478–487). -/
local instance complementarySideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original output segments (BHPW l.616–620). -/
local instance complementaryCornerFintype :
    Fintype ((D.webPrefoam h).intervals.Segment red) := Fintype.ofFinite _

/-- The original complementary piece has exactly its actual sewn facet
attachment in the marked composite (BHPW l.478–487, 616–620, 728–740). -/
theorem complementaryPiece_facet (x : Piece (D.ComplementaryRegular red)) :
    (D.sewing red).remainingFacet
        ((D.sewing red).residualRight (D.complementaryInputEquiv red x)).val =
      (surface (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦(D.complementaryPieceEquiv h red x).val⟧)) := by
  change _ = (surface (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red)).boundary (.inr (.inr ⟦((D.retainedSubdivision h red).symm
      ((D.sewing red).residualRight (D.complementaryInputEquiv red x))).val⟧))
  exact (congrArg (fun z : Piece (D.sewing red).IsRegular =>
    (D.sewing red).remainingFacet z.val)
    ((D.retainedSubdivision h red).apply_symm_apply
      ((D.sewing red).residualRight (D.complementaryInputEquiv red x)))).symm.trans
        (D.retainedSubdivision_facet h red ((D.retainedSubdivision h red).symm
          ((D.sewing red).residualRight (D.complementaryInputEquiv red x))))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
