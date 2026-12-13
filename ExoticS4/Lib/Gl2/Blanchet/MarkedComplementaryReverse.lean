module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBoundaryReverse
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentReverse
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCutSurfaces

/-!
# Complementary components on the actual reflected exterior

The original exterior's complementary support is reflected into the
actual marked boundary of its reversed prefoam. Every maximal interval,
whole circle, endpoint and facet attachment is retained. The whole circles
selected by the first sewing remain separate and unsewn
(BHPW l.597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- The actual reflected marked exterior boundary successor
(BHPW (2.20), l.621–627). -/
abbrev complementaryReverseNext :=
  next G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight

/-- The complementary support at the reflected finite positions of
the actual exterior, with the original whole-circle selection retained
(BHPW l.616–627, 774). -/
def ComplementaryReverseRegular
    (x : Segment G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight) : Prop :=
  D.ComplementaryRegular red
    ((reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight).symm x)

/-- All original complementary pieces occur once in the actual
reflected marking (BHPW (2.20), l.621–627, 774). -/
def complementaryReversePieceEquiv :
    Piece (D.ComplementaryRegular red) ≃ Piece (D.ComplementaryReverseRegular red) :=
  (reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight).subtypeEquiv
    (fun x => (congrArg (D.ComplementaryRegular red)
      ((reverseSegment G red (D.sewing red).circleRight
        (D.sewing red).marksRight).symm_apply_apply x)).to_iff.symm)

/-- A reflected complementary piece is an actual regular piece;
no ordered binding side has become selectable (BHPW l.478–487, 621–627). -/
theorem complementaryReverse_regular (x : Piece (D.ComplementaryRegular red)) :
    IsRegular G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.complementaryReversePieceEquiv red x).val :=
  (reverseSegment_regular G red (D.sewing red).circleRight (D.sewing red).marksRight
    x.val).mpr x.property.1

/-- Every piece of the actual reflected complementary support is
regular (BHPW Figure 1, l.478–487, 621–627). -/
theorem complementaryReverse_regular_support
    (x : Segment G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight)
    (hx : D.ComplementaryReverseRegular red x) :
    IsRegular G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight x :=
  ((reverseSegment G red (D.sewing red).circleRight
    (D.sewing red).marksRight).apply_symm_apply x) ▸
      ((reverseSegment_regular G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((reverseSegment G red (D.sewing red).circleRight
          (D.sewing red).marksRight).symm x)).mpr hx.1)

/-- Reflected complementary adjacency is the actual exterior
predecessor relation, including circle wraparound (BHPW l.621–627, 774). -/
theorem complementaryReverse_adjacency (x y : Piece (D.ComplementaryRegular red)) :
    (D.complementaryInputNext red).symm x.val = y.val ↔
      D.complementaryReverseNext red (D.complementaryReversePieceEquiv red x).val =
        (D.complementaryReversePieceEquiv red y).val :=
  (reverseSegment G red (D.sewing red).circleRight
    (D.sewing red).marksRight).injective.eq_iff.symm.trans
    (congrArg (· = reverseSegment G red (D.sewing red).circleRight
      (D.sewing red).marksRight y.val)
      (reverseSegment_prev G red (D.sewing red).circleRight
        (D.sewing red).marksRight x.val)).to_iff

/-- Maximal complementary intervals on the actual reflected exterior,
starting at the reflected original terminal piece (BHPW l.621–627, 774). -/
def complementaryReverseIntervalEquiv : D.ComplementaryInterval red ≃
    Initial (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red) :=
  (reverseInterval (D.complementaryInputNext red) (D.ComplementaryRegular red)).trans
    (initialEquiv (D.complementaryInputNext red).symm (D.complementaryReverseNext red)
      (D.ComplementaryRegular red) (D.ComplementaryReverseRegular red)
      (D.complementaryReversePieceEquiv red) (D.complementaryReverse_adjacency red))

/-- Terminal pieces in the actual reflected exterior are the
reflections of the original initial pieces (BHPW l.621–627, 774). -/
def complementaryReverseTerminalEquiv : D.ComplementaryInterval red ≃
    Terminal (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red) :=
  terminalEquiv (D.complementaryInputNext red).symm (D.complementaryReverseNext red)
    (D.ComplementaryRegular red) (D.ComplementaryReverseRegular red)
    (D.complementaryReversePieceEquiv red) (D.complementaryReverse_adjacency red)

/-- Actual reflected continuation ends at exactly the original
initial piece, with no lost or added interval (BHPW l.621–627, 774). -/
theorem complementaryReverse_endpoints (a : D.ComplementaryInterval red) :
    endpoints (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
        (D.complementaryReverseIntervalEquiv red a) =
      D.complementaryReverseTerminalEquiv red a := by
  simpa only [complementaryReverseIntervalEquiv, complementaryReverseTerminalEquiv,
    Equiv.trans_apply, reverseInterval,
    Equiv.coe_fn_mk, endpoints_reverse] using
    (endpoints_transport (D.complementaryInputNext red).symm (D.complementaryReverseNext red)
      (D.ComplementaryRegular red) (D.ComplementaryReverseRegular red)
      (D.complementaryReversePieceEquiv red) (D.complementaryReverse_adjacency red)
      (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) a)).symm

/-- Every whole complementary circle is present in the actual
reflected exterior with its entire original support (BHPW l.430–432, 621–627). -/
def complementaryReverseCircleEquiv : D.ComplementaryCircle red ≃
    Circle (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red) :=
  (reverseCircle (D.complementaryInputNext red) (D.ComplementaryRegular red)).trans
    (componentCircleEquiv (D.complementaryInputNext red).symm (D.complementaryReverseNext red)
      (D.ComplementaryRegular red) (D.ComplementaryReverseRegular red)
      (D.complementaryReversePieceEquiv red) (D.complementaryReverse_adjacency red))

/-- The actual original web ends, and the actual regular ports,
reflect with their original edge and opposite orientation
(BHPW l.478–487, 621–627, 774). -/
theorem complementaryReverse_endpoint (x : Piece (D.ComplementaryRegular red)) (b : Bool) :
    endpoint G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
        ⟨(D.complementaryReversePieceEquiv red x).val, D.complementaryReverse_regular red x⟩ b =
      (endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
        ⟨x.val, x.property.1⟩ (!b)).map (fun e => (e.1, !e.2)) :=
  reversePiece_endpoint G red (D.sewing red).circleRight (D.sewing red).marksRight
    ⟨x.val, x.property.1⟩ b

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance complementaryReverseSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–627). -/
local instance complementaryReverseCornerFintype :
    Fintype (G.intervals.Segment red) := Fintype.ofFinite _

/-- Every actual reflected complementary piece has its original
exterior cut-facet attachment (BHPW l.478–487, 621–627, 728–740). -/
theorem complementaryReverse_facet (x : Piece (D.ComplementaryRegular red)) :
    (surface G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
        (.inr (.inr ⟦(D.complementaryReversePieceEquiv red x).val⟧)) =
      (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
        (.inr (.inr ⟦x.val⟧)) :=
  reverseSegment_facet G red (D.sewing red).circleRight (D.sewing red).marksRight x.val

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
