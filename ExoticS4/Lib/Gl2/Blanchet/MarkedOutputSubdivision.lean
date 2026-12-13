module

public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivisionTransport
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions
public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebPrefoam

/-!
# Actual marked subdivisions of open composite prefoams

Construct marked points on every maximal output regular interval and
circle so that its marked regular pieces are bijective with all retained
original regular pieces. The construction applies to arbitrary marked
common open webs (BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- All regular circles are retained in the marked output subdivision
(BHPW (2.19), l.616–620). -/
def subdivisionCircle (red : Bool) : Empty ↪ D.outputWeb.CircleOf red :=
  Function.Embedding.ofIsEmpty

/-- Retaining all output circles leaves their actual index unchanged
(BHPW (2.19), l.616–620). -/
def subdivisionCircleEquiv (red : Bool) :
    UnselectedCircle red (D.subdivisionCircle red) ≃ D.outputWeb.CircleOf red where
  toFun := Subtype.val
  invFun c := ⟨c, fun ⟨e, _⟩ => Empty.elim e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regular components of the output are exactly the maximal
intervals and closed regular components of its retained original pieces
(BHPW (2.19), l.616–620). -/
def subdivisionRegularEquiv (red : Bool) :
    Regular red (D.subdivisionCircle red) ≃
      (D.sewing red).RegularInitial ⊕ (D.sewing red).RegularCircle :=
  Equiv.sumCongr (D.outputEdgeEquiv red)
    ((D.subdivisionCircleEquiv red).trans (D.outputCircleEquiv red))

/-- The constructed number of marked points on each actual output
regular component (BHPW (2.19), l.616–620). -/
def subdivisionMarks (red : Bool) : Regular red (D.subdivisionCircle red) → ℕ :=
  Sum.elim
    (RegularContinuation.edgeMarks (D.sewing red).remainingNext (D.sewing red).IsRegular)
    (RegularContinuation.circleMarks (D.sewing red).remainingNext (D.sewing red).IsRegular) ∘
      D.subdivisionRegularEquiv red

/-- The actual marked piece at a regular component and oriented position
of the output prefoam (BHPW (2.19), l.616–620). -/
abbrev subdivisionPiece (h : D.Compatible) (red : Bool)
    (r : Regular red (D.subdivisionCircle red)) (i : Fin (D.subdivisionMarks red r + 1)) :=
  (regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red)).symm ⟨r, i⟩

/-- The marked regular pieces of the actual output prefoam are precisely
all retained original regular pieces, with their oriented finite
positions constructed rather than assumed (BHPW (2.19), l.616–620). -/
def retainedSubdivision (h : D.Compatible) (red : Bool) :
    RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red) ≃
      RegularContinuation.Piece (D.sewing red).IsRegular :=
  (regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
    (D.subdivisionMarks red)).trans
    ((Equiv.sigmaCongrLeft (β := fun r => Fin (Sum.elim
      (RegularContinuation.edgeMarks (D.sewing red).remainingNext (D.sewing red).IsRegular)
      (RegularContinuation.circleMarks (D.sewing red).remainingNext
        (D.sewing red).IsRegular) r + 1))
      (D.subdivisionRegularEquiv red)).trans
      ((Equiv.sumSigmaDistrib _).trans
        (RegularContinuation.subdivision (D.sewing red).remainingNext (D.sewing red).IsRegular)))

/-- An output edge position is its actual retained oriented interval
piece (BHPW (2.19), l.616–620). -/
@[simp] theorem retainedSubdivision_edge (h : D.Compatible) (red : Bool)
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red})
    (i : Fin (D.subdivisionMarks red (.inl e) + 1)) :
    D.retainedSubdivision h red
      ((regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red)).symm ⟨.inl e, i⟩) =
      RegularContinuation.subdivision (D.sewing red).remainingNext (D.sewing red).IsRegular
        (.inl ⟨D.outputEdgeEquiv red e, i⟩) := rfl

/-- An output circle position is its actual retained oriented closed
regular piece (BHPW (2.19), l.616–620). -/
@[simp] theorem retainedSubdivision_circle (h : D.Compatible) (red : Bool)
    (c : UnselectedCircle red (D.subdivisionCircle red))
    (i : Fin (D.subdivisionMarks red (.inr c) + 1)) :
    D.retainedSubdivision h red
      ((regularPieceEquiv (D.webPrefoam h) red (D.subdivisionCircle red)
        (D.subdivisionMarks red)).symm ⟨.inr c, i⟩) =
      RegularContinuation.subdivision (D.sewing red).remainingNext (D.sewing red).IsRegular
        (.inr ⟨D.outputCircleEquiv red c.val, i⟩) := rfl

/-- The first marked position retains the actual original initial
interface of the output edge (BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem retainedSubdivision_initial (h : D.Compatible) (red : Bool)
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :
    D.retainedSubdivision h red (D.subdivisionPiece h red (.inl e) 0) =
      (D.outputEdgeEquiv red e).val :=
  RegularContinuation.subdivision_initial (D.sewing red).remainingNext
    (D.sewing red).IsRegular (D.outputEdgeEquiv red e)

/-- The last marked position retains the actual original terminal
interface of the output edge (BHPW Figure 1, l.478–487, 616–620). -/
theorem retainedSubdivision_terminal (h : D.Compatible) (red : Bool)
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :
    D.retainedSubdivision h red
      (D.subdivisionPiece h red (.inl e) (Fin.last (D.subdivisionMarks red (.inl e)))) =
      ((D.sewing red).regularEndpoints (D.outputEdgeEquiv red e)).val :=
  RegularContinuation.subdivision_terminal (D.sewing red).remainingNext
    (D.sewing red).IsRegular (D.outputEdgeEquiv red e)

/-- Ordered binding sides of the actual output are finite
(BHPW Figure 1, l.478–487). -/
local instance subdivisionSideFintype (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Original output corner segments are finite (BHPW l.616–620). -/
local instance subdivisionCornerFintype (h : D.Compatible) (red : Bool) :
    Fintype ((D.webPrefoam h).intervals.Segment red) := Fintype.ofFinite _

/-- Transport retains the actual cut-facet attachment of every regular
piece of the marked output prefoam (BHPW l.458–487, 616–620, 728–740). -/
theorem retainedSubdivision_facet (h : D.Compatible) (red : Bool)
    (x : RegularPiece (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)) :
    (D.sewing red).remainingFacet (D.retainedSubdivision h red x).val =
      (surface (D.webPrefoam h) red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦x.val⟧)) := by
  rcases x with ⟨⟨((s | e) | c), i⟩, hx⟩
  · exact False.elim hx
  · exact (RegularContinuation.subdivision_interval_preserves
      (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.sewing red).remainingFacet (D.sewing red).remainingFacet_next
      (D.outputEdgeEquiv red e) i).trans
        ((surface_boundary_segment (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red) (.inr e) i).trans (D.outputSurface_cornerEdge h red e)).symm
  · exact (RegularContinuation.subdivision_circle_preserves
      (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.sewing red).remainingFacet (D.sewing red).remainingFacet_next
      (D.outputCircleEquiv red c.val) i).trans
        ((surface_boundary_circle_piece (D.webPrefoam h) red (D.subdivisionCircle red)
          (D.subdivisionMarks red) c i).trans (D.outputSurface_regularCircle h red c.val)).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
