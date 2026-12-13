module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewingSuppression
public import ExoticS4.Lib.Gl2.Blanchet.SewingSubdivision

/-!
# Boundary subdivision in an actual marked sewing

Subdivide the actual original segment occurrences, leaving the selected
interval interiors unsubdivided, then exchange their selected occurrences.
The resulting actual boundary permutation has exactly the original sewn
circles, with the original sewn facet attachment at every piece
(BHPW l.597–620; F l.1213–1219, 1272–1283).

This comparison concerns the segment occurrences before flattening the
new finite positions into one marking of each original edge or circle.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red) (n : D.AllSegment → ℕ)
  (hn : ∀ i, n (D.selection i) = 0)

/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance markedSubdivisionLeftFintype : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance markedSubdivisionRightFintype : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _
/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance markedSubdivisionSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

/-- Actual sewing after inserting the extra input boundary marks.
The exchange is defined on the selected original occurrences
(BHPW l.597–620). -/
def subdividedSewnNext : Equiv.Perm (RegularSubdivision.Segment n) :=
  SewingSubdivision.refinedNext
    (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)) D.selection (Equiv.sumComm _ _) n

/-- The sewing exchange on the actual original occurrences is exactly
the original marked sewing permutation (BHPW l.597–620). -/
theorem originalSewnNext_eq : SewingSubdivision.sewnNext
    (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)) D.selection (Equiv.sumComm _ _) =
      D.sewnNext := by
  unfold SewingSubdivision.sewnNext sewnNext PartialSewing.next PartialSewing.exchange
  exact congrArg (fun t : Equiv.Perm D.AllSegment => t.trans
    (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)))
        (SewingSubdivision.viaEmbedding_decidableEq D.selection (Equiv.sumComm _ _) _ _)

include hn in
/-- Subdividing actual input occurrences and then sewing is exactly
the subdivision of the original sewn boundary successor (BHPW l.597–620). -/
theorem subdividedSewnNext_eq (x : RegularSubdivision.Segment n) :
    D.subdividedSewnNext n x = RegularSubdivision.next D.sewnNext n x := by
  simpa only [D.originalSewnNext_eq, subdividedSewnNext] using SewingSubdivision.refinedNext_eq
    (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
      (next G red D.circleRight D.marksRight)) D.selection (Equiv.sumComm _ _) n hn x

/-- Every actual sewn boundary circle survives extra input subdivision
away from selected interval interiors (BHPW l.597–620). -/
def subdividedSewnCircleEquiv : BoundaryCycles (D.subdividedSewnNext n) ≃
    BoundaryCycles D.sewnNext :=
  (BoundaryCycles.congr _ _ (Equiv.refl _) (D.subdividedSewnNext_eq n hn)).trans
    (RegularSubdivision.circleEquiv D.sewnNext n)

/-- Every actual subdivided piece retains its original sewn boundary
circle (BHPW l.597–620). -/
@[simp] theorem subdividedSewnCircleEquiv_mk (x : RegularSubdivision.Segment n) :
    D.subdividedSewnCircleEquiv n hn ⟦x⟧ = ⟦x.1⟧ := rfl

/-- The transported boundary circle has precisely the sewn facet of
the original segment occurrence, including every ordered binding side
(BHPW Figure 1, l.478–487, l.597–620). -/
theorem subdividedSewnCircleEquiv_facet (x : RegularSubdivision.Segment n) :
    D.sewnSurface.boundary (.inr (D.subdividedSewnCircleEquiv n hn ⟦x⟧)) =
      PartialSewing.segmentFacet D.leftPiece D.rightPiece D.leftSurface D.rightSurface x.1 := rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing
