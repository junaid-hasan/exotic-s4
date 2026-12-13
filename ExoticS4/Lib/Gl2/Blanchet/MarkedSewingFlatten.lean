module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenSelections
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewingSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRemarkingFacets
public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionSum
public import ExoticS4.Lib.Gl2.Blanchet.SewingSubdivisionRelabel

/-!
# Flattening subdivisions on both sides of a marked sewing

Compute both new original-component markings, construct the actual new
sewing, and concatenate the nested positions on both input boundaries.
Selected interval labels and whole-circle labels are retained exactly
(BHPW Figure 1, l.478–487, (2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Actual marked sewing after extra regular marks on both sides are
flattened onto their original components (BHPW (2.19), l.616–620). -/
def flatten : MarkedSewing F G red where
  Circle := D.Circle
  Interval := D.Interval
  circleLeft := D.circleLeft
  circleRight := D.circleRight
  marksLeft := flattenMarks F red D.circleLeft D.marksLeft m
  marksRight := flattenMarks G red D.circleRight D.marksRight n
  intervalLeft := D.intervalLeft.trans (firstFlattenPiece F red D.circleLeft D.marksLeft m)
  intervalRight := D.intervalRight.trans (firstFlattenPiece G red D.circleRight D.marksRight n)
  separatedLeft := firstFlattenPiece_separated F red D.circleLeft D.marksLeft m
    D.intervalLeft D.separatedLeft hm
  separatedRight := firstFlattenPiece_separated G red D.circleRight D.marksRight n
    D.intervalRight D.separatedRight hn

/-- Extra counts on the actual disjoint union of input occurrences
(BHPW (2.19), l.616–620). -/
def extraMarks : D.AllSegment → ℕ :=
  Sum.elim (extraCount F red D.circleLeft D.marksLeft m)
    (extraCount G red D.circleRight D.marksRight n)

include hm hn in
/-- No selected sewing interval receives an extra interior mark
(BHPW (2.19), l.616–620). -/
theorem extraMarks_selected (i : D.Interval ⊕ D.Interval) :
    D.extraMarks m n (D.selection i) = 0 := by
  cases i with
  | inl i => exact (extraCount_regular F red D.circleLeft D.marksLeft m _).trans (hm i)
  | inr i => exact (extraCount_regular G red D.circleRight D.marksRight n _).trans (hn i)

/-- Explicit concatenation of all nested input positions into the
actual new sewing's boundary occurrences (BHPW l.597–620). -/
def flattenAllSegment : RegularSubdivision.Segment (D.extraMarks m n) ≃
    (D.flatten m n hm hn).AllSegment :=
  (RegularSubdivision.sumEquiv (D.extraMarks m n)).trans
    (Equiv.sumCongr (flattenSegment F red D.circleLeft D.marksLeft m)
      (flattenSegment G red D.circleRight D.marksRight n))

/-- Each original selected occurrence becomes its actual new selected
occurrence, with its original interval label (BHPW l.597–620). -/
theorem flattenAllSegment_selected (i : D.Interval ⊕ D.Interval) :
    D.flattenAllSegment m n hm hn
      (RegularSubdivision.first (D.extraMarks m n) (D.selection i)) =
      (D.flatten m n hm hn).selection i := by
  cases i <;> rfl

/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance flattenSewingLeftFintype : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance flattenSewingRightFintype : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _
/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenSewingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

set_option maxHeartbeats 600000 in
-- Comparing the two dependent segment types normalizes both flattened marking counts.
/-- Concatenation preserves input continuation on both actual marked
boundaries (BHPW (2.19), l.616–620). -/
theorem flattenAllSegment_inputNext (x : RegularSubdivision.Segment (D.extraMarks m n)) :
    D.flattenAllSegment m n hm hn
      (RegularSubdivision.next (Equiv.sumCongr (next F red D.circleLeft D.marksLeft)
        (next G red D.circleRight D.marksRight)) (D.extraMarks m n) x) =
      (Equiv.sumCongr (next F red D.circleLeft (D.flatten m n hm hn).marksLeft)
        (next G red D.circleRight (D.flatten m n hm hn).marksRight))
          (D.flattenAllSegment m n hm hn x) := by
  have hs := RegularSubdivision.sumEquiv_next (D.extraMarks m n)
    (next F red D.circleLeft D.marksLeft) (next G red D.circleRight D.marksRight) x
  rcases x with ⟨x | y, i⟩
  · exact (congrArg (Equiv.sumCongr (flattenSegment F red D.circleLeft D.marksLeft m)
      (flattenSegment G red D.circleRight D.marksRight n)) hs).trans
        (congrArg Sum.inl (flattenSegment_next F red D.circleLeft D.marksLeft m ⟨x, i⟩))
  · exact (congrArg (Equiv.sumCongr (flattenSegment F red D.circleLeft D.marksLeft m)
      (flattenSegment G red D.circleRight D.marksRight n)) hs).trans
        (congrArg Sum.inr (flattenSegment_next G red D.circleRight D.marksRight n ⟨y, i⟩))

/-- The image of the original sewing exchange is the actual flattened
selection, including both copies of every interval (BHPW l.597–620). -/
theorem flattenAllSegment_selection :
    (SewingSubdivision.selected D.selection (D.extraMarks m n)).trans
      (D.flattenAllSegment m n hm hn).toEmbedding = (D.flatten m n hm hn).selection :=
  Function.Embedding.ext (D.flattenAllSegment_selected m n hm hn)


end ExoticS4.Gl2.Blanchet.MarkedSewing
