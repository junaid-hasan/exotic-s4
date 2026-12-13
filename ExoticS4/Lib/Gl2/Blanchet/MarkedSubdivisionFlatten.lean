module

public import ExoticS4.Lib.Gl2.Blanchet.SubdivisionFlatten
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionPositions
public import ExoticS4.Lib.Gl2.Blanchet.RegularSubdivisionReverse

/-!
# Flattening actual marked prefoam boundaries

Extra marks are allowed on regular pieces only. Concatenating them gives
one computed marking on every original regular edge or circle and fixes
all ordered binding occurrences (BHPW Figure 1, l.478–487, (2.19),
l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (m : RegularPiece F red circle n → ℕ)

/-- Extend extra regular marking counts by zero on every ordered
binding occurrence (BHPW Figure 1, l.478–487, l.616–620). -/
def extraCount : Segment F red circle n → ℕ
  | ⟨.inl (.inl _), _⟩ => 0
  | ⟨.inl (.inr e), i⟩ => m ⟨⟨.inl (.inr e), i⟩, trivial⟩
  | ⟨.inr c, i⟩ => m ⟨⟨.inr c, i⟩, trivial⟩

/-- Compute the single new marking on each original regular component
(BHPW (2.19), l.616–620). -/
def flattenMarks (r : Regular red circle) : ℕ :=
  n r + ∑ i : Fin (n r + 1), m ((regularPieceEquiv F red circle n).symm ⟨r, i⟩)

/-- The generic flattened counts are exactly the counts of the actual
new marking, with no extra binding marks (BHPW l.478–487, l.616–620). -/
theorem flattenMarks_count :
    RegularSubdivision.flattenCount (count F red circle n) (extraCount F red circle n m) =
      count F red circle (flattenMarks F red circle n m) := by
  funext a
  rcases a with (s | e) | c
  all_goals simp [RegularSubdivision.flattenCount, count, extraCount, flattenMarks,
    regularPieceEquiv]
  all_goals rfl

/-- Concatenate the nested pieces into the actual new boundary marking
(BHPW (2.19), l.616–620). -/
def flattenSegment : RegularSubdivision.Segment (extraCount F red circle n m) ≃
    Segment F red circle (flattenMarks F red circle n m) :=
  (RegularSubdivision.flatten (count F red circle n) (extraCount F red circle n m)).trans
    (RegularSubdivision.countEquiv _ (flattenMarks_count F red circle n m))

/-- Flattening retains the original corner segment or regular circle
(BHPW Figure 1, l.478–487, l.616–620). -/
@[simp] theorem flattenSegment_component
    (x : RegularSubdivision.Segment (extraCount F red circle n m)) :
    (flattenSegment F red circle n m x).1 = x.1.1 := rfl

/-- The flattened position has the explicit oriented concatenation index
(BHPW (2.19), l.616–620). -/
theorem flattenSegment_position
    (x : RegularSubdivision.Segment (extraCount F red circle n m)) :
    (flattenSegment F red circle n m x).2.val =
      (RegularSubdivision.flattenPosition (count F red circle n)
        (extraCount F red circle n m) x.1.1 ⟨x.1.2, x.2⟩).val := rfl

/-- Only pieces of an original regular edge or circle are regular
before and after flattening (BHPW Figure 1, l.478–487, l.616–620). -/
theorem flattenSegment_regular
    (x : RegularSubdivision.Segment (extraCount F red circle n m)) :
    IsRegular F red circle (flattenMarks F red circle n m)
      (flattenSegment F red circle n m x) ↔ IsRegular F red circle n x.1 := by
  rcases x with ⟨⟨(s | e) | c, i⟩, j⟩ <;> rfl

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.616–620). -/
local instance flattenCornerFintype : Fintype (F.intervals.Segment red) := Fintype.ofFinite _
/-- Finite unselected regular circles (BHPW l.430–432, l.616–620). -/
local instance flattenCircleFintype : Fintype (UnselectedCircle red circle) := Fintype.ofFinite _

/-- Finite actual marked segments (BHPW l.616–620). -/
local instance flattenNestedSegmentFintype : Fintype (Segment F red circle n) :=
  Fintype.ofFinite _

/-- Flattening conjugates the actual marked-boundary successor
(BHPW (2.19), l.616–620). -/
theorem flattenSegment_next
    (x : RegularSubdivision.Segment (extraCount F red circle n m)) :
    flattenSegment F red circle n m
      (RegularSubdivision.next (next F red circle n) (extraCount F red circle n m) x) =
      next F red circle (flattenMarks F red circle n m)
        (flattenSegment F red circle n m x) :=
  (congrArg (RegularSubdivision.countEquiv _ (flattenMarks_count F red circle n m))
    (RegularSubdivision.flatten_next (count F red circle n) (extraCount F red circle n m)
      (baseNext F red circle) x)).trans
    (RegularSubdivision.countEquiv_next (baseNext F red circle) _
      (flattenMarks_count F red circle n m) _)

variable [Fintype C]

/-- Every flattened piece retains its actual original cut-facet
attachment, including all ordered binding sides (BHPW l.478–487, l.616–620). -/
theorem surface_flattenSegment
    (x : RegularSubdivision.Segment (extraCount F red circle n m)) :
    (surface F red circle (flattenMarks F red circle n m)).boundary
        (.inr (.inr ⟦flattenSegment F red circle n m x⟧)) =
      (surface F red circle n).boundary (.inr (.inr ⟦x.1⟧)) := by
  rcases x with ⟨⟨a | c, i⟩, j⟩
  · exact (surface_boundary_segment F red circle (flattenMarks F red circle n m) a _).trans
      (surface_boundary_segment F red circle n a i).symm
  · exact (surface_boundary_circle_piece F red circle (flattenMarks F red circle n m) c _).trans
      (surface_boundary_circle_piece F red circle n c i).symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
