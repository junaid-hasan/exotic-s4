module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRefinementPositions

/-!
# Endpoint data for actual boundary refinements

An endpoint refinement records the original finite positions and a larger
endpoint set with the same extremes. All extra counts, their concatenation
and the selected target pieces are derived from these data
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable (α : Type) [LinearOrder α] {W : BicoloredWeb} (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)

/-- A refinement of actual ordered endpoint locations on every regular
component, retaining the original extremes (BHPW l.616–620). -/
structure EndpointRefinement where
  /-- Original endpoint locations in their induced orientation. -/
  source : Regular red circle → Finset α
  /-- Refined endpoint locations in the same orientation. -/
  target : Regular red circle → Finset α
  /-- Original initial endpoint on each component. -/
  lower : Regular red circle → α
  /-- Original terminal endpoint on each component. -/
  upper : Regular red circle → α
  /-- The source locations present the original marked pieces. -/
  source_card : ∀ r, (source r).card = n r + 2
  /-- The source locations have the specified extremes. -/
  source_extremes : ∀ r, Extremes (source r) (lower r) (upper r)
  /-- The target retains the same extremes. -/
  target_extremes : ∀ r, Extremes (target r) (lower r) (upper r)
  /-- Every original endpoint is retained. -/
  subset : ∀ r, source r ⊆ target r

namespace EndpointRefinement

variable {α red circle n} (P : EndpointRefinement α red circle n)

/-- The refined marking count is computed from actual endpoint locations
(BHPW (2.19), l.616–620). -/
def marks (r : Regular red circle) : ℕ := (P.target r).card - 2

/-- Both extremes ensure the computed refined count accounts for every
endpoint (BHPW (2.19), l.616–620). -/
theorem target_card (r : Regular red circle) : (P.target r).card = P.marks r + 2 :=
  (Nat.sub_add_cancel (extremes_card (P.target_extremes r))).symm

variable (F : WebPrefoam W)

/-- The actual extra marking counts, with no selected-interval or output
comparison supplied as an input (BHPW l.616–620). -/
def extra : RegularPiece F red circle n → ℕ :=
  endpointExtra F red circle n P.marks P.source P.target P.source_card P.target_card P.subset

/-- Concatenation computes precisely the prescribed target marking
(BHPW (2.19), l.616–620). -/
theorem flattenMarks_extra : flattenMarks F red circle n (P.extra F) = P.marks :=
  flattenMarks_endpointExtra F red circle n P.marks P.source P.target P.source_card
    P.target_card P.subset P.lower P.upper P.source_extremes P.target_extremes

/-- The actual source endpoint pair of an original regular occurrence
(BHPW (2.19), l.616–620). -/
def originalPiece (x : RegularPiece F red circle n) :
    (r : Regular red circle) × Piece (P.source r) :=
  (endpointPieceEquiv F red circle n P.source P.source_card).symm x

/-- Endpoint coordinates recover an actual source closed piece exactly
(BHPW (2.19), l.616–620). -/
theorem originalPiece_pieceEmbedding (r : Regular red circle) (x : Piece (P.source r)) :
    P.originalPiece F (pieceEmbedding F red circle n r (P.source r) (P.source_card r) x) =
      ⟨r, x⟩ :=
  (endpointPieceEquiv F red circle n P.source P.source_card).symm_apply_apply ⟨r, x⟩

/-- A selected interval survives if its same two actual endpoint values
are consecutive in the target set (BHPW (2.19), l.616–620). -/
def Preserves (x : RegularPiece F red circle n) : Prop :=
  Consecutive (P.target (P.originalPiece F x).1)
    (P.originalPiece F x).2.val.1 (P.originalPiece F x).2.val.2

/-- Surviving closed endpoint pairs give preserved actual occurrences
(BHPW (2.19), l.616–620). -/
theorem preserves_pieceEmbedding (r : Regular red circle) (x : Piece (P.source r))
    (hc : Consecutive (P.target r) x.val.1 x.val.2) :
    P.Preserves F (pieceEmbedding F red circle n r (P.source r) (P.source_card r) x) := by
  unfold Preserves
  rw [P.originalPiece_pieceEmbedding]
  exact hc

/-- A surviving interval's actual target occurrence (BHPW l.616–620). -/
def targetPiece (x : RegularPiece F red circle n) (hc : P.Preserves F x) :
    RegularPiece F red circle P.marks :=
  let p := P.originalPiece F x
  pieceEmbedding F red circle P.marks p.1 (P.target p.1) (P.target_card p.1) ⟨p.2.val, hc⟩

/-- Equal original occurrences give equal actual target occurrences,
independently of the proofs of preservation (BHPW l.616–620). -/
theorem targetPiece_congr {x y : RegularPiece F red circle n} (h : x = y)
    (hx : P.Preserves F x) (hy : P.Preserves F y) :
    P.targetPiece F x hx = P.targetPiece F y hy := by
  subst y
  rfl

set_option maxHeartbeats 800000 in
-- Comparing the dependent endpoint coordinates normalizes both inverse finite reindexings.
/-- The selected target occurrence uses exactly the source interval's
endpoint pair (BHPW (2.19), l.616–620). -/
theorem targetPiece_pieceEmbedding (r : Regular red circle) (x : Piece (P.source r))
    (hc : Consecutive (P.target r) x.val.1 x.val.2) :
    P.targetPiece F (pieceEmbedding F red circle n r (P.source r) (P.source_card r) x)
      (P.preserves_pieceEmbedding F r x hc) =
        pieceEmbedding F red circle P.marks r (P.target r) (P.target_card r) ⟨x.val, hc⟩ := by
  let S := {p : (r : Regular red circle) × Piece (P.source r) //
    Consecutive (P.target p.1) p.2.val.1 p.2.val.2}
  let a : S := ⟨P.originalPiece F
    (pieceEmbedding F red circle n r (P.source r) (P.source_card r) x),
    P.preserves_pieceEmbedding F r x hc⟩
  let b : S := ⟨⟨r, x⟩, hc⟩
  have he : a = b := Subtype.ext (P.originalPiece_pieceEmbedding F r x)
  exact congrArg (fun p : S => pieceEmbedding F red circle P.marks p.val.1
    (P.target p.val.1) (P.target_card p.val.1) ⟨p.val.2.val, p.property⟩) he

/-- No extra mark is inserted into any surviving selected interval
(BHPW (2.19), l.616–620). -/
theorem extra_zero (x : RegularPiece F red circle n) (hc : P.Preserves F x) :
    P.extra F x = 0 := by
  have he := (endpointPieceEquiv F red circle n P.source P.source_card).apply_symm_apply x
  change endpointPieceEquiv F red circle n P.source P.source_card
    (P.originalPiece F x) = x at he
  rw [← he]
  exact endpointExtra_zero F red circle n P.marks P.source P.target P.source_card P.target_card
    P.subset (P.originalPiece F x).1 (P.originalPiece F x).2 hc

/-- After the computed count equality is transported, each surviving
selected occurrence is exactly its prescribed target occurrence
(BHPW (2.19), l.616–620). -/
theorem firstFlattenPiece_targetPiece (x : RegularPiece F red circle n)
    (hc : P.Preserves F x) :
    markingPieceEquiv F red circle (P.flattenMarks_extra F)
      (firstFlattenPiece F red circle n (P.extra F) x) = P.targetPiece F x hc := by
  have he := (endpointPieceEquiv F red circle n P.source P.source_card).apply_symm_apply x
  change endpointPieceEquiv F red circle n P.source P.source_card
    (P.originalPiece F x) = x at he
  exact (congrArg (fun y => markingPieceEquiv F red circle (P.flattenMarks_extra F)
    (firstFlattenPiece F red circle n (P.extra F) y)) he).symm.trans
      (endpointRefinementPiece_selected F red circle n P.marks P.source P.target P.source_card
        P.target_card P.subset P.lower P.upper P.source_extremes P.target_extremes
        (P.originalPiece F x).1 (P.originalPiece F x).2 hc)

end EndpointRefinement

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
