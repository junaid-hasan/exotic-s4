module

public import ExoticS4.Lib.Gl2.Blanchet.EndpointRefinementData
public import ExoticS4.Lib.Gl2.Blanchet.ProtectedCommonRefinement
public import ExoticS4.Lib.Gl2.Blanchet.GlobalMarkedRefinement

/-!
# Two actual refinements through restored common endpoint sets

Construct both extra-subdivision comparisons needed to undo suppression
of marks by another selected family. Their target counts and selected
occurrences agree exactly, independently of the source marking counts
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open IntervalCommonRefinement

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n m : Regular red circle → ℕ)
  (s t : Regular red circle → Finset α)
  (hn : ∀ r, (s r).card = n r + 2) (hm : ∀ r, (t r).card = m r + 2)
  {I J : Regular red circle → Type}
  (ι : ∀ r, I r ↪ Piece (s r)) (κ : ∀ r, J r ↪ Piece (t r))
  (lo hi : Regular red circle → α)
  (hs : ∀ r, Extremes (s r) (lo r) (hi r)) (ht : ∀ r, Extremes (t r) (lo r) (hi r))

/-- Refine the first original marking after restoring its original marks
inside the second family's intervals (BHPW l.616–620). -/
def restoredOriginalLeft : EndpointRefinement α red circle n where
  source := s
  target r := restoredCommonLeft (ι r) (κ r)
  lower := lo
  upper := hi
  source_card := hn
  source_extremes := hs
  target_extremes r := (restoredCommon_extremes (ι r) (κ r) (hs r) (ht r)).1
  subset r := (restoredCommonLeft_subsets (ι r) (κ r)).1

/-- Refine the joint common marking to the same first intermediate
endpoint set (BHPW (2.19), l.616–620). -/
def restoredJointLeft : EndpointRefinement α red circle (commonMarks red circle s t ι κ) where
  source r := commonSuppressed (ι r) (κ r)
  target r := restoredCommonLeft (ι r) (κ r)
  lower := lo
  upper := hi
  source_card := commonMarks_card red circle s t ι κ lo hi hs ht
  source_extremes := common_extremes red circle s t ι κ lo hi hs ht
  target_extremes r := (restoredCommon_extremes (ι r) (κ r) (hs r) (ht r)).1
  subset r := (restoredCommonLeft_subsets (ι r) (κ r)).2

/-- The second original marking has its own intermediate refinement;
no equality of the two independent original counts is needed
(BHPW (2.19), l.616–620). -/
def restoredOriginalRight : EndpointRefinement α red circle m where
  source := t
  target r := restoredCommonRight (ι r) (κ r)
  lower := lo
  upper := hi
  source_card := hm
  source_extremes := ht
  target_extremes r := (restoredCommon_extremes (ι r) (κ r) (hs r) (ht r)).2
  subset r := (restoredCommonRight_subsets (ι r) (κ r)).1

/-- Refine the joint common marking to the second intermediate endpoint
set (BHPW (2.19), l.616–620). -/
def restoredJointRight : EndpointRefinement α red circle (commonMarks red circle s t ι κ) where
  source r := commonSuppressed (ι r) (κ r)
  target r := restoredCommonRight (ι r) (κ r)
  lower := lo
  upper := hi
  source_card := commonMarks_card red circle s t ι κ lo hi hs ht
  source_extremes := common_extremes red circle s t ι κ lo hi hs ht
  target_extremes r := (restoredCommon_extremes (ι r) (κ r) (hs r) (ht r)).2
  subset r := (restoredCommonRight_subsets (ι r) (κ r)).2

/-- Both first-side refinements have exactly the same target marking
(BHPW (2.19), l.616–620). -/
theorem restoredLeft_marks :
    (restoredOriginalLeft red circle n s t hn ι κ lo hi hs ht).marks =
      (restoredJointLeft red circle s t ι κ lo hi hs ht).marks := rfl

/-- Both second-side refinements also have the same target marking
(BHPW (2.19), l.616–620). -/
theorem restoredRight_marks :
    (restoredOriginalRight red circle m s t hm ι κ lo hi hs ht).marks =
      (restoredJointRight red circle s t ι κ lo hi hs ht).marks := rfl

variable (F : WebPrefoam W)

/-- The first original selected intervals survive in the constructed
intermediate marking (BHPW (2.19), l.616–620). -/
theorem restoredOriginalLeft_preserves (r : Regular red circle) (i : I r) :
    (restoredOriginalLeft red circle n s t hn ι κ lo hi hs ht).Preserves F
      (pieceEmbedding F red circle n r (s r) (hn r) (ι r i)) :=
  EndpointRefinement.preserves_pieceEmbedding _ F r _
    (consecutive_restoredCommonLeft (ι r) (κ r) i)

/-- The second original selected intervals survive in their constructed
intermediate marking (BHPW (2.19), l.616–620). -/
theorem restoredOriginalRight_preserves (r : Regular red circle) (j : J r) :
    (restoredOriginalRight red circle m s t hm ι κ lo hi hs ht).Preserves F
      (pieceEmbedding F red circle m r (t r) (hm r) (κ r j)) :=
  EndpointRefinement.preserves_pieceEmbedding _ F r _
    (consecutive_restoredCommonRight (ι r) (κ r) j)

variable (hdisj : ∀ r i j, i ≠ j →
  (joint (ι r) (κ r) i).2 < (joint (ι r) (κ r) j).1 ∨
  (joint (ι r) (κ r) j).2 < (joint (ι r) (κ r) i).1)

/-- The common marking's first-family intervals survive when original
marks are restored (BHPW (2.19), l.616–620). -/
theorem restoredJointLeft_preserves (r : Regular red circle) (i : I r) :
    (restoredJointLeft red circle s t ι κ lo hi hs ht).Preserves F
      (pieceEmbedding F red circle (commonMarks red circle s t ι κ) r
        (commonSuppressed (ι r) (κ r))
        (commonMarks_card red circle s t ι κ lo hi hs ht r)
        (commonSelection (ι r) (κ r) (hdisj r) (.inl i))) :=
  EndpointRefinement.preserves_pieceEmbedding _ F r _
    (consecutive_restoredCommonLeft (ι r) (κ r) i)

/-- The common marking's second-family intervals survive in their own
intermediate refinement (BHPW (2.19), l.616–620). -/
theorem restoredJointRight_preserves (r : Regular red circle) (j : J r) :
    (restoredJointRight red circle s t ι κ lo hi hs ht).Preserves F
      (pieceEmbedding F red circle (commonMarks red circle s t ι κ) r
        (commonSuppressed (ι r) (κ r))
        (commonMarks_card red circle s t ι κ lo hi hs ht r)
        (commonSelection (ι r) (κ r) (hdisj r) (.inr j))) :=
  EndpointRefinement.preserves_pieceEmbedding _ F r _
    (consecutive_restoredCommonRight (ι r) (κ r) j)

/-- Both first-side comparisons select the same actual target occurrence,
with its original endpoint pair and original interval label
(BHPW (2.19), l.616–620). -/
theorem restoredLeft_targetPiece (r : Regular red circle) (i : I r) :
    (restoredOriginalLeft red circle n s t hn ι κ lo hi hs ht).targetPiece F
      (pieceEmbedding F red circle n r (s r) (hn r) (ι r i))
      (restoredOriginalLeft_preserves red circle n s t hn ι κ lo hi hs ht F r i) =
    (restoredJointLeft red circle s t ι κ lo hi hs ht).targetPiece F
      (pieceEmbedding F red circle (commonMarks red circle s t ι κ) r
        (commonSuppressed (ι r) (κ r))
        (commonMarks_card red circle s t ι κ lo hi hs ht r)
        (commonSelection (ι r) (κ r) (hdisj r) (.inl i)))
      (restoredJointLeft_preserves red circle s t ι κ lo hi hs ht F hdisj r i) := by
  exact ((restoredOriginalLeft red circle n s t hn ι κ lo hi hs ht).targetPiece_pieceEmbedding
    F r (ι r i) (consecutive_restoredCommonLeft (ι r) (κ r) i)).trans
      ((restoredJointLeft red circle s t ι κ lo hi hs ht).targetPiece_pieceEmbedding F r
        (commonSelection (ι r) (κ r) (hdisj r) (.inl i))
        (consecutive_restoredCommonLeft (ι r) (κ r) i)).symm

/-- Both second-side comparisons select exactly the same actual target
occurrence, without equating independent original counts
(BHPW (2.19), l.616–620). -/
theorem restoredRight_targetPiece (r : Regular red circle) (j : J r) :
    (restoredOriginalRight red circle m s t hm ι κ lo hi hs ht).targetPiece F
      (pieceEmbedding F red circle m r (t r) (hm r) (κ r j))
      (restoredOriginalRight_preserves red circle m s t hm ι κ lo hi hs ht F r j) =
    (restoredJointRight red circle s t ι κ lo hi hs ht).targetPiece F
      (pieceEmbedding F red circle (commonMarks red circle s t ι κ) r
        (commonSuppressed (ι r) (κ r))
        (commonMarks_card red circle s t ι κ lo hi hs ht r)
        (commonSelection (ι r) (κ r) (hdisj r) (.inr j)))
      (restoredJointRight_preserves red circle s t ι κ lo hi hs ht F hdisj r j) := by
  exact ((restoredOriginalRight red circle m s t hm ι κ lo hi hs ht).targetPiece_pieceEmbedding
    F r (κ r j) (consecutive_restoredCommonRight (ι r) (κ r) j)).trans
      ((restoredJointRight red circle s t ι κ lo hi hs ht).targetPiece_pieceEmbedding F r
        (commonSelection (ι r) (κ r) (hdisj r) (.inr j))
        (consecutive_restoredCommonRight (ι r) (κ r) j)).symm

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
