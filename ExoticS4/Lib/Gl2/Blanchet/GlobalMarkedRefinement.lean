module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComponentSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.IntervalRefinementExtremes

/-!
# Protected common subdivisions of the full regular boundary

Independent endpoint sets are combined on every original edge and circle.
The new marked counts are constructed, not assumed. Both original families
are selected simultaneously and separated in the actual marked boundary,
including cyclic continuation at the chosen circle cuts
(BHPW (2.19), l.616–620; F l.1213–1219, 1272–1283).

This constructs a common marked presentation from ordered endpoint data.
It does not yet identify the sewn prefoams before and after removing
redundant interior marks.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.IntervalCommonRefinement

open WebPrefoam.MarkedBoundary

variable {α : Type} [LinearOrder α] {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red)
  (s t : Regular red circle → Finset α)
  {I J : Regular red circle → Type}
  (ι : ∀ r, I r ↪ Piece (s r)) (κ : ∀ r, J r ↪ Piece (t r))

/-- The number of marks on each original regular component is determined
by its actual protected endpoint set (BHPW (2.19), l.616–620). -/
def commonMarks (r : Regular red circle) : ℕ :=
  (commonSuppressed (ι r) (κ r)).card - 2

/-- The original two extremes survive on every component
(BHPW (2.19), l.616–620). -/
theorem common_extremes (a b : Regular red circle → α)
    (hs : ∀ r, Extremes (s r) (a r) (b r)) (ht : ∀ r, Extremes (t r) (a r) (b r))
    (r : Regular red circle) : Extremes (commonSuppressed (ι r) (κ r)) (a r) (b r) :=
  extremes_suppress (extremes_common (hs r) (ht r)) (joint (ι r) (κ r)) (joint_mem _ _)

/-- The constructed count accounts for every actual endpoint. This also
covers components with no selected intervals (BHPW l.616–620). -/
theorem commonMarks_card (a b : Regular red circle → α)
    (hs : ∀ r, Extremes (s r) (a r) (b r)) (ht : ∀ r, Extremes (t r) (a r) (b r))
    (r : Regular red circle) :
    (commonSuppressed (ι r) (κ r)).card = commonMarks red circle s t ι κ r + 2 :=
  (Nat.sub_add_cancel (extremes_card (common_extremes red circle s t ι κ a b hs ht r))).symm

/-- Both original families on the entire regular boundary, embedded into
one actual marked subdivision without changing their closed endpoints
(BHPW (2.19), l.616–620). -/
def globalCommonSelection (a b : Regular red circle → α)
    (hs : ∀ r, Extremes (s r) (a r) (b r)) (ht : ∀ r, Extremes (t r) (a r) (b r))
    (hdisj : ∀ r i j, i ≠ j →
      (joint (ι r) (κ r) i).2 < (joint (ι r) (κ r) j).1 ∨
      (joint (ι r) (κ r) j).2 < (joint (ι r) (κ r) i).1) :
    ((r : Regular red circle) × (I r ⊕ J r)) ↪
      RegularPiece F red circle (commonMarks red circle s t ι κ) :=
  endpointSelection F red circle (commonMarks red circle s t ι κ)
    (fun r => commonSuppressed (ι r) (κ r))
    (commonMarks_card red circle s t ι κ a b hs ht)
    (fun r => commonSelection (ι r) (κ r) (hdisj r))

/-- The global common marking retains each original regular component
(BHPW (2.19), l.616–620). -/
theorem globalCommonSelection_component (a b : Regular red circle → α)
    (hs : ∀ r, Extremes (s r) (a r) (b r)) (ht : ∀ r, Extremes (t r) (a r) (b r))
    (hdisj : ∀ r i j, i ≠ j →
      (joint (ι r) (κ r) i).2 < (joint (ι r) (κ r) j).1 ∨
      (joint (ι r) (κ r) j).2 < (joint (ι r) (κ r) i).1)
    (x : (r : Regular red circle) × (I r ⊕ J r)) :
    (regularPieceEquiv F red circle (commonMarks red circle s t ι κ)
      (globalCommonSelection F red circle s t ι κ a b hs ht hdisj x)).1 = x.1 :=
  endpointSelection_component F red circle (commonMarks red circle s t ι κ)
    (fun r => commonSuppressed (ι r) (κ r))
    (commonMarks_card red circle s t ι κ a b hs ht)
    (fun r => commonSelection (ι r) (κ r) (hdisj r)) x

/-- The two original families are separated globally. The only circle
condition concerns the original terminal and initial endpoint values,
rather than an assumed separation in the constructed subdivision
(BHPW (2.19), l.616–620). -/
theorem globalCommonSelection_separated (a b : Regular red circle → α)
    (hs : ∀ r, Extremes (s r) (a r) (b r)) (ht : ∀ r, Extremes (t r) (a r) (b r))
    (hdisj : ∀ r i j, i ≠ j →
      (joint (ι r) (κ r) i).2 < (joint (ι r) (κ r) j).1 ∨
      (joint (ι r) (κ r) j).2 < (joint (ι r) (κ r) i).1)
    (hwrap : ∀ c i j, (joint (ι (.inr c)) (κ (.inr c)) i).2 = b (.inr c) →
      (joint (ι (.inr c)) (κ (.inr c)) j).1 ≠ a (.inr c))
    (x y : (r : Regular red circle) × (I r ⊕ J r)) :
    next F red circle (commonMarks red circle s t ι κ)
        (globalCommonSelection F red circle s t ι κ a b hs ht hdisj x).val ≠
      (globalCommonSelection F red circle s t ι κ a b hs ht hdisj y).val :=
  endpointSelection_separated F red circle (commonMarks red circle s t ι κ)
    (fun r => commonSuppressed (ι r) (κ r))
    (commonMarks_card red circle s t ι κ a b hs ht)
    (fun r => commonSelection (ι r) (κ r) (hdisj r))
    (fun r => commonSelection_separated (ι r) (κ r) (hdisj r))
    (fun c i j hi hj => hwrap c i j
      (((pieceIndex_last_iff _ _ _ _).mp hi).trans
        (lastEndpoint_eq (common_extremes red circle s t ι κ a b hs ht (.inr c)) _ _))
      (((pieceIndex_zero_iff _ _ _ _).mp hj).trans
        (firstEndpoint_eq (common_extremes red circle s t ι κ a b hs ht (.inr c)) _ _))) x y

end ExoticS4.Gl2.Blanchet.IntervalCommonRefinement
