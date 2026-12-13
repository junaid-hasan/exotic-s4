module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedResidualIntervals

/-!
# Partition of the retained regular pieces

Every regular piece after marked sewing comes from exactly one original
unselected regular piece. This partition is used to recover the first
input after complementary sewing (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- The original side of each retained regular piece, with its exact
marked occurrence (BHPW l.616–627, 774). -/
def residualPiecesEquiv :
    {x : RegularPiece F red D.circleLeft D.marksLeft // x ∉ Set.range D.intervalLeft} ⊕
      {x : RegularPiece G red D.circleRight D.marksRight // x ∉ Set.range D.intervalRight} ≃
        Piece D.IsRegular where
  toFun := Sum.elim D.residualLeft D.residualRight
  invFun
    | ⟨⟨.inl y, hy⟩, hr⟩ => .inl ⟨⟨y, hr⟩,
        fun ⟨a, ha⟩ => hy ⟨.inl a, congrArg Sum.inl (congrArg Subtype.val ha)⟩⟩
    | ⟨⟨.inr y, hy⟩, hr⟩ => .inr ⟨⟨y, hr⟩,
        fun ⟨a, ha⟩ => hy ⟨.inr a, congrArg Sum.inr (congrArg Subtype.val ha)⟩⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟨x | x, hx⟩, hr⟩ <;> rfl

/-- First-input residual pieces retain their original labels
(BHPW l.616–627, 774). -/
@[simp] theorem residualPiecesEquiv_left (x) :
    D.residualPiecesEquiv (.inl x) = D.residualLeft x := rfl

/-- Exterior residual pieces retain their original labels
(BHPW l.616–627, 774). -/
@[simp] theorem residualPiecesEquiv_right (x) :
    D.residualPiecesEquiv (.inr x) = D.residualRight x := rfl

/-- The original predecessor of a selected second-side interval
continues to the original successor of its first-side interval
(BHPW l.616–627, 774). -/
theorem residualRight_next_left
    (x : {x : RegularPiece G red D.circleRight D.marksRight // x ∉ Set.range D.intervalRight})
    (y : {y : RegularPiece F red D.circleLeft D.marksLeft // y ∉ Set.range D.intervalLeft})
    (a : D.Interval)
    (hx : next G red D.circleRight D.marksRight x.val.val = D.rightPiece a)
    (hy : next F red D.circleLeft D.marksLeft (D.leftPiece a) = y.val.val) :
    D.remainingNext (D.residualRight x).val = (D.residualLeft y).val :=
  (congrArg D.remainingNext (show (D.residualRight x).val = D.portBeforeRemaining a true from
    Subtype.ext (congrArg Sum.inr
      ((Equiv.eq_symm_apply (next G red D.circleRight D.marksRight)).mpr hx)))).trans
    ((D.remainingNext_port a true).trans (Subtype.ext
      (by simpa only [portAfterRemaining, portAfter_true, residualLeft, residualLeftSegment,
        Function.Embedding.coeFn_mk] using congrArg Sum.inl hy)))

/-- The other endpoint of a selected interval continues from the
original first-side predecessor to the original second-side successor
(BHPW l.616–627, 774). -/
theorem residualLeft_next_right
    (x : {x : RegularPiece F red D.circleLeft D.marksLeft // x ∉ Set.range D.intervalLeft})
    (y : {y : RegularPiece G red D.circleRight D.marksRight // y ∉ Set.range D.intervalRight})
    (a : D.Interval)
    (hx : next F red D.circleLeft D.marksLeft x.val.val = D.leftPiece a)
    (hy : next G red D.circleRight D.marksRight (D.rightPiece a) = y.val.val) :
    D.remainingNext (D.residualLeft x).val = (D.residualRight y).val :=
  (congrArg D.remainingNext (show (D.residualLeft x).val = D.portBeforeRemaining a false from
    Subtype.ext (congrArg Sum.inl
      ((Equiv.eq_symm_apply (next F red D.circleLeft D.marksLeft)).mpr hx)))).trans
    ((D.remainingNext_port a false).trans (Subtype.ext
      (by simpa only [portAfterRemaining, portAfter_false, residualRight, residualRightSegment,
        Function.Embedding.coeFn_mk] using congrArg Sum.inr hy)))

end ExoticS4.Gl2.Blanchet.MarkedSewing
