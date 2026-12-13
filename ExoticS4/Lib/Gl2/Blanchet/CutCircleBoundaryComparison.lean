module

public import ExoticS4.Lib.Gl2.Blanchet.CutCircleRetainedSupport
public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryPieces
public import ExoticS4.Lib.Gl2.Blanchet.OrderedCyclicPieces

/-!
# Complete boundary permutation comparison on an original cut circle

Identify every retained original piece and every maximal interval, then
compare the complete actual coarsened cyclic successor with contractedNext.
The last-to-first step is included (BHPW l.430–432, 616–620, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle

open IntervalCommonRefinement

variable {n : ℕ} (R : Fin (n + 1) → Prop) (hzero : ¬ R 0)

/-- Every contracted circle piece is an actual ordered closed piece
of the constructed coarsening (BHPW l.616–620, 774). -/
def contractedClosedPieceEquiv :
    Initial (finRotate (n + 1)) R ⊕ {i : Fin (n + 1) // ¬ R i} ≃
      IntervalCommonRefinement.Piece (contractedEndpoints R) :=
  (Equiv.sumCongr (Equiv.refl _) (retainedPositionEquiv R hzero).symm).trans
    (suppressedPieceEquiv n (intervalEndpoints R) (intervalEndpoints_mem R)
      (intervalEndpoints_lt R hzero) (intervalEndpoints_disjoint R hzero))

/-- The comparison retains the first original endpoint of every
selected interval and every untouched piece (BHPW l.616–620, 774). -/
@[simp] theorem contractedClosedPieceEquiv_start
    (z : Initial (finRotate (n + 1)) R ⊕ {i : Fin (n + 1) // ¬ R i}) :
    (contractedClosedPieceEquiv R hzero z).val.1 =
      (contractedPieceStart (finRotate (n + 1)) R z).val := by
  cases z <;> rfl

/-- The comparison retains the last original endpoint of every
selected interval and every untouched piece (BHPW l.616–620, 774). -/
@[simp] theorem contractedClosedPieceEquiv_end
    (z : Initial (finRotate (n + 1)) R ⊕ {i : Fin (n + 1) // ¬ R i}) :
    (contractedClosedPieceEquiv R hzero z).val.2 =
      (contractedPieceEnd (finRotate (n + 1)) R z).val + 1 := by
  cases z <;> rfl

/-- The actual coarsened finite positions of the contracted circle,
including all original untouched labels (BHPW l.616–620, 774). -/
def contractedCirclePositionEquiv :
    ContractedSegment (finRotate (n + 1)) R ≃ Fin (contractedMarks R + 1) :=
  (contractedPieceEquiv (finRotate (n + 1)) R).symm.trans
    ((contractedClosedPieceEquiv R hzero).trans
      (pieceEquiv (contractedEndpoints R) (contractedMarks R) (contractedMarks_card R)))

/-- Complete adjacency, including cyclic wraparound, agrees with the
actual coarsened finite circle (BHPW l.430–432, 616–620, 774). -/
theorem contractedClosedPieceEquiv_adjacent
    (x y : Initial (finRotate (n + 1)) R ⊕ {i : Fin (n + 1) // ¬ R i}) :
    contractedNext (finRotate (n + 1)) R
        (contractedPieceEquiv (finRotate (n + 1)) R x) =
      contractedPieceEquiv (finRotate (n + 1)) R y ↔
    finRotate (contractedMarks R + 1)
        (pieceIndex (contractedEndpoints R) (contractedMarks R) (contractedMarks_card R)
          (contractedClosedPieceEquiv R hzero x)) =
      pieceIndex (contractedEndpoints R) (contractedMarks R) (contractedMarks_card R)
        (contractedClosedPieceEquiv R hzero y) := by
  rw [contractedPieceEquiv_adjacent, pieceIndex_cyclic_iff (contractedEndpoints R)
    (contractedMarks R) (n + 1) (contractedMarks_card R) (zero_mem_contractedEndpoints R)
    (last_mem_contractedEndpoints R)
    (fun a ha => Nat.le_of_lt_succ
      (Finset.mem_range.mp ((mem_suppress _ _ _).mp ha).1)),
    contractedClosedPieceEquiv_start, contractedClosedPieceEquiv_end, finRotate_eq_iff]
  omega

/-- The complete coarsened circle permutation is conjugate to the
contracted original permutation (BHPW l.430–432, 616–620, 774). -/
theorem contractedCirclePositionEquiv_next
    (z : ContractedSegment (finRotate (n + 1)) R) :
    contractedCirclePositionEquiv R hzero (contractedNext (finRotate (n + 1)) R z) =
      finRotate (contractedMarks R + 1) (contractedCirclePositionEquiv R hzero z) := by
  exact ((contractedClosedPieceEquiv_adjacent R hzero
    ((contractedPieceEquiv (finRotate (n + 1)) R).symm z)
    ((contractedPieceEquiv (finRotate (n + 1)) R).symm
      (contractedNext (finRotate (n + 1)) R z))).mp
        (by simp only [Equiv.apply_symm_apply])).symm

/-- All boundary circles agree under the constructed full successor
comparison (BHPW l.430–432, 616–620, 774). -/
def contractedCircleBoundaryEquiv :
    BoundaryCycles (contractedNext (finRotate (n + 1)) R) ≃
      BoundaryCycles (finRotate (contractedMarks R + 1)) :=
  BoundaryCycles.congr _ _ (contractedCirclePositionEquiv R hzero)
    (contractedCirclePositionEquiv_next R hzero)

/-- The circle comparison retains the actual finite position of every
boundary representative (BHPW l.430–432, 616–620, 774). -/
@[simp] theorem contractedCircleBoundaryEquiv_mk
    (z : ContractedSegment (finRotate (n + 1)) R) :
    contractedCircleBoundaryEquiv R hzero ⟦z⟧ =
      ⟦contractedCirclePositionEquiv R hzero z⟧ := rfl

include hzero in
/-- In particular no boundary circle is lost by contracting intervals
in the actual cyclic marking (BHPW l.430–432, 616–620, 774). -/
theorem contractedCircle_boundaryCount :
    Nat.card (BoundaryCycles (contractedNext (finRotate (n + 1)) R)) =
      Nat.card (BoundaryCycles (finRotate (contractedMarks R + 1))) :=
  Nat.card_congr (contractedCircleBoundaryEquiv R hzero)

end ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle
