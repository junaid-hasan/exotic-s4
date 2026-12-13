module

public import ExoticS4.Lib.Gl2.Blanchet.CutCircleBoundaryComparison

/-!
# Original retained labels on actual coarsened circles

Transport the complete cut-circle comparison to the actual original
circle with its constructed unselected cut and to an actual new marking.
Every cyclic successor and original retained label is included
(BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation IntervalCommonRefinement

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  (c : UnselectedCircle red circle)
  (hc : c ∉ Set.range (regularCircleEmbedding F red circle n R hR))

/-- Retained coarsening positions are precisely the original unselected
positions, including the inverse of the chosen cut rotation
(BHPW l.430–432, 616–627, 774). -/
def circleRetainedPositionEquiv : CircleRetainedPosition F red circle n R hR c hc ≃
    {i : Fin (n (.inr c) + 1) //
      ¬ R ((regularPieceEquiv F red circle n).symm ⟨.inr c, i⟩).val} :=
  (CutCircle.retainedPositionEquiv (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc)).trans
      ((finCycle (circleCut F red circle n R hR c hc)).subtypeEquiv (fun _ => Iff.rfl))

/-- The retained original label is the actual chosen circle rotation,
with no independent renumbering (BHPW l.430–432, 616–627, 774). -/
theorem circleRetainedPositionEquiv_val
    (i : CircleRetainedPosition F red circle n R hR c hc) :
    (circleRetainedPositionEquiv F red circle n R hR c hc i).val =
      finCycle (circleCut F red circle n R hR c hc) i.val := rfl

variable {S : Type} (K : WebPrefoam W) (selected : S ↪ W.CircleOf red)
  (m : Regular red selected → ℕ) (d : UnselectedCircle red selected)
  (hm : m (.inr d) = circleContractedMarks F red circle n R hR c hc)

/-- The entire contracted original circle, in the actual new marking
with its constructed count (BHPW l.430–432, 616–627, 774). -/
def circleContractedEmbeddingOn :
    ContractedSegment (finRotate (n (.inr c) + 1))
      (CircleCutSupport F red circle n R hR c hc) ↪ RegularPiece K red selected m :=
  (CutCircle.contractedCirclePositionEquiv (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc)).toEmbedding.trans
      ((finCongr (congrArg (· + 1) hm.symm)).toEmbedding.trans
        ((Function.Embedding.sigmaMk (.inr d)).trans
          (regularPieceEquiv K red selected m).symm.toEmbedding))

/-- Every actual piece of the new marked circle occurs in the complete
contracted-circle comparison (BHPW l.430–432, 616–627, 774). -/
theorem circleContractedEmbeddingOn_surjective (i : Fin (m (.inr d) + 1)) :
    ∃ z, circleContractedEmbeddingOn F red circle n R hR c hc K selected m d hm z =
      (regularPieceEquiv K red selected m).symm ⟨.inr d, i⟩ := by
  exact ⟨(CutCircle.contractedCirclePositionEquiv (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc)).symm
      ((finCongr (congrArg (· + 1) hm.symm)).symm i),
    congrArg (fun j => (regularPieceEquiv K red selected m).symm ⟨.inr d, j⟩)
      ((congrArg (finCongr (congrArg (· + 1) hm.symm))
        (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _))⟩

/-- The contracted circle comparison uses exactly the earlier actual
maximal-interval selection (BHPW l.616–627, 774). -/
theorem circleContractedEmbeddingOn_selection
    (a : Initial (finRotate (n (.inr c) + 1)) (CircleCutSupport F red circle n R hR c hc)) :
    circleContractedEmbeddingOn F red circle n R hR c hc K selected m d hm
        (contractedSelection (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) a) =
      circleMarkedSelectionOn F red circle n R hR c hc K selected m d hm
        (circleIntervalEquiv F red circle n R c (circleCut F red circle n R hR c hc) a) := by
  dsimp only [circleContractedMarks] at hm
  change (regularPieceEquiv K red selected m).symm
    ⟨.inr d, finCongr (congrArg (· + 1) hm.symm)
      (CutCircle.contractedCirclePositionEquiv (CircleCutSupport F red circle n R hR c hc)
        (circleCutSupport_zero F red circle n R hR c hc)
          (contractedPieceEquiv (finRotate (n (.inr c) + 1))
            (CircleCutSupport F red circle n R hR c hc) (.inl a)))⟩ = _
  simp only [CutCircle.contractedCirclePositionEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  change _ = CutCircle.markedSelectionOn (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc) K red selected m d hm
      ((circleIntervalEquiv F red circle n R c (circleCut F red circle n R hR c hc)).symm
        ((circleIntervalEquiv F red circle n R c (circleCut F red circle n R hR c hc)) a))
  erw [Equiv.symm_apply_apply]
  rfl

/-- The contracted interface labels are exactly the actual retained
original circle pieces (BHPW l.616–627, 774). -/
theorem circleContractedEmbeddingOn_interface
    (i : {i : Fin (n (.inr c) + 1) // ¬ CircleCutSupport F red circle n R hR c hc i}) :
    circleContractedEmbeddingOn F red circle n R hR c hc K selected m d hm
        (contractedInterface (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) i) =
      circleRetainedSelectionOn F red circle n R hR c hc K selected m d hm
        ((CutCircle.retainedPositionEquiv (CircleCutSupport F red circle n R hR c hc)
          (circleCutSupport_zero F red circle n R hR c hc)).symm i) := by
  dsimp only [circleContractedMarks] at hm
  change (regularPieceEquiv K red selected m).symm
    ⟨.inr d, finCongr (congrArg (· + 1) hm.symm)
      (CutCircle.contractedCirclePositionEquiv (CircleCutSupport F red circle n R hR c hc)
        (circleCutSupport_zero F red circle n R hR c hc)
          (contractedPieceEquiv (finRotate (n (.inr c) + 1))
            (CircleCutSupport F red circle n R hR c hc) (.inr i)))⟩ = _
  simp only [CutCircle.contractedCirclePositionEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The whole actual marked circle has the contracted successor at
every position, including both cyclic cuts (BHPW l.430–432, 616–627, 774). -/
theorem circleContractedEmbeddingOn_next
    (z : ContractedSegment (finRotate (n (.inr c) + 1))
      (CircleCutSupport F red circle n R hR c hc)) :
    next K red selected m
        (circleContractedEmbeddingOn F red circle n R hR c hc K selected m d hm z).val =
      (circleContractedEmbeddingOn F red circle n R hR c hc K selected m d hm
        (contractedNext (finRotate (n (.inr c) + 1))
          (CircleCutSupport F red circle n R hR c hc) z)).val := by
  let E := CutCircle.contractedCirclePositionEquiv (CircleCutSupport F red circle n R hR c hc)
    (circleCutSupport_zero F red circle n R hR c hc)
  have he := (congrArg (finCongr (congrArg (· + 1) hm.symm))
    (CutCircle.contractedCirclePositionEquiv_next (CircleCutSupport F red circle n R hR c hc)
      (circleCutSupport_zero F red circle n R hR c hc) z)).trans
        (finCongr_rotate (congrArg (· + 1) hm.symm) (E z))
  exact (next_circle_position K red selected m d
    (finCongr (congrArg (· + 1) hm.symm) (E z))).trans
      (congrArg (fun j => ((regularPieceEquiv K red selected m).symm ⟨.inr d, j⟩).val) he.symm)

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
