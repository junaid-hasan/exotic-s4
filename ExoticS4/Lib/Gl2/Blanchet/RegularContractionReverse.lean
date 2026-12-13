module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryOccurrences
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentReverse

/-!
# Reflection of the complete contracted boundary

Reversing traversal exchanges the initial and terminal occurrences of
every maximal interval and fixes every untouched original piece. The
complete contracted permutations are conjugate, with inverse successor
on the original contraction (BHPW (2.20), l.621–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Reflect all contracted pieces using actual terminal intervals and
unchanged original unselected labels (BHPW l.621–627, 774). -/
def contractionReverse : ContractedSegment p R ≃ ContractedSegment p.symm R :=
  (contractedPieceEquiv p R).symm.trans
    ((Equiv.sumCongr (reverseInterval p R) (Equiv.refl _)).trans
      (contractedPieceEquiv p.symm R))

/-- The reflected interval starts at its original terminal occurrence
(BHPW l.621–627, 774). -/
theorem contractionReverse_start (z : ContractedSegment p R) :
    contractedStart p.symm R (contractionReverse p R z) = contractedEnd p R z := by
  obtain ⟨x, rfl⟩ := (contractedPieceEquiv p R).surjective z
  simp only [contractionReverse, contractedStart, contractedEnd, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  cases x <;> rfl

/-- The reflected interval ends at its original initial occurrence
(BHPW l.621–627, 774). -/
theorem contractionReverse_end (z : ContractedSegment p R) :
    contractedEnd p.symm R (contractionReverse p R z) = contractedStart p R z := by
  obtain ⟨x, rfl⟩ := (contractedPieceEquiv p R).surjective z
  simp only [contractionReverse, contractedStart, contractedEnd, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  cases x with
  | inl a => exact congrArg (fun t => t.val.val) (endpoints_reverse p R a)
  | inr x => rfl

/-- Reflection conjugates the full inverse contracted successor to
the contracted reflected successor (BHPW l.621–627, 774). -/
theorem contractionReverse_next (z : ContractedSegment p R) :
    contractionReverse p R ((contractedNext p R).symm z) =
      contractedNext p.symm R (contractionReverse p R z) := by
  apply Eq.symm
  apply (contractedNext_iff p.symm R _ _).mpr
  rw [contractionReverse_end, contractionReverse_start]
  exact (Equiv.symm_apply_eq p).mpr
    ((contractedNext_iff p R _ _).mp ((contractedNext p R).apply_symm_apply z)).symm

/-- Reflection retains each selected maximal interval with its actual
terminal initial occurrence (BHPW l.621–627, 774). -/
@[simp] theorem contractionReverse_selection (a : Initial p R) :
    contractionReverse p R (contractedSelection p R a) =
      contractedSelection p.symm R (reverseInterval p R a) := by
  simp only [contractionReverse, Equiv.trans_apply, ← contractedPieceEquiv_interval,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

/-- Reflection fixes every untouched original piece
(BHPW l.621–627, 774). -/
@[simp] theorem contractionReverse_interface (x : {x : X // ¬ R x}) :
    contractionReverse p R (contractedInterface p R x) =
      contractedInterface p.symm R x := by
  simp only [contractionReverse, Equiv.trans_apply, ← contractedPieceEquiv_interface,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

end ExoticS4.Gl2.Blanchet.RegularContinuation
