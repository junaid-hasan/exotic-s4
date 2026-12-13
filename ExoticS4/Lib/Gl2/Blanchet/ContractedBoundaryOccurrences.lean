module

public import ExoticS4.Lib.Gl2.Blanchet.RegularContractionEmbedding

/-!
# Original occurrences of contracted boundary pieces

The initial occurrence distinguishes every contracted maximal interval
and every retained original piece. Invariant inclusions preserve both
initial and terminal occurrences (BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X Y : Type} [Finite X] [Finite Y]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (R : X → Prop) (S : Y → Prop)

/-- The original initial occurrence of a contracted piece
(BHPW l.616–627, 774). -/
def contractedStart (z : ContractedSegment p R) : X :=
  contractedPieceStart p R ((contractedPieceEquiv p R).symm z)

/-- The original terminal occurrence of a contracted piece
(BHPW l.616–627, 774). -/
def contractedEnd (z : ContractedSegment p R) : X :=
  contractedPieceEnd p R ((contractedPieceEquiv p R).symm z)

omit [Finite X] in
/-- Distinct contracted pieces have distinct original initial
occurrences (BHPW l.616–627, 774). -/
theorem contractedStart_injective : Function.Injective (contractedStart p R) :=
  (contractedPieceStart_injective p R).comp (contractedPieceEquiv p R).symm.injective

omit [Finite X] in
/-- The original initial occurrence of a selected maximal interval
(BHPW l.616–627, 774). -/
@[simp] theorem contractedStart_selection (a : Initial p R) :
    contractedStart p R (contractedSelection p R a) = a.val.val :=
  congrArg (contractedPieceStart p R) ((contractedPieceEquiv p R).symm_apply_apply (.inl a))

omit [Finite X] in
/-- The original initial occurrence of a retained unit piece
(BHPW l.616–627, 774). -/
@[simp] theorem contractedStart_interface (x : {x : X // ¬ R x}) :
    contractedStart p R (contractedInterface p R x) = x.val :=
  congrArg (contractedPieceStart p R) ((contractedPieceEquiv p R).symm_apply_apply (.inr x))

/-- The original terminal occurrence of a selected maximal interval
(BHPW l.616–627, 774). -/
@[simp] theorem contractedEnd_selection (a : Initial p R) :
    contractedEnd p R (contractedSelection p R a) = (endpoints p R a).val.val :=
  congrArg (contractedPieceEnd p R) ((contractedPieceEquiv p R).symm_apply_apply (.inl a))

/-- The original terminal occurrence of an untouched original piece
(BHPW l.616–627, 774). -/
@[simp] theorem contractedEnd_interface (x : {x : X // ¬ R x}) :
    contractedEnd p R (contractedInterface p R x) = x.val :=
  congrArg (contractedPieceEnd p R) ((contractedPieceEquiv p R).symm_apply_apply (.inr x))

/-- The original successor of the terminal occurrence is the next
contracted piece's initial occurrence (BHPW l.616–627, 774). -/
theorem contractedNext_iff (x y : ContractedSegment p R) :
    contractedNext p R x = y ↔ p (contractedEnd p R x) = contractedStart p R y := by
  simpa only [contractedEnd, contractedStart, Equiv.apply_symm_apply] using
    contractedPieceEquiv_adjacent p R
    ((contractedPieceEquiv p R).symm x) ((contractedPieceEquiv p R).symm y)

variable (f : X ↪ Y) (hf : ∀ x, f (p x) = q (f x)) (hs : ∀ x, R x ↔ S (f x))

omit [Finite X] [Finite Y] in
/-- An invariant inclusion preserves the original initial occurrence
of every contracted piece (BHPW l.616–627, 774). -/
@[simp] theorem contractionEmbedding_start (z : ContractedSegment p R) :
    contractedStart q S (contractionEmbedding p q R S f hf hs z) =
      f (contractedStart p R z) := by
  simp only [contractedStart, contractionEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply, embeddedPiece_start]

/-- An invariant inclusion preserves the original terminal occurrence
of every contracted piece (BHPW l.616–627, 774). -/
@[simp] theorem contractionEmbedding_end (z : ContractedSegment p R) :
    contractedEnd q S (contractionEmbedding p q R S f hf hs z) =
      f (contractedEnd p R z) := by
  simp only [contractedEnd, contractionEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply, embeddedPiece_end]

end ExoticS4.Gl2.Blanchet.RegularContinuation
