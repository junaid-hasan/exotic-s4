module

public import ExoticS4.Lib.Gl2.Blanchet.RegularIntervalContraction

/-!
# All pieces of the contracted boundary permutation

The complete boundary after contracting selected intervals contains one
piece per maximal interval and every unselected original piece. The
successor compares the original terminal and initial occurrences
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)

/-- Finite retained original interfaces (BHPW l.616–620). -/
local instance contractedPiecesInterfaceFintype : Fintype {x : X // ¬ R x} :=
  Fintype.ofFinite _

omit [Finite X] in
/-- Every contracted segment is a selected maximal interval or a
retained original interface (BHPW l.616–620, 774). -/
theorem contractedSegment_cases (z : ContractedSegment p R) :
    (∃ a, contractedSelection p R a = z) ∨
      ∃ x, contractedInterface p R x = z := by
  rcases z with ⟨x, i⟩
  by_cases hi : i.val = 0
  · exact .inr ⟨x, Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))⟩
  · have hr : R (p x.val) := by
      by_contra hn
      have hm : contractionMarks p R x = 0 := ite_eq_right hn
      exact hi (by have hb := i.isLt; omega)
    refine .inl ⟨initialInterface p R ⟨x, hr⟩, ?_⟩
    have he : before p R (initialInterface p R ⟨x, hr⟩) = x :=
      before_initialInterface p R ⟨x, hr⟩
    change (⟨before p R (initialInterface p R ⟨x, hr⟩), Fin.last _⟩ :
      ContractedSegment p R) = ⟨x, i⟩
    rw [he]
    exact congrArg (Sigma.mk x) (Fin.ext (show contractionMarks p R x = i.val from by
      have hm : contractionMarks p R x = 1 := ite_eq_left hr
      have hb := i.isLt
      omega))

/-- The complete piece classification retains the maximal interval
labels and every original interface (BHPW l.616–620, 774). -/
def contractedPieceEquiv : Initial p R ⊕ {x : X // ¬ R x} ≃ ContractedSegment p R :=
  Equiv.ofBijective (Sum.elim (contractedSelection p R) (contractedInterface p R))
    ⟨by
      rintro (a | x) (b | y) he
      · exact congrArg Sum.inl ((contractedSelection p R).injective he)
      · exact False.elim (contractedInterface_ne_selection p R y a he.symm)
      · exact False.elim (contractedInterface_ne_selection p R x b he)
      · exact congrArg Sum.inr ((contractedInterface p R).injective he),
      fun z => (contractedSegment_cases p R z).elim
        (fun ⟨a, ha⟩ => ⟨.inl a, ha⟩) (fun ⟨x, hx⟩ => ⟨.inr x, hx⟩)⟩

omit [Finite X] in
/-- The selected summand retains its actual interval occurrence
(BHPW l.616–620, 774). -/
@[simp] theorem contractedPieceEquiv_interval (a : Initial p R) :
    contractedPieceEquiv p R (.inl a) = contractedSelection p R a := rfl

omit [Finite X] in
/-- The interface summand retains its original occurrence
(BHPW l.616–620, 774). -/
@[simp] theorem contractedPieceEquiv_interface (x : {x : X // ¬ R x}) :
    contractedPieceEquiv p R (.inr x) = contractedInterface p R x := rfl

/-- The original first piece of a contracted maximal interval or
retained unit piece (BHPW l.616–620, 774). -/
def contractedPieceStart : Initial p R ⊕ {x : X // ¬ R x} → X :=
  Sum.elim (fun a => a.val.val) Subtype.val

/-- The original last piece, before the successor to the next
contracted piece (BHPW l.616–620, 774). -/
def contractedPieceEnd : Initial p R ⊕ {x : X // ¬ R x} → X :=
  Sum.elim (fun a => (endpoints p R a).val.val) Subtype.val

/-- Successors from selected intervals retain the actual original
terminal interface (BHPW l.616–620, 774). -/
theorem contractedPieceEquiv_next_interval (a : Initial p R) :
    contractedNext p R (contractedPieceEquiv p R (.inl a)) =
      contractedPieceEquiv p R (.inr (after p R (endpoints p R a))) :=
  contractedNext_selection p R a

/-- An interface followed by a selected piece is followed by that
piece's actual maximal interval after contraction (BHPW l.616–620, 774). -/
theorem contractedNext_interface_selected (x : {x : X // ¬ R x}) (hx : R (p x.val)) :
    contractedNext p R (contractedInterface p R x) =
      contractedSelection p R (initialInterface p R ⟨x, hx⟩) := by
  have hm : contractionMarks p R x = 1 := ite_eq_left hx
  change RegularSubdivision.next (suppressionNext p R).trace (contractionMarks p R)
    ⟨x, 0⟩ = ⟨before p R (initialInterface p R ⟨x, hx⟩), Fin.last _⟩
  rw [before_initialInterface]
  exact (RegularSubdivision.next_of_lt (suppressionNext p R).trace (contractionMarks p R)
    x 0 (by simpa only [hm, Fin.val_zero] using Nat.zero_lt_one)).trans
      (congrArg (Sigma.mk x) (Fin.ext hm.symm))

/-- Two consecutive unselected original pieces remain consecutive
under contraction (BHPW l.616–620, 774). -/
theorem contractedNext_interface_unselected (x : {x : X // ¬ R x}) (hx : ¬ R (p x.val)) :
    contractedNext p R (contractedInterface p R x) =
      contractedInterface p R ⟨p x.val, hx⟩ := by
  have ht : (suppressionNext p R).trace x = ⟨p x.val, hx⟩ := by
    apply (suppressionNext p R).trace_eq_iff.mpr
    refine ⟨0, ?_⟩
    apply (suppressionPartition R).injective
    simp [suppressionNext, Equiv.permCongr_apply, suppressionPartition]
  have hm : contractionMarks p R x = 0 := ite_eq_right hx
  have hi : (0 : Fin (contractionMarks p R x + 1)) = Fin.last _ := Fin.ext hm.symm
  exact (congrArg (fun i => contractedNext p R ⟨x, i⟩) hi).trans
    ((RegularSubdivision.next_last (suppressionNext p R).trace (contractionMarks p R) x).trans
      (congrArg (contractedInterface p R) ht))

omit [Finite X] in
/-- The first original occurrence determines a contracted piece,
including whether it is selected (BHPW l.616–620, 774). -/
theorem contractedPieceStart_injective : Function.Injective (contractedPieceStart p R) := by
  rintro (a | x) (b | y) he
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext he))
  · exact False.elim (y.property ((show a.val.val = y.val from he) ▸ a.val.property))
  · exact False.elim (x.property ((show b.val.val = x.val from he.symm) ▸ b.val.property))
  · exact congrArg Sum.inr (Subtype.ext he)

/-- Contracted successors match the successor of the original last
piece to the original first piece (BHPW l.616–620, 774). -/
theorem contractedPieceEquiv_next_start (z : Initial p R ⊕ {x : X // ¬ R x}) :
    contractedPieceStart p R ((contractedPieceEquiv p R).symm
      (contractedNext p R (contractedPieceEquiv p R z))) =
        p (contractedPieceEnd p R z) := by
  cases z with
  | inl a =>
    rw [contractedPieceEquiv_interval, contractedNext_selection,
      ← contractedPieceEquiv_interface, Equiv.symm_apply_apply]
    rfl
  | inr x =>
    by_cases hx : R (p x.val)
    · rw [contractedPieceEquiv_interface, contractedNext_interface_selected p R x hx,
        ← contractedPieceEquiv_interval, Equiv.symm_apply_apply]
      rfl
    · rw [contractedPieceEquiv_interface, contractedNext_interface_unselected p R x hx,
        ← contractedPieceEquiv_interface, Equiv.symm_apply_apply]
      rfl

/-- The complete adjacency criterion for the contracted permutation,
retaining all original unselected pieces (BHPW l.616–620, 774). -/
theorem contractedPieceEquiv_adjacent (x y : Initial p R ⊕ {x : X // ¬ R x}) :
    contractedNext p R (contractedPieceEquiv p R x) = contractedPieceEquiv p R y ↔
      p (contractedPieceEnd p R x) = contractedPieceStart p R y := by
  constructor
  · intro he
    simpa only [he, Equiv.symm_apply_apply] using (contractedPieceEquiv_next_start p R x).symm
  · intro he
    exact (Equiv.symm_apply_eq _).mp (contractedPieceStart_injective p R
      ((contractedPieceEquiv_next_start p R x).trans he))

end ExoticS4.Gl2.Blanchet.RegularContinuation
