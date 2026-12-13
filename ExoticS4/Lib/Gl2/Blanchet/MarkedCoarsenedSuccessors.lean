module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedGlobalCoarsening

/-!
# Successors of all actual coarsened component families

Compare the complete original contracted successor and the actual
coarsened successor, including both ordered binding transitions
(BHPW l.478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary

open RegularContinuation

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red) (n : Regular red circle → ℕ)
  (R : Segment F red circle n → Prop)
  (hR : ∀ x, R x → IsRegular F red circle n x)
  {S : Type} (selected : S ↪ W.CircleOf red)
  (hwhole : Set.range selected = Set.range (wholeCircleSelection F red circle n R hR))

/-- The first piece of an actual coarsened edge follows the same
ordered binding side in both presentations (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamily_successor_binding
    (e : {e : W.Edge // W.redEdge e = red}) :
    ∃ y : CoarsenedPieceFamily F red circle n R hR,
      contractedNext (next F red circle n) R
          (contractedBindingPiece F red circle n R hR ((F.corners red).sideBefore e)) =
        coarsenedFamilyOriginal F red circle n R hR y ∧
      next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
          (bindingPiece F red selected _ ((F.corners red).sideBefore e)) =
        coarsenedFamilyActual F red circle n R hR selected hwhole y := by
  let P := edgePiecePositionEquiv F red circle n R hR e selected
    (coarsenedMarks F red circle n R hR selected hwhole) rfl
  have ha : next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
      (bindingPiece F red selected _ ((F.corners red).sideBefore e)) =
        (edgeContractedPieceOn F red circle n R hR e F selected _ rfl (P.symm 0)).val :=
    (bindingPiece_before_next_iff F red selected _ e (P (P.symm 0))).mpr
      (congrArg Fin.val (P.apply_symm_apply 0))
  exact ⟨.inr (.inl ⟨e, P.symm 0⟩),
    (bindingComparison_before F red circle n R hR selected _ e rfl (P.symm 0)).mpr ha, ha⟩

/-- Every actual coarsened edge piece has the same successor in both
presentations, including its terminal binding side (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamily_successor_edge
    (e : {e : W.Edge // W.redEdge e = red}) (x : EdgePieceLabel F red circle n R e) :
    ∃ y : CoarsenedPieceFamily F red circle n R hR,
      contractedNext (next F red circle n) R
          (edgeContractedOriginalEmbedding F red circle n R e x) =
        coarsenedFamilyOriginal F red circle n R hR y ∧
      next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
          (edgeContractedPieceOn F red circle n R hR e F selected _ rfl x).val =
        coarsenedFamilyActual F red circle n R hR selected hwhole y := by
  let P := edgePiecePositionEquiv F red circle n R hR e selected
    (coarsenedMarks F red circle n R hR selected hwhole) rfl
  by_cases hi : (P x).val < coarsenedMarks F red circle n R hR selected hwhole (.inl e)
  · let j : Fin (coarsenedMarks F red circle n R hR selected hwhole (.inl e) + 1) :=
      ⟨(P x).val + 1, Nat.succ_lt_succ hi⟩
    have ha : next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (edgeContractedPieceOn F red circle n R hR e F selected _ rfl x).val =
          (edgeContractedPieceOn F red circle n R hR e F selected _ rfl (P.symm j)).val :=
      (edge_next_position_iff red e F selected _ (P x) (P (P.symm j))).mpr
        (congrArg Fin.val (P.apply_symm_apply j)).symm
    exact ⟨.inr (.inl ⟨e, P.symm j⟩),
      (edgeContractedOriginalEmbedding_actual F red circle n R hR e F selected _ rfl
        x (P.symm j)).mpr ha, ha⟩
  · have ha : next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (edgeContractedPieceOn F red circle n R hR e F selected _ rfl x).val =
          bindingPiece F red selected _ ((F.corners red).sideAfter e) :=
      (edge_next_bindingPiece_after_iff F red selected _ e (P x)).mpr
        (Nat.le_antisymm (Nat.le_of_lt_succ (P x).isLt) (Nat.le_of_not_gt hi))
    exact ⟨.inl ((F.corners red).sideAfter e),
      (bindingComparison_after F red circle n R hR selected _ e rfl x).mpr ha, ha⟩

/-- Every component label has a common successor label in the
contracted and actual coarsened boundaries (BHPW l.478–487, 616–627, 774). -/
theorem coarsenedFamily_successor (x : CoarsenedPieceFamily F red circle n R hR) :
    ∃ y : CoarsenedPieceFamily F red circle n R hR,
      contractedNext (next F red circle n) R
          (coarsenedFamilyOriginal F red circle n R hR x) =
        coarsenedFamilyOriginal F red circle n R hR y ∧
      next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
          (coarsenedFamilyActual F red circle n R hR selected hwhole x) =
        coarsenedFamilyActual F red circle n R hR selected hwhole y := by
  rcases x with s | (⟨e, a⟩ | ⟨c, a⟩)
  · obtain ⟨e, rfl⟩ := (F.corners red).edgeAfterEquiv.symm.surjective s
    exact coarsenedFamily_successor_binding F red circle n R hR selected hwhole e
  · exact coarsenedFamily_successor_edge F red circle n R hR selected hwhole e a
  · exact ⟨.inr (.inr ⟨c, contractedNext _ _ a⟩),
      circleContractedOriginalEmbedding_next F red circle n R hR c.val c.property a,
      circleContractedEmbeddingOn_next F red circle n R hR c.val c.property F selected _
        (coarsenedCircle F red circle n R hR selected hwhole c.val c.property)
        (coarsenedMarks_circle F red circle n R hR selected hwhole c.val c.property) a⟩

/-- The global bijection preserves successor on every original
contracted piece (BHPW l.478–487, 616–627, 774). -/
theorem globalCoarseningEquiv_next_contracted
    (z : ContractedSegment (next F red circle n) R) :
    globalCoarseningEquiv F red circle n R hR selected hwhole
        (.inl (contractedNext (next F red circle n) R z)) =
      next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (globalCoarseningEquiv F red circle n R hR selected hwhole (.inl z)) := by
  obtain ⟨x, rfl⟩ := coarsenedFamilyOriginal_surjective F red circle n R hR z
  obtain ⟨y, ho, ha⟩ := coarsenedFamily_successor F red circle n R hR selected hwhole x
  simpa only [ho, globalCoarseningEquiv_family] using ha.symm

/-- The global comparison conjugates the entire contracted successor,
with identity successor on restored old whole circles, to the actual
coarsened successor (BHPW l.430–432, 478–487, 616–627, 774). -/
theorem globalCoarseningEquiv_next
    (z : ContractedSegment (next F red circle n) R ⊕ C) :
    globalCoarseningEquiv F red circle n R hR selected hwhole
        ((Equiv.sumCongr (contractedNext (next F red circle n) R) (Equiv.refl C)) z) =
      next F red selected (coarsenedMarks F red circle n R hR selected hwhole)
        (globalCoarseningEquiv F red circle n R hR selected hwhole z) :=
  Sum.rec (globalCoarseningEquiv_next_contracted F red circle n R hR selected hwhole)
    (fun c => (coarsenedRestoredPiece_next F red circle n R hR selected hwhole c).symm) z

/-- All contracted boundary circles together with the restored old
whole circles are the actual coarsened boundary circles
(BHPW l.430–432, 478–487, 616–627, 774). -/
def globalCoarseningBoundaryEquiv :
    BoundaryCycles (contractedNext (next F red circle n) R) ⊕ C ≃
      BoundaryCycles
        (next F red selected (coarsenedMarks F red circle n R hR selected hwhole)) := by
  letI : Finite C := Finite.of_injective circle circle.injective
  exact (Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.identityEquiv C).symm).trans
    ((Equiv.Perm.sameCycleQuotientSumCongrEquiv
      (contractedNext (next F red circle n) R) (Equiv.refl C)).symm.trans
        (BoundaryCycles.congr _ _ (globalCoarseningEquiv F red circle n R hR selected hwhole)
          (globalCoarseningEquiv_next F red circle n R hR selected hwhole)))

end ExoticS4.Gl2.Blanchet.WebPrefoam.MarkedBoundary
