module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryGlobalComparison
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingFixedCircles

/-!
# Complete sewn complementary boundary permutations

The actual complementary marked sewing is conjugate to the constructed
contracted sewing with the original whole exterior circles restored as
fixed components (BHPW l.430–432, 478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Finite maximal complementary intervals (BHPW l.616–627). -/
local instance globalSewnIntervalFintype : Fintype (D.ComplementaryInterval red) :=
  Fintype.ofFinite _
/-- Finite original contracted exterior pieces (BHPW l.616–627). -/
local instance globalSewnLeftFintype : Fintype
    (ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red)) :=
  Fintype.ofFinite _
/-- Finite original contracted closing pieces (BHPW l.616–627). -/
local instance globalSewnRightFintype : Fintype
    (ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :=
  Fintype.ofFinite _
/-- Finite actual coarsened exterior pieces (BHPW l.616–627). -/
local instance globalSewnActualLeftFintype : Fintype
    (Segment G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red)) := Fintype.ofFinite _
/-- Finite actual coarsened closing pieces (BHPW l.616–627). -/
local instance globalSewnActualRightFintype : Fintype
    (Segment H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red)) := Fintype.ofFinite _

/-- Original contracted sewn boundary continuation
(BHPW l.616–627, 774). -/
abbrev complementaryContractedSewnNext :=
  PartialSewing.next
    (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
    (contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
    (D.complementaryLeftSelection red) (D.complementaryRightSelection h H red)

/-- Restore the old whole exterior circles in the first contracted
input before sewing (BHPW l.430–432, 616–627, 774). -/
abbrev complementaryExtendedSewnNext :=
  PartialSewing.next
    (Equiv.sumCongr
      (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
      (Equiv.refl (D.sewing red).Circle))
    (contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
    ((D.complementaryLeftSelection red).trans Function.Embedding.inl)
    (D.complementaryRightSelection h H red)

/-- All extended original pieces in both actual coarsened marked
boundaries (BHPW l.430–432, 616–627, 774). -/
def complementaryExtendedGlobalEquiv :=
  Equiv.sumCongr (D.complementaryExteriorGlobalEquiv red)
    (D.complementaryClosingGlobalEquiv h H red)

/-- The transported exterior interval selection is exactly the actual
marked selection (BHPW l.616–627, 774). -/
theorem complementaryExteriorGlobal_selection_embedding :
    (((D.complementaryLeftSelection red).trans Function.Embedding.inl).trans
      (D.complementaryExteriorGlobalEquiv red).toEmbedding) =
        (D.complementaryMarkedSewing h H red).leftPiece :=
  Function.Embedding.ext (D.complementaryExteriorGlobalEquiv_selection red)

/-- The transported closing interval selection is exactly the actual
marked selection (BHPW l.616–627, 774). -/
theorem complementaryClosingGlobal_selection_embedding :
    (D.complementaryRightSelection h H red).trans
      (D.complementaryClosingGlobalEquiv h H red).toEmbedding =
        (D.complementaryMarkedSewing h H red).rightPiece :=
  Function.Embedding.ext (D.complementaryClosingGlobalEquiv_selection h H red)

/-- Both complete global comparisons preserve the extended sewn
successor on every piece (BHPW l.478–487, 616–627, 774). -/
theorem complementaryExtendedGlobalEquiv_next
    (z : (ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ⊕
      (D.sewing red).Circle) ⊕
        ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :
    D.complementaryExtendedGlobalEquiv h H red (D.complementaryExtendedSewnNext h H red z) =
      (D.complementaryMarkedSewing h H red).sewnNext
        (D.complementaryExtendedGlobalEquiv h H red z) := by
  have hn := PartialSewing.next_relabel
    ((D.complementaryLeftSelection red).trans Function.Embedding.inl)
    (D.complementaryRightSelection h H red) (D.complementaryExteriorGlobalEquiv red)
    (D.complementaryClosingGlobalEquiv h H red) _ _ _ _
    (D.complementaryExteriorGlobalEquiv_next red) (D.complementaryClosingGlobalEquiv_next h H red) z
  rw [D.complementaryExteriorGlobal_selection_embedding h H red,
    D.complementaryClosingGlobal_selection_embedding h H red] at hn
  exact hn.trans (congrArg
    (fun fp : Fintype (D.ComplementaryInterval red) =>
      @PartialSewing.next _ _ _ fp
        (next G.reverse red (D.complementaryExteriorCircle red)
          (D.complementaryExteriorCoarsenedMarks red))
        (next H red (D.complementaryClosingCircle h H red)
          (D.complementaryClosingCoarsenedMarks h H red))
        (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryExtendedGlobalEquiv h H red z)) (Subsingleton.elim _ _))

/-- Every original contracted sewn piece and every old whole exterior
circle occurs exactly once in the actual complementary sewn boundary
(BHPW l.430–432, 478–487, 616–627, 774). -/
def complementarySewnGlobalEquiv :=
  (PartialSewing.fixedLeftEquiv
    (X := ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red))
    (Y := ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
    (C := (D.sewing red).Circle)).symm.trans (D.complementaryExtendedGlobalEquiv h H red)

/-- The complete actual sewn permutation is the original contracted
sewn permutation together with fixed old whole exterior circles
(BHPW l.430–432, 478–487, 616–627, 774). -/
theorem complementarySewnGlobalEquiv_next
    (z : (ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ⊕
      ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) ⊕
        (D.sewing red).Circle) :
    D.complementarySewnGlobalEquiv h H red
        ((Equiv.sumCongr (D.complementaryContractedSewnNext h H red) (Equiv.refl _)) z) =
      (D.complementaryMarkedSewing h H red).sewnNext (D.complementarySewnGlobalEquiv h H red z) :=
  (congrArg (D.complementaryExtendedGlobalEquiv h H red)
    (PartialSewing.fixedLeftEquiv_symm_next
      (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
      (contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
      (D.complementaryLeftSelection red) (D.complementaryRightSelection h H red) z)).trans
        (D.complementaryExtendedGlobalEquiv_next h H red _)

/-- All actual sewn cut-boundary circles are exactly the original
contracted sewn circles and the restored old whole exterior circles
(BHPW l.430–432, 478–487, 616–627, 774). -/
def complementarySewnCycleEquiv :
    BoundaryCycles (D.complementaryContractedSewnNext h H red) ⊕ (D.sewing red).Circle ≃
      BoundaryCycles (D.complementaryMarkedSewing h H red).sewnNext :=
  (Equiv.sumCongr (Equiv.refl _) (BoundaryCycles.identityEquiv (D.sewing red).Circle).symm).trans
    ((Equiv.Perm.sameCycleQuotientSumCongrEquiv
      (D.complementaryContractedSewnNext h H red) (Equiv.refl (D.sewing red).Circle)).symm.trans
        (BoundaryCycles.congr _ _ (D.complementarySewnGlobalEquiv h H red)
          (D.complementarySewnGlobalEquiv_next h H red)))

/-- The complete sewn cyclic boundary count includes precisely one
circle for each restored old whole exterior circle
(BHPW l.430–432, 478–487, 616–627, 774). -/
theorem complementarySewnCycle_count :
    Nat.card (BoundaryCycles (D.complementaryMarkedSewing h H red).sewnNext) =
      Nat.card (BoundaryCycles (D.complementaryContractedSewnNext h H red)) +
        Nat.card (D.sewing red).Circle := by
  rw [← Nat.card_congr (D.complementarySewnCycleEquiv h H red), Nat.card_sum]

/-- The sewn circle bijection retains the actual global occurrence
of every original sewn boundary representative (BHPW l.616–627, 774). -/
@[simp] theorem complementarySewnCycleEquiv_original
    (z : ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ⊕
      ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :
    D.complementarySewnCycleEquiv h H red (.inl ⟦z⟧) =
      ⟦D.complementarySewnGlobalEquiv h H red (.inl z)⟧ := by
  simp only [complementarySewnCycleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.refl_apply, Equiv.Perm.sameCycleQuotientSumCongrEquiv_symm_inl_mk]
  rfl

/-- Every restored whole exterior circle retains its actual global
occurrence as a sewn boundary circle (BHPW l.430–432, 616–627, 774). -/
@[simp] theorem complementarySewnCycleEquiv_restored (c : (D.sewing red).Circle) :
    D.complementarySewnCycleEquiv h H red (.inr c) =
      ⟦D.complementarySewnGlobalEquiv h H red (.inr c)⟧ := by
  change BoundaryCycles.congr _ _ (D.complementarySewnGlobalEquiv h H red)
    (D.complementarySewnGlobalEquiv_next h H red)
      ((Equiv.Perm.sameCycleQuotientSumCongrEquiv
        (D.complementaryContractedSewnNext h H red) (Equiv.refl (D.sewing red).Circle)).symm
          (.inr ⟦c⟧)) = _
  rw [Equiv.Perm.sameCycleQuotientSumCongrEquiv_symm_inr_mk]
  rfl

/-- The full boundary-circle bijection for actual complementary
sewing, including retained ordered binding circles and all old whole
exterior circles (BHPW l.430–432, 478–487, 616–627, 774). -/
def complementaryFullBoundaryEquiv :
    PartialSewing.Boundary (D.complementaryLeftSelection red)
      (D.complementaryRightSelection h H red)
      (p := (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm)
      (q := contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
      (B := D.ComplementaryLeftRetained red) (D := D.ComplementaryRightRetained H red) ≃
        (D.complementaryMarkedSewing h H red).Boundary :=
  PartialSewing.retainedFixedBoundaryEquiv.trans
    (Equiv.sumCongr (Equiv.refl _) (D.complementarySewnCycleEquiv h H red))

/-- The actual and contracted complementary sewings have the same
total number of boundary circles (BHPW l.616–627, 774).
Componentwise attachment is needed before inferring facet genera. -/
theorem complementaryFullBoundary_count :
    Nat.card (D.complementaryMarkedSewing h H red).Boundary =
      Nat.card (PartialSewing.Boundary (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red)
        (p := (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm)
        (q := contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
        (B := D.ComplementaryLeftRetained red) (D := D.ComplementaryRightRetained H red)) :=
  (Nat.card_congr (D.complementaryFullBoundaryEquiv h H red)).symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
