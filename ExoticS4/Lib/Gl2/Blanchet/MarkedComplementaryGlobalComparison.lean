module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedGlobalCoarseningFacets
public import ExoticS4.Lib.Gl2.Blanchet.RegularContractionEquiv
public import ExoticS4.Lib.Gl2.Blanchet.RegularContractionReverse
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementarySewing

/-!
# Global comparisons for both complementary marked boundaries

Reflect the entire original contracted exterior, then compare it with
the actual coarsened reflected marking. Compare the arbitrary closing
marking as well. The old whole exterior circles are retained as fixed
pieces (BHPW l.430–432, 478–487, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Reflection transports exactly the actual complementary support
(BHPW l.621–627, 774). -/
theorem complementaryReverse_support (x : Segment G red (D.sewing red).circleRight
    (D.sewing red).marksRight) :
    D.ComplementaryRegular red x ↔ D.ComplementaryReverseRegular red
      (reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight x) :=
  (congrArg (D.ComplementaryRegular red)
    ((reverseSegment G red (D.sewing red).circleRight
      (D.sewing red).marksRight).symm_apply_apply x)).to_iff.symm

/-- The complete original contracted exterior reflected into the
actual reflected marked contraction (BHPW l.621–627, 774). -/
def complementaryReflectedContractionEquiv :
    ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ≃
      ContractedSegment (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red) :=
  (contractionReverse (D.complementaryInputNext red) (D.ComplementaryRegular red)).trans
    (contractionEquiv (D.complementaryInputNext red).symm (D.complementaryReverseNext red)
      (D.ComplementaryRegular red) (D.ComplementaryReverseRegular red)
      (reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight)
      (reverseSegment_prev G red (D.sewing red).circleRight (D.sewing red).marksRight)
      (D.complementaryReverse_support red))

/-- The reflected contraction retains the full inverse original
successor, including every untouched piece (BHPW l.621–627, 774). -/
theorem complementaryReflectedContractionEquiv_next
    (z : ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red)) :
    D.complementaryReflectedContractionEquiv red
        ((contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm z) =
      contractedNext (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
        (D.complementaryReflectedContractionEquiv red z) := by
  simp only [complementaryReflectedContractionEquiv, Equiv.trans_apply,
    contractionReverse_next, contractionEquiv_next]

/-- The complete global original exterior comparison, with the old
whole-circle summand restored (BHPW l.430–432, 621–627, 774). -/
def complementaryExteriorGlobalEquiv :
    ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ⊕
        (D.sewing red).Circle ≃
      Segment G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red) :=
  (Equiv.sumCongr (D.complementaryReflectedContractionEquiv red) (Equiv.refl _)).trans
    (globalCoarseningEquiv G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
      (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red))

/-- The arbitrary actual closing boundary is the full original
contracted closing boundary (BHPW l.616–627, 774). -/
def complementaryClosingGlobalEquiv :
    ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) ≃
      Segment H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red) :=
  (Equiv.sumEmpty _ Empty).symm.trans
    (globalCoarseningEquiv H red (D.subdivisionCircle red) (D.subdivisionMarks red)
      (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
      (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red))

/-- The full exterior global comparison retains inverse traversal of
the original contracted exterior and fixes restored circles
(BHPW l.430–432, 621–627, 774). -/
theorem complementaryExteriorGlobalEquiv_next
    (z : ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) ⊕
      (D.sewing red).Circle) :
    D.complementaryExteriorGlobalEquiv red
        ((Equiv.sumCongr
          (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
          (Equiv.refl _)) z) =
      next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red) (D.complementaryExteriorGlobalEquiv red z) := by
  cases z with
  | inl z =>
    change globalCoarseningEquiv G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCircle_range red)
      (.inl (D.complementaryReflectedContractionEquiv red
        ((contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm z))) = _
    rw [complementaryReflectedContractionEquiv_next]
    exact globalCoarseningEquiv_next_contracted G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCircle_range red) (D.complementaryReflectedContractionEquiv red z)
  | inr c => exact (coarsenedRestoredPiece_next G.reverse red (D.sewing red).circleRight
      (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
      (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCircle_range red) c).symm

/-- The complete closing global comparison preserves successor
(BHPW l.616–627, 774). -/
theorem complementaryClosingGlobalEquiv_next
    (z : ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :
    D.complementaryClosingGlobalEquiv h H red
        (contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) z) =
      next H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingGlobalEquiv h H red z) :=
  globalCoarseningEquiv_next_contracted H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) z

/-- Each original interval reflects to the same previously constructed
actual complementary interval (BHPW l.621–627, 774). -/
theorem complementaryReflectedContractionEquiv_selection (a : D.ComplementaryInterval red) :
    D.complementaryReflectedContractionEquiv red (D.complementaryLeftSelection red a) =
      contractedSelection (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
        (D.complementaryReverseIntervalEquiv red a) := by
  apply contractedStart_injective (D.complementaryReverseNext red)
    (D.ComplementaryReverseRegular red)
  simp only [complementaryReflectedContractionEquiv, Equiv.trans_apply,
    contractionEquiv_start, contractionReverse_start, complementaryLeftSelection,
    contractedEnd_selection, contractedStart_selection]
  rfl

/-- The global exterior bijection carries every sewn interval to its
actual coarsened selection (BHPW l.616–627, 774). -/
@[simp] theorem complementaryExteriorGlobalEquiv_selection (a : D.ComplementaryInterval red) :
    D.complementaryExteriorGlobalEquiv red (.inl (D.complementaryLeftSelection red a)) =
      (D.complementaryExteriorSelection red a).val := by
  change globalCoarseningEquiv G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red)
      (.inl (D.complementaryReflectedContractionEquiv red (D.complementaryLeftSelection red a))) = _
  rw [complementaryReflectedContractionEquiv_selection]
  exact globalCoarseningEquiv_selection G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) (D.complementaryReverseIntervalEquiv red a)

/-- The global arbitrary closing bijection carries every sewn interval
to its actual coarsened selection (BHPW l.616–627, 774). -/
@[simp] theorem complementaryClosingGlobalEquiv_selection (a : D.ComplementaryInterval red) :
    D.complementaryClosingGlobalEquiv h H red (D.complementaryRightSelection h H red a) =
      (D.complementaryClosingSelection h H red a).val :=
  globalCoarseningEquiv_selection H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)
    (D.complementaryTestIntervalEquiv h H red a)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
