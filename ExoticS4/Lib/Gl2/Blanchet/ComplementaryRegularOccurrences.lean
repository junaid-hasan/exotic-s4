module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryRegularIntervals
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryGlobalComparison

/-!
# Original occurrences of recovered complementary pieces

The recovered pieces occupy exactly their original retained interface
labels under the complete global coarsening comparison. These formulas
retain the original selected-interval label on the reflected exterior
and the original first-input residual position on the closing side
(BHPW l.616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Every original selected exterior interval is outside the
complementary support (BHPW l.616–627, 774). -/
theorem originalSelected_not_complementary (a : (D.sewing red).Interval) :
    ¬ D.ComplementaryRegular red ((D.sewing red).rightPiece a) :=
  fun hx => hx.2 ⟨a, rfl⟩

/-- Reflection of an original retained interface is the same actual
reflected interface, with no new interval choice
(BHPW l.621–627, 774). -/
theorem complementaryReflectedContractionEquiv_interface
    (x : {x : Segment G red (D.sewing red).circleRight (D.sewing red).marksRight //
      ¬ D.ComplementaryRegular red x}) :
    D.complementaryReflectedContractionEquiv red
        (contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red) x) =
      contractedInterface (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
        ⟨reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight x.val,
          fun hx => x.property ((D.complementaryReverse_support red x.val).mpr hx)⟩ := by
  apply contractedStart_injective (D.complementaryReverseNext red)
    (D.ComplementaryReverseRegular red)
  simp only [complementaryReflectedContractionEquiv, Equiv.trans_apply,
    contractionEquiv_start, contractionReverse_start, contractedEnd_interface,
    contractedStart_interface]

/-- The recovered exterior occurrence is exactly the global image of
its original selected interval's retained interface
(BHPW l.616–627, 774). -/
theorem complementaryExteriorResidualEquiv_interval_occurrence (a : (D.sewing red).Interval) :
    (D.complementaryExteriorResidualEquiv red (.inl a)).val.val =
      D.complementaryExteriorGlobalEquiv red (.inl
        (contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red)
          ⟨(D.sewing red).rightPiece a, D.originalSelected_not_complementary red a⟩)) := by
  change _ = globalCoarseningEquiv G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red)
    (.inl (D.complementaryReflectedContractionEquiv red
      (contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red)
        ⟨(D.sewing red).rightPiece a, D.originalSelected_not_complementary red a⟩)))
  rw [D.complementaryReflectedContractionEquiv_interface]
  rfl

/-- The recovered closing occurrence is exactly the global image of
the actual first-input residual position in the arbitrary closing
filling (BHPW l.616–627, 774). -/
theorem complementaryClosingResidualEquiv_occurrence (x : D.InputResidual red) :
    (D.complementaryClosingResidualEquiv h H red x).val.val =
      D.complementaryClosingGlobalEquiv h H red
        (contractedInterface (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
          ⟨(D.closingInputResidual h H red x).val,
            D.closingInputResidual_not_complementary h H red x⟩) := rfl

/-- A maximal exterior interval ending just before an original selected
piece is reached immediately after its reflected recovered occurrence
(BHPW l.616–627, 774). -/
theorem complementaryExteriorResidual_next_selection
    (a : (D.sewing red).Interval) (b : D.ComplementaryInterval red)
    (hb : D.complementaryInputNext red
      (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) b).val.val =
        (D.sewing red).rightPiece a) :
    next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorResidualEquiv red (.inl a)).val.val =
      (D.complementaryExteriorSelection red b).val := by
  have ht : contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)
      (D.complementaryLeftSelection red b) =
    contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red)
      ⟨(D.sewing red).rightPiece a, D.originalSelected_not_complementary red a⟩ :=
    (contractedNext_iff _ _ _ _).mpr (by simpa only [complementaryLeftSelection,
      contractedEnd_selection, contractedStart_interface] using hb)
  have hp : (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
      (contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red)
        ⟨(D.sewing red).rightPiece a, D.originalSelected_not_complementary red a⟩) =
      D.complementaryLeftSelection red b := (Equiv.symm_apply_eq _).mpr ht.symm
  rw [D.complementaryExteriorResidualEquiv_interval_occurrence,
    ← D.complementaryExteriorGlobalEquiv_selection,
    ← D.complementaryExteriorGlobalEquiv_next]
  exact congrArg (fun z => D.complementaryExteriorGlobalEquiv red (.inl z)) hp

/-- The successor of a complementary closing selection is the
recovered residual piece at its original terminal interface
(BHPW l.616–627, 774). -/
theorem complementaryClosingSelection_next_residual
    (b : D.ComplementaryInterval red) (y : D.InputResidual red)
    (hb : D.complementaryTestNext H red
      (endpoints (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
        (D.complementaryTestIntervalEquiv h H red b)).val.val =
          (D.closingInputResidual h H red y).val) :
    next H red (D.complementaryClosingCircle h H red) (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingSelection h H red b).val =
      (D.complementaryClosingResidualEquiv h H red y).val.val := by
  have ht : contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
      (D.complementaryRightSelection h H red b) =
    contractedInterface (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
      ⟨(D.closingInputResidual h H red y).val,
        D.closingInputResidual_not_complementary h H red y⟩ :=
    (contractedNext_iff _ _ _ _).mpr (by simpa only [complementaryRightSelection,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      contractedEnd_selection, contractedStart_interface] using hb)
  rw [← D.complementaryClosingGlobalEquiv_selection,
    ← D.complementaryClosingGlobalEquiv_next, ht,
    ← D.complementaryClosingResidualEquiv_occurrence]

/-- The terminal occurrence of the actual complementary closing
interval is the original exterior terminal piece at the same marked
position (BHPW l.616–627, 774). -/
theorem complementaryTestInterval_terminal (b : D.ComplementaryInterval red) :
    (endpoints (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
        (D.complementaryTestIntervalEquiv h H red b)).val.val =
      (D.complementaryTestPiece h H red
        (endpoints (D.complementaryInputNext red) (D.ComplementaryRegular red) b).val).val :=
  (congrArg (fun t : Terminal (D.complementaryTestNext H red)
      (D.ComplementaryTestRegular h H red) => t.val.val)
    (endpoints_transport (D.complementaryInputNext red) (D.complementaryTestNext H red)
      (D.ComplementaryRegular red) (D.ComplementaryTestRegular h H red)
      (D.complementaryTestEquiv h H red) (D.complementaryTestEquiv_adjacency h H red) b)).symm.trans
        (D.complementaryTestEquiv_val h H red _)

/-- The initial actual test occurrence is the original initial
exterior piece at the same marked position (BHPW l.616–627, 774). -/
theorem complementaryTestInterval_initial (b : D.ComplementaryInterval red) :
    (D.complementaryTestIntervalEquiv h H red b).val.val =
      (D.complementaryTestPiece h H red b.val).val :=
  D.complementaryTestEquiv_val h H red b.val

/-- An original residual closing piece reaches precisely the
complementary interval whose actual initial occurrence follows it
(BHPW l.616–627, 774). -/
theorem complementaryClosingResidual_next_selection
    (x : D.InputResidual red) (b : D.ComplementaryInterval red)
    (hb : D.complementaryTestNext H red (D.closingInputResidual h H red x).val =
      (D.complementaryTestIntervalEquiv h H red b).val.val) :
    next H red (D.complementaryClosingCircle h H red) (D.complementaryClosingCoarsenedMarks h H red)
        (D.complementaryClosingResidualEquiv h H red x).val.val =
      (D.complementaryClosingSelection h H red b).val := by
  have ht : contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
      (contractedInterface (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
        ⟨(D.closingInputResidual h H red x).val,
          D.closingInputResidual_not_complementary h H red x⟩) =
    D.complementaryRightSelection h H red b :=
    (contractedNext_iff _ _ _ _).mpr (by simpa only [complementaryRightSelection,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      contractedEnd_interface, contractedStart_selection] using hb)
  rw [D.complementaryClosingResidualEquiv_occurrence,
    ← D.complementaryClosingGlobalEquiv_selection,
    ← D.complementaryClosingGlobalEquiv_next, ht]

/-- After crossing a complementary exterior interval, the actual
reflected continuation reaches the original selected interval at its
retained interface (BHPW l.616–627, 774). -/
theorem complementaryExteriorSelection_next_residual
    (b : D.ComplementaryInterval red) (a : (D.sewing red).Interval)
    (hb : D.complementaryInputNext red ((D.sewing red).rightPiece a) = b.val.val) :
    next G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red)
        (D.complementaryExteriorSelection red b).val =
      (D.complementaryExteriorResidualEquiv red (.inl a)).val.val := by
  have ht : contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)
      (contractedInterface (D.complementaryInputNext red) (D.ComplementaryRegular red)
        ⟨(D.sewing red).rightPiece a, D.originalSelected_not_complementary red a⟩) =
    D.complementaryLeftSelection red b :=
    (contractedNext_iff _ _ _ _).mpr (by simpa only [complementaryLeftSelection,
      contractedEnd_interface, contractedStart_selection] using hb)
  have hp := (Equiv.eq_symm_apply
    (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red))).mpr ht
  rw [D.complementaryExteriorResidualEquiv_interval_occurrence,
    ← D.complementaryExteriorGlobalEquiv_selection,
    ← D.complementaryExteriorGlobalEquiv_next]
  exact congrArg (fun z => D.complementaryExteriorGlobalEquiv red (.inl z)) hp.symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
