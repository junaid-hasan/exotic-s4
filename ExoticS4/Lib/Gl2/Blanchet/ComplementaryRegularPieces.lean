module

public import ExoticS4.Lib.Gl2.Blanchet.CoarsenedRegularPieces
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryResidualRecovery
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedWeb

/-!
# Original regular pieces in the second complementary sewing

Classify both actual unselected regular boundaries used in complementary
sewing. The reflected exterior retains precisely the original selected
intervals and whole circles; the closing boundary retains precisely the
original first-input residual pieces (BHPW l.430–432, 616–627, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Reflection of an original selected interval is outside the
complementary support (BHPW l.616–627, 774). -/
theorem complementaryReflectedSelected_not_complementary (a : (D.sewing red).Interval) :
    ¬ D.ComplementaryReverseRegular red
      (reversePiece G red (D.sewing red).circleRight (D.sewing red).marksRight
        ((D.sewing red).intervalRight a)).val := by
  intro hx
  exact hx.2 ⟨a, ((reverseSegment G red (D.sewing red).circleRight
    (D.sewing red).marksRight).symm_apply_apply ((D.sewing red).intervalRight a).val).symm⟩

/-- Every reflected regular piece outside the complementary support
is an original selected interval (BHPW l.616–627, 774). -/
theorem complementaryReflectedSelected_iff
    (x : RegularPiece G red (D.sewing red).circleRight (D.sewing red).marksRight) :
    x ∈ Set.range (D.sewing red).intervalRight ↔
      ¬ D.ComplementaryReverseRegular red
        (reversePiece G red (D.sewing red).circleRight (D.sewing red).marksRight x).val := by
  constructor
  · exact fun ⟨a, ha⟩ => ha ▸ D.complementaryReflectedSelected_not_complementary red a
  · exact fun hx => Classical.byContradiction (fun hn => hx
      ((congrArg (D.ComplementaryRegular red)
        ((reverseSegment G red (D.sewing red).circleRight
          (D.sewing red).marksRight).symm_apply_apply x.val)).mpr
            ⟨x.property, fun ⟨a, ha⟩ => hn ⟨a, Subtype.ext ha⟩⟩))

/-- The unselected reflected regular pieces are precisely the original
selected interval occurrences (BHPW l.616–627, 774). -/
def complementaryReflectedSelectedEquiv : (D.sewing red).Interval ≃
    {x : RegularPiece G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight //
      ¬ D.ComplementaryReverseRegular red x.val} :=
  (Equiv.ofInjective (D.sewing red).intervalRight (D.sewing red).intervalRight.injective).trans
    ((reversePiece G red (D.sewing red).circleRight (D.sewing red).marksRight).subtypeEquiv
      (D.complementaryReflectedSelected_iff red))

/-- Reindexing the complete exterior interval family does not alter
its actual selected subset (BHPW l.616–627, 774). -/
theorem complementaryExteriorSelection_range :
    Set.range (D.complementaryExteriorSelection red) =
      Set.range (coarsenedIntervalSelection G.reverse red (D.sewing red).circleRight
        (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
        (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCircle_range red)) :=
  Set.ext (fun _ => ⟨fun ⟨a, ha⟩ => ⟨D.complementaryReverseIntervalEquiv red a, ha⟩,
    fun ⟨a, ha⟩ => ⟨(D.complementaryReverseIntervalEquiv red).symm a,
      (congrArg (fun b => coarsenedIntervalSelection G.reverse red
        (D.sewing red).circleRight (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
        (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCircle_range red) b)
          ((D.complementaryReverseIntervalEquiv red).apply_symm_apply a)).trans ha⟩⟩)

/-- Reindexing the complete closing interval family does not alter
its actual selected subset (BHPW l.616–627, 774). -/
theorem complementaryClosingSelection_range :
    Set.range (D.complementaryClosingSelection h H red) =
      Set.range (coarsenedIntervalSelection H red (D.subdivisionCircle red)
        (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
        (D.complementaryTest_regular h H red) (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCircle_range h H red)) :=
  Set.ext (fun _ => ⟨fun ⟨a, ha⟩ => ⟨D.complementaryTestIntervalEquiv h H red a, ha⟩,
    fun ⟨a, ha⟩ => ⟨(D.complementaryTestIntervalEquiv h H red).symm a,
      (congrArg (fun b => coarsenedIntervalSelection H red
        (D.subdivisionCircle red) (D.subdivisionMarks red) (D.ComplementaryTestRegular h H red)
        (D.complementaryTest_regular h H red) (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCircle_range h H red) b)
          ((D.complementaryTestIntervalEquiv h H red).apply_symm_apply a)).trans ha⟩⟩)

/-- All unselected regular pieces on the actual complementary exterior
are the original selected intervals and restored whole circles
(BHPW l.430–432, 616–627, 774). -/
def complementaryExteriorResidualEquiv : (D.sewing red).Interval ⊕ (D.sewing red).Circle ≃
    {x : RegularPiece G.reverse red (D.complementaryExteriorCircle red)
        (D.complementaryExteriorCoarsenedMarks red) //
      x ∉ Set.range (D.complementaryExteriorSelection red)} :=
  (Equiv.sumCongr (D.complementaryReflectedSelectedEquiv red) (Equiv.refl _)).trans
    ((coarsenedResidualEquiv G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
      (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
      (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red)).trans
        ((Equiv.refl _).subtypeEquiv (fun x => (congrArg (fun s => x ∉ s)
          (D.complementaryExteriorSelection_range red)).to_iff.symm)))

/-- All unselected regular pieces on the actual complementary closing
boundary are exactly the original first-input residual pieces
(BHPW l.616–627, 774). -/
def complementaryClosingResidualEquiv : D.InputResidual red ≃
    {x : RegularPiece H red (D.complementaryClosingCircle h H red)
        (D.complementaryClosingCoarsenedMarks h H red) //
      x ∉ Set.range (D.complementaryClosingSelection h H red)} :=
  (D.closingResidualEquiv h H red).trans
    ((Equiv.sumEmpty _ Empty).symm.trans
      ((coarsenedResidualEquiv H red (D.subdivisionCircle red) (D.subdivisionMarks red)
        (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
        (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red)).trans
          ((Equiv.refl _).subtypeEquiv
            (fun x => (congrArg (fun s => x ∉ s)
              (D.complementaryClosingSelection_range h H red)).to_iff.symm))))

/-- Every retained regular piece in the actual complementary sewn
boundary is recovered from an original first-input occurrence:
selected intervals, selected whole circles, or residual pieces
(BHPW l.430–432, 616–627, 774). -/
def complementaryRegularPiecesEquiv :
    ((D.sewing red).Interval ⊕ (D.sewing red).Circle) ⊕ D.InputResidual red ≃
      Piece (D.complementaryMarkedSewing h H red).IsRegular :=
  (Equiv.sumCongr (D.complementaryExteriorResidualEquiv red)
    (D.complementaryClosingResidualEquiv h H red)).trans
      (D.complementaryMarkedSewing h H red).residualPiecesEquiv

open Classical in
/-- The original marked regular boundary is the disjoint union of its
selected intervals and residual pieces (BHPW l.616–627, 774). -/
def inputRegularPiecesEquiv : (D.sewing red).Interval ⊕ D.InputResidual red ≃
    RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft :=
  (Equiv.sumCongr
    (Equiv.ofInjective (D.sewing red).intervalLeft (D.sewing red).intervalLeft.injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (fun x => x ∈ Set.range (D.sewing red).intervalLeft))

/-- Recover every original first-input regular piece and every original
selected whole circle from the actual second complementary sewing.
The piece bijection alone does not assert cross-port adjacency
(BHPW l.430–432, 616–627, 774). -/
def complementaryInputPieceEquiv :
    RegularPiece F red (D.sewing red).circleLeft (D.sewing red).marksLeft ⊕
        (D.sewing red).Circle ≃
      Piece (D.complementaryMarkedSewing h H red).IsRegular :=
  (Equiv.sumCongr (D.inputRegularPiecesEquiv red).symm (Equiv.refl _)).trans
    (((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm)).trans (D.complementaryRegularPiecesEquiv h H red))

/-- Original selected intervals are recovered at their reflected and
coarsened exterior occurrences (BHPW l.616–627, 774). -/
theorem complementaryInputPieceEquiv_selected (a : (D.sewing red).Interval) :
    D.complementaryInputPieceEquiv h H red (.inl ((D.sewing red).intervalLeft a)) =
      (D.complementaryMarkedSewing h H red).residualLeft
        (D.complementaryExteriorResidualEquiv red (.inl a)) := by
  change D.complementaryInputPieceEquiv h H red
    (.inl (D.inputRegularPiecesEquiv red (.inl a))) = _
  simp only [complementaryInputPieceEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.symm_apply_apply]
  rfl

/-- Original residual pieces are recovered on the arbitrary closing
side of the actual second sewing (BHPW l.616–627, 774). -/
theorem complementaryInputPieceEquiv_residual (x : D.InputResidual red) :
    D.complementaryInputPieceEquiv h H red (.inl x.val) =
      (D.complementaryMarkedSewing h H red).residualRight
        (D.complementaryClosingResidualEquiv h H red x) := by
  change D.complementaryInputPieceEquiv h H red
    (.inl (D.inputRegularPiecesEquiv red (.inr x))) = _
  simp only [complementaryInputPieceEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.symm_apply_apply]
  rfl

/-- Every old whole circle is recovered as its restored exterior
piece, including when every original interval was selected
(BHPW l.430–432, 616–627, 774). -/
theorem complementaryInputPieceEquiv_circle (c : (D.sewing red).Circle) :
    D.complementaryInputPieceEquiv h H red (.inr c) =
      (D.complementaryMarkedSewing h H red).residualLeft
        (D.complementaryExteriorResidualEquiv red (.inr c)) := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
