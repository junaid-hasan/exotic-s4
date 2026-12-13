module

public import ExoticS4.Lib.Gl2.Blanchet.CutCircleIntervals
public import ExoticS4.Lib.Gl2.Blanchet.MarkedIntervalRefinement

/-!
# Coarsening selected intervals on a cut circle

Suppress precisely the internal marks of the actual maximal selected
intervals. The unselected cut piece survives, so the resulting actual
marked selection is separated even across cyclic wraparound
(BHPW (2.19), l.616–620, and l.774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle

variable {n : ℕ} (R : Fin (n + 1) → Prop) (hzero : ¬ R 0)

/-- Actual endpoint subdivision after suppressing selected interiors
(BHPW l.616–620, 774). -/
def contractedEndpoints : Finset ℕ :=
  IntervalCommonRefinement.suppress (Finset.range (n + 2)) (intervalEndpoints R)

/-- The initial boundary point of the cut piece survives coarsening
(BHPW l.616–620, 774). -/
theorem zero_mem_contractedEndpoints : 0 ∈ contractedEndpoints R :=
  (IntervalCommonRefinement.mem_suppress _ _ _).mpr
    ⟨Finset.mem_range.mpr (by omega), fun _ h => Nat.not_lt_zero _ h.1⟩

/-- The terminal boundary point at the cut also survives coarsening
(BHPW l.616–620, 774). -/
theorem last_mem_contractedEndpoints : n + 1 ∈ contractedEndpoints R :=
  (IntervalCommonRefinement.mem_suppress _ _ _).mpr
    ⟨Finset.mem_range.mpr (by omega), fun a ha => (not_lt_of_ge
      (Nat.succ_le_of_lt (endpoints _ R a).val.val.isLt)) ha.2⟩

/-- At least one actual circle piece is retained (BHPW l.616–620, 774). -/
theorem contractedEndpoints_card : 2 ≤ (contractedEndpoints R).card :=
  Finset.one_lt_card.mpr ⟨0, zero_mem_contractedEndpoints R,
    n + 1, last_mem_contractedEndpoints R, Nat.zero_ne_add_one _⟩

/-- Number of marks on the coarsened original circle
(BHPW l.616–620, 774). -/
def contractedMarks : ℕ := (contractedEndpoints R).card - 2

/-- The constructed endpoint count is that of the actual marking
(BHPW l.616–620, 774). -/
theorem contractedMarks_card : (contractedEndpoints R).card = contractedMarks R + 2 :=
  (Nat.sub_add_cancel (contractedEndpoints_card R)).symm

/-- Each actual maximal interval becomes one whole closed piece of the
coarsened subdivision (BHPW l.616–620, 774). -/
def contractedSelection : Initial (finRotate (n + 1)) R ↪
    IntervalCommonRefinement.Piece (contractedEndpoints R) :=
  IntervalCommonRefinement.suppressedSelection (Finset.range (n + 2)) (intervalEndpoints R)
    (intervalEndpoints_mem R) (intervalEndpoints_lt R hzero) (intervalEndpoints_disjoint R hzero)

/-- The actual unselected cut guarantees that no selected piece is
first in the coarsened subdivision (BHPW l.616–620, 774). -/
theorem contractedSelection_position_pos (a : Initial (finRotate (n + 1)) R) :
    0 < (IntervalCommonRefinement.piecePosition (contractedEndpoints R)
      (contractedSelection R hzero a)).val := by
  exact lt_of_le_of_lt (Nat.zero_le _) ((IntervalCommonRefinement.position
    (contractedEndpoints R)).strictMono (show
      (⟨0, zero_mem_contractedEndpoints R⟩ : contractedEndpoints R) <
        ⟨(intervalEndpoints R a).1, (contractedSelection R hzero a).property.1⟩ from
          intervalEndpoints_start_pos R hzero a))

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} (circle : C ↪ W.CircleOf red)
  (m : WebPrefoam.MarkedBoundary.Regular red circle → ℕ)
  (c : WebPrefoam.MarkedBoundary.UnselectedCircle red circle)
  (hm : m (.inr c) = contractedMarks R)

/-- Select the contracted intervals in an actual marked original
circle, with the constructed number of marks (BHPW l.616–620, 774). -/
def markedSelectionOn : Initial (finRotate (n + 1)) R ↪
    WebPrefoam.MarkedBoundary.RegularPiece F red circle m :=
  (contractedSelection R hzero).trans
    (IntervalCommonRefinement.pieceEmbedding F red circle m (.inr c) (contractedEndpoints R)
      ((contractedMarks_card R).trans (congrArg (· + 2) hm.symm)))

/-- The actual marked successor cannot join two selected pieces,
including when the first is the last piece of the circle. The cut
condition is proved from its unselected original piece
(BHPW l.616–620, 774). -/
theorem markedSelectionOn_separated (a b : Initial (finRotate (n + 1)) R) :
    WebPrefoam.MarkedBoundary.next F red circle m
        (markedSelectionOn R hzero F red circle m c hm a).val ≠
      (markedSelectionOn R hzero F red circle m c hm b).val := by
  exact IntervalCommonRefinement.pieceEmbedding_separated F red circle m (.inr c)
    (contractedEndpoints R) ((contractedMarks_card R).trans (congrArg (· + 2) hm.symm))
    (contractedSelection R hzero)
    (IntervalCommonRefinement.intervals_endpoints_ne (intervalEndpoints R)
      (intervalEndpoints_lt R hzero) (intervalEndpoints_disjoint R hzero))
    (fun _ _ i => Nat.ne_of_gt (contractedSelection_position_pos R hzero i)) a b

end ExoticS4.Gl2.Blanchet.RegularContinuation.CutCircle
