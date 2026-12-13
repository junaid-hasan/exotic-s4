module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenRemaining

/-!
# Maximal regular output intervals after flattening

The constructed remaining-segment conjugacy identifies the actual maximal
regular intervals. Both interfaces and the endpoint continuation are
retained after suppressing selected occurrences and added marks
(BHPW l.478–487, 597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Finite original remaining occurrences (BHPW l.616–620). -/
local instance flattenIntervalFintype : Fintype D.RemainingSegment := Fintype.ofFinite _

/-- Actual regular pieces after extra subdivision and after flattening
correspond, including at suppressed common boundary points
(BHPW l.597–620). -/
def flattenRegularPieceEquiv :
    Piece (RegularSubdivision.RefinedRegular (D.remainingExtraMarks m n) D.IsRegular) ≃
      Piece (D.flatten m n hm hn).IsRegular :=
  (D.flattenRemainingSegment m n hm hn).subtypeEquiv
    (fun x => (D.flattenRemainingSegment_regular m n hm hn x).symm)

/-- The regular-piece bijection preserves and reflects actual oriented
adjacency in the remaining boundary (BHPW l.597–620). -/
theorem flattenRegularPiece_adjacency
    (x y : Piece (RegularSubdivision.RefinedRegular (D.remainingExtraMarks m n) D.IsRegular)) :
    RegularSubdivision.next D.remainingNext (D.remainingExtraMarks m n) x.val = y.val ↔
      (D.flatten m n hm hn).remainingNext
        (D.flattenRegularPieceEquiv m n hm hn x).val =
        (D.flattenRegularPieceEquiv m n hm hn y).val :=
  ⟨fun h => (D.flattenRemainingSegment_next m n hm hn x.val).symm.trans
      (congrArg (D.flattenRemainingSegment m n hm hn) h),
    fun h => (D.flattenRemainingSegment m n hm hn).injective
      ((D.flattenRemainingSegment_next m n hm hn x.val).trans h)⟩

/-- Every original maximal regular interval has exactly its actual
initial piece in the flattened sewing (BHPW l.478–487, 616–620). -/
def flattenRegularInitialEquiv : D.RegularInitial ≃ (D.flatten m n hm hn).RegularInitial :=
  (RegularSubdivision.initialEquiv D.remainingNext
    (D.remainingExtraMarks m n) D.IsRegular).symm.trans
    (RegularContinuation.initialEquiv
      (RegularSubdivision.next D.remainingNext (D.remainingExtraMarks m n))
      (D.flatten m n hm hn).remainingNext
      (RegularSubdivision.RefinedRegular (D.remainingExtraMarks m n) D.IsRegular)
      (D.flatten m n hm hn).IsRegular (D.flattenRegularPieceEquiv m n hm hn)
      (D.flattenRegularPiece_adjacency m n hm hn))

/-- Every original terminal interface has exactly its actual final
piece in the flattened sewing (BHPW l.478–487, 616–620). -/
def flattenRegularTerminalEquiv : D.RegularTerminal ≃ (D.flatten m n hm hn).RegularTerminal :=
  (RegularSubdivision.terminalEquiv D.remainingNext
    (D.remainingExtraMarks m n) D.IsRegular).symm.trans
    (RegularContinuation.terminalEquiv
      (RegularSubdivision.next D.remainingNext (D.remainingExtraMarks m n))
      (D.flatten m n hm hn).remainingNext
      (RegularSubdivision.RefinedRegular (D.remainingExtraMarks m n) D.IsRegular)
      (D.flatten m n hm hn).IsRegular (D.flattenRegularPieceEquiv m n hm hn)
      (D.flattenRegularPiece_adjacency m n hm hn))

/-- Initial interfaces are the initial added positions on the actual
original initial pieces (BHPW l.478–487, 616–620). -/
@[simp] theorem flattenRegularInitialEquiv_val (a : D.RegularInitial) :
    (D.flattenRegularInitialEquiv m n hm hn a).val.val =
      D.flattenRemainingSegment m n hm hn ⟨a.val.val, 0⟩ := rfl

/-- Terminal interfaces are the final added positions on the actual
original terminal pieces (BHPW l.478–487, 616–620). -/
@[simp] theorem flattenRegularTerminalEquiv_val (a : D.RegularTerminal) :
    (D.flattenRegularTerminalEquiv m n hm hn a).val.val =
      D.flattenRemainingSegment m n hm hn
        ⟨a.val.val, Fin.last (D.remainingExtraMarks m n a.val.val)⟩ := rfl

/-- The constructed interval comparison preserves actual continuation
from the initial to the terminal interface (BHPW l.478–487, 616–620). -/
theorem flatten_regularEndpoints (a : D.RegularInitial) :
    D.flattenRegularTerminalEquiv m n hm hn (D.regularEndpoints a) =
      (D.flatten m n hm hn).regularEndpoints (D.flattenRegularInitialEquiv m n hm hn a) := by
  have hr := RegularSubdivision.endpoints_refinement D.remainingNext
    (D.remainingExtraMarks m n) D.IsRegular
    ((RegularSubdivision.initialEquiv D.remainingNext
      (D.remainingExtraMarks m n) D.IsRegular).symm a)
  simp only [Equiv.apply_symm_apply] at hr
  have hs := (Equiv.symm_apply_eq
    (RegularSubdivision.terminalEquiv D.remainingNext (D.remainingExtraMarks m n) D.IsRegular)).mpr
    hr.symm
  simp only [flattenRegularTerminalEquiv, flattenRegularInitialEquiv,
    regularEndpoints, Equiv.trans_apply]
  rw [hs]
  exact RegularContinuation.endpoints_transport _ _ _ _ _ _ _

end ExoticS4.Gl2.Blanchet.MarkedSewing
