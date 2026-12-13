module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenIntervals

/-!
# External incidence of flattened marked sewings

The maximal regular interval comparison retains both original external
interfaces, and therefore the actual endpoint permutation
(BHPW Figure 1, l.478–487, (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- The actual initial position at each original ordered binding side
is fixed by the remaining-segment comparison (BHPW l.478–487, 616–620). -/
theorem flattenRemainingSegment_binding_first (s : D.OriginalSide) :
    D.flattenRemainingSegment m n hm hn ⟨(D.originalBindingPiece s).val, 0⟩ =
      ((D.flatten m n hm hn).originalBindingPiece s).val :=
  Subtype.ext (D.flattenAllSegment_binding m n hm hn s)

/-- The final position at an ordered binding side is the same unique
position, since extra marks occur only on regular pieces
(BHPW Figure 1, l.478–487, 616–620). -/
theorem flattenRemainingSegment_binding_last (s : D.OriginalSide) :
    D.flattenRemainingSegment m n hm hn
      ⟨(D.originalBindingPiece s).val,
        Fin.last (D.remainingExtraMarks m n (D.originalBindingPiece s).val)⟩ =
      ((D.flatten m n hm hn).originalBindingPiece s).val := by
  cases s <;> exact D.flattenRemainingSegment_binding_first m n hm hn _

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)
  (m : (red : Bool) → RegularPiece F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft → ℕ)
  (n : (red : Bool) → RegularPiece G red (D.sewing red).circleRight
    (D.sewing red).marksRight → ℕ)
  (hm : ∀ red i, m red ((D.sewing red).intervalLeft i) = 0)
  (hn : ∀ red i, n red ((D.sewing red).intervalRight i) = 0)

/-- External interfaces keep their exact original ordered binding
side labels (BHPW l.478–487, 616–620). -/
theorem flatten_externalOriginalSideEquiv (red terminal : Bool)
    (x : D.ExternalOriginalSide red terminal) :
    ((D.flatten m n hm hn).externalOriginalSideEquiv red terminal x).val =
      (D.externalOriginalSideEquiv red terminal x).val := by
  cases x <;> rfl

/-- The actual initial interface at every external ordered binding
side is retained by flattening (BHPW l.478–487, 616–620). -/
theorem flatten_regularInitialEquiv (red : Bool) (x : D.ExternalOriginalSide red true) :
    (D.sewing red).flattenRegularInitialEquiv (m red) (n red) (hm red) (hn red)
      (D.regularInitialEquiv red x) =
      (D.flatten m n hm hn).regularInitialEquiv red x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [(D.sewing red).flattenRegularInitialEquiv_val]
  have ho := congrArg (fun b : (D.sewing red).BindingPiece =>
    (D.sewing red).remainingNext b.val) (D.before_regularInitialEquiv red x)
  simp only [RegularContinuation.before, Equiv.apply_symm_apply] at ho
  have hf := congrArg (fun b : ((D.flatten m n hm hn).sewing red).BindingPiece =>
    ((D.flatten m n hm hn).sewing red).remainingNext b.val)
    ((D.flatten m n hm hn).before_regularInitialEquiv red x)
  simp only [RegularContinuation.before, Equiv.apply_symm_apply] at hf
  rw [D.flatten_externalOriginalSideEquiv] at hf
  let s := (D.externalOriginalSideEquiv red true x).val
  have hs := ((D.sewing red).flattenRemainingSegment_last (m red) (n red) (hm red) (hn red)
    ((D.sewing red).originalBindingPiece s).val).symm
  rw [(D.sewing red).flattenRemainingSegment_binding_last] at hs
  exact (congrArg (fun z : (D.sewing red).RemainingSegment =>
    (D.sewing red).flattenRemainingSegment (m red) (n red) (hm red) (hn red) ⟨z, 0⟩) ho).trans
      (hs.trans hf.symm)

/-- The actual terminal interface at every external ordered binding
side is retained by flattening (BHPW l.478–487, 616–620). -/
theorem flatten_regularTerminalEquiv (red : Bool) (x : D.ExternalOriginalSide red false) :
    (D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red)
      (D.regularTerminalEquiv red x) =
      (D.flatten m n hm hn).regularTerminalEquiv red x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [(D.sewing red).flattenRegularTerminalEquiv_val]
  apply ((D.flatten m n hm hn).sewing red).remainingNext.injective
  have ho := congrArg (fun b : (D.sewing red).BindingPiece => b.val)
    (D.after_regularTerminalEquiv red x)
  have hf := congrArg (fun b : ((D.flatten m n hm hn).sewing red).BindingPiece => b.val)
    ((D.flatten m n hm hn).after_regularTerminalEquiv red x)
  simp only [RegularContinuation.after] at ho hf
  rw [D.flatten_externalOriginalSideEquiv] at hf
  exact ((D.sewing red).flattenRemainingSegment_last (m red) (n red) (hm red) (hn red)
    (D.regularTerminalEquiv red x).val.val).trans
    ((congrArg (fun z : (D.sewing red).RemainingSegment =>
      (D.sewing red).flattenRemainingSegment (m red) (n red) (hm red) (hn red) ⟨z, 0⟩) ho).trans
      (((D.sewing red).flattenRemainingSegment_binding_first (m red) (n red) (hm red) (hn red)
        (D.externalOriginalSideEquiv red false x).val).trans hf.symm))

/-- External endpoint continuation returns the actual terminal
interface of its maximal regular interval (BHPW l.616–620). -/
theorem regularExternalEndpoints_terminal (red : Bool) (x : D.ExternalOriginalSide red true) :
    D.regularTerminalEquiv red (D.regularExternalEndpoints red x) =
      (D.sewing red).regularEndpoints (D.regularInitialEquiv red x) := by
  simp only [regularExternalEndpoints, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Flattening preserves the independently constructed permutation
from outgoing to incoming external interfaces (BHPW l.478–487, 616–620). -/
theorem flatten_regularExternalEndpoints (red : Bool) (x : D.ExternalOriginalSide red true) :
    (D.flatten m n hm hn).regularExternalEndpoints red x = D.regularExternalEndpoints red x := by
  have h := (D.sewing red).flatten_regularEndpoints (m red) (n red) (hm red) (hn red)
    (D.regularInitialEquiv red x)
  rw [D.flatten_regularInitialEquiv] at h
  exact ((D.flatten m n hm hn).regularTerminalEquiv red).injective
    (((D.flatten m n hm hn).regularExternalEndpoints_terminal red x).trans
      (h.symm.trans ((congrArg
        ((D.sewing red).flattenRegularTerminalEquiv (m red) (n red) (hm red) (hn red))
        (D.regularExternalEndpoints_terminal red x)).symm.trans
          (D.flatten_regularTerminalEquiv m n hm hn red (D.regularExternalEndpoints red x)))))

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
