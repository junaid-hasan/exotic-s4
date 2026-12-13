module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingChainSubdivision
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSubdivisionAdjacency

/-!
# Expansion of the actual output boundary into original pieces

Expand both binding and regular intervals and circles into all their
original occurrences. Newly closed bindings remain separate circles.
The alternating corner successor is the actual output successor
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Open binding sides alternate with maximal regular intervals;
regular circles and newly closed binding sides are separate
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
abbrev ExpansionBase :=
  ((D.OpenContinuedBinding × FacetSide red) ⊕ (D.sewing red).RegularInitial) ⊕
    ((D.sewing red).RegularCircle ⊕ (D.ClosedContinuedBinding × FacetSide red))

/-- The alternating actual corner successor, together with fixed circle
indices, before all original subdivisions are restored
(BHPW Figure 1, l.478–487, 616–627). -/
def expansionBaseNext : Equiv.Perm (D.ExpansionBase red) :=
  Equiv.sumCongr
    (AlternatingBoundary.next (D.initialSideEquiv red)
      ((D.sewing red).regularEndpoints.trans (D.terminalSideEquiv red).symm)) (Equiv.refl _)

/-- The precise number of extra original pieces on each actual output
interval or circle (BHPW l.478–487, 616–627, 728–740). -/
def expansionCount (h : D.Compatible) : D.ExpansionBase red → ℕ
  | .inl (.inl s) => D.bindingIntervalLength red s - 1
  | .inl (.inr a) => RegularContinuation.edgeMarks (D.sewing red).remainingNext
      (D.sewing red).IsRegular a
  | .inr (.inl c) => RegularContinuation.circleMarks (D.sewing red).remainingNext
      (D.sewing red).IsRegular c
  | .inr (.inr s) => D.bindingCircleLength red h s - 1

/-- The finite actual output components have finitely many original
occurrences (BHPW l.478–487, 616–627, 728–740). -/
local instance expansionBaseFintype : Fintype (D.ExpansionBase red) := Fintype.ofFinite _

/-- The complete expansion of actual output binding and regular pieces
is bijective with all original remaining segment occurrences. This
includes every piece on a newly closed binding circle
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def boundaryExpansion (h : D.Compatible) :
    RegularSubdivision.Segment (D.expansionCount red h) ≃ (D.sewing red).RemainingSegment :=
  (Equiv.sumSigmaDistrib _).trans
    ((Equiv.sumCongr (Equiv.sumSigmaDistrib _) (Equiv.sumSigmaDistrib _)).trans
      (((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        (Equiv.sumSumSumComm _ _ _ _)).trans
        ((Equiv.sumCongr
          ((Equiv.sumCongr
            (Equiv.sigmaCongrRight (fun s => finCongr
              (Nat.sub_add_cancel (D.bindingIntervalLength_pos red s))))
            (Equiv.sigmaCongrRight (fun s => finCongr
              (Nat.sub_add_cancel (D.bindingCircleLength_pos red h s))))).trans
                (D.bindingSubdivision red h))
          (RegularContinuation.subdivision (D.sewing red).remainingNext
            (D.sewing red).IsRegular)).trans
              (RegularContinuation.suppressionPartition (D.sewing red).IsRegular))))

/-- The outgoing interface of an expanded binding side is precisely
the side before its actual maximal regular interval
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingTerminal_before_regular (s : D.OpenContinuedBinding × FacetSide red) :
    (D.bindingIntervalTerminal red s).val =
      RegularContinuation.before (D.sewing red).remainingNext (D.sewing red).IsRegular
        (D.initialSideEquiv red s) := by
  obtain ⟨x, rfl⟩ := (D.externalSideEquiv red true).surjective s
  simp only [bindingIntervalTerminal, initialSideEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, bindingTerminalEquiv_val, before_regularInitialEquiv]

/-- The incoming interface of an expanded binding side is precisely
the side after its actual incoming maximal regular interval
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingInitial_after_regular (s : D.OpenContinuedBinding × FacetSide red) :
    (D.bindingIntervalInitial red s).val =
      RegularContinuation.after (D.sewing red).remainingNext (D.sewing red).IsRegular
        (D.terminalSideEquiv red s) := by
  obtain ⟨x, rfl⟩ := (D.externalSideEquiv red false).surjective s
  simp only [bindingIntervalInitial, terminalSideEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, bindingInitialEquiv_val, after_regularTerminalEquiv]

/-- Expanding an open binding side gives its actual directed interval
positions (BHPW Figure 1, l.478–487, 616–627). -/
@[simp] theorem boundaryExpansion_bindingInterval (h : D.Compatible)
    (s : D.OpenContinuedBinding × FacetSide red)
    (i : Fin (D.expansionCount red h (.inl (.inl s)) + 1)) :
    D.boundaryExpansion red h ⟨.inl (.inl s), i⟩ =
      (D.bindingSubdivision red h (.inl ⟨s,
        finCongr (Nat.sub_add_cancel (D.bindingIntervalLength_pos red s)) i⟩)).val := rfl

/-- Expanding a regular interval gives its actual retained original
regular pieces (BHPW l.478–487, 616–627). -/
@[simp] theorem boundaryExpansion_regularInterval (h : D.Compatible)
    (a : (D.sewing red).RegularInitial)
    (i : Fin (D.expansionCount red h (.inl (.inr a)) + 1)) :
    D.boundaryExpansion red h ⟨.inl (.inr a), i⟩ =
      (RegularContinuation.subdivision (D.sewing red).remainingNext (D.sewing red).IsRegular
        (.inl ⟨a, i⟩)).val := rfl

/-- Expanding a regular circle retains all of its original occurrences
(BHPW l.430–432, 616–627). -/
@[simp] theorem boundaryExpansion_regularCircle (h : D.Compatible)
    (c : (D.sewing red).RegularCircle)
    (i : Fin (D.expansionCount red h (.inr (.inl c)) + 1)) :
    D.boundaryExpansion red h ⟨.inr (.inl c), i⟩ =
      (RegularContinuation.subdivision (D.sewing red).remainingNext (D.sewing red).IsRegular
        (.inr ⟨c, i⟩)).val := rfl

/-- Expanding a newly closed binding side retains every original
occurrence on its actual closed chain (BHPW l.478–487, 728–740). -/
@[simp] theorem boundaryExpansion_bindingCircle (h : D.Compatible)
    (s : D.ClosedContinuedBinding × FacetSide red)
    (i : Fin (D.expansionCount red h (.inr (.inr s)) + 1)) :
    D.boundaryExpansion red h ⟨.inr (.inr s), i⟩ =
      (D.bindingSubdivision red h (.inr ⟨s,
        finCongr (Nat.sub_add_cancel (D.bindingCircleLength_pos red h s)) i⟩)).val := rfl

/-- Every internal position of the full expansion follows the actual
remaining boundary successor, through either color of interval or circle
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem boundaryExpansion_internal (h : D.Compatible) (a : D.ExpansionBase red)
    (i : Fin (D.expansionCount red h a + 1)) (hi : i.val < D.expansionCount red h a) :
    D.boundaryExpansion red h ⟨a, ⟨i.val + 1, by omega⟩⟩ =
      (D.sewing red).remainingNext (D.boundaryExpansion red h ⟨a, i⟩) := by
  rcases a with (s | a) | (c | s)
  · exact Function.iterate_succ_apply' (D.sewing red).remainingNext i.val _
  · exact Function.iterate_succ_apply' (D.sewing red).remainingNext i.val _
  · exact RegularContinuation.subdivision_circle_succ _ _ c i hi
  · simpa only [boundaryExpansion_bindingCircle, finCongr, Fin.cast, Equiv.coe_fn_mk] using
      D.bindingSubdivision_circle_succ red h s i.val
        (by change i.val < D.bindingCircleLength red h s - 1 at hi; omega)

/-- At the end of any expanded component the actual successor reaches
the first position of its actual next component. This includes both
binding/regular interfaces and the last-to-first steps of both kinds of
circle (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem boundaryExpansion_last (h : D.Compatible) (a : D.ExpansionBase red) :
    (D.sewing red).remainingNext
        (D.boundaryExpansion red h ⟨a, Fin.last (D.expansionCount red h a)⟩) =
      D.boundaryExpansion red h
        (RegularSubdivision.first (D.expansionCount red h) (D.expansionBaseNext red a)) := by
  rcases a with (s | a) | (c | s)
  · have ht : D.boundaryExpansion red h
        ⟨.inl (.inl s), Fin.last (D.expansionCount red h (.inl (.inl s)))⟩ =
        (D.bindingIntervalTerminal red s).val.val :=
      congrArg Subtype.val (D.bindingSubdivision_terminal red h s)
    exact (congrArg (D.sewing red).remainingNext ht).trans
      ((congrArg (fun z : (D.sewing red).BindingPiece =>
        (D.sewing red).remainingNext z.val) (D.bindingTerminal_before_regular red s)).trans
          ((D.sewing red).remainingNext.apply_symm_apply _))
  · have ht : D.boundaryExpansion red h
        ⟨.inl (.inr a), Fin.last (D.expansionCount red h (.inl (.inr a)))⟩ =
        ((D.sewing red).regularEndpoints a).val.val :=
      congrArg Subtype.val (RegularContinuation.subdivision_terminal
        (D.sewing red).remainingNext (D.sewing red).IsRegular a)
    simpa only [expansionBaseNext, AlternatingBoundary.next, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
      RegularSubdivision.first_apply, ht, boundaryExpansion_bindingInterval,
      bindingSubdivision_interval, RegularContinuation.intervalPiece,
      Fin.val_zero, Function.iterate_zero_apply, finCongr, Fin.cast, Equiv.coe_fn_mk,
      RegularContinuation.after, Equiv.apply_symm_apply] using
        congrArg Subtype.val (D.bindingInitial_after_regular red
          ((D.terminalSideEquiv red).symm ((D.sewing red).regularEndpoints a))).symm
  · exact RegularContinuation.subdivision_circle_last _ _ c
  · exact D.bindingSubdivision_circle_last red h s

/-- The fully expanded actual output successor is conjugate to the
actual original remaining boundary successor. Both continued binding
chains and regular chains, including both kinds of closed circle, are
compared at every original occurrence
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem boundaryExpansion_next (h : D.Compatible)
    (x : RegularSubdivision.Segment (D.expansionCount red h)) :
    D.boundaryExpansion red h
        (RegularSubdivision.next (D.expansionBaseNext red) (D.expansionCount red h) x) =
      (D.sewing red).remainingNext (D.boundaryExpansion red h x) := by
  rcases x with ⟨a, i⟩
  by_cases hi : i.val < D.expansionCount red h a
  · simpa only [RegularSubdivision.next_of_lt _ _ a i hi] using
      D.boundaryExpansion_internal red h a i hi
  · have he : i = Fin.last (D.expansionCount red h a) := Fin.ext
      (by have := i.isLt; simp only [Fin.val_last]; omega)
    simpa only [he, RegularSubdivision.next_last] using
      (D.boundaryExpansion_last red h a).symm

/-- The full expansion comparison induces an actual bijection of all
remaining cut-boundary circles. It does not discard newly closed binding
circles or regular circles (BHPW l.478–487, 616–627, 728–740). -/
def expansionCircleEquiv (h : D.Compatible) :
    BoundaryCycles (D.sewing red).remainingNext ≃ BoundaryCycles (D.expansionBaseNext red) :=
  (BoundaryCycles.congr _ _ (D.boundaryExpansion red h)
    (D.boundaryExpansion_next red h)).symm.trans
      (RegularSubdivision.circleEquiv (D.expansionBaseNext red) (D.expansionCount red h))

/-- Each expanded original occurrence represents the cycle of the
actual output component on which it lies
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
@[simp] theorem expansionCircleEquiv_mk (h : D.Compatible)
    (x : RegularSubdivision.Segment (D.expansionCount red h)) :
    D.expansionCircleEquiv red h ⟦D.boundaryExpansion red h x⟧ = ⟦x.1⟧ := by
  change RegularSubdivision.circleEquiv _ _
    ⟦(D.boundaryExpansion red h).symm (D.boundaryExpansion red h x)⟧ = _
  simp only [Equiv.symm_apply_apply, RegularSubdivision.circleEquiv_mk]

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
