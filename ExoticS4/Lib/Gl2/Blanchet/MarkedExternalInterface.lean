module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingInterface
public import ExoticS4.Lib.Gl2.Blanchet.RegularInterface

/-!
# Exhaustive external interfaces of regular continuation

Initial and terminal regular pieces correspond to the actual external
ordered binding sides, with the second input reflected. The proof uses
selected-piece incidence, so no external-interface bijection is assumed
(BHPW Figure 1, l.458–487, (2.19)–(2.20), l.616–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Original ordered binding sides at external vertices, with the
second boundary reflected (BHPW Figure 1, l.478–487, 616–627). -/
abbrev ExternalOriginalSide (terminal : Bool) :=
  {s : F.intervals.Interval × FacetSide red //
    F.intervals.endpoint (s.1, terminal ^^ red) ∉ Set.range D.vertexLeft} ⊕
  {s : G.intervals.Interval × FacetSide red //
    G.intervals.endpoint (s.1, (!terminal) ^^ red) ∉ Set.range D.vertexRight}

/-- At a first-side terminal corner, the outgoing first piece is
unselected precisely when the original binding endpoint is external
(BHPW Figure 1, l.478–487, 616–620). -/
theorem afterBindingLeft_unselected (s : F.intervals.Interval × FacetSide red) :
    afterBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s ∉
      Set.range (D.sewing red).intervalLeft ↔
    F.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexLeft := by
  have h := D.selectedLeft_iff red (endpoint_afterBinding F red
    (D.sewing red).circleLeft (D.sewing red).marksLeft s)
  have hv : W.toClosedWeb.incident (((F.corners red).edgeAfter s).val, false) =
      F.intervals.endpoint (s.1, !red) := by
    simpa only [BindingIntervals.vertex, Bool.true_xor] using (F.corners red).edgeAfter_vertex s
  rw [hv] at h
  exact not_congr h

/-- At a reflected second-side initial corner, the outgoing last piece
is unselected exactly at an external binding endpoint
(BHPW Figure 1, l.478–487, 616–627). -/
theorem beforeBindingRight_unselected (s : G.intervals.Interval × FacetSide red) :
    beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s ∉
      Set.range (D.sewing red).intervalRight ↔
    G.intervals.endpoint (s.1, red) ∉ Set.range D.vertexRight := by
  have h := D.selectedRight_iff red (endpoint_beforeBinding G red
    (D.sewing red).circleRight (D.sewing red).marksRight s)
  have hv : V.toClosedWeb.incident (((G.corners red).edgeBefore s).val, true) =
      G.intervals.endpoint (s.1, red) := by
    simpa only [BindingIntervals.vertex, Bool.false_xor] using (G.corners red).edgeBefore_vertex s
  rw [hv] at h
  exact not_congr h

/-- The first-side successor of an external binding side is its actual
first residual regular piece (BHPW Figure 1, l.478–487, 616–620). -/
theorem remainingNext_bindingLeft (s : F.intervals.Interval × FacetSide red)
    (h : F.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexLeft) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece (.inl s)).val =
      (D.sewing red).remainingLeft _ ((D.afterBindingLeft_unselected red s).mpr h) := by
  apply (D.sewing red).remainingNext_of_sewnNext
  rw [(D.sewing red).sewnNext_remaining]
  change Sum.inl (next F red _ _ (bindingPiece F red _ _ s)) = _
  rw [next_bindingPiece]
  rfl

/-- Reflection sends an external second-side binding corner to its
actual last residual regular piece (BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingNext_bindingRight (s : G.intervals.Interval × FacetSide red)
    (h : G.intervals.endpoint (s.1, red) ∉ Set.range D.vertexRight) :
    (D.sewing red).remainingNext ((D.sewing red).originalBindingPiece (.inr s)).val =
      (D.sewing red).remainingRight _ ((D.beforeBindingRight_unselected red s).mpr h) := by
  apply (D.sewing red).remainingNext_of_sewnNext
  rw [(D.sewing red).sewnNext_remaining]
  change Sum.inr ((next G red _ _).symm (bindingPiece G red _ _ s)) = _
  rw [show (next G red _ _).symm (bindingPiece G red _ _ s) =
      (beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s).val from
    (Equiv.symm_apply_eq _).mpr (next_beforeBinding G red _ _ s).symm]
  rfl

/-- An internal first-side binding corner crosses a selected trivalent
flag to another binding side; it cannot start a regular interval
(BHPW Figure 1, l.478–487, 616–620). -/
theorem not_regular_next_bindingLeft (s : F.intervals.Interval × FacetSide red)
    (h : F.intervals.endpoint (s.1, !red) ∈ Set.range D.vertexLeft) :
    ¬ (D.sewing red).IsRegular ((D.sewing red).remainingNext
      ((D.sewing red).originalBindingPiece (.inl s)).val) := by
  classical
  have hs : afterBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s ∈
      Set.range (D.sewing red).intervalLeft :=
    Classical.not_not.mp (mt (D.afterBindingLeft_unselected red s).mp (not_not.mpr h))
  obtain ⟨a, ha⟩ := hs
  have he : (D.sewing red).endpointLeft a false ≠ none := by
    change endpoint F red _ _ ((D.sewing red).intervalLeft a) false ≠ none
    rw [ha, endpoint_afterBinding]
    simp
  have hr := mt (D.endpoint_none_iff red a false).mpr he
  have hb : (D.sewing red).portBeforeRemaining a false =
      ((D.sewing red).originalBindingPiece (.inl s)).val := by
    apply Subtype.ext
    change Sum.inl ((next F red _ _).symm ((D.sewing red).leftPiece a)) = _
    have hv : (D.sewing red).leftPiece a =
        (afterBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s).val :=
      congrArg Subtype.val ha
    rw [hv, ← next_bindingPiece, Equiv.symm_apply_apply]
    rfl
  rw [← hb, (D.sewing red).remainingNext_port]
  simp only [MarkedSewing.IsRegular, MarkedSewing.portAfterRemaining,
    MarkedSewing.portAfter_false, Sum.elim_inr]
  exact mt (prev_regular_iff G red _ _ ((D.sewing red).intervalRight a)).mp hr

/-- An internal reflected second-side corner also continues to a
binding side across the common vertex (BHPW Figure 1, l.478–487, 616–627). -/
theorem not_regular_next_bindingRight (s : G.intervals.Interval × FacetSide red)
    (h : G.intervals.endpoint (s.1, red) ∈ Set.range D.vertexRight) :
    ¬ (D.sewing red).IsRegular ((D.sewing red).remainingNext
      ((D.sewing red).originalBindingPiece (.inr s)).val) := by
  classical
  have hs : beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s ∈
      Set.range (D.sewing red).intervalRight :=
    Classical.not_not.mp (mt (D.beforeBindingRight_unselected red s).mp (not_not.mpr h))
  obtain ⟨a, ha⟩ := hs
  have he : (D.sewing red).endpointRight a true ≠ none := by
    change endpoint G red _ _ ((D.sewing red).intervalRight a) true ≠ none
    rw [ha, endpoint_beforeBinding]
    simp
  have hl := mt (D.endpoint_none_iff red a true).mp he
  have hb : (D.sewing red).portBeforeRemaining a true =
      ((D.sewing red).originalBindingPiece (.inr s)).val := by
    apply Subtype.ext
    change Sum.inr (next G red _ _ ((D.sewing red).rightPiece a)) = _
    have hv : (D.sewing red).rightPiece a =
        (beforeBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s).val :=
      congrArg Subtype.val ha
    rw [hv, next_beforeBinding]
    rfl
  rw [← hb, (D.sewing red).remainingNext_port]
  simp only [MarkedSewing.IsRegular, MarkedSewing.portAfterRemaining,
    MarkedSewing.portAfter_true, Sum.elim_inl]
  exact mt (next_regular_iff F red _ _ ((D.sewing red).intervalLeft a)).mp hl


/-- The incoming first-side piece is unselected exactly at an external
initial binding endpoint (BHPW Figure 1, l.478–487, 616–620). -/
theorem beforeBindingLeft_unselected (s : F.intervals.Interval × FacetSide red) :
    beforeBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s ∉
      Set.range (D.sewing red).intervalLeft ↔
    F.intervals.endpoint (s.1, red) ∉ Set.range D.vertexLeft := by
  have h := D.selectedLeft_iff red (endpoint_beforeBinding F red
    (D.sewing red).circleLeft (D.sewing red).marksLeft s)
  have hv : W.toClosedWeb.incident (((F.corners red).edgeBefore s).val, true) =
      F.intervals.endpoint (s.1, red) := by
    simpa only [BindingIntervals.vertex, Bool.false_xor] using (F.corners red).edgeBefore_vertex s
  rw [hv] at h
  exact not_congr h

/-- Reflection makes the first piece after an external second-side
terminal binding corner incoming (BHPW Figure 1, l.478–487, 616–627). -/
theorem afterBindingRight_unselected (s : G.intervals.Interval × FacetSide red) :
    afterBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s ∉
      Set.range (D.sewing red).intervalRight ↔
    G.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexRight := by
  have h := D.selectedRight_iff red (endpoint_afterBinding G red
    (D.sewing red).circleRight (D.sewing red).marksRight s)
  have hv : V.toClosedWeb.incident (((G.corners red).edgeAfter s).val, false) =
      G.intervals.endpoint (s.1, !red) := by
    simpa only [BindingIntervals.vertex, Bool.true_xor] using (G.corners red).edgeAfter_vertex s
  rw [hv] at h
  exact not_congr h

/-- The actual incoming first-side piece reaches its external binding
side after suppression (BHPW Figure 1, l.478–487, 616–620). -/
theorem remainingPrev_bindingLeft (s : F.intervals.Interval × FacetSide red)
    (h : F.intervals.endpoint (s.1, red) ∉ Set.range D.vertexLeft) :
    (D.sewing red).remainingNext.symm ((D.sewing red).originalBindingPiece (.inl s)).val =
      (D.sewing red).remainingLeft _ ((D.beforeBindingLeft_unselected red s).mpr h) := by
  apply (Equiv.symm_apply_eq _).mpr
  symm
  apply (D.sewing red).remainingNext_of_sewnNext
  rw [(D.sewing red).sewnNext_remaining]
  change Sum.inl (next F red _ _ (beforeBinding F red _ _ s).val) = _
  rw [next_beforeBinding]
  rfl

/-- The actual incoming reflected second-side piece reaches its
external binding side (BHPW Figure 1, l.478–487, 616–627). -/
theorem remainingPrev_bindingRight (s : G.intervals.Interval × FacetSide red)
    (h : G.intervals.endpoint (s.1, !red) ∉ Set.range D.vertexRight) :
    (D.sewing red).remainingNext.symm ((D.sewing red).originalBindingPiece (.inr s)).val =
      (D.sewing red).remainingRight _ ((D.afterBindingRight_unselected red s).mpr h) := by
  apply (Equiv.symm_apply_eq _).mpr
  symm
  apply (D.sewing red).remainingNext_of_sewnNext
  rw [(D.sewing red).sewnNext_remaining]
  change Sum.inr ((next G red _ _).symm (afterBinding G red _ _ s).val) = _
  rw [← next_bindingPiece, Equiv.symm_apply_apply]
  rfl

/-- At a common first-side initial binding corner, the predecessor is
another binding side rather than a terminal regular piece
(BHPW Figure 1, l.478–487, 616–620). -/
theorem not_regular_prev_bindingLeft (s : F.intervals.Interval × FacetSide red)
    (h : F.intervals.endpoint (s.1, red) ∈ Set.range D.vertexLeft) :
    ¬ (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm
      ((D.sewing red).originalBindingPiece (.inl s)).val) := by
  classical
  have hs : beforeBinding F red (D.sewing red).circleLeft (D.sewing red).marksLeft s ∈
      Set.range (D.sewing red).intervalLeft :=
    Classical.not_not.mp (mt (D.beforeBindingLeft_unselected red s).mp (not_not.mpr h))
  obtain ⟨a, ha⟩ := hs
  have he : (D.sewing red).endpointLeft a true ≠ none := by
    change endpoint F red _ _ ((D.sewing red).intervalLeft a) true ≠ none
    rw [ha, endpoint_beforeBinding]
    simp
  have hr := mt (D.endpoint_none_iff red a true).mpr he
  have hb : (D.sewing red).portAfterRemaining a true =
      ((D.sewing red).originalBindingPiece (.inl s)).val := by
    apply Subtype.ext
    simp only [MarkedSewing.portAfterRemaining, MarkedSewing.portAfter_true]
    have hv := congrArg Subtype.val ha
    change (D.sewing red).leftPiece a = _ at hv
    rw [hv, next_beforeBinding]
    rfl
  rw [← hb, ← (D.sewing red).remainingNext_port, Equiv.symm_apply_apply]
  simp only [MarkedSewing.IsRegular, MarkedSewing.portBeforeRemaining,
    MarkedSewing.portBefore, ↓reduceIte, Sum.elim_inr]
  exact mt (next_regular_iff G red _ _ ((D.sewing red).intervalRight a)).mp hr

/-- At a common reflected second-side terminal binding corner, the
predecessor is a binding side (BHPW Figure 1, l.478–487, 616–627). -/
theorem not_regular_prev_bindingRight (s : G.intervals.Interval × FacetSide red)
    (h : G.intervals.endpoint (s.1, !red) ∈ Set.range D.vertexRight) :
    ¬ (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm
      ((D.sewing red).originalBindingPiece (.inr s)).val) := by
  classical
  have hs : afterBinding G red (D.sewing red).circleRight (D.sewing red).marksRight s ∈
      Set.range (D.sewing red).intervalRight :=
    Classical.not_not.mp (mt (D.afterBindingRight_unselected red s).mp (not_not.mpr h))
  obtain ⟨a, ha⟩ := hs
  have he : (D.sewing red).endpointRight a false ≠ none := by
    change endpoint G red _ _ ((D.sewing red).intervalRight a) false ≠ none
    rw [ha, endpoint_afterBinding]
    simp
  have hl := mt (D.endpoint_none_iff red a false).mp he
  have hb : (D.sewing red).portAfterRemaining a false =
      ((D.sewing red).originalBindingPiece (.inr s)).val := by
    apply Subtype.ext
    simp only [MarkedSewing.portAfterRemaining, MarkedSewing.portAfter_false]
    have hv := congrArg Subtype.val ha
    change (D.sewing red).rightPiece a = _ at hv
    rw [hv, ← next_bindingPiece, Equiv.symm_apply_apply]
    rfl
  rw [← hb, ← (D.sewing red).remainingNext_port, Equiv.symm_apply_apply]
  simp only [MarkedSewing.IsRegular, MarkedSewing.portBeforeRemaining,
    MarkedSewing.portBefore, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
  exact mt (prev_regular_iff F red _ _ ((D.sewing red).intervalLeft a)).mp hl


/-- Externality of an original ordered side at its specified oriented
endpoint (BHPW Figure 1, l.478–487, 616–627). -/
def SideExternal (terminal : Bool) (s : (D.sewing red).OriginalSide) : Prop :=
  match s with
  | .inl s => F.intervals.endpoint (s.1, terminal ^^ red) ∉ Set.range D.vertexLeft
  | .inr s => G.intervals.endpoint (s.1, (!terminal) ^^ red) ∉ Set.range D.vertexRight

/-- The sum presentation retains the actual original side and its
external endpoint (BHPW Figure 1, l.478–487). -/
def externalOriginalSideEquiv (terminal : Bool) :
    D.ExternalOriginalSide red terminal ≃
      {s : (D.sewing red).OriginalSide // D.SideExternal red terminal s} where
  toFun := Sum.elim (fun s => ⟨.inl s.val, s.property⟩) (fun s => ⟨.inr s.val, s.property⟩)
  invFun s := match s with
    | ⟨.inl s, h⟩ => .inl ⟨s, h⟩
    | ⟨.inr s, h⟩ => .inr ⟨s, h⟩
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨s | s, h⟩ <;> rfl

/-- A retained binding side is followed by a regular piece exactly at
its external outgoing endpoint; this includes every retained side
(BHPW Figure 1, l.478–487, 616–627). -/
theorem regular_next_binding_iff (s : (D.sewing red).OriginalSide) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext
      ((D.sewing red).originalBindingPiece s).val) ↔ D.SideExternal red true s := by
  classical
  cases s with
  | inl s =>
    simp only [SideExternal, Bool.true_xor]
    by_cases h : F.intervals.endpoint (s.1, !red) ∈ Set.range D.vertexLeft
    · exact iff_of_false (D.not_regular_next_bindingLeft red s h) (not_not.mpr h)
    · rw [D.remainingNext_bindingLeft red s h]
      exact iff_of_true trivial h
  | inr s =>
    simp only [SideExternal, Bool.not_true, Bool.false_xor]
    by_cases h : G.intervals.endpoint (s.1, red) ∈ Set.range D.vertexRight
    · exact iff_of_false (D.not_regular_next_bindingRight red s h) (not_not.mpr h)
    · rw [D.remainingNext_bindingRight red s h]
      exact iff_of_true trivial h

/-- A retained binding side is preceded by a regular piece exactly at
its external incoming endpoint (BHPW Figure 1, l.478–487, 616–627). -/
theorem regular_prev_binding_iff (s : (D.sewing red).OriginalSide) :
    (D.sewing red).IsRegular ((D.sewing red).remainingNext.symm
      ((D.sewing red).originalBindingPiece s).val) ↔ D.SideExternal red false s := by
  classical
  cases s with
  | inl s =>
    simp only [SideExternal, Bool.false_xor]
    by_cases h : F.intervals.endpoint (s.1, red) ∈ Set.range D.vertexLeft
    · exact iff_of_false (D.not_regular_prev_bindingLeft red s h) (not_not.mpr h)
    · rw [D.remainingPrev_bindingLeft red s h]
      exact iff_of_true trivial h
  | inr s =>
    simp only [SideExternal, Bool.not_false, Bool.true_xor]
    by_cases h : G.intervals.endpoint (s.1, !red) ∈ Set.range D.vertexRight
    · exact iff_of_false (D.not_regular_prev_bindingRight red s h) (not_not.mpr h)
    · rw [D.remainingPrev_bindingRight red s h]
      exact iff_of_true trivial h

/-- Exhaustive bijection from actual ordered external outgoing sides
to the initial pieces of the continued regular intervals. The first-side
endpoint is `(i,!red)` and the reflected second-side endpoint is `(j,red)`
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def regularInitialEquiv : D.ExternalOriginalSide red true ≃ (D.sewing red).RegularInitial :=
  (D.externalOriginalSideEquiv red true).trans
    (((D.sewing red).originalBindingEquiv.subtypeEquiv
      (fun s => (D.regular_next_binding_iff red s).symm)).trans
        (RegularContinuation.initialInterface (D.sewing red).remainingNext (D.sewing
          red).IsRegular))

/-- Exhaustive bijection from actual ordered external incoming sides
to the terminal pieces of the continued regular intervals. The first-side
endpoint is `(i,red)` and the reflected second-side endpoint is `(j,!red)`
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def regularTerminalEquiv : D.ExternalOriginalSide red false ≃ (D.sewing red).RegularTerminal :=
  (D.externalOriginalSideEquiv red false).trans
    (((D.sewing red).originalBindingEquiv.subtypeEquiv
      (fun s => (D.regular_prev_binding_iff red s).symm)).trans
        (RegularContinuation.terminalInterface (D.sewing red).remainingNext (D.sewing
          red).IsRegular))

/-- The initial interface retains its actual original binding side
(BHPW Figure 1, l.478–487, 616–620). -/
theorem before_regularInitialEquiv (s : D.ExternalOriginalSide red true) :
    RegularContinuation.before (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.regularInitialEquiv red s) =
    (D.sewing red).originalBindingPiece ((D.externalOriginalSideEquiv red true s).val) :=
  RegularContinuation.before_initialInterface _ _ _

/-- The terminal interface retains its actual original binding side
(BHPW Figure 1, l.478–487, 616–620). -/
theorem after_regularTerminalEquiv (s : D.ExternalOriginalSide red false) :
    RegularContinuation.after (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.regularTerminalEquiv red s) =
    (D.sewing red).originalBindingPiece ((D.externalOriginalSideEquiv red false s).val) :=
  RegularContinuation.after_terminalInterface _ _ _


/-- Oriented endpoint continuation on the exhaustive external interfaces
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def regularExternalEndpoints : D.ExternalOriginalSide red true ≃ D.ExternalOriginalSide red false :=
  (D.regularInitialEquiv red).trans
    ((D.sewing red).regularEndpoints.trans (D.regularTerminalEquiv red).symm)

/-- The external endpoint bijection follows only actual residual regular
pieces (BHPW (2.19), l.616–620; F l.1213–1219). -/
theorem regularExternalEndpoints_path (s : D.ExternalOriginalSide red true) :
    RegularContinuation.Path (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.regularInitialEquiv red s).val
      (D.regularTerminalEquiv red (D.regularExternalEndpoints red s)).val := by
  simpa only [regularExternalEndpoints, Equiv.trans_apply, Equiv.apply_symm_apply] using
    (D.sewing red).regularEndpoints_path (D.regularInitialEquiv red s)

/-- Endpoint continuation has the same actual sewn facet on both external
ordered sides (BHPW Figure 1, l.478–487, 616–620, 728–740). -/
theorem regularExternalEndpoints_facet (s : D.ExternalOriginalSide red true) :
    (D.sewing red).remainingFacet
      (D.regularTerminalEquiv red (D.regularExternalEndpoints red s)).val.val =
    (D.sewing red).remainingFacet (D.regularInitialEquiv red s).val.val := by
  simpa only [regularExternalEndpoints, Equiv.trans_apply, Equiv.apply_symm_apply] using
    (D.sewing red).regularEndpoints_facet (D.regularInitialEquiv red s)

/-- Contracting a regular interval sends its actual original outgoing
binding side to its actual original incoming binding side. This compares
the exhaustive endpoint bijection with the sewn boundary permutation
(BHPW Figure 1, l.478–487, 616–620, 728–740; F l.1213–1219). -/
theorem bindingNext_regularExternalEndpoints (s : D.ExternalOriginalSide red true) :
    (D.sewing red).bindingNext
      ((D.sewing red).originalBindingPiece ((D.externalOriginalSideEquiv red true s).val)) =
    (D.sewing red).originalBindingPiece
      ((D.externalOriginalSideEquiv red false (D.regularExternalEndpoints red s)).val) := by
  rw [← D.before_regularInitialEquiv red s]
  rw [(D.sewing red).regularEndpoints_bindingNext]
  have he : (D.sewing red).regularEndpoints (D.regularInitialEquiv red s) =
      D.regularTerminalEquiv red (D.regularExternalEndpoints red s) := by
    simp only [regularExternalEndpoints, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [he, D.after_regularTerminalEquiv]

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
