module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingContinuation
public import ExoticS4.Lib.Gl2.Blanchet.MarkedExternalSides

/-!
# Boundary cycles after continuation of open-web bindings

Contracting original binding intervals distinguishes newly closed ordered
binding sides from the corner cycles meeting external regular intervals
(BHPW Figure 1, l.478–487, 597–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Each actual retained binding piece records its continued binding
and ordered side (BHPW Figure 1, l.478–487). -/
def bindingSideClass (a : (D.sewing red).BindingPiece) :
    D.ContinuedBinding × FacetSide red :=
  D.originalSideClass red ((D.sewing red).originalBindingEquiv.symm a)

/-- The class of an original side retains its component and order
(BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingSideClass_original (s : (D.sewing red).OriginalSide) :
    D.bindingSideClass red ((D.sewing red).originalBindingPiece s) = D.originalSideClass red s := by
  change D.originalSideClass red ((D.sewing red).originalBindingEquiv.symm
    ((D.sewing red).originalBindingEquiv s)) = _
  rw [Equiv.symm_apply_apply]

/-- A label on continued ordered sides descends through every actual
boundary step when it agrees at the two ends of every continued regular
interval. Common-vertex steps use exactly local side compatibility
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSide_label_next {X : Type} (h : D.Compatible)
    (l : D.ContinuedBinding × FacetSide red → X)
    (hl : ∀ s : D.ExternalOriginalSide red true,
      l (D.originalSideClass red
        ((D.externalOriginalSideEquiv red false (D.regularExternalEndpoints red s)).val)) =
      l (D.originalSideClass red ((D.externalOriginalSideEquiv red true s).val)))
    (a : (D.sewing red).BindingPiece) :
    l (D.bindingSideClass red ((D.sewing red).bindingNext a)) =
      l (D.bindingSideClass red a) := by
  classical
  obtain ⟨s, rfl⟩ := (D.sewing red).originalBindingEquiv.surjective a
  change l (D.bindingSideClass red ((D.sewing red).bindingNext
    ((D.sewing red).originalBindingPiece s))) =
    l (D.bindingSideClass red ((D.sewing red).originalBindingPiece s))
  rw [D.bindingSideClass_original]
  rcases s with ⟨i, s⟩ | ⟨j, s⟩
  · by_cases hv : F.intervals.endpoint (i, !red) ∈ Set.range D.vertexLeft
    · obtain ⟨v, hv⟩ := hv
      have hi : F.intervals.intervalAt (D.vertexLeft v) = i := by
        rw [hv, BindingIntervals.intervalAt_endpoint]
      have ht : F.intervals.terminalAt (D.vertexLeft v) = !red := by
        rw [hv, BindingIntervals.terminalAt_endpoint]
      rw [← hi, D.bindingNext_common_left red h v s ht, D.bindingSideClass_original]
      change l (D.bindingClass (.inr (G.intervals.intervalAt (D.vertexRight v))), s) =
        l (D.bindingClass (.inl (F.intervals.intervalAt (D.vertexLeft v))), s)
      rw [D.bindingClass_common]
    · let x : D.ExternalOriginalSide red true := .inl ⟨(i, s), by
        simpa only [Bool.true_xor] using hv⟩
      have hx := D.bindingNext_regularExternalEndpoints red x
      change (D.sewing red).bindingNext
        ((D.sewing red).originalBindingPiece (.inl (i, s))) = _ at hx
      rw [hx, D.bindingSideClass_original]
      exact hl x
  · by_cases hv : G.intervals.endpoint (j, red) ∈ Set.range D.vertexRight
    · obtain ⟨v, hv⟩ := hv
      have hj : G.intervals.intervalAt (D.vertexRight v) = j := by
        rw [hv, BindingIntervals.intervalAt_endpoint]
      have ht : F.intervals.terminalAt (D.vertexLeft v) = red := by
        rw [D.terminalAt_common, hv, BindingIntervals.terminalAt_endpoint]
      rw [← hj, D.bindingNext_common_right red h v s ht, D.bindingSideClass_original]
      change l (D.bindingClass (.inl (F.intervals.intervalAt (D.vertexLeft v))), s) =
        l (D.bindingClass (.inr (G.intervals.intervalAt (D.vertexRight v))), s)
      rw [D.bindingClass_common]
    · let x : D.ExternalOriginalSide red true := .inr ⟨(j, s), by
        simpa only [Bool.not_true, Bool.false_xor] using hv⟩
      have hx := D.bindingNext_regularExternalEndpoints red x
      change (D.sewing red).bindingNext
        ((D.sewing red).originalBindingPiece (.inr (j, s))) = _ at hx
      rw [hx, D.bindingSideClass_original]
      exact hl x

/-- Newly closed ordered binding sides and the actual external corner
cycles (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
abbrev ContractedBoundaryCycle :=
  (D.ClosedContinuedBinding × FacetSide red) ⊕ BoundaryCycles (D.regularSideEndpoints red)

open Classical in
/-- A continued ordered side lies on its closed binding circle or its
external corner cycle (BHPW Figure 1, l.478–487, 728–740). -/
def continuedSideCycle (x : D.ContinuedBinding × FacetSide red) : D.ContractedBoundaryCycle red :=
  if hc : D.externalEndpointCount x.1 = 0 then .inl (⟨x.1, hc⟩, x.2)
  else .inr ⟦(⟨x.1, (BindingGluing.externalEndpointCount_eq_two_iff
    F.intervals G.intervals D.vertexLeft D.vertexRight x.1).mpr hc⟩, x.2)⟧

/-- An open continued side retains its external corner cycle
(BHPW Figure 1, l.478–487, 616–627). -/
@[simp] theorem continuedSideCycle_open (c : D.OpenContinuedBinding) (s : FacetSide red) :
    D.continuedSideCycle red (c.val, s) = .inr ⟦(c, s)⟧ := by
  simp only [continuedSideCycle, show D.externalEndpointCount c.val = 2 from c.property,
    Nat.reduceEqDiff, ↓reduceDIte]

/-- A closed continued side retains its actual circular binding and
order (BHPW Figure 1, l.478–487, 728–740). -/
@[simp] theorem continuedSideCycle_closed (c : D.ClosedContinuedBinding) (s : FacetSide red) :
    D.continuedSideCycle red (c.val, s) = .inl (c, s) := by
  simp only [continuedSideCycle, show D.externalEndpointCount c.val = 0 from c.property,
    ↓reduceDIte]

/-- The continued-side cycle is unchanged along an actual regular
interval, with its two exhaustive external interfaces
(BHPW Figure 1, l.478–487, 616–627). -/
theorem continuedSideCycle_regular (s : D.ExternalOriginalSide red true) :
    D.continuedSideCycle red (D.originalSideClass red
      ((D.externalOriginalSideEquiv red false (D.regularExternalEndpoints red s)).val)) =
    D.continuedSideCycle red
      (D.originalSideClass red ((D.externalOriginalSideEquiv red true s).val)) := by
  rw [← D.externalSideAt_component, ← D.externalSideAt_component]
  rw [D.continuedSideCycle_open, D.continuedSideCycle_open]
  rw [← D.regularSideEndpoints_external]
  exact congrArg Sum.inr (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left))

/-- Contract every actual boundary step, retaining both closed binding
sides and external corner cycles (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def contractBindingCycle (h : D.Compatible) :
    BoundaryCycles (D.sewing red).bindingNext → D.ContractedBoundaryCycle red :=
  BoundaryCycles.lift (D.sewing red).bindingNext
    (fun a => D.continuedSideCycle red (D.bindingSideClass red a))
    (D.bindingSide_label_next red h (D.continuedSideCycle red) (D.continuedSideCycle_regular red))

/-- The contracted cycle of an actual continued side is its prescribed
closed binding or external corner cycle (BHPW Figure 1, l.478–487, 728–740). -/
theorem contractBindingCycle_continued (h : D.Compatible) (c : D.ContinuedBinding)
    (s : FacetSide red) :
    D.contractBindingCycle red h (D.continuedCycle red h s c) = D.continuedSideCycle red (c, s)
      := by
  induction c using Quot.inductionOn with
  | h i =>
    cases i with
    | inl i =>
      change D.continuedSideCycle red (D.bindingSideClass red
        ((D.sewing red).originalBindingPiece (.inl (i, s)))) = _
      rw [D.bindingSideClass_original]
      rfl
    | inr j =>
      change D.continuedSideCycle red (D.bindingSideClass red
        ((D.sewing red).originalBindingPiece (.inr (j, s)))) = _
      rw [D.bindingSideClass_original]
      rfl


/-- The continued cycle retains every actual original ordered side
(BHPW Figure 1, l.478–487). -/
theorem continuedCycle_originalSideClass (h : D.Compatible)
    (s : (D.sewing red).OriginalSide) :
    D.continuedCycle red h (D.originalSideClass red s).2 (D.originalSideClass red s).1 =
      D.originalSideCycle red s := by
  cases s <;> rfl

/-- Either external interface gives the actual cycle of its continued
ordered binding side (BHPW Figure 1, l.478–487, 616–627). -/
theorem continuedCycle_external (h : D.Compatible) (terminal : Bool)
    (x : D.ExternalOriginalSide red terminal) :
    D.continuedCycle red h (D.externalSideAt red terminal x).2
      (D.externalSideAt red terminal x).1.val =
    D.originalSideCycle red ((D.externalOriginalSideEquiv red terminal x).val) := by
  have he := congrArg (fun z : D.ContinuedBinding × FacetSide red =>
    D.continuedCycle red h z.2 z.1) (D.externalSideAt_component red terminal x)
  exact he.trans (D.continuedCycle_originalSideClass red h _)

/-- Following a regular interval preserves the actual sewn cycle of
its adjacent continued binding sides (BHPW Figure 1, l.478–487, 616–627). -/
theorem continuedCycle_regular (h : D.Compatible)
    (s : D.OpenContinuedBinding × FacetSide red) :
    D.continuedCycle red h (D.regularSideEndpoints red s).2
      (D.regularSideEndpoints red s).1.val = D.continuedCycle red h s.2 s.1.val := by
  obtain ⟨x, rfl⟩ := D.externalSideAt_bijective red true |>.surjective s
  rw [D.regularSideEndpoints_external, D.continuedCycle_external, D.continuedCycle_external]
  change (⟦(D.sewing red).originalBindingPiece _⟧ :
    BoundaryCycles (D.sewing red).bindingNext) = ⟦_⟧
  rw [← D.bindingNext_regularExternalEndpoints red x]
  exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)

/-- Expand an external corner cycle into its actual contracted sewn
boundary cycle (BHPW Figure 1, l.478–487, 616–627). -/
def expandExternalCycle (h : D.Compatible) :
    BoundaryCycles (D.regularSideEndpoints red) → BoundaryCycles (D.sewing red).bindingNext :=
  BoundaryCycles.lift (D.regularSideEndpoints red)
    (fun s => D.continuedCycle red h s.2 s.1.val) (D.continuedCycle_regular red h)

/-- Expand closed ordered binding sides and external corner cycles,
retaining their actual sewn cycles (BHPW l.478–487, 616–627, 728–740). -/
def expandBindingCycle (h : D.Compatible) :
    D.ContractedBoundaryCycle red → BoundaryCycles (D.sewing red).bindingNext :=
  Sum.elim (fun s => D.continuedCycle red h s.2 s.1.val) (D.expandExternalCycle red h)

/-- Expansion recovers the actual cycle of every continued ordered
binding side (BHPW Figure 1, l.478–487, 728–740). -/
theorem expandBindingCycle_continued (h : D.Compatible) (c : D.ContinuedBinding)
    (s : FacetSide red) :
    D.expandBindingCycle red h (D.continuedSideCycle red (c, s)) = D.continuedCycle red h s c := by
  obtain ⟨c | c, hc⟩ := D.continuedBindingPartition.surjective c
  · have he : c.val = _ := hc
    subst he
    rw [D.continuedSideCycle_closed]
    rfl
  · have he : c.val = _ := hc
    subst he
    rw [D.continuedSideCycle_open]
    rfl

/-- Contraction and expansion retain every closed binding side and
external corner cycle (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem contract_expandBindingCycle (h : D.Compatible) (c : D.ContractedBoundaryCycle red) :
    D.contractBindingCycle red h (D.expandBindingCycle red h c) = c := by
  cases c with
  | inl s =>
    change D.contractBindingCycle red h (D.continuedCycle red h s.2 s.1.val) = _
    rw [D.contractBindingCycle_continued, D.continuedSideCycle_closed]
  | inr c =>
    induction c using Quotient.inductionOn with
    | h s =>
      change D.contractBindingCycle red h (D.continuedCycle red h s.2 s.1.val) = _
      rw [D.contractBindingCycle_continued, D.continuedSideCycle_open]

/-- Expansion and contraction retain every actual sewn boundary cycle
(BHPW Figure 1, l.478–487, 616–627, 728–740). -/
theorem expand_contractBindingCycle (h : D.Compatible)
    (c : BoundaryCycles (D.sewing red).bindingNext) :
    D.expandBindingCycle red h (D.contractBindingCycle red h c) = c := by
  induction c using Quotient.inductionOn with
  | h a =>
    obtain ⟨s, rfl⟩ := (D.sewing red).originalBindingEquiv.surjective a
    change D.expandBindingCycle red h (D.continuedSideCycle red
      (D.bindingSideClass red ((D.sewing red).originalBindingPiece s))) = _
    rw [D.bindingSideClass_original, D.expandBindingCycle_continued,
      D.continuedCycle_originalSideClass]
    rfl

/-- The exhaustive binding contraction: actual cut-boundary circles
meeting bindings are exactly newly closed ordered binding sides or
external corner cycles. No comparison is supplied as an assumption
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219). -/
def bindingCycleEquiv (h : D.Compatible) :
    BoundaryCycles (D.sewing red).bindingNext ≃ D.ContractedBoundaryCycle red where
  toFun := D.contractBindingCycle red h
  invFun := D.expandBindingCycle red h
  left_inv := D.expand_contractBindingCycle red h
  right_inv := D.contract_expandBindingCycle red h

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
