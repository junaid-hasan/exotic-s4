module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingCycles

/-!
# Directed chains of original ordered binding sides

The connected components of actual binding-to-binding steps are precisely
the continued binding curves with their original ordered sides. Regular
pieces are never used as steps in these chains
(BHPW Figure 1, l.478–487, 597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- One actual directed boundary step between original binding sides,
without passage through a regular piece (BHPW Figure 1, l.478–487). -/
def BindingStep (a b : (D.sewing red).BindingPiece) : Prop :=
  (D.sewing red).remainingNext a.val = b.val

/-- Actual directed chains have constant continued binding and ordered
side. In particular they cannot exchange the two blue sides
(BHPW Figure 1, l.478–487, 616–627). -/
theorem bindingSideClass_step (h : D.Compatible)
    {a b : (D.sewing red).BindingPiece} (hab : D.BindingStep red a b) :
    D.bindingSideClass red a = D.bindingSideClass red b := by
  obtain ⟨s, rfl⟩ := (D.sewing red).originalBindingEquiv.surjective a
  have hn : ¬ D.SideExternal red true s := fun he => b.property
    (hab ▸ (D.regular_next_binding_iff red s).mpr he)
  rcases s with ⟨i, s⟩ | ⟨j, s⟩
  · obtain ⟨v, hv⟩ := Classical.not_not.mp
      (show ¬ F.intervals.endpoint (i, !red) ∉ Set.range D.vertexLeft from
        by simpa only [SideExternal, Bool.true_xor] using hn)
    have hi : F.intervals.intervalAt (D.vertexLeft v) = i := by
      simp only [hv, BindingIntervals.intervalAt_endpoint]
    have hb : b = (D.sewing red).originalBindingPiece
        (.inr (G.intervals.intervalAt (D.vertexRight v), s)) :=
      Subtype.ext (hab.symm.trans (by
        simpa only [hi, MarkedSewing.originalBindingEquiv, Equiv.ofBijective,
          Equiv.coe_fn_mk] using D.remainingNext_common_left red h v s
          (by simp only [hv, BindingIntervals.terminalAt_endpoint])))
    simpa only [hb, MarkedSewing.originalBindingEquiv, Equiv.ofBijective,
      Equiv.coe_fn_mk, bindingSideClass_original, originalSideClass, Sum.elim_inl,
      Sum.elim_inr, ← hi] using
      congrArg (fun c => (c, s)) (D.bindingClass_common v)
  · obtain ⟨v, hv⟩ := Classical.not_not.mp
      (show ¬ G.intervals.endpoint (j, !red) ∉ Set.range D.vertexRight from
        by simpa only [SideExternal, Bool.true_xor] using hn)
    have hj : G.intervals.intervalAt (D.vertexRight v) = j := by
      simp only [hv, BindingIntervals.intervalAt_endpoint]
    have hb : b = (D.sewing red).originalBindingPiece
        (.inl (F.intervals.intervalAt (D.vertexLeft v), s)) :=
      Subtype.ext (hab.symm.trans (by
        simpa only [hj, MarkedSewing.originalBindingEquiv, Equiv.ofBijective,
          Equiv.coe_fn_mk] using D.remainingNext_common_right red h v s
          (by simp only [D.terminalAt_common, hv,
            BindingIntervals.terminalAt_endpoint, Bool.not_not])))
    simpa only [hb, MarkedSewing.originalBindingEquiv, Equiv.ofBijective,
      Equiv.coe_fn_mk, bindingSideClass_original, originalSideClass, Sum.elim_inl,
      Sum.elim_inr, ← hj] using
      congrArg (fun c => (c, s)) (D.bindingClass_common v).symm

/-- Components of the actual binding-side chains. The generating relation
contains only direct binding-to-binding steps (BHPW l.478–487, 616–627). -/
abbrev BindingChain := Quot (D.BindingStep red)

/-- At a common vertex the two original ordered sides belong to the
same actual binding chain (BHPW Figure 1, l.478–487). -/
theorem bindingChain_common (h : D.Compatible) (v : D.Vertex) (s : FacetSide red) :
    (Quot.mk (D.BindingStep red) ((D.sewing red).originalBindingPiece
      (.inl (F.intervals.intervalAt (D.vertexLeft v), s)))) =
    Quot.mk (D.BindingStep red) ((D.sewing red).originalBindingPiece
      (.inr (G.intervals.intervalAt (D.vertexRight v), s))) := by
  by_cases ht : F.intervals.terminalAt (D.vertexLeft v) = !red
  · exact Quot.sound (D.remainingNext_common_left red h v s ht)
  · exact (Quot.sound (r := D.BindingStep red) (D.remainingNext_common_right red h v s
      (by cases red <;> cases he : F.intervals.terminalAt (D.vertexLeft v) <;>
        simp_all))).symm

/-- Continue an original ordered side through its actual binding chain
(BHPW Figure 1, l.478–487, 616–627). -/
def continuedChain (h : D.Compatible) (s : FacetSide red) :
    D.ContinuedBinding → D.BindingChain red :=
  Quot.lift
    (Sum.elim (fun i => Quot.mk _ ((D.sewing red).originalBindingPiece (.inl (i, s))))
      (fun j => Quot.mk _ ((D.sewing red).originalBindingPiece (.inr (j, s)))))
    (fun _ _ ⟨v, ha, hb⟩ => ha ▸ hb ▸ D.bindingChain_common red h v s)

/-- The chain component retains the actual continued binding and order
(BHPW Figure 1, l.478–487). -/
def bindingChainClass (h : D.Compatible) :
    D.BindingChain red → D.ContinuedBinding × FacetSide red :=
  Quot.lift (D.bindingSideClass red) (fun _ _ hab => D.bindingSideClass_step red h hab)

/-- Every continued ordered side is recovered by its chain of original
occurrences, including a newly closed binding (BHPW l.478–487, 728–740). -/
theorem bindingChainClass_continuedChain (h : D.Compatible)
    (c : D.ContinuedBinding) (s : FacetSide red) :
    D.bindingChainClass red h (D.continuedChain red h s c) = (c, s) := by
  induction c using Quot.inductionOn with
  | h i => cases i <;> simp [continuedChain, bindingChainClass,
      D.bindingSideClass_original, originalSideClass, bindingClass, BindingGluing.bindingClass]

/-- Expanding a chain class recovers every original ordered side
(BHPW Figure 1, l.478–487, 616–627). -/
theorem continuedChain_bindingChainClass (h : D.Compatible) (c : D.BindingChain red) :
    D.continuedChain red h (D.bindingChainClass red h c).2
      (D.bindingChainClass red h c).1 = c := by
  induction c using Quot.inductionOn with
  | h a =>
    obtain ⟨s, rfl⟩ := (D.sewing red).originalBindingEquiv.surjective a
    cases s <;> simp [bindingChainClass, MarkedSewing.originalBindingEquiv,
      Equiv.ofBijective, originalSideClass, continuedChain, bindingClass,
      BindingGluing.bindingClass]

/-- All actual ordered binding chains are exactly the continued binding
curves with their prescribed side order. No connectedness comparison is
assumed (BHPW Figure 1, l.478–487, 616–627, 728–740). -/
def bindingChainEquiv (h : D.Compatible) :
    D.BindingChain red ≃ D.ContinuedBinding × FacetSide red where
  toFun := D.bindingChainClass red h
  invFun x := D.continuedChain red h x.2 x.1
  left_inv := D.continuedChain_bindingChainClass red h
  right_inv x := D.bindingChainClass_continuedChain red h x.1 x.2

/-- Each original occurrence retains its actual component and order
under the full chain comparison (BHPW Figure 1, l.478–487). -/
@[simp] theorem bindingChainEquiv_original (h : D.Compatible)
    (s : (D.sewing red).OriginalSide) :
    D.bindingChainEquiv red h (Quot.mk _ ((D.sewing red).originalBindingPiece s)) =
      D.originalSideClass red s := D.bindingSideClass_original red s

/-- Equality of actual chain components is equivalent to equality of
continued bindings and ordered sides (BHPW Figure 1, l.478–487). -/
theorem bindingChain_eq_iff (h : D.Compatible) (a b : (D.sewing red).BindingPiece) :
    Quot.mk (D.BindingStep red) a = Quot.mk (D.BindingStep red) b ↔
      D.bindingSideClass red a = D.bindingSideClass red b :=
  (D.bindingChainEquiv red h).injective.eq_iff.symm

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
