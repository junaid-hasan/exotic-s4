module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingChainEndpoints

/-!
# Closed chains of original ordered binding sides

The actual circles supported entirely on retained binding-side pieces
are exactly the ordered sides of the newly closed binding curves.
The original occurrences and their actual cut facets are retained
(BHPW Figure 1, l.478–487, 616–627, 728–740; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (red : Bool)

/-- Suppress original binding pieces, retaining regular pieces as
external interfaces (BHPW Figure 1, l.478–487, 616–627). -/
abbrev bindingSuppressionNext := RegularContinuation.suppressionNext
  (D.sewing red).remainingNext (fun z => ¬ (D.sewing red).IsRegular z)

/-- An actual original binding occurrence belongs to a closed binding
chain precisely when its continued binding has no external endpoint
(BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingLoop_iff_closed (h : D.Compatible) (a : (D.sewing red).BindingPiece) :
    a ∈ (D.bindingSuppressionNext red).traceLoop ↔
      D.externalEndpointCount (D.bindingSideClass red a).1 = 0 := by
  have he := D.externalEndpointCount_eq_zero_or_two (D.bindingSideClass red a).1
  constructor
  · intro ha
    exact he.resolve_right (fun ht =>
      (RegularContinuation.loopEquivOutside (D.sewing red).remainingNext
        (fun z => ¬ (D.sewing red).IsRegular z) ⟨a, ha⟩).property
          ((D.bindingPiece_interval_iff red h a).mpr ht))
  · intro ha
    exact RegularContinuation.outside_mem_loop (D.sewing red).remainingNext
      (fun z => ¬ (D.sewing red).IsRegular z)
      ⟨a, fun hi => by have ht := (D.bindingPiece_interval_iff red h a).mp hi; omega⟩

/-- Each actual closed binding occurrence retains its continued circle
and its prescribed side order (BHPW Figure 1, l.478–487, 728–740). -/
def bindingLoopSide (h : D.Compatible) (u : (D.bindingSuppressionNext red).traceLoop) :
    D.ClosedContinuedBinding × FacetSide red :=
  (⟨(D.bindingSideClass red u.val).1, (D.bindingLoop_iff_closed red h u.val).mp u.property⟩,
    (D.bindingSideClass red u.val).2)

/-- The successor around a closed chain retains its binding circle
and ordered side (BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingLoopSide_next (h : D.Compatible)
    (u : (D.bindingSuppressionNext red).traceLoop) :
    D.bindingLoopSide red h ((D.bindingSuppressionNext red).traceLoopPerm u) =
      D.bindingLoopSide red h u := by
  have he := (D.bindingSideClass_step red h (RegularContinuation.loop_next
    (D.sewing red).remainingNext (fun z => ¬ (D.sewing red).IsRegular z) u)).symm
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (congrArg (fun z : D.ContinuedBinding × FacetSide red => z.2) he)

/-- A circle made entirely of original binding pieces determines its
newly closed binding and ordered side (BHPW l.478–487, 728–740). -/
def bindingCircleSide (h : D.Compatible) :
    (D.bindingSuppressionNext red).TraceCycle → D.ClosedContinuedBinding × FacetSide red :=
  BoundaryCycles.lift (D.bindingSuppressionNext red).traceLoopPerm
    (D.bindingLoopSide red h) (D.bindingLoopSide_next red h)

/-- Each closed occurrence represents its original continued ordered
side, with no chosen circle representative in the result
(BHPW Figure 1, l.478–487, 728–740). -/
@[simp] theorem bindingCircleSide_mk (h : D.Compatible)
    (u : (D.bindingSuppressionNext red).traceLoop) :
    D.bindingCircleSide red h ⟦u⟧ = D.bindingLoopSide red h u := rfl

/-- Every binding chain lies on its actual cut-boundary circle. This
map follows actual directed steps, not facet attachments
(BHPW Figure 1, l.478–487, 616–627). -/
def bindingChainBoundary : D.BindingChain red → BoundaryCycles (D.sewing red).remainingNext :=
  Quot.lift (fun a => ⟦a.val⟧) (fun _ _ hab =>
    (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)).symm.trans
      (congrArg (fun a => ⟦a⟧) hab))

/-- Distinct closed binding chains have distinct continued ordered
sides (BHPW Figure 1, l.478–487, 728–740). -/
theorem bindingCircleSide_injective (h : D.Compatible) :
    Function.Injective (D.bindingCircleSide red h) := by
  intro c d hcd
  induction c using Quotient.inductionOn with
  | h u =>
    induction d using Quotient.inductionOn with
    | h v =>
      have he : D.bindingSideClass red u.val = D.bindingSideClass red v.val :=
        congrArg (fun z : D.ClosedContinuedBinding × FacetSide red => (z.1.val, z.2)) hcd
      have hb : (⟦u.val.val⟧ : BoundaryCycles (D.sewing red).remainingNext) = ⟦v.val.val⟧ :=
        congrArg (D.bindingChainBoundary red) ((D.bindingChain_eq_iff red h _ _).mpr he)
      exact Sum.inr.inj (by
        simpa only [RegularContinuation.boundaryEquiv_loop] using
          congrArg (RegularContinuation.boundaryEquiv (D.sewing red).remainingNext
            (fun z => ¬ (D.sewing red).IsRegular z)) hb)

/-- Each newly closed ordered side is represented by an actual closed
chain of original binding pieces (BHPW l.478–487, 728–740). -/
theorem bindingCircleSide_surjective (h : D.Compatible) :
    Function.Surjective (D.bindingCircleSide red h) := by
  intro x
  obtain ⟨c, hc⟩ := (D.bindingChainEquiv red h).surjective (x.1.val, x.2)
  obtain ⟨a, rfl⟩ := Quot.mk_surjective c
  have ha : a ∈ (D.bindingSuppressionNext red).traceLoop :=
    (D.bindingLoop_iff_closed red h a).mpr
      ((congrArg (fun z : D.ContinuedBinding × FacetSide red =>
        D.externalEndpointCount z.1) hc).trans x.1.property)
  exact ⟨⟦(⟨a, ha⟩ : (D.bindingSuppressionNext red).traceLoop)⟧,
    Prod.ext (Subtype.ext (congrArg Prod.fst hc))
      (congrArg (fun z : D.ContinuedBinding × FacetSide red => z.2) hc)⟩

/-- The actual closed binding-chain circles are exactly the ordered
sides of the newly closed binding curves. Every original occurrence is
retained and no circle comparison is assumed
(BHPW Figure 1, l.478–487, 728–740). -/
def bindingCircleEquiv (h : D.Compatible) :
    (D.bindingSuppressionNext red).TraceCycle ≃ D.ClosedContinuedBinding × FacetSide red :=
  Equiv.ofBijective (D.bindingCircleSide red h)
    ⟨D.bindingCircleSide_injective red h, D.bindingCircleSide_surjective red h⟩

/-- The closed-circle comparison retains each actual original
occurrence (BHPW Figure 1, l.478–487, 728–740). -/
@[simp] theorem bindingCircleEquiv_mk (h : D.Compatible)
    (u : (D.bindingSuppressionNext red).traceLoop) :
    D.bindingCircleEquiv red h ⟦u⟧ = D.bindingLoopSide red h u := rfl

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
