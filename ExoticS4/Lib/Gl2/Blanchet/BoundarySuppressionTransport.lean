module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryTrace
public import ExoticS4.Lib.Gl2.Blanchet.RegularComponentTransport

/-!
# Transport of first-return boundary permutations

An oriented segment bijection retaining the suppressed support induces a
bijection of retained segments conjugating their actual first-return
successors. Thus a sewing associator on a simultaneous original marking
also compares continuation after removal of the selected interval symbols
(BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryTrace

/-- A further exchange supported on retained pieces can be performed
before or after suppressing the internal pieces. This is the successor
identity needed for successive disjoint interval sewings
(BHPW l.597–620; F l.1213–1219). -/
theorem trace_precompose_retained {A U : Type} [Finite U]
    (p : Equiv.Perm (A ⊕ U)) (a : Equiv.Perm A) :
    ((Equiv.sumCongr a (Equiv.refl U)).trans p).trace = a.trans p.trace := by
  let q := (Equiv.sumCongr a (Equiv.refl U)).trans p
  have hs : q.traceStep = p.traceStep := by
    funext x
    cases x with
    | inl x => simp only [Equiv.traceStep_inl]
    | inr x =>
      simp only [Equiv.traceStep_inr, q, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.refl_apply]
  ext x
  change q.trace x = p.trace (a x)
  apply q.trace_eq_iff.mpr
  obtain ⟨n, hn⟩ := p.exists_iterate_traceStep_eq_trace (a x)
  refine ⟨n, ?_⟩
  simpa only [hs, q, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl] using hn

variable {A U B V : Type} (p : Equiv.Perm (A ⊕ U)) (q : Equiv.Perm (B ⊕ V))
  (a : A ≃ B) (u : U ≃ V)
  (h : ∀ x, (Equiv.sumCongr a u) (p x) = q ((Equiv.sumCongr a u) x))

include h in
/-- The stopped continuation maps are conjugate, including every
internal suppressed step (BHPW l.597–620). -/
theorem traceStep_transport (x : A ⊕ U) :
    (Equiv.sumCongr a u) (p.traceStep x) =
      q.traceStep ((Equiv.sumCongr a u) x) := by
  cases x with
  | inl x => simp only [Equiv.traceStep_inl, Equiv.sumCongr_apply, Sum.map_inl]
  | inr x => simpa only [Equiv.traceStep_inr, Equiv.sumCongr_apply, Sum.map_inr] using h (.inr x)

include h in
/-- Every finite stopped continuation path is transported with its
actual length and endpoint (BHPW l.597–620). -/
theorem iterate_traceStep_transport (n : ℕ) (x : A ⊕ U) :
    (Equiv.sumCongr a u) (p.traceStep^[n] x) =
      q.traceStep^[n] ((Equiv.sumCongr a u) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ← ih, traceStep_transport p q a u h]

variable [Finite U] [Finite V]

include h in
/-- The actual first-return permutations are conjugate on retained
segments, with no supplied endpoint comparison (BHPW l.597–620). -/
theorem trace_transport (x : A) : a (p.trace x) = q.trace (a x) := by
  obtain ⟨n, hn⟩ := p.exists_iterate_traceStep_eq_trace x
  apply Eq.symm
  apply q.trace_eq_iff.mpr
  refine ⟨n, ?_⟩
  have he := iterate_traceStep_transport p q a u h n (p (.inl x))
  rw [hn, h] at he
  exact he.symm

variable [Finite A] [Finite B]

/-- The retained oriented boundary cycles correspond after suppression
under the constructed first-return conjugacy (BHPW l.597–620). -/
def traceCircleEquiv : BoundaryCycles p.trace ≃ BoundaryCycles q.trace :=
  BoundaryCycles.congr p.trace q.trace a (trace_transport p q a u h)

/-- Each retained segment remains in its transported actual cycle
(BHPW l.597–620). -/
@[simp] theorem traceCircleEquiv_mk (x : A) :
    traceCircleEquiv p q a u h ⟦x⟧ = ⟦a x⟧ := rfl

end ExoticS4.Gl2.Blanchet.BoundaryTrace

namespace ExoticS4.Gl2.Blanchet.BoundarySuppression

variable {X Y : Type} [Finite X] [Finite Y]
  (p : Equiv.Perm X) (q : Equiv.Perm Y) (R : X → Prop) (S : Y → Prop)
  (e : X ≃ Y) (he : ∀ x, e (p x) = q (e x)) (hR : ∀ x, R x ↔ S (e x))

open Classical in
/-- Partition a boundary into its retained and suppressed occurrences
(BHPW l.597–620). -/
def partition : {x : X // R x} ⊕ {x : X // ¬ R x} ≃ X := Equiv.sumCompl R

/-- The permutation on retained and suppressed occurrences before
taking its first return (BHPW l.597–620). -/
abbrev splitNext := (partition R).symm.permCongr p

/-- The actual first-return successor on the retained boundary
(BHPW l.597–620). -/
abbrev next := (splitNext p R).trace

/-- Retained segment occurrences correspond exactly
(BHPW l.597–620). -/
def retainedEquiv : {x : X // R x} ≃ {y : Y // S y} := e.subtypeEquiv hR

/-- Suppressed segment occurrences correspond as well
(BHPW l.597–620). -/
def suppressedEquiv : {x : X // ¬ R x} ≃ {y : Y // ¬ S y} :=
  e.subtypeEquiv (fun x => not_congr (hR x))

omit [Finite X] [Finite Y] in
/-- Splitting the support commutes with the original segment bijection
(BHPW l.597–620). -/
theorem partition_transport (x : {x : X // R x} ⊕ {x : X // ¬ R x}) :
    partition S ((Equiv.sumCongr (retainedEquiv R S e hR) (suppressedEquiv R S e hR)) x) =
      e (partition R x) := by
  cases x <;> rfl

include he in
omit [Finite X] [Finite Y] in
/-- The support partitions transport every actual unsuppressed boundary
step (BHPW l.597–620). -/
theorem splitNext_transport (x : {x : X // R x} ⊕ {x : X // ¬ R x}) :
    (Equiv.sumCongr (retainedEquiv R S e hR) (suppressedEquiv R S e hR)) (splitNext p R x) =
      splitNext q S ((Equiv.sumCongr (retainedEquiv R S e hR)
        (suppressedEquiv R S e hR)) x) := by
  apply (partition S).injective
  rw [partition_transport]
  simp only [splitNext, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [partition_transport, he]

include he in
/-- First-return continuation after suppressing the specified support
is transported by the restriction of the original segment bijection
(BHPW l.597–620). -/
theorem next_transport (x : {x : X // R x}) :
    retainedEquiv R S e hR (next p R x) = next q S (retainedEquiv R S e hR x) :=
  BoundaryTrace.trace_transport (splitNext p R) (splitNext q S)
    (retainedEquiv R S e hR) (suppressedEquiv R S e hR)
    (splitNext_transport p q R S e he hR) x

/-- The actual retained cut-boundary circles correspond after support
suppression (BHPW l.597–620). -/
def circleEquiv : BoundaryCycles (next p R) ≃ BoundaryCycles (next q S) :=
  BoundaryCycles.congr _ _ (retainedEquiv R S e hR) (next_transport p q R S e he hR)

/-- Extend a further sewing exchange on the actual retained occurrences
by fixing every occurrence already suppressed (BHPW l.597–620). -/
def retainedExchange (a : Equiv.Perm {x : X // R x}) : Equiv.Perm X :=
  (partition R).symm.trans ((Equiv.sumCongr a (Equiv.refl _)).trans (partition R))

omit [Finite X] in
/-- Splitting the boundary after a further retained exchange gives
exactly that exchange followed by the previous split successor
(BHPW l.597–620). -/
theorem splitNext_retainedExchange (a : Equiv.Perm {x : X // R x}) :
    splitNext ((retainedExchange R a).trans p) R =
      (Equiv.sumCongr a (Equiv.refl _)).trans (splitNext p R) := by
  ext x
  simp only [splitNext, retainedExchange, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Actual first-return continuation commutes with the second exchange
when it is supported outside the first sewing symbols. Thus no new
subdivision-invariance hypothesis is required for this step
(BHPW l.597–620; F l.1213–1219). -/
theorem next_retainedExchange (a : Equiv.Perm {x : X // R x}) :
    next ((retainedExchange R a).trans p) R = a.trans (next p R) := by
  unfold next
  rw [splitNext_retainedExchange, BoundaryTrace.trace_precompose_retained]

end ExoticS4.Gl2.Blanchet.BoundarySuppression
