module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleFiber
public import ExoticS4.Lib.Gl2.Blanchet.BindingContinuation

/-!
# Boundary circles under suppression of regular subdivisions

Suppressing finitely many regular boundary segments gives the first-return
permutation on the retained segments and the closed cycles consisting only
of suppressed segments. Both sorts of circle retain their facet attachment.
The second summand is necessary at boundary ports: regular circles can have
no retained trivalent vertex (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundaryTrace

variable {A U : Type} [Finite U] (p : Equiv.Perm (A ⊕ U))

/-- A boundary path leaves the suppressed segments at `a`
(BHPW (2.19), l.616–620). -/
def Exits (x : A ⊕ U) (a : A) : Prop :=
  ∃ n : ℕ, p.traceStep^[n] x = .inl a

omit [Finite U] in
/-- There is at most one first-return endpoint from a given boundary
segment (BHPW (2.19), l.616–620). -/
theorem exits_unique {x : A ⊕ U} {a b : A}
    (ha : Exits p x a) (hb : Exits p x b) : a = b :=
  p.eq_of_iterate_traceStep ha.choose_spec hb.choose_spec

/-- The successor of a closed suppressed segment stays in the same
closed suppressed cycle (BHPW (2.19), l.616–620). -/
theorem iterate_loop (u : p.traceLoop) (n : ℕ) :
    p.traceStep^[n] (.inr u.val) = .inr ((p.traceLoopPerm ^ n) u).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', ih, Equiv.traceStep_inr,
      pow_succ', Equiv.Perm.mul_apply] using
        p.apply_inr_eq_inr_traceLoopPerm ((p.traceLoopPerm ^ n) u)

/-- A closed suppressed cycle never reaches a retained segment
(BHPW (2.19), l.616–620). -/
theorem not_exits_loop (u : p.traceLoop) (a : A) : ¬ Exits p (.inr u.val) a := by
  rintro ⟨n, hn⟩
  have h := iterate_loop p u n
  exact Sum.inr_ne_inl (h.symm.trans hn)

omit [Finite U] in
/-- On a path that never reaches a retained segment, the boundary
permutation and its continuation agree (BHPW (2.19), l.616–620). -/
theorem iterate_of_not_exits (u : U) (h : ¬ ∃ a, Exits p (.inr u) a) (n : ℕ) :
    p.traceStep^[n] (.inr u) = (p ^ n) (.inr u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hx : p.traceStep^[n] (.inr u) with
    | inl a => exact (h ⟨a, n, hx⟩).elim
    | inr v =>
      simp only [Function.iterate_succ_apply', Equiv.traceStep_inr,
        pow_succ', Equiv.Perm.mul_apply, ← ih, hx]

variable [Finite A]

/-- Every suppressed segment that never exits lies on an actual closed
cycle; no circle is omitted by suppression (BHPW (2.19), l.616–620). -/
theorem loop_of_not_exits (u : U) (h : ¬ ∃ a, Exits p (.inr u) a) :
    u ∈ p.traceLoop :=
  (Equiv.mem_traceLoop_iff p).mpr ⟨orderOf p, orderOf_pos p,
    (iterate_of_not_exits p u h (orderOf p)).trans
      (by simp only [pow_orderOf_eq_one, Equiv.Perm.one_apply])⟩

open Classical in
/-- The closed suppressed segment associated with a non-exiting path
(BHPW (2.19), l.616–620). -/
def closedSegment (x : A ⊕ U) (h : ¬ ∃ a, Exits p x a) : p.traceLoop :=
  match x with
  | .inl a => (h ⟨a, 0, rfl⟩).elim
  | .inr u => ⟨u, loop_of_not_exits p u h⟩

open Classical in
/-- A retained segment determines a first-return circle; a non-exiting
suppressed segment determines a closed suppressed circle
(BHPW (2.19), l.616–620). -/
def label (x : A ⊕ U) : BoundaryCycles p.trace ⊕ p.TraceCycle :=
  if h : ∃ a, Exits p x a then .inl ⟦h.choose⟧
  else .inr ⟦closedSegment p x h⟧

/-- Any exiting path determines the circle of its unique exit
(BHPW (2.19), l.616–620). -/
theorem label_of_exits {x : A ⊕ U} {a : A} (h : Exits p x a) :
    label p x = .inl ⟦a⟧ := by
  simp only [label, dite_eq_left (show ∃ b, Exits p x b from ⟨a, h⟩)]
  exact congrArg (fun b : A => Sum.inl (⟦b⟧ : BoundaryCycles p.trace))
    (exits_unique p (Exists.choose_spec (show ∃ b, Exits p x b from ⟨a, h⟩)) h)

/-- Retained segments already label their first-return boundary circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem label_inl (a : A) : label p (.inl a) = .inl ⟦a⟧ :=
  label_of_exits p ⟨0, rfl⟩

/-- A closed suppressed segment labels its own closed circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem label_loop (u : p.traceLoop) :
    label p (.inr u.val) = .inr ⟦u⟧ := by
  simp only [label, dite_eq_right (show ¬ ∃ a, Exits p (.inr u.val) a from
    fun ⟨a, ha⟩ => not_exits_loop p u a ha), closedSegment]

omit [Finite A] [Finite U] in
/-- Continuation from an internal segment does not change its exit
(BHPW (2.19), l.616–620). -/
theorem exits_step_iff (u : U) (a : A) :
    Exits p (p (.inr u)) a ↔ Exits p (.inr u) a := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa only [Function.iterate_succ_apply, Equiv.traceStep_inr] using hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (Sum.inr_ne_inl hn).elim
    | succ n => exact ⟨n, by simpa only [Function.iterate_succ_apply, Equiv.traceStep_inr] using hn⟩

/-- The circle label is invariant under the original boundary
permutation (BHPW (2.19), l.616–620). -/
theorem label_next (x : A ⊕ U) : label p (p x) = label p x := by
  cases x with
  | inl a =>
    rw [label_of_exits p (p.exists_iterate_traceStep_eq_trace a), label_inl]
    exact congrArg Sum.inl (Quotient.sound
      (Equiv.Perm.SameCycle.rfl.apply_left (f := p.trace) (x := a)))
  | inr u =>
    by_cases h : ∃ a, Exits p (.inr u) a
    · obtain ⟨a, ha⟩ := h
      exact (label_of_exits p ((exits_step_iff p u a).mpr ha)).trans
        (label_of_exits p ha).symm
    · let v : p.traceLoop := ⟨u, loop_of_not_exits p u h⟩
      rw [p.apply_inr_eq_inr_traceLoopPerm v, label_loop, label_loop p v]
      exact congrArg Sum.inr (Quotient.sound
        (Equiv.Perm.SameCycle.rfl.apply_left (f := p.traceLoopPerm) (x := v)))

/-- Suppression maps an original boundary circle to its retained or
closed suppressed circle (BHPW (2.19), l.616–620). -/
def toReduced : BoundaryCycles p → BoundaryCycles p.trace ⊕ p.TraceCycle :=
  BoundaryCycles.lift p (label p) (label_next p)

omit [Finite A] in
/-- First return does not change the original boundary circle
(BHPW (2.19), l.616–620). -/
theorem cycle_inl_trace (a : A) :
    (⟦Sum.inl (p.trace a)⟧ : BoundaryCycles p) = ⟦Sum.inl a⟧ :=
  p.apply_inl_trace (fun x => (⟦x⟧ : BoundaryCycles p))
    (fun x => (⟦x⟧ : BoundaryCycles p))
    (fun x => Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := x)))
    (fun _ => rfl) a

omit [Finite A] in
/-- A closed suppressed step stays on its original boundary circle
(BHPW (2.19), l.616–620). -/
theorem cycle_inr_loop (u : p.traceLoop) :
    (⟦Sum.inr (p.traceLoopPerm u).val⟧ : BoundaryCycles p) = ⟦Sum.inr u.val⟧ :=
  (congrArg (fun x => (⟦x⟧ : BoundaryCycles p))
    (p.apply_inr_eq_inr_traceLoopPerm u).symm).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := .inr u.val)))

/-- Include either type of suppressed boundary circle in the original
subdivided boundary (BHPW (2.19), l.616–620). -/
def fromReduced : BoundaryCycles p.trace ⊕ p.TraceCycle → BoundaryCycles p :=
  Sum.elim
    (BoundaryCycles.lift p.trace (fun a => ⟦Sum.inl a⟧) (cycle_inl_trace p))
    (BoundaryCycles.lift p.traceLoopPerm (fun u => ⟦Sum.inr u.val⟧) (cycle_inr_loop p))

omit [Finite A] [Finite U] in
/-- Each continuation step preserves the original boundary circle
(BHPW (2.19), l.616–620). -/
theorem cycle_traceStep (x : A ⊕ U) :
    (⟦p.traceStep x⟧ : BoundaryCycles p) = ⟦x⟧ :=
  match x with
  | .inl a => congrArg (fun x => (⟦x⟧ : BoundaryCycles p)) (p.traceStep_inl a)
  | .inr u => (congrArg (fun x => (⟦x⟧ : BoundaryCycles p)) (p.traceStep_inr u)).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := .inr u)))

omit [Finite A] [Finite U] in
/-- A finite continuation preserves the original boundary circle
(BHPW (2.19), l.616–620). -/
theorem cycle_iterate_traceStep (x : A ⊕ U) (n : ℕ) :
    (⟦p.traceStep^[n] x⟧ : BoundaryCycles p) = ⟦x⟧ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply'] using
      (cycle_traceStep p (p.traceStep^[n] x)).trans ih

/-- Expanding a suppressed circle returns the original circle,
including circles consisting entirely of suppressed segments
(BHPW (2.19), l.616–620). -/
theorem fromReduced_toReduced (c : BoundaryCycles p) :
    fromReduced p (toReduced p c) = c := by
  induction c using Quotient.inductionOn with
  | h x =>
    change fromReduced p (label p x) = ⟦x⟧
    unfold label
    split_ifs with h
    · exact (congrArg (fun x => (⟦x⟧ : BoundaryCycles p))
        h.choose_spec.choose_spec.symm).trans
          (cycle_iterate_traceStep p x h.choose_spec.choose)
    · cases x with
      | inl a => exact (h ⟨a, 0, rfl⟩).elim
      | inr u => rfl

/-- Suppression after expansion preserves every retained and closed
suppressed circle (BHPW (2.19), l.616–620). -/
theorem toReduced_fromReduced (c : BoundaryCycles p.trace ⊕ p.TraceCycle) :
    toReduced p (fromReduced p c) = c := by
  cases c with
  | inl c =>
    induction c using Quotient.inductionOn with
    | h a => exact label_inl p a
  | inr c =>
    induction c using Quotient.inductionOn with
    | h u => exact label_loop p u

/-- Actual boundary circles under suppression of arbitrary finite
regular subdivisions: circles meeting retained segments, and circles
made entirely of suppressed segments. In particular no vertex-free
regular circle is discarded (BHPW (2.19), l.616–620;
F l.1213–1219, 1272–1283). -/
def circleEquiv : BoundaryCycles p ≃ BoundaryCycles p.trace ⊕ p.TraceCycle where
  toFun := toReduced p
  invFun := fromReduced p
  left_inv := fromReduced_toReduced p
  right_inv := toReduced_fromReduced p

/-- The retained segment belongs to exactly its original boundary
circle after suppression (BHPW (2.19), l.616–620). -/
@[simp] theorem circleEquiv_inl (a : A) : circleEquiv p ⟦Sum.inl a⟧ = .inl ⟦a⟧ :=
  label_inl p a

/-- Every closed suppressed segment retains its actual regular circle
(BHPW (2.19), l.616–620). -/
@[simp] theorem circleEquiv_loop (u : p.traceLoop) :
    circleEquiv p ⟦Sum.inr u.val⟧ = .inr ⟦u⟧ := label_loop p u

/-- The actual facet attachment on each suppressed boundary circle
(BHPW (2.19), l.616–620, (2.23), l.730–740). -/
def attachment {M : Type} (l : A ⊕ U → M) (h : ∀ x, l (p x) = l x) :
    BoundaryCycles p.trace ⊕ p.TraceCycle → M :=
  BoundaryCycles.lift p l h ∘ fromReduced p

/-- Suppression preserves the attachment on each actual boundary
circle, including those with no retained segment
(BHPW (2.19), l.616–620, (2.23), l.730–740). -/
theorem attachment_circleEquiv {M : Type} (l : A ⊕ U → M) (h : ∀ x, l (p x) = l x)
    (c : BoundaryCycles p) :
    attachment p l h (circleEquiv p c) = BoundaryCycles.lift p l h c :=
  congrArg (BoundaryCycles.lift p l h) (fromReduced_toReduced p c)

/-- Attachments on retained regular segments are unchanged by
suppression (BHPW (2.19), l.616–620, (2.23), l.730–740). -/
@[simp] theorem attachment_inl {M : Type} (l : A ⊕ U → M) (h : ∀ x, l (p x) = l x)
    (a : A) : attachment p l h (.inl ⟦a⟧) = l (.inl a) := rfl

/-- The attachment of a newly closed regular circle comes from its
actual original segment (BHPW (2.19), l.616–620, (2.23), l.730–740). -/
@[simp] theorem attachment_loop {M : Type} (l : A ⊕ U → M) (h : ∀ x, l (p x) = l x)
    (u : p.traceLoop) : attachment p l h (.inr ⟦u⟧) = l (.inr u.val) := rfl

omit [Finite A] [Finite U] in
/-- If every suppressed segment is followed by a retained segment,
there are no closed suppressed circles. This is the case for the
symbols of disjoint sewn intervals (BHPW (2.18)–(2.19), l.597–620). -/
theorem isEmpty_traceLoop (h : ∀ u, (p (.inr u)).isLeft = true) : IsEmpty p.traceLoop := by
  refine ⟨fun u => ?_⟩
  obtain ⟨v, _, hv⟩ := p.exists_apply_inr_eq_inr_of_mem_traceLoop u.property
  have hh := h u.val
  simp only [hv, Sum.isLeft_inr, Bool.false_eq_true] at hh

/-- Suppress symbols of disjoint sewn intervals without losing an
actual cut-boundary circle (BHPW (2.18)–(2.19), l.597–620). -/
def circleEquivOfExiting (h : ∀ u, (p (.inr u)).isLeft = true) :
    BoundaryCycles p ≃ BoundaryCycles p.trace := by
  letI : IsEmpty p.traceLoop := isEmpty_traceLoop p h
  exact (circleEquiv p).trans (Equiv.sumEmpty _ _)

/-- An actual retained segment represents its same first-return
circle after suppressing the disjoint sewing symbols
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem circleEquivOfExiting_inl (h : ∀ u, (p (.inr u)).isLeft = true) (a : A) :
    circleEquivOfExiting p h ⟦Sum.inl a⟧ = ⟦a⟧ := by
  simp [circleEquivOfExiting]

end ExoticS4.Gl2.Blanchet.BoundaryTrace
