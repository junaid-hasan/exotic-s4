module

public import ExoticS4.Lib.Gl2.Blanchet.RegularContinuation

/-!
# Boundary comparison for oriented regular paths

The first-return boundary permutation on binding-side pieces passes from
the binding side before a regular interval to the binding side after its
actual terminal piece. This compares regular-edge continuation with the
cut-boundary contraction rather than assuming their agreement
(BHPW Figure 1, l.458–487, (2.19), l.616–620,
(2.23), l.728–740; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.RegularContinuation

variable {X : Type} (p : Equiv.Perm X) (R : X → Prop)

/-- The binding-side piece immediately before a regular interval
(BHPW Figure 1, l.458–487). -/
def before (a : Initial p R) : {x : X // ¬ R x} := ⟨p.symm a.val.val, a.property⟩

/-- The binding-side piece immediately after a regular interval
(BHPW Figure 1, l.458–487). -/
def after (a : Terminal p R) : {x : X // ¬ R x} := ⟨p a.val.val, a.property⟩

/-- Regular continuation starts immediately after its actual initial
binding-side interface (BHPW Figure 1, l.458–487, 616–620). -/
theorem suppressionNext_before (a : Initial p R) :
    suppressionNext p R (.inl (before p R a)) = .inr a.val := by
  apply (suppressionPartition R).injective
  simp [suppressionNext, Equiv.permCongr_apply, suppressionPartition, before]

/-- The regular terminal piece is followed by its actual terminal
binding-side interface (BHPW Figure 1, l.458–487, 616–620). -/
theorem suppressionNext_after (a : Terminal p R) :
    suppressionNext p R (.inr a.val) = .inl (after p R a) := by
  apply (suppressionPartition R).injective
  simp [suppressionNext, Equiv.permCongr_apply, suppressionPartition, after]

/-- Every oriented regular step is exactly the corresponding suppressed
boundary step (BHPW (2.19), l.616–620). -/
theorem suppressionNext_regular {a b : Piece R} (h : p a.val = b.val) :
    suppressionNext p R (.inr a) = .inr b := by
  apply (suppressionPartition R).injective
  simpa [suppressionNext, Equiv.permCongr_apply, suppressionPartition] using h

/-- A directed path of regular pieces gives a finite continuation
inside the suppressed regular part (BHPW (2.19), l.616–620). -/
theorem path_continues {a b : Piece R} (h : Path p R a b) :
    BindingContinuation.Continues (suppressionNext p R).traceStep (.inr a) (.inr b) := by
  induction h with
  | refl => exact BindingContinuation.Continues.refl _
  | tail h hab ih =>
    exact ih.trans ⟨1, by simpa only [Function.iterate_one, Equiv.traceStep_inr] using
      suppressionNext_regular p R hab⟩

variable [Finite X]

/-- Contracting the actual regular interval sends its preceding binding
side to its following binding side. The interval endpoint construction
and the actual cut-boundary contraction agree
(BHPW Figure 1, l.458–487, 616–620, 728–740; F l.1213–1219). -/
theorem bindingNext_before (a : Initial p R) :
    (suppressionNext p R).trace (before p R a) = after p R (endpoints p R a) := by
  obtain ⟨n, hn⟩ := path_continues p R (endpoints_path p R a)
  apply (suppressionNext p R).trace_eq_iff.mpr
  exact ⟨n + 1, by rw [suppressionNext_before, Function.iterate_succ_apply', hn,
    Equiv.traceStep_inr, suppressionNext_after]⟩

end ExoticS4.Gl2.Blanchet.RegularContinuation
