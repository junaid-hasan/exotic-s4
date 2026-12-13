module

public import ExoticS4.Lib.Gl2.Blanchet.BoundarySuppressionTransport

/-!
# Boundary circles when suppressed symbols all exit

If each suppressed symbol is followed by a retained symbol, first return
preserves all actual cut-boundary circles and their attachments. This is
used for jointly separated sewing intervals (BHPW l.597–620;
F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BoundarySuppression

variable {X : Type} [Finite X] (p : Equiv.Perm X) (R : X → Prop)
  (h : ∀ x, ¬ R x → R (p x))

include h in
omit [Finite X] in
/-- Splitting retained from suppressed symbols records every actual
exit to a retained occurrence (BHPW l.597–620). -/
theorem splitNext_exits (u : {x // ¬ R x}) :
    ((splitNext p R) (.inr u)).isLeft = true :=
  congrArg Sum.isLeft ((partition R).symm_apply_apply
    (.inl ⟨p u.val, h u.val u.property⟩))

/-- Suppression of exiting symbols retains every original boundary
circle, without a discarded closed-cycle summand (BHPW l.597–620). -/
def circleEquivOfExiting : BoundaryCycles p ≃ BoundaryCycles (next p R) :=
  (BoundaryCycles.congr p (splitNext p R) (partition R).symm
    (fun x => congrArg (fun y => (partition R).symm (p y))
      ((partition R).apply_symm_apply x).symm)).trans
    (BoundaryTrace.circleEquivOfExiting (splitNext p R) (splitNext_exits p R h))

/-- A retained original segment represents its actual first-return
circle after suppression (BHPW l.597–620). -/
@[simp] theorem circleEquivOfExiting_mk (a : {x // R x}) :
    circleEquivOfExiting p R h ⟦a.val⟧ = ⟦a⟧ := by
  change BoundaryTrace.circleEquivOfExiting (splitNext p R) (splitNext_exits p R h)
    ⟦(partition R).symm a.val⟧ = ⟦a⟧
  simpa only [show (partition R).symm a.val = .inl a from
    (partition R).symm_apply_apply (.inl a)] using
    BoundaryTrace.circleEquivOfExiting_inl (splitNext p R) (splitNext_exits p R h) a

include h in
omit [Finite X] in
open Classical in
/-- Every original cut-boundary circle has an actual retained segment
when suppressed segments exit (BHPW l.597–620). -/
theorem exists_retained_representative (c : BoundaryCycles p) :
    ∃ a : {x // R x}, (⟦a.val⟧ : BoundaryCycles p) = c :=
  Quotient.inductionOn c (fun x => if hx : R x then ⟨⟨x, hx⟩, rfl⟩ else
    ⟨⟨p x, h x hx⟩, Quotient.sound
      (Equiv.Perm.SameCycle.rfl.apply_left (f := p) (x := x))⟩)

end ExoticS4.Gl2.Blanchet.BoundarySuppression
