module

public import ExoticS4.Lib.Gl2.Blanchet.CornerCycles

/-!
# Cycles of an alternating boundary permutation

Alternating binding sides and regular edges can be traversed two steps
at a time. Their actual circles are the cycles of the induced permutation
on ordered binding sides (BHPW Figure 1, l.458–487, 616–620).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.AlternatingBoundary

variable {S E : Type} [Finite S] [Finite E] (f : S ≃ E) (g : E ≃ S)

/-- Alternate an ordered binding side with its actual adjacent regular
edge (BHPW Figure 1, l.478–487). -/
def next : Equiv.Perm (S ⊕ E) := (Equiv.sumCongr f g).trans (Equiv.sumComm _ _)

/-- Two steps traverse a regular edge from one ordered binding side
to the next (BHPW Figure 1, l.478–487). -/
def sideNext : Equiv.Perm S := f.trans g

omit [Finite S] [Finite E] in
/-- Each alternating step retains its two-step side cycle
(BHPW Figure 1, l.478–487). -/
theorem projection_next (x : S ⊕ E) :
    (⟦Sum.elim id g (next f g x)⟧ : BoundaryCycles (sideNext f g)) = ⟦Sum.elim id g x⟧ := by
  cases x with
  | inl s => exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)
  | inr e => rfl

/-- Compress each alternating boundary circle to its ordered sides
(BHPW Figure 1, l.478–487). -/
def toSides : BoundaryCycles (next f g) → BoundaryCycles (sideNext f g) :=
  BoundaryCycles.lift (next f g) (fun x => ⟦Sum.elim id g x⟧) (projection_next f g)

/-- Reinsert the regular edges in each side cycle
(BHPW Figure 1, l.478–487). -/
def fromSides : BoundaryCycles (sideNext f g) → BoundaryCycles (next f g) :=
  BoundaryCycles.lift (sideNext f g) (fun s => ⟦Sum.inl s⟧) (fun s => by
    change (⟦next f g (next f g (.inl s))⟧ : BoundaryCycles (next f g)) = ⟦.inl s⟧
    exact (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)).trans
      (Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)))

/-- Alternating circles are exactly the cycles on their ordered sides
(BHPW Figure 1, l.478–487, 616–620). -/
def circleEquiv : BoundaryCycles (next f g) ≃ BoundaryCycles (sideNext f g) where
  toFun := toSides f g
  invFun := fromSides f g
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h x =>
      cases x with
      | inl s => rfl
      | inr e =>
        change (⟦next f g (.inr e)⟧ : BoundaryCycles (next f g)) = ⟦.inr e⟧
        exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)
  right_inv c := Quotient.inductionOn c (fun _ => rfl)

/-- The side-cycle equivalence retains each actual ordered side
(BHPW Figure 1, l.478–487). -/
@[simp] theorem circleEquiv_side (s : S) : circleEquiv f g ⟦Sum.inl s⟧ = ⟦s⟧ := rfl

end ExoticS4.Gl2.Blanchet.AlternatingBoundary
