module

public import Mathlib.Logic.Equiv.Defs

/-!
# Successive identifications of cut-facet components

For cut surfaces, gluing identifies the components incident to each
regular boundary interval or circle. Taking these identifications in two
stages gives the same component set as taking their union. This proves
the component part of successive gluing, without a hypothesis about
composition or genera (BHPW l.458–487, 597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetIdentifications

variable {X : Type*} (r s : X → X → Prop)

/-- The second set of identifications, on components after the first
set has been imposed (BHPW l.458–487, 597–603). -/
def remaining (a b : Quot r) : Prop :=
  ∃ x y, s x y ∧ Quot.mk r x = a ∧ Quot.mk r y = b

/-- First-stage components map to components with all identifications
imposed (BHPW l.458–487, 597–603). -/
def firstToUnion : Quot r → Quot (fun x y => r x y ∨ s x y) :=
  Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound (Or.inl h))

/-- Imposing the remaining identifications gives a map to the
simultaneous quotient (BHPW l.458–487, 597–603). -/
def successiveToUnion : Quot (remaining r s) → Quot (fun x y => r x y ∨ s x y) :=
  Quot.lift (firstToUnion r s)
    (fun _ _ ⟨_, _, h, hx, hy⟩ => hx ▸ hy ▸ Quot.sound (Or.inr h))

/-- Every simultaneous identification holds after the two stages
(BHPW l.458–487, 597–603). -/
def unionToSuccessive : Quot (fun x y => r x y ∨ s x y) → Quot (remaining r s) :=
  Quot.lift (fun x => Quot.mk _ (Quot.mk r x)) (fun x y h =>
    h.elim (fun h => congrArg (Quot.mk _) (Quot.sound h))
      (fun h => Quot.sound ⟨x, y, h, rfl, rfl⟩))

/-- Identifying cut facets in two stages or simultaneously gives
canonically equivalent component sets. Both maps retain each original
component (BHPW l.458–487, 597–627; F l.1213–1219). -/
def successiveEquivUnion : Quot (remaining r s) ≃ Quot (fun x y => r x y ∨ s x y) where
  toFun := successiveToUnion r s
  invFun := unionToSuccessive r s
  left_inv := Quot.ind (fun q =>
    Quot.ind (β := fun a => unionToSuccessive r s (firstToUnion r s a) = Quot.mk _ a)
      (fun _ => rfl) q)
  right_inv := Quot.ind (fun _ => rfl)

end ExoticS4.Gl2.Blanchet.FacetIdentifications
