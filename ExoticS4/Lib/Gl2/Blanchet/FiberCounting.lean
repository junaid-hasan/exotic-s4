module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting boundary attachments on a connected facet

The boundary circles attached to a sewn facet are the disjoint union of
the circles attached to its original facets. These finite-fibre identities
are used in the genus calculation (BHPW l.458–487, 597–627, 728–740).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FiberCounting

/-- A fibre of a composite is the disjoint union of the original
fibres over its intermediate fibre (BHPW l.458–487, 728–740). -/
def compEquiv {X Y Z : Type} (p : X → Y) (q : Y → Z) (K : Z) :
    (Σ y : {y // q y = K}, {x // p x = y.val}) ≃ {x // q (p x) = K} where
  toFun x := ⟨x.2.val, (congrArg q x.2.property).trans x.1.property⟩
  invFun x := ⟨⟨p x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y, hy⟩, x, hx⟩
    cases hx
    rfl
  right_inv _ := rfl

open Classical in
/-- Count boundary circles over the original components of one sewn
facet (BHPW l.458–487, 728–740). -/
theorem sum_card_comp {X Y Z : Type} [Finite X] [Fintype Y]
    (p : X → Y) (q : Y → Z) (K : Z) :
    (∑ y : {y // q y = K}, Nat.card {x // p x = y.val}) =
      Nat.card {x // q (p x) = K} := by
  simpa only [Nat.card_sigma] using Nat.card_congr (compEquiv p q K)

/-- The fibre of a sum is the disjoint union of its two fibres
(BHPW l.458–487, 728–740). -/
theorem card_sum {X Y : Type} [Finite X] [Finite Y] (p : X ⊕ Y → Prop) :
    Nat.card {x // p x} = Nat.card {x // p (.inl x)} + Nat.card {y // p (.inr y)} :=
  (Nat.card_congr Equiv.subtypeSum).trans Nat.card_sum

/-- Count a boundary fibre before combining the two input surfaces
(BHPW l.458–487, 728–740). -/
theorem card_sumMap {X Y Z V : Type} [Finite X] [Finite Y]
    (p : X → Z) (q : Y → V) (v : Z ⊕ V) :
    Nat.card {x // Sum.map p q x = v} =
      Sum.elim (fun z => Nat.card {x // p x = z})
        (fun v => Nat.card {y // q y = v}) v := by
  cases v <;> simp [card_sum, Sum.map]

end ExoticS4.Gl2.Blanchet.FiberCounting
