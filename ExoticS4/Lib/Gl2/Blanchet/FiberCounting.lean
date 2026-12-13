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

open Classical in
/-- Multiplicative facet decorations can be regrouped over the fibers
of a composite boundary attachment (BHPW l.728–747). -/
theorem prod_comp {X Y Z : Type} {M : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z] [CommMonoid M]
    (p : X → Y) (q : Y → Z) (w : X → M) (K : Z) :
    (∏ y : {y // q y = K}, ∏ x : {x // p x = y.val}, w x.val) =
      ∏ x : {x // q (p x) = K}, w x.val := by
  simpa only [Fintype.prod_sigma, compEquiv, Equiv.coe_fn_mk] using
    (compEquiv p q K).prod_comp (fun x => w x.val)

open Classical in
/-- A multiplicative decoration on a boundary fiber separates over the
two colors of a disjoint union of surfaces (BHPW l.728–747). -/
theorem prod_sumMap {X Y Z V : Type} {M : Type*} [Fintype X] [Fintype Y] [CommMonoid M]
    (p : X → Z) (q : Y → V) (w : X ⊕ Y → M) (v : Z ⊕ V) :
    (∏ t : {t // Sum.map p q t = v}, w t.val) =
      Sum.elim (fun z => ∏ x : {x // p x = z}, w (.inl x.val))
        (fun v => ∏ y : {y // q y = v}, w (.inr y.val)) v := by
  cases v with
  | inl z =>
    rw [← Equiv.prod_comp Equiv.subtypeSum.symm, Fintype.prod_sum_type]
    change (∏ x : {x // Sum.map p q (.inl x) = .inl z}, w (.inl x.val)) *
      (∏ y : {y // Sum.map p q (.inr y) = .inl z}, w (.inr y.val)) = _
    let : IsEmpty {y // Sum.map p q (.inr y) = .inl z} :=
      ⟨fun y => Sum.inr_ne_inl y.property⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (Equiv.subtypeEquivRight (fun x =>
      show Sum.map p q (.inl x) = .inl z ↔ p x = z from ⟨Sum.inl.inj, congrArg Sum.inl⟩)).prod_comp
      (fun x => w (.inl x.val))
  | inr v =>
    rw [← Equiv.prod_comp Equiv.subtypeSum.symm, Fintype.prod_sum_type]
    change (∏ x : {x // Sum.map p q (.inl x) = .inr v}, w (.inl x.val)) *
      (∏ y : {y // Sum.map p q (.inr y) = .inr v}, w (.inr y.val)) = _
    let : IsEmpty {x // Sum.map p q (.inl x) = .inr v} :=
      ⟨fun x => Sum.inl_ne_inr x.property⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact (Equiv.subtypeEquivRight (fun y =>
      show Sum.map p q (.inr y) = .inr v ↔ q y = v from ⟨Sum.inr.inj, congrArg Sum.inr⟩)).prod_comp
      (fun y => w (.inr y.val))

end ExoticS4.Gl2.Blanchet.FiberCounting
