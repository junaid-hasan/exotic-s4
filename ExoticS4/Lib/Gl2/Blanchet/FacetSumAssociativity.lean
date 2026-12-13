module

public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedFacets

/-!
# Additive facet decorations under reassociation

Sums over successive facet quotients agree with sums over the original
facets (BHPW l.458–464, l.601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FiberSum

variable {A B C M : Type} [AddCommMonoid M]

open Classical in
/-- Sum an additive decoration over one fiber (BHPW l.458–464, 601–603). -/
def value [Fintype A] (p : A → B) (f : A → M) (b : B) : M :=
  ∑ a : {a // p a = b}, f a.val

/-- The fiber of a composite is the union of its successive fibers
(BHPW l.601–603). -/
def compositeFiber (p : A → B) (q : B → C) (c : C) :
    (Σ b : {b // q b = c}, {a // p a = b.val}) ≃ {a // q (p a) = c} where
  toFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
  invFun a := ⟨⟨p a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    cases ha
    rfl
  right_inv _ := rfl

open Classical in
/-- Add decorations before or after taking successive fibers
(BHPW l.458–464, 601–603). -/
theorem comp [Fintype A] [Fintype B] (p : A → B) (q : B → C) (f : A → M) (c : C) :
    value q (value p f) c = value (q ∘ p) f c := by
  unfold value
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (compositeFiber p q c) _ _ (fun _ => rfl)

open Classical in
/-- Separate the two inputs in a fiber of their disjoint union
(BHPW l.458–464, 601–603). -/
theorem sum [Fintype A] [Fintype B] (p : A ⊕ B → C) (f : A → M) (g : B → M) (c : C) :
    value p (Sum.elim f g) c =
      value (p ∘ Sum.inl) f c + value (p ∘ Sum.inr) g c := by
  unfold value
  exact (Fintype.sum_equiv Equiv.subtypeSum _
    (Sum.elim (fun a => f a.val) (fun b => g b.val)) (fun x => by
    rcases x with ⟨a | b, h⟩ <;> rfl)).trans (Fintype.sum_sum_type _)

open Classical in
/-- Transporting the component label by an equivalence preserves the sum
(BHPW l.458–464, 601–603). -/
theorem equiv [Fintype A] (p : A → B) (f : A → M) (e : B ≃ C) (b : B) :
    value p f b = value (e ∘ p) f (e b) := by
  unfold value
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight (fun _ => e.injective.eq_iff.symm)) _ _ (fun _ => rfl)

open Classical in
/-- Decorations on the three original inputs determine the same sum in
both orders once their actual component maps agree (BHPW l.458–464, 601–603). -/
theorem reassociate {Q S L R : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype Q] [Fintype S]
    (p : A ⊕ B → Q) (q : Q ⊕ C → L) (r : B ⊕ C → S) (s : A ⊕ S → R)
    (e : L ≃ R)
    (ha : ∀ a, e (q (.inl (p (.inl a)))) = s (.inl a))
    (hb : ∀ b, e (q (.inl (p (.inr b)))) = s (.inr (r (.inl b))))
    (hc : ∀ c, e (q (.inr c)) = s (.inr (r (.inr c))))
    (f : A → M) (g : B → M) (h : C → M) (l : L) :
    value q (Sum.elim (value p (Sum.elim f g)) h) l =
      value s (Sum.elim f (value r (Sum.elim g h))) (e l) := by
  simp_rw [sum, comp]
  simp only [sum]
  rw [equiv _ f e l, equiv _ g e l, equiv _ h e l]
  simp only [Function.comp_def, ha, hb, hc, add_assoc]

end FiberSum

namespace PartialComposition

/-- The facet associator retains every original blue dot, component by
component, on the two actual iterated prefoams (BHPW l.458–464, 601–603). -/
theorem leftAssociated_dots_eq {W Z V U T : BicoloredWeb.{0}}
    (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)
    (K : ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface false).Component) :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).dots K =
      (rightAssociated F G H ι κ σ μ hd hFG hGH).dots
        (facetAssoc F G H ι κ σ μ hd hFG hGH false K) := by
  exact FiberSum.reassociate
    (facetClass F G ι κ false)
    (facetClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ false)
    (facetClass G H σ μ false)
    (facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) false)
    (facetAssoc F G H ι κ σ μ hd hFG hGH false)
    (facetAssoc_left F G H ι κ σ μ hd hFG hGH false)
    (facetAssoc_middle F G H ι κ σ μ hd hFG hGH false)
    (facetAssoc_right F G H ι κ σ μ hd hFG hGH false)
    F.dots G.dots H.dots K

end PartialComposition

end ExoticS4.Gl2.Blanchet
