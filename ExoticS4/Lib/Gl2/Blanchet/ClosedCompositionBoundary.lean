module

public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedSewing

/-!
# External boundary reassociation for closed-web composition

Removing two disjoint common closed webs from the middle boundary
retains the same original external flags in either order
(BHPW l.601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

namespace Complement

/-- Removing a selection from the second summand retains the entire
first summand (BHPW l.601–603). -/
def inr {A B K : Type} (f : K ↪ B) :
    {x : A ⊕ B // x ∉ Set.range (f.trans Function.Embedding.inr)} ≃
      A ⊕ {b : B // b ∉ Set.range f} where
  toFun x := match x with
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr ⟨b, fun ⟨k, hk⟩ => h ⟨k, congrArg Sum.inr hk⟩⟩
  invFun x := match x with
    | .inl a => ⟨.inl a, fun ⟨_, hk⟩ => Sum.inr_ne_inl hk⟩
    | .inr b => ⟨.inr b.val, fun ⟨k, hk⟩ => b.property ⟨k, Sum.inr.inj hk⟩⟩
  left_inv x := by rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv x := by cases x <;> rfl

/-- Removing a selection from the first summand retains the entire
second summand (BHPW l.601–603). -/
def inl {A B K : Type} (f : K ↪ A) :
    {x : A ⊕ B // x ∉ Set.range (f.trans Function.Embedding.inl)} ≃
      {a : A // a ∉ Set.range f} ⊕ B where
  toFun x := match x with
    | ⟨.inl a, h⟩ => .inl ⟨a, fun ⟨k, hk⟩ => h ⟨k, congrArg Sum.inl hk⟩⟩
    | ⟨.inr b, _⟩ => .inr b
  invFun x := match x with
    | .inl a => ⟨.inl a.val, fun ⟨k, hk⟩ => a.property ⟨k, Sum.inl.inj hk⟩⟩
    | .inr b => ⟨.inr b, fun ⟨_, hk⟩ => Sum.inl_ne_inr hk⟩
  left_inv x := by rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv x := by cases x <;> rfl

/-- Successive complements retain precisely the original elements
outside both selected ranges (BHPW l.601–603). -/
def flatten {A K L : Type} (i : K ↪ A)
    (j : L ↪ {a : A // a ∉ Set.range i}) :
    {a : {a : A // a ∉ Set.range i} // a ∉ Set.range j} ≃
      {a : A // a ∉ Set.range i ∧ a ∉ Set.range (Subtype.val ∘ j)} where
  toFun a := ⟨a.val.val, a.val.property,
    fun ⟨l, hl⟩ => a.property ⟨l, Subtype.ext hl⟩⟩
  invFun a := ⟨⟨a.val, a.property.1⟩,
    fun ⟨l, hl⟩ => a.property.2 ⟨l, congrArg Subtype.val hl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restrict a disjoint selection to the retained complement
(BHPW l.601–603). -/
abbrev restrict {A K L : Type} (i : K ↪ A) (j : L ↪ A)
    (h : _root_.Disjoint (Set.range i) (Set.range j)) :
    L ↪ {a : A // a ∉ Set.range i} where
  toFun l := ⟨j l, fun hj => Set.disjoint_left.mp h hj ⟨l, rfl⟩⟩
  inj' _ _ he := j.injective (congrArg Subtype.val he)

/-- Interchanging the order of two disjoint removals retains the same
original elements (BHPW l.601–603). -/
def swap {A K L : Type} (i : K ↪ A) (j : L ↪ A)
    (h : _root_.Disjoint (Set.range i) (Set.range j)) :
    {a : {a : A // a ∉ Set.range i} // a ∉ Set.range (restrict i j h)} ≃
      {a : {a : A // a ∉ Set.range j} // a ∉ Set.range (restrict j i h.symm)} :=
  (flatten i (restrict i j h)).trans
    ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
      (flatten j (restrict j i h.symm)).symm)

end Complement

variable {W Z V U T : BicoloredWeb}
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)

/-- Canonical reassociation of the retained original external vertices
(BHPW l.601–603). -/
def externalVertexAssoc :
    (externalWeb (rightInduced ι κ σ hd) μ).Vertex ≃
      (externalWeb ι (leftInduced κ σ μ hd)).Vertex :=
  ((Equiv.sumCongr (Complement.inr (σ.intoComplement κ hd.symm).vertex)
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Complement.swap κ.vertex σ.vertex hd.1) (Equiv.refl _)).trans
          (Complement.inl (κ.intoComplement σ hd).vertex).symm))

/-- Canonical reassociation of the retained original directed edges
(BHPW l.601–603). -/
def externalEdgeAssoc :
    (externalWeb (rightInduced ι κ σ hd) μ).Edge ≃
      (externalWeb ι (leftInduced κ σ μ hd)).Edge :=
  ((Equiv.sumCongr (Complement.inr (σ.intoComplement κ hd.symm).edge)
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Complement.swap κ.edge σ.edge hd.edges) (Equiv.refl _)).trans
          (Complement.inl (κ.intoComplement σ hd).edge).symm))

/-- Canonical reassociation of the retained original vertex-free circles
(BHPW l.601–603). -/
def externalCircleAssoc :
    (externalWeb (rightInduced ι κ σ hd) μ).Circle ≃
      (externalWeb ι (leftInduced κ σ μ hd)).Circle :=
  ((Equiv.sumCongr (Complement.inr (σ.intoComplement κ hd.symm).circle)
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Complement.swap κ.circle σ.circle hd.2) (Equiv.refl _)).trans
          (Complement.inl (κ.intoComplement σ hd).circle).symm))

/-- The two intermediate removals have canonically isomorphic oriented
external webs, preserving every local flag (BHPW l.601–603). -/
def externalWebAssoc :
    (externalWeb (rightInduced ι κ σ hd) μ).toClosedWeb.Iso
      (externalWeb ι (leftInduced κ σ μ hd)).toClosedWeb where
  vertex := externalVertexAssoc ι κ σ μ hd
  edge := externalEdgeAssoc ι κ σ μ hd
  circle := externalCircleAssoc ι κ σ μ hd
  map_ends x := by
    rcases x with ⟨(⟨v | v, hv⟩ | v), k⟩ <;> rfl

/-- Reassociation preserves the color of every retained regular edge
(BHPW l.601–603). -/
theorem externalWebAssoc_redEdge
    (e : (externalWeb (rightInduced ι κ σ hd) μ).Edge) :
    (externalWeb ι (leftInduced κ σ μ hd)).redEdge
        ((externalWebAssoc ι κ σ μ hd).edge e) =
      (externalWeb (rightInduced ι κ σ hd) μ).redEdge e := by
  rcases e with (⟨e | e, he⟩ | e) <;> rfl

/-- Reassociation preserves the color of every retained regular circle
(BHPW l.601–603). -/
theorem externalWebAssoc_redCircle
    (c : (externalWeb (rightInduced ι κ σ hd) μ).Circle) :
    (externalWeb ι (leftInduced κ σ μ hd)).redCircle
        ((externalWebAssoc ι κ σ μ hd).circle c) =
      (externalWeb (rightInduced ι κ σ hd) μ).redCircle c := by
  rcases c with (⟨c | c, hc⟩ | c) <;> rfl

end ExoticS4.Gl2.Blanchet.PartialComposition
