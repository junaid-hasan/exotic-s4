module

public import ExoticS4.Lib.Gl2.Blanchet.FacetGraph
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamReverse

/-!
# Relabeling the facets in a sewing graph

Bijections of the original facets and sewing intervals induce a bijection
of the actual sewn components. Fiberwise sums retain genera, Euler
characteristics and decorations (BHPW l.458–487, 597–613, 728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph

variable {A B E A' B' E' : Type}
  {f : E → A} {g : E → B} {f' : E' → A'} {g' : E' → B'}
  (a : A ≃ A') (b : B ≃ B') (e : E ≃ E')
  (hf : ∀ x, a (f x) = f' (e x)) (hg : ∀ x, b (g x) = g' (e x))

/-- Relabel every original facet and every sewing interval, retaining
its actual two attachments (BHPW l.458–487, 597–613). -/
def relabel : Component f g ≃ Component f' g' where
  toFun := Quot.lift (component f' g' ∘ Sum.map a b) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    simpa only [Function.comp_apply, Sum.map_inl, Sum.map_inr, hf, hg] using
      component_circle f' g' (e x))
  invFun := Quot.lift (component f g ∘ Sum.map a.symm b.symm) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    have hfa : a.symm (f' x) = f (e.symm x) := by
      apply a.injective
      simp only [a.apply_symm_apply, hf, e.apply_symm_apply]
    have hgb : b.symm (g' x) = g (e.symm x) := by
      apply b.injective
      simp only [b.apply_symm_apply, hg, e.apply_symm_apply]
    simpa only [Function.comp_apply, Sum.map_inl, Sum.map_inr, hfa, hgb] using
      component_circle f g (e.symm x))
  left_inv := by
    intro K
    induction K using Quot.ind with
    | mk v =>
      change component f g ((Equiv.sumCongr a b).symm ((Equiv.sumCongr a b) v)) = _
      rw [Equiv.symm_apply_apply]; rfl
  right_inv := by
    intro K
    induction K using Quot.ind with
    | mk v =>
      change component f' g' ((Equiv.sumCongr a b) ((Equiv.sumCongr a b).symm v)) = _
      rw [Equiv.apply_symm_apply]; rfl

/-- Relabeling the quotient retains each original facet class
(BHPW l.458–487, 597–613). -/
@[simp] theorem relabel_component (v : A ⊕ B) :
    relabel a b e hf hg (component f g v) =
      component f' g' ((Equiv.sumCongr a b) v) := rfl

/-- The original facets in corresponding sewn components are
bijective, including facets with no sewing intervals
(BHPW l.458–487, 597–613). -/
def relabelVertex (K : Component f g) :
    Vertex f g K ≃ Vertex f' g' (relabel a b e hf hg K) :=
  Equiv.subtypeEquiv (Equiv.sumCongr a b) (fun v => by
    rw [← relabel_component a b e hf hg, (relabel a b e hf hg).injective.eq_iff])

/-- The sewing intervals in corresponding actual components are
bijective (BHPW (2.18), l.597–613). -/
def relabelCircle (K : Component f g) :
    Circle f g K ≃ Circle f' g' (relabel a b e hf hg K) :=
  Equiv.subtypeEquiv e (fun x => by
    rw [← hf]
    change component f g (.inl (f x)) = K ↔
      component f' g' ((Equiv.sumCongr a b) (.inl (f x))) = _
    rw [← relabel_component a b e hf hg, (relabel a b e hf hg).injective.eq_iff])

open Classical in
/-- Every additive decoration or Euler contribution is preserved on
its sewn component (BHPW l.458–464, 597–613). -/
theorem sum_relabelVertex [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {M : Type*} [AddCommMonoid M] (u : A' → M) (v : B' → M) (K : Component f g) :
    (∑ x : Vertex f g K, Sum.elim (u ∘ a) (v ∘ b) x.val) =
      ∑ x : Vertex f' g' (relabel a b e hf hg K), Sum.elim u v x.val := by
  classical
  refine Fintype.sum_equiv (relabelVertex a b e hf hg K) _ _ ?_
  rintro ⟨x | x, _⟩ <;> rfl

end ExoticS4.Gl2.Blanchet.FacetGraph

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance relabelingBoundaryFintype {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool) :
    Fintype ((F.corners red).Boundary F.BindingCircle) :=
  (F.corners red).instFintypeBoundaryOfFinite _
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance relabelingReverseBoundaryFintype {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool) :
    Fintype ((F.reverse.corners red).Boundary F.reverse.BindingCircle) :=
  (F.reverse.corners red).instFintypeBoundaryOfFinite _

/-- Reflection retains the Euler characteristic of each original cut
facet (BHPW l.621–627, 728–747). -/
theorem reverse_surface_eulerChar {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
    (K : (F.surface red).Component) :
    (F.reverse.surface red).toNilPreFoam.eulerChar K = (F.surface red).toNilPreFoam.eulerChar K :=
  (F.surface red).reindexBoundary_eulerChar _ K

end ExoticS4.Gl2.Blanchet.WebPrefoam
