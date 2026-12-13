module

public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedFacets

/-!
# Binding components under successive closed-web sewings

Original circular bindings remain isolated components. Original interval
bindings are identified at precisely the selected common vertices
(BHPW Figure 1, l.478–487, 601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetGraph

/-- Changing the names of original components preserves their gluing
quotient (BHPW l.601–603). -/
def congr {A B A' B' E : Type} {f : E → A} {g : E → B}
    {f' : E → A'} {g' : E → B'} (a : A ≃ A') (b : B ≃ B')
    (ha : ∀ e, a (f e) = f' e) (hb : ∀ e, b (g e) = g' e) :
    Component f g ≃ Component f' g' :=
  Quot.congr (Equiv.sumCongr a b) (by
    intro x y
    cases x <;> cases y <;> simp [Identification, ← ha, ← hb])

variable {A B I J E : Type} (f : E → I) (g : E → J)

/-- Splitting off original circular bindings from the gluing quotient
(BHPW Figure 1, l.478–487, 601–603). -/
def separateIsolatedTo : Component (Sum.inr ∘ f : E → A ⊕ I) (Sum.inr ∘ g : E → B ⊕ J) →
    A ⊕ (B ⊕ Component f g) :=
  Quot.lift (Sum.elim
    (Sum.elim Sum.inl (fun i => .inr (.inr (component f g (.inl i)))))
    (Sum.elim (fun b => .inr (.inl b)) (fun j => .inr (.inr (component f g (.inr j))))))
    (fun _ _ ⟨e, hx, hy⟩ => hx ▸ hy ▸
      congrArg (fun q => Sum.inr (Sum.inr q)) (component_circle f g e))

/-- Restoring isolated circular bindings to the component quotient
(BHPW Figure 1, l.478–487, 601–603). -/
def separateIsolatedInv : A ⊕ (B ⊕ Component f g) →
    Component (Sum.inr ∘ f : E → A ⊕ I) (Sum.inr ∘ g : E → B ⊕ J) :=
  Sum.elim (fun a => component _ _ (.inl (.inl a)))
    (Sum.elim (fun b => component _ _ (.inr (.inl b)))
      (Quot.lift (Sum.elim (fun i => component _ _ (.inl (.inr i)))
        (fun j => component _ _ (.inr (.inr j))))
        (fun _ _ ⟨e, hx, hy⟩ => hx ▸ hy ▸ component_circle _ _ e)))

/-- Original circles are precisely the isolated summands; the other
components are continued original intervals (BHPW l.478–487, 601–603). -/
def separateIsolated :
    Component (Sum.inr ∘ f : E → A ⊕ I) (Sum.inr ∘ g : E → B ⊕ J) ≃
      A ⊕ (B ⊕ Component f g) where
  toFun := separateIsolatedTo f g
  invFun := separateIsolatedInv f g
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk x => rcases x with (a | i) | (b | j) <;> rfl
  right_inv := by
    intro x
    rcases x with a | b | q
    · rfl
    · rfl
    · induction q using Quot.ind with
      | mk x => cases x <;> rfl

end ExoticS4.Gl2.Blanchet.FacetGraph

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam

/-- All connected binding curves, circular or with boundary
(BHPW Figure 1, l.478–487). -/
abbrev AllBinding {V : BicoloredWeb} (F : WebPrefoam V) :=
  F.BindingCircle ⊕ F.intervals.Interval

/-- The binding interval incident to a selected vertex, regarded among
all binding components (BHPW l.478–487, 601–603). -/
def selectedBinding {W V : BicoloredWeb} (F : WebPrefoam V) (ι : W.Embedding V) :
    W.Vertex → F.AllBinding := fun v => .inr (F.intervals.intervalAt (ι.vertex v))

end WebPrefoam

namespace PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}

/-- The actual output bindings are the quotient of all original bindings
at common vertices. Original circular bindings remain distinct
(BHPW Figure 1, l.478–487, 601–603). -/
def allBindingQuotient (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ) :
    (webPrefoam F G ι κ h).AllBinding ≃
      FacetGraph.Component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ) :=
  (bindingPartition F G ι κ).trans
    (FacetGraph.separateIsolated
      (fun v => F.intervals.intervalAt (ι.vertex v))
      (fun v => G.intervals.intervalAt (κ.vertex v))).symm

/-- An external vertex belongs to its original continued binding in the
quotient of all bindings (BHPW l.478–487, 601–603). -/
theorem allBindingQuotient_vertex (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (v : (externalWeb ι κ).Vertex) :
    allBindingQuotient F G ι κ h (.inr ((webPrefoam F G ι κ h).intervals.intervalAt v)) =
      Sum.elim
        (fun v => FacetGraph.component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
          (.inl (.inr (F.intervals.intervalAt v.val))))
        (fun v => FacetGraph.component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
          (.inr (.inr (G.intervals.intervalAt v.val)))) v := by
  cases v <;> rfl

/-- The induced second sewing has its original middle-input binding
incidence in the component quotient (BHPW l.601–603). -/
theorem rightInduced_selectedBinding (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (σ : Z.Embedding U)
    (hd : κ.Disjoint σ) (h : Compatible F G ι κ) (v : Z.Vertex) :
    allBindingQuotient F G ι κ h
        ((webPrefoam F G ι κ h).selectedBinding (rightInduced ι κ σ hd) v) =
      FacetGraph.component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
        (.inr (G.selectedBinding σ v)) := by
  exact allBindingQuotient_vertex F G ι κ h (.inr ((σ.intoComplement κ hd.symm).vertex v))

/-- The induced first sewing has its original middle-input binding
incidence in the component quotient (BHPW l.601–603). -/
theorem leftInduced_selectedBinding (G : WebPrefoam U) (H : WebPrefoam T)
    (κ : W.reverse.Embedding U) (σ : Z.Embedding U) (μ : Z.reverse.Embedding T)
    (hd : κ.Disjoint σ) (h : Compatible G H σ μ) (v : W.Vertex) :
    allBindingQuotient G H σ μ h
        ((webPrefoam G H σ μ h).selectedBinding (leftInduced κ σ μ hd) v) =
      FacetGraph.component (G.selectedBinding σ) (H.selectedBinding (W := Z.reverse) μ)
        (.inl (G.selectedBinding (W := W.reverse) κ v)) := by
  exact allBindingQuotient_vertex G H σ μ h (.inl ((κ.intoComplement σ hd).vertex v))

variable (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- Normalize the left iterated binding quotient to original bindings
(BHPW l.478–487, 601–603). -/
def leftBindingNormalization :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).AllBinding ≃
      FacetGraph.LeftAssociated (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
        (G.selectedBinding σ) (H.selectedBinding (W := Z.reverse) μ) :=
  (allBindingQuotient (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
    (rightInduced_compatible F G H ι κ σ μ hd hFG hGH)).trans
    (FacetGraph.congr (allBindingQuotient F G ι κ hFG) (Equiv.refl _)
      (rightInduced_selectedBinding F G ι κ σ hd hFG) (fun _ => rfl))

/-- Normalize the right iterated binding quotient to original bindings
(BHPW l.478–487, 601–603). -/
def rightBindingNormalization :
    (rightAssociated F G H ι κ σ μ hd hFG hGH).AllBinding ≃
      FacetGraph.RightAssociated (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
        (G.selectedBinding σ) (H.selectedBinding (W := Z.reverse) μ) :=
  (allBindingQuotient F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
    (leftInduced_compatible F G H ι κ σ μ hd hFG hGH)).trans
    (FacetGraph.congr (Equiv.refl _) (allBindingQuotient G H σ μ hGH)
      (fun _ => rfl) (leftInduced_selectedBinding G H κ σ μ hd hGH))

/-- The two actual iterated prefoams have canonically equivalent connected
binding curves, including bindings that close during either sewing
(BHPW Figure 1, l.478–487, 601–603). -/
def allBindingAssoc :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).AllBinding ≃
      (rightAssociated F G H ι κ σ μ hd hFG hGH).AllBinding :=
  (leftBindingNormalization F G H ι κ σ μ hd hFG hGH).trans
    ((FacetGraph.assoc _ _ _ _).trans
      (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).symm)

/-- The binding associator preserves the interval incident to every
retained original external vertex (BHPW l.478–487, 601–603). -/
theorem allBindingAssoc_vertex
    (v : (externalWeb (rightInduced ι κ σ hd) μ).Vertex) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH
        (.inr ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt v)) =
      .inr ((rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.intervalAt
        (externalVertexAssoc ι κ σ μ hd v)) := by
  apply (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).injective
  simp only [allBindingAssoc, Equiv.trans_apply, Equiv.apply_symm_apply]
  rcases v with (⟨v | v, hv⟩ | v) <;> rfl

end PartialComposition

end ExoticS4.Gl2.Blanchet
