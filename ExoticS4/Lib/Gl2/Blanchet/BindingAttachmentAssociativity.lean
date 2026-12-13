module

public import ExoticS4.Lib.Gl2.Blanchet.CornerAssociativity

/-!
# Ordered binding attachments in the closed-web associator

Each original ordered binding side retains its actual cut facet in both
orders of sewing (BHPW Figure 1, l.478–487, 601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam

/-- The actual cut facet incident to an ordered side of a circular or
interval binding (BHPW Figure 1, l.478–487). -/
def allBindingFacet {V : BicoloredWeb} (F : WebPrefoam V) (red : Bool)
    (s : FacetSide red) : F.AllBinding → (F.surface red).Component :=
  Sum.elim (fun c => (F.surface red).boundary (.inl (c, s)))
    (fun i => F.segmentFacet red (.inl (i, s)))

end WebPrefoam

namespace PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}

/-- Include any original binding in the actual output binding curves
(BHPW Figure 1, l.478–487, 601–603). -/
def allBindingClass (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (x : F.AllBinding ⊕ G.AllBinding) : (webPrefoam F G ι κ h).AllBinding :=
  (allBindingQuotient F G ι κ h).symm
    (FacetGraph.component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ) x)

/-- Normalization retains each original binding representative
(BHPW l.478–487, 601–603). -/
@[simp] theorem allBindingQuotient_class (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (x : F.AllBinding ⊕ G.AllBinding) :
    allBindingQuotient F G ι κ h (allBindingClass F G ι κ h x) =
      FacetGraph.component (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ) x :=
  (allBindingQuotient F G ι κ h).apply_symm_apply _

/-- Every actual output binding contains an original circular or interval
binding (BHPW l.478–487, 601–603). -/
theorem allBindingClass_surjective (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ) :
    Function.Surjective (allBindingClass F G ι κ h) :=
  (allBindingQuotient F G ι κ h).symm.surjective.comp Quot.mk_surjective

/-- The actual ordered binding attachments agree with those in the
computed binding partition (BHPW l.478–487, 601–603). -/
theorem allBindingFacet_composite (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (s : FacetSide red) (x : (webPrefoam F G ι κ h).AllBinding) :
    (webPrefoam F G ι κ h).allBindingFacet red s x =
      bindingAttachment F G ι κ h red (bindingPartition F G ι κ x, s) := by
  rcases x with (a | b | c) | c
  · exact webPrefoam_boundary_old_left F G ι κ h red a s
  · exact webPrefoam_boundary_old_right F G ι κ h red b s
  · exact webPrefoam_boundary_closed F G ι κ h red c s
  · exact webPrefoam_boundary_side F G ι κ h red c s

/-- Inclusion of an original binding retains its ordered facet
attachments (BHPW Figure 1, l.478–487, 601–603). -/
theorem allBindingFacet_class (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (s : FacetSide red) (x : F.AllBinding ⊕ G.AllBinding) :
    (webPrefoam F G ι κ h).allBindingFacet red s (allBindingClass F G ι κ h x) =
      Sum.elim (fun a => facetClass F G ι κ red (.inl (F.allBindingFacet red s a)))
        (fun b => facetClass F G ι κ red (.inr (G.allBindingFacet red s b))) x := by
  rw [allBindingFacet_composite]
  change bindingAttachment F G ι κ h red
    (bindingPartition F G ι κ ((bindingPartition F G ι κ).symm _), s) = _
  rw [Equiv.apply_symm_apply]
  rcases x with (a | i) | (b | j) <;> rfl

variable (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- The left normalization retains original binding representatives
(BHPW l.478–487, 601–603). -/
@[simp] theorem leftBindingNormalization_class
    (x : (webPrefoam F G ι κ hFG).AllBinding ⊕ H.AllBinding) :
    leftBindingNormalization F G H ι κ σ μ hd hFG hGH
      (allBindingClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
        (rightInduced_compatible F G H ι κ σ μ hd hFG hGH) x) =
      FacetGraph.component _ _ (Sum.map (allBindingQuotient F G ι κ hFG) id x) := by
  unfold leftBindingNormalization
  erw [Equiv.trans_apply, allBindingQuotient_class]
  rfl

/-- The right normalization retains original binding representatives
(BHPW l.478–487, 601–603). -/
@[simp] theorem rightBindingNormalization_class
    (x : F.AllBinding ⊕ (webPrefoam G H σ μ hGH).AllBinding) :
    rightBindingNormalization F G H ι κ σ μ hd hFG hGH
      (allBindingClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
        (leftInduced_compatible F G H ι κ σ μ hd hFG hGH) x) =
      FacetGraph.component _ _ (Sum.map id (allBindingQuotient G H σ μ hGH) x) := by
  unfold rightBindingNormalization
  erw [Equiv.trans_apply, allBindingQuotient_class]
  rfl

/-- The actual binding associator has the successive quotient map
as its normalization (BHPW l.478–487, 601–603). -/
theorem allBindingAssoc_normalized
    (b : (leftAssociated F G H ι κ σ μ hd hFG hGH).AllBinding) :
    rightBindingNormalization F G H ι κ σ μ hd hFG hGH
        (allBindingAssoc F G H ι κ σ μ hd hFG hGH b) =
      FacetGraph.assoc _ _ _ _ (leftBindingNormalization F G H ι κ σ μ hd hFG hGH b) :=
  (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).apply_symm_apply _

/-- The binding associator retains every original first-input binding
(BHPW l.478–487, 601–603). -/
@[simp] theorem allBindingAssoc_left (a : F.AllBinding) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH
      (allBindingClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
        (rightInduced_compatible F G H ι κ σ μ hd hFG hGH)
        (.inl (allBindingClass F G ι κ hFG (.inl a)))) =
      allBindingClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
        (leftInduced_compatible F G H ι κ σ μ hd hFG hGH) (.inl a) := by
  apply (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).injective
  erw [allBindingAssoc_normalized]
  erw [leftBindingNormalization_class, rightBindingNormalization_class]
  simp only [Sum.map_inl]
  erw [allBindingQuotient_class]
  rfl

/-- The binding associator retains every original middle-input binding
(BHPW l.478–487, 601–603). -/
@[simp] theorem allBindingAssoc_middle (b : G.AllBinding) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH
      (allBindingClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
        (rightInduced_compatible F G H ι κ σ μ hd hFG hGH)
        (.inl (allBindingClass F G ι κ hFG (.inr b)))) =
      allBindingClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
        (leftInduced_compatible F G H ι κ σ μ hd hFG hGH)
        (.inr (allBindingClass G H σ μ hGH (.inl b))) := by
  apply (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).injective
  erw [allBindingAssoc_normalized, leftBindingNormalization_class, rightBindingNormalization_class]
  simp only [Sum.map_inl, Sum.map_inr]
  erw [allBindingQuotient_class, allBindingQuotient_class]
  rfl

/-- The binding associator retains every original last-input binding
(BHPW l.478–487, 601–603). -/
@[simp] theorem allBindingAssoc_right (c : H.AllBinding) :
    allBindingAssoc F G H ι κ σ μ hd hFG hGH
      (allBindingClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
        (rightInduced_compatible F G H ι κ σ μ hd hFG hGH) (.inr c)) =
      allBindingClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
        (leftInduced_compatible F G H ι κ σ μ hd hFG hGH)
        (.inr (allBindingClass G H σ μ hGH (.inr c))) := by
  apply (rightBindingNormalization F G H ι κ σ μ hd hFG hGH).injective
  erw [allBindingAssoc_normalized, leftBindingNormalization_class, rightBindingNormalization_class]
  simp only [Sum.map_inr]
  erw [allBindingQuotient_class]
  rfl

/-- Reassociation preserves the actual facet attached to every ordered
binding side, including newly closed bindings (BHPW l.478–487, 601–603). -/
theorem allBindingFacet_assoc (red : Bool) (s : FacetSide red)
    (b : (leftAssociated F G H ι κ σ μ hd hFG hGH).AllBinding) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).allBindingFacet red s b) =
      (rightAssociated F G H ι κ σ μ hd hFG hGH).allBindingFacet red s
        (allBindingAssoc F G H ι κ σ μ hd hFG hGH b) := by
  obtain ⟨x, rfl⟩ := allBindingClass_surjective (webPrefoam F G ι κ hFG) H
    (rightInduced ι κ σ hd) μ (rightInduced_compatible F G H ι κ σ μ hd hFG hGH) b
  cases x with
  | inl b =>
    obtain ⟨x, rfl⟩ := allBindingClass_surjective F G ι κ hFG b
    cases x with
    | inl a =>
      erw [allBindingAssoc_left]
      simp only [leftAssociated, rightAssociated, allBindingFacet_class, Sum.elim_inl]
      exact facetAssoc_left F G H ι κ σ μ hd hFG hGH red _
    | inr b =>
      erw [allBindingAssoc_middle]
      simp only [leftAssociated, rightAssociated, allBindingFacet_class, Sum.elim_inl, Sum.elim_inr]
      exact facetAssoc_middle F G H ι κ σ μ hd hFG hGH red _
  | inr c =>
    erw [allBindingAssoc_right]
    simp only [leftAssociated, rightAssociated, allBindingFacet_class, Sum.elim_inr]
    exact facetAssoc_right F G H ι κ σ μ hd hFG hGH red _

end PartialComposition

end ExoticS4.Gl2.Blanchet
