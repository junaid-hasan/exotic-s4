module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedBindings
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedFacets
public import ExoticS4.Lib.Gl2.Blanchet.ClosedBindingRepresentatives

/-!
# Ordered binding attachments in complementary closures

Compare the two blue sides and the red side through original binding
representatives (BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- First-closure normalization retains each original binding
representative (BHPW l.478–487, 597–627, 728–774). -/
theorem leftClosedBindingNormalization_class
    (x : (webPrefoam F G ι κ h).AllBinding ⊕ H.AllBinding) :
    leftClosedBindingNormalization F G ι κ h H hH
      ((webPrefoam F G ι κ h).closedBindingClass H hH x) =
    FacetGraph.component _ _ (Sum.map (allBindingQuotient F G ι κ h) id x) := by
  simp only [leftClosedBindingNormalization, WebPrefoam.closedBindingClass,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  cases x <;> rfl

/-- Complementary-closure normalization retains each original binding
representative (BHPW l.478–487, 597–627, 728–774). -/
theorem rightClosedBindingNormalization_symm_class
    (x : F.AllBinding ⊕ (prefoam F G ι κ h H hH).AllBinding) :
    (rightClosedBindingNormalization F G ι κ h H hH).symm
      (F.closedBindingClass (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH) x) =
    FacetGraph.component _ _ (Sum.map id (complementBindingNormalization F G ι κ h H hH) x) := by
  unfold rightClosedBindingNormalization WebPrefoam.closedBindingClass
  erw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  cases x <;> rfl

/-- The closed binding comparison has the simultaneous quotient map
as its normalization (BHPW l.478–487, 597–627, 728–774). -/
theorem closedBindingEquiv_normalized
    (x : ((webPrefoam F G ι κ h).closedWebComposite H hH).Binding) :
    (rightClosedBindingNormalization F G ι κ h H hH).symm
      (closedBindingEquiv F G ι κ h H hH x) =
    FacetGraph.Recutting.equiv _ _ _ _ _ _
      (leftClosedBindingNormalization F G ι κ h H hH x) :=
  (rightClosedBindingNormalization F G ι κ h H hH).symm_apply_apply _

/-- Recutting retains every original input binding curve
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closedBindingEquiv_input (a : F.AllBinding) :
    closedBindingEquiv F G ι κ h H hH
      ((webPrefoam F G ι κ h).closedBindingClass H hH
        (.inl (allBindingClass F G ι κ h (.inl a)))) =
    F.closedBindingClass (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH) (.inl a) := by
  apply (rightClosedBindingNormalization F G ι κ h H hH).symm.injective
  erw [closedBindingEquiv_normalized, leftClosedBindingNormalization_class,
    rightClosedBindingNormalization_symm_class]
  erw [Sum.map_inl, allBindingQuotient_class]
  rfl

/-- Include an original exterior or test binding in the complementary
prefoam (BHPW l.478–487, 597–627, 728–774). -/
def complementBindingClass (x : G.AllBinding ⊕ H.AllBinding) :
    (prefoam F G ι κ h H hH).AllBinding :=
  allBindingClass G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) x

/-- Complementary normalization retains the original binding class
(BHPW l.478–487, 597–627, 728–774). -/
theorem complementBindingNormalization_class (x : G.AllBinding ⊕ H.AllBinding) :
    complementBindingNormalization F G ι κ h H hH
      (complementBindingClass F G ι κ h H hH x) = FacetGraph.component _ _ x :=
  allBindingQuotient_class G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) x

/-- Recutting retains every original exterior binding curve
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closedBindingEquiv_exterior (a : G.AllBinding) :
    closedBindingEquiv F G ι κ h H hH
      ((webPrefoam F G ι κ h).closedBindingClass H hH
        (.inl (allBindingClass F G ι κ h (.inr a)))) =
    F.closedBindingClass (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH)
      (.inr (complementBindingClass F G ι κ h H hH (.inl a))) := by
  apply (rightClosedBindingNormalization F G ι κ h H hH).symm.injective
  erw [closedBindingEquiv_normalized, leftClosedBindingNormalization_class,
    rightClosedBindingNormalization_symm_class, Sum.map_inl, Sum.map_inr,
    allBindingQuotient_class, complementBindingNormalization_class]
  rfl

/-- Recutting retains every original closing-test binding curve
(BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closedBindingEquiv_test (a : H.AllBinding) :
    closedBindingEquiv F G ι κ h H hH
      ((webPrefoam F G ι κ h).closedBindingClass H hH (.inr a)) =
    F.closedBindingClass (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH)
      (.inr (complementBindingClass F G ι κ h H hH (.inr a))) := by
  apply (rightClosedBindingNormalization F G ι κ h H hH).symm.injective
  erw [closedBindingEquiv_normalized, leftClosedBindingNormalization_class,
    rightClosedBindingNormalization_symm_class, Sum.map_inr, Sum.map_inr,
    complementBindingNormalization_class]
  rfl

/-- Boundary transport retains the ordered binding facets of the actual
complementary sewing (BHPW l.478–487, 597–627, 728–774). -/
theorem allBindingFacet_transport (red : Bool) (s : FacetSide red)
    (x : (prefoam F G ι κ h H hH).AllBinding) :
    (prefoam F G ι κ h H hH).allBindingFacet red s x =
      (sewn F G ι κ h H hH).allBindingFacet red s x := by
  cases x <;> rfl

/-- Each original complementary binding retains its ordered facet
attachment after sewing and transport (BHPW l.478–487, 597–627, 728–774). -/
theorem complementBindingClass_attachment (red : Bool) (s : FacetSide red)
    (x : G.AllBinding ⊕ H.AllBinding) :
    (prefoam F G ι κ h H hH).allBindingFacet red s
      (complementBindingClass F G ι κ h H hH x) =
    Sum.elim (fun a => facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red (.inl (G.allBindingFacet red s a)))
      (fun a => facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red (.inr (H.allBindingFacet red s a))) x :=
  (allBindingFacet_transport F G ι κ h H hH red s _).trans
    (allBindingFacet_class G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) red s x)

/-- Both ordered blue sides and the red side meet corresponding actual
closed facets after recutting (BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closed_attachment (red : Bool) (s : FacetSide red)
    (b : ((webPrefoam F G ι κ h).closedWebComposite H hH).Binding) :
    closedFacetEquiv F G ι κ h H hH red
      (((webPrefoam (webPrefoam F G ι κ h) H.reverse
        (.refl (externalWeb ι κ)) (.refl (externalWeb ι κ).reverse)
        ((compatible_whole_iff _ _).mpr hH)).surface red).boundary (.inl (b, s))) =
    ((webPrefoam F (prefoam F G ι κ h H hH).reverse (.refl V) (.refl V.reverse)
      ((compatible_whole_iff _ _).mpr (blueCornersCompatible F G ι κ h H hH))).surface red).boundary
        (.inl (closedBindingEquiv F G ι κ h H hH b, s)) := by
  obtain ⟨a, rfl⟩ := (webPrefoam F G ι κ h).closedBindingClass_surjective H hH b
  rcases a with a | a
  · obtain ⟨a, rfl⟩ := allBindingClass_surjective F G ι κ h a
    cases a with
    | inl a =>
      erw [closedBindingEquiv_input, WebPrefoam.closedBindingClass_attachment,
        WebPrefoam.closedBindingClass_attachment]
      erw [Sum.elim_inl, Sum.elim_inl, allBindingFacet_class, Sum.elim_inl]
      exact closedFacetEquiv_input F G ι κ h H hH red _
    | inr a =>
      erw [closedBindingEquiv_exterior, WebPrefoam.closedBindingClass_attachment,
        WebPrefoam.closedBindingClass_attachment, Sum.elim_inl, Sum.elim_inr,
        allBindingFacet_class, Sum.elim_inr, complementBindingClass_attachment, Sum.elim_inl]
      exact closedFacetEquiv_exterior F G ι κ h H hH red _
  · erw [closedBindingEquiv_test, WebPrefoam.closedBindingClass_attachment,
      WebPrefoam.closedBindingClass_attachment, Sum.elim_inr, Sum.elim_inr,
      complementBindingClass_attachment, Sum.elim_inr]
    exact closedFacetEquiv_test F G ι κ h H hH red _

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
