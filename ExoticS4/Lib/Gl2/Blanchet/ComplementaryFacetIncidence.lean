module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.InducedClosedFacets

/-!
# Regular facet attachments for complementary closure

Reflection and boundary transport retain the actual cut facets incident
to regular intervals and circles (BHPW l.458–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

/-- Reflection retains each regular facet attachment
(BHPW (2.20), l.621–627). -/
@[simp] theorem reverse_regularFacet {W : BicoloredWeb} (F : WebPrefoam W)
    (red : Bool) (a : W.Regular red) :
    F.reverse.regularFacet red a = F.regularFacet red a := by
  cases a <;> rfl

/-- An isomorphism retains the regular facet attachment under its
oriented boundary identification (BHPW l.458–487, 728–774). -/
theorem Iso.regularFacet {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
    (e : F.Iso G) (red : Bool) (a : W.Regular red) :
    e.facet red (F.regularFacet red a) = G.regularFacet red
      ((Equiv.sumCongr (e.toIncidenceIso.edge red) (e.toIncidenceIso.circle red)) a) := by
  cases a with
  | inl a => exact e.attachment red (.inr (.inr ⟦Sum.inr a⟧))
  | inr a => exact e.attachment red (.inr (.inl a))

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- The selected original regular components survive on the reflected
exterior boundary (BHPW l.597–627, 728–774). -/
def selectedRegular (red : Bool) : W.Regular red →
    (ComplementaryWeb.selection κ).complementWeb.Regular red :=
  Sum.elim
    (fun a => .inl ⟨⟨κ.edge a.val, fun ⟨b, hb⟩ =>
      b.property ⟨a.val, hb.symm⟩⟩, (κ.red_edge _).trans a.property⟩)
    (fun a => .inr ⟨⟨κ.circle a.val, fun ⟨b, hb⟩ =>
      b.property ⟨a.val, hb.symm⟩⟩, (κ.red_circle _).trans a.property⟩)

/-- The complementary boundary identification recovers the selected
original regular label (BHPW l.597–627, 728–774). -/
theorem regular_selected (red : Bool) (a : W.Regular red) :
    (Equiv.sumCongr ((iso F G ι κ h H hH).toIncidenceIso.edge red)
      ((iso F G ι κ h H hH).toIncidenceIso.circle red))
      ((BicoloredWeb.inl _ _).regular red (selectedRegular κ red a)) =
        ι.regular red a := by
  cases a with
  | inl a => exact congrArg Sum.inl (Subtype.ext
      (congrArg ι.edge (ComplementaryWeb.doubleComplement_mk κ.edge a.val _)))
  | inr a => exact congrArg Sum.inr (Subtype.ext
      (congrArg ι.circle (ComplementaryWeb.doubleComplement_mk κ.circle a.val _)))

/-- The retained selected component has its original exterior facet
(BHPW l.597–627, 728–774). -/
theorem selectedRegular_facet (red : Bool) (a : W.Regular red) :
    G.reverse.selectedFacet (ComplementaryWeb.selection κ).complementInclusion red
      (selectedRegular κ red a) = G.selectedFacet κ red a := by
  cases a <;> rfl

/-- A selected original regular component meets its original exterior
facet in the complementary prefoam (BHPW l.597–627, 728–774). -/
theorem regularFacet_selected (red : Bool) (a : W.Regular red) :
    (prefoam F G ι κ h H hH).selectedFacet ι red a =
      facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red
        (.inl (G.selectedFacet κ red a)) := by
  change (prefoam F G ι κ h H hH).regularFacet red (ι.regular red a) = _
  simpa only [regular_selected, selectedRegular_facet] using
      ((iso F G ι κ h H hH).regularFacet red
        ((BicoloredWeb.inl _ _).regular red (selectedRegular κ red a))).symm.trans
          (webPrefoam_regularFacet_left G.reverse H (ComplementaryWeb.selection κ)
            (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) red
            (selectedRegular κ red a))

/-- Unselected input components survive on the closing-test boundary
(BHPW l.597–627, 728–774). -/
def retainedRegular (red : Bool) : ι.complementWeb.Regular red →
    (ComplementaryWeb.closingSelection ι κ).complementWeb.Regular red :=
  Sum.elim
    (fun a => .inl ⟨⟨.inl a.val, fun ⟨_, hb⟩ => Sum.inr_ne_inl hb⟩, a.property⟩)
    (fun a => .inr ⟨⟨.inl a.val, fun ⟨_, hb⟩ => Sum.inr_ne_inl hb⟩, a.property⟩)

/-- The complementary boundary identification recovers the unselected
original regular label (BHPW l.597–627, 728–774). -/
theorem regular_retained (red : Bool) (a : ι.complementWeb.Regular red) :
    (Equiv.sumCongr ((iso F G ι κ h H hH).toIncidenceIso.edge red)
      ((iso F G ι κ h H hH).toIncidenceIso.circle red))
      ((BicoloredWeb.inr _ _).regular red (retainedRegular ι κ red a)) =
        ι.complement.regular red a := by
  cases a <;> rfl

/-- The retained component meets its original closing-test facet
(BHPW l.597–627, 728–774). -/
theorem retainedRegular_facet (red : Bool) (a : ι.complementWeb.Regular red) :
    H.selectedFacet (ComplementaryWeb.closingSelection ι κ).complementInclusion red
      (retainedRegular ι κ red a) = H.selectedFacet (BicoloredWeb.inl _ _) red a := by
  cases a <;> rfl

/-- An unselected original regular component meets its closing-test
facet in the complementary prefoam (BHPW l.597–627, 728–774). -/
theorem regularFacet_retained (red : Bool) (a : ι.complementWeb.Regular red) :
    (prefoam F G ι κ h H hH).selectedFacet ι.complement red a =
      facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red
        (.inr (H.selectedFacet (BicoloredWeb.inl _ _) red a)) := by
  change (prefoam F G ι κ h H hH).regularFacet red (ι.complement.regular red a) = _
  simpa only [regular_retained, retainedRegular_facet] using
    ((iso F G ι κ h H hH).regularFacet red
      ((BicoloredWeb.inr _ _).regular red (retainedRegular ι κ red a))).symm.trans
        (webPrefoam_regularFacet_right G.reverse H (ComplementaryWeb.selection κ)
          (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) red
          (retainedRegular ι κ red a))

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
