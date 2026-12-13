module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryBindingIncidence
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRecutting
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# Closed bindings under complementary recutting

All original binding curves have the same connected components in both
closed decompositions, including circles closed in either intermediate
sewing (BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- Simultaneous binding identifications for the first closed
decomposition (BHPW l.478–487, 597–627, 728–774). -/
abbrev LeftBindings := FacetGraph.Recutting.Left
  (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
  (F.selectedBinding ι.complement) (H.selectedBinding (BicoloredWeb.inl _ _))
  (G.selectedBinding κ.complement) (H.selectedBinding (BicoloredWeb.inr _ _))

/-- Simultaneous binding identifications for the complementary closed
decomposition (BHPW l.478–487, 597–627, 728–774). -/
abbrev RightBindings := FacetGraph.Recutting.Right
  (F.selectedBinding ι) (G.selectedBinding (W := W.reverse) κ)
  (F.selectedBinding ι.complement) (H.selectedBinding (BicoloredWeb.inl _ _))
  (G.selectedBinding κ.complement) (H.selectedBinding (BicoloredWeb.inr _ _))

/-- Normalize all actual first-closure bindings to the simultaneous
quotient of original bindings (BHPW l.478–487, 597–627, 728–774). -/
def leftClosedBindingNormalization :
    ((webPrefoam F G ι κ h).closedWebComposite H hH).Binding ≃ LeftBindings F G ι κ H :=
  ((webPrefoam F G ι κ h).closedBindingNormalization H hH).trans
    (FacetGraph.relabel (allBindingQuotient F G ι κ h) (Equiv.refl _) (Equiv.refl _)
      (allBindingQuotient_vertex F G ι κ h) (fun v => by cases v <;> rfl))

/-- Normalize all actual complementary-closure bindings to the same
original pieces (BHPW l.478–487, 597–627, 728–774). -/
def rightClosedBindingNormalization : RightBindings F G ι κ H ≃
    (F.closedWebComposite (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH)).Binding :=
  (FacetGraph.relabel (Equiv.refl _) (complementBindingNormalization F G ι κ h H hH).symm
    (ComplementaryWeb.partition ι.vertex)
    (fun a => by cases a <;> rfl)
    (fun a => match a with
      | .inl v => (Equiv.symm_apply_eq _).mpr (binding_selected F G ι κ h H hH v).symm
      | .inr v => (Equiv.symm_apply_eq _).mpr (binding_retained F G ι κ h H hH v).symm)).trans
    (F.closedBindingNormalization (prefoam F G ι κ h H hH)
      (blueCornersCompatible F G ι κ h H hH)).symm

/-- The two actual closed prefoams have canonically equivalent binding
circles. No circle is duplicated or discarded when a binding closes in
one of the intermediate sewings (BHPW l.478–487, 597–627, 728–774). -/
def closedBindingEquiv :
    ((webPrefoam F G ι κ h).closedWebComposite H hH).Binding ≃
      (F.closedWebComposite (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH)).Binding :=
  (leftClosedBindingNormalization F G ι κ h H hH).trans
    ((FacetGraph.Recutting.equiv _ _ _ _ _ _).trans
      (rightClosedBindingNormalization F G ι κ h H hH))

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
