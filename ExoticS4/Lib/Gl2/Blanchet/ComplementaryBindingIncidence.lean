module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.BindingAttachmentAssociativity

/-!
# Binding incidences of a complementary closing prefoam

Normalize the actual binding components of the complementary sewing to
the original exterior and closing-test bindings
(BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

/-- With empty external boundary, all actual binding components are
circular (BHPW l.597–627, 728–774). -/
def closedBindingNormalization {W : BicoloredWeb} (F G : WebPrefoam W)
    (h : F.BlueCornersCompatible G) :
    (F.closedWebComposite G h).Binding ≃
      FacetGraph.Component (F.selectedBinding (.refl W)) (G.selectedBinding (.refl W)) :=
  (Equiv.sumEmpty _ _).symm.trans
    (PartialComposition.allBindingQuotient F G.reverse (.refl W) (.refl W.reverse)
      ((PartialComposition.compatible_whole_iff F G).mpr h))

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- The actual complementary binding quotient retains every original
exterior and test binding (BHPW l.478–487, 597–627, 728–774). -/
def complementBindingNormalization : (prefoam F G ι κ h H hH).AllBinding ≃
    FacetGraph.Component (G.selectedBinding κ.complement)
      (H.selectedBinding (BicoloredWeb.inr _ _)) :=
  allBindingQuotient G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH)

/-- A selected original vertex survives on the complementary exterior
boundary (BHPW l.597–627, 728–774). -/
def selectedVertex (v : W.Vertex) : (ComplementaryWeb.selection κ).complementWeb.Vertex :=
  ⟨κ.vertex v, fun ⟨b, hb⟩ => b.property ⟨v, hb.symm⟩⟩

/-- The complementary boundary recovers the selected original vertex
(BHPW l.597–627, 728–774). -/
theorem vertex_selected (v : W.Vertex) :
    (iso F G ι κ h H hH).web.vertex (.inl (selectedVertex κ v)) = ι.vertex v :=
  congrArg ι.vertex (ComplementaryWeb.doubleComplement_mk κ.vertex v _)

/-- A retained original vertex survives on the complementary test
boundary (BHPW l.597–627, 728–774). -/
def retainedVertex (v : ι.complementWeb.Vertex) :
    (ComplementaryWeb.closingSelection ι κ).complementWeb.Vertex :=
  ⟨.inl v, fun ⟨_, hb⟩ => Sum.inr_ne_inl hb⟩

/-- The complementary boundary recovers the retained original vertex
(BHPW l.597–627, 728–774). -/
theorem vertex_retained (v : ι.complementWeb.Vertex) :
    (iso F G ι κ h H hH).web.vertex (.inr (retainedVertex ι κ v)) = v.val := rfl

/-- The binding at a selected input vertex is the original exterior
binding in the complementary quotient (BHPW l.478–487, 597–627, 728–774). -/
theorem binding_selected (v : W.Vertex) :
    complementBindingNormalization F G ι κ h H hH
      ((prefoam F G ι κ h H hH).selectedBinding ι v) =
    FacetGraph.component _ _ (.inl (G.selectedBinding κ v)) :=
  (congrArg (fun i => complementBindingNormalization F G ι κ h H hH (.inr i))
    ((congrArg (prefoam F G ι κ h H hH).intervals.intervalAt
      (vertex_selected F G ι κ h H hH v)).symm.trans
        ((iso F G ι κ h H hH).toIncidenceIso.intervalAt (.inl (selectedVertex κ v))))).trans
    (allBindingQuotient_vertex G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH)
      (.inl (selectedVertex κ v)))

/-- The binding at a retained input vertex is the original closing-test
binding in the complementary quotient (BHPW l.478–487, 597–627, 728–774). -/
theorem binding_retained (v : ι.complementWeb.Vertex) :
    complementBindingNormalization F G ι κ h H hH
      ((prefoam F G ι κ h H hH).selectedBinding ι.complement v) =
    FacetGraph.component _ _ (.inr (H.selectedBinding (BicoloredWeb.inl _ _) v)) :=
  (congrArg (fun i => complementBindingNormalization F G ι κ h H hH (.inr i))
    ((congrArg (prefoam F G ι κ h H hH).intervals.intervalAt
      (vertex_retained F G ι κ h H hH v)).symm.trans
        ((iso F G ι κ h H hH).toIncidenceIso.intervalAt (.inr (retainedVertex ι κ v))))).trans
    (allBindingQuotient_vertex G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH)
      (.inr (retainedVertex ι κ v)))

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
