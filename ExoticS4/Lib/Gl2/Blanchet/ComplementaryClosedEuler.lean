module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedDecorations
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryEulerSums

/-!
# Componentwise Euler characteristic under complementary closure

Each original surface and every sewn regular interval contributes to
the same actual closed facet (BHPW (2.18), l.597–613, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam

open PartialComposition

/-- The actual cut surface of a whole-web closure before removing its
empty external boundary (BHPW l.597–627, 728–774). -/
def closedCutSurface {W : BicoloredWeb} (F G : WebPrefoam W)
    (h : F.BlueCornersCompatible G) (red : Bool) :=
  (webPrefoam F G.reverse (.refl W) (.refl W.reverse)
    ((compatible_whole_iff F G).mpr h)).surface red

/-- Whole-web closing has the componentwise Euler sum over the actual
original facets, subtracting each regular interval once
(BHPW (2.18), l.597–613, 728–774). -/
theorem closedCutSurface_euler {W : BicoloredWeb} (F G : WebPrefoam W)
    (h : F.BlueCornersCompatible G) (red : Bool) (K : F.GluedFacet G red) :
    (F.closedCutSurface G h red).toNilPreFoam.eulerChar K =
      FiberSum.value (F.facetClass G red)
        (Sum.elim (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar) K -
      FiberSum.value (fun e : {e : W.Edge // W.redEdge e = red} =>
        F.facetClass G red (.inl (F.regularFacet red (.inl e)))) (fun _ => (1 : ℤ)) K := by
  have he := webPrefoam_euler_fiberSum F G.reverse (.refl W) (.refl W.reverse)
    ((compatible_whole_iff F G).mpr h) red K
  erw [funext (reverse_surface_eulerChar G red)] at he
  convert he using 1 <;> rfl

end WebPrefoam

namespace ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- Transport to the input boundary retains the actual complementary
cut-surface Euler characteristic (BHPW l.597–627, 728–774). -/
theorem prefoam_euler (red : Bool) (a : ((sewn F G ι κ h H hH).surface red).Component) :
    ((prefoam F G ι κ h H hH).surface red).toNilPreFoam.eulerChar a =
      ((sewn F G ι κ h H hH).surface red).toNilPreFoam.eulerChar a :=
  ((sewn F G ι κ h H hH).surface red).reindexBoundary_eulerChar
    (WebPrefoam.Transport.boundary (sewn F G ι κ h H hH) (ComplementaryWeb.iso ι κ)
      (ComplementaryWeb.red_edge ι κ) (ComplementaryWeb.red_circle ι κ) red).symm a

/-- The complementary cut-surface Euler function is the sum of original
exterior and test contributions with the retained-exterior interval
correction (BHPW (2.18), l.597–613, 728–774). -/
theorem prefoam_euler_fiberSum_fun (red : Bool) :
    ((prefoam F G ι κ h H hH).surface red).toNilPreFoam.eulerChar =
    fun a => FiberSum.value
      (facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red)
      (Sum.elim (G.surface red).toNilPreFoam.eulerChar (H.surface red).toNilPreFoam.eulerChar) a -
    FiberSum.value (fun e : {e : κ.complementWeb.Edge // κ.complementWeb.redEdge e = red} =>
      facetClass G.reverse H (ComplementaryWeb.selection κ)
        (ComplementaryWeb.closingSelection ι κ) red
        (.inl (G.selectedFacet κ.complement red (.inl e)))) (fun _ => (1 : ℤ)) a := by
  funext a
  have he := webPrefoam_euler_fiberSum G.reverse H (ComplementaryWeb.selection κ)
    (ComplementaryWeb.closingSelection ι κ) (compatible F G ι κ h H hH) red a
  erw [funext (WebPrefoam.reverse_surface_eulerChar G red)] at he
  convert (prefoam_euler F G ι κ h H hH red a).trans he using 1; rfl

/-- The remaining regular intervals are precisely the unselected
intervals of the two original boundaries (BHPW l.597–627, 728–774). -/
def externalEdgePartition (red : Bool) :
    {e : ι.complementWeb.Edge // ι.complementWeb.redEdge e = red} ⊕
      {e : κ.complementWeb.Edge // κ.complementWeb.redEdge e = red} ≃
    {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red} :=
  (Equiv.subtypeSum (p := fun e => (externalWeb ι κ).redEdge e = red)).symm

/-- The closing interval correction separates into the two retained
original boundaries, on their actual facets
(BHPW (2.18), l.597–613, 728–774). -/
theorem external_intervalSum (red : Bool) (a : (webPrefoam F G ι κ h).GluedFacet H red) :
    FiberSum.value
      (fun e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red} =>
        (webPrefoam F G ι κ h).facetClass H red
          (.inl ((webPrefoam F G ι κ h).regularFacet red (.inl e)))) (fun _ => (1 : ℤ)) a =
    FiberSum.value
      (fun e : {e : ι.complementWeb.Edge // ι.complementWeb.redEdge e = red} =>
        (webPrefoam F G ι κ h).facetClass H red
          (.inl (facetClass F G ι κ red (.inl (F.selectedFacet ι.complement red (.inl e))))))
      (fun _ => (1 : ℤ)) a +
    FiberSum.value
      (fun e : {e : κ.complementWeb.Edge // κ.complementWeb.redEdge e = red} =>
        (webPrefoam F G ι κ h).facetClass H red
          (.inl (facetClass F G ι κ red (.inr (G.selectedFacet κ.complement red (.inl e))))))
      (fun _ => (1 : ℤ)) a := by
  have he := FiberSum.reindex (externalEdgePartition ι κ red)
    (fun e : {e : (externalWeb ι κ).Edge // (externalWeb ι κ).redEdge e = red} =>
      (webPrefoam F G ι κ h).facetClass H red
        (.inl ((webPrefoam F G ι κ h).regularFacet red (.inl e)))) (fun _ => (1 : ℤ)) a
  dsimp only [Function.comp_def] at he
  erw [FiberSum.sum_const] at he
  have hl (e : {e : ι.complementWeb.Edge // ι.complementWeb.redEdge e = red}) :
      (webPrefoam F G ι κ h).regularFacet red
        (.inl (externalEdgePartition ι κ red (.inl e))) =
      facetClass F G ι κ red (.inl (F.selectedFacet ι.complement red (.inl e))) :=
    webPrefoam_regularFacet_left F G ι κ h red (.inl e)
  have hr (e : {e : κ.complementWeb.Edge // κ.complementWeb.redEdge e = red}) :
      (webPrefoam F G ι κ h).regularFacet red
        (.inl (externalEdgePartition ι κ red (.inr e))) =
      facetClass F G ι κ red (.inr (G.selectedFacet κ.complement red (.inl e))) :=
    webPrefoam_regularFacet_right F G ι κ h red (.inl e)
  simp only [Function.comp_def, hl, hr] at he
  exact he

/-- The full input-boundary interval correction separates into selected
and retained original intervals (BHPW (2.18), l.597–613, 728–774). -/
theorem input_intervalSum (red : Bool)
    (a : F.GluedFacet (prefoam F G ι κ h H hH) red) :
    FiberSum.value (fun e : {e : V.Edge // V.redEdge e = red} =>
      F.facetClass (prefoam F G ι κ h H hH) red (.inl (F.regularFacet red (.inl e))))
      (fun _ => (1 : ℤ)) a =
    FiberSum.value (fun e : {e : W.Edge // W.redEdge e = red} =>
      F.facetClass (prefoam F G ι κ h H hH) red (.inl (F.selectedFacet ι red (.inl e))))
      (fun _ => (1 : ℤ)) a +
    FiberSum.value (fun e : {e : ι.complementWeb.Edge // ι.complementWeb.redEdge e = red} =>
      F.facetClass (prefoam F G ι κ h H hH) red
        (.inl (F.selectedFacet ι.complement red (.inl e)))) (fun _ => (1 : ℤ)) a := by
  classical
  let : Fintype {b : {e : V.Edge // e ∉ Set.range ι.edge} // V.redEdge b.val = red} :=
    Fintype.ofFinite _
  have he := FiberSum.reindex
    (BicoloredWeb.coloredPartition ι.edge W.redEdge V.redEdge ι.red_edge red)
    (fun e : {e : V.Edge // V.redEdge e = red} =>
      F.facetClass (prefoam F G ι κ h H hH) red (.inl (F.regularFacet red (.inl e))))
    (fun _ => (1 : ℤ)) a
  dsimp only [Function.comp_def] at he
  erw [FiberSum.sum_const] at he
  convert he using 1; rfl

/-- Corresponding actual closed facets have equal Euler characteristic;
every original genus and every sewn interval is retained
(BHPW (2.18), l.597–613, 728–774). -/
theorem closed_euler (red : Bool) (a : (webPrefoam F G ι κ h).GluedFacet H red) :
    ((webPrefoam F G ι κ h).closedCutSurface H hH red).toNilPreFoam.eulerChar a =
      (F.closedCutSurface (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH) red).toNilPreFoam.eulerChar
          (closedFacetEquiv F G ι κ h H hH red a) := by
  erw [WebPrefoam.closedCutSurface_euler, WebPrefoam.closedCutSurface_euler,
    external_intervalSum, input_intervalSum]
  erw [webPrefoam_euler_fiberSum_fun F G ι κ h red,
    prefoam_euler_fiberSum_fun F G ι κ h H hH red]
  exact FiberSum.recut_euler
    (facetClass F G ι κ red) ((webPrefoam F G ι κ h).facetClass H red)
    (facetClass G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) red)
    (F.facetClass (prefoam F G ι κ h H hH) red)
    (closedFacetEquiv F G ι κ h H hH red)
    (closedFacetEquiv_input F G ι κ h H hH red)
    (closedFacetEquiv_exterior F G ι κ h H hH red)
    (closedFacetEquiv_test F G ι κ h H hH red)
    (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar
    (H.surface red).toNilPreFoam.eulerChar
    (fun e => F.selectedFacet ι red (.inl e))
    (fun e => F.selectedFacet ι.complement red (.inl e))
    (fun e => G.selectedFacet κ.complement red (.inl e)) a

end ComplementaryPrefoam

end ExoticS4.Gl2.Blanchet
