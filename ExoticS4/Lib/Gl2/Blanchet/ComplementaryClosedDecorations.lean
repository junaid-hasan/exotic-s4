module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosedFacets
public import ExoticS4.Lib.Gl2.Blanchet.ClosedCompositionEuler

/-!
# Decorations in complementary closed decompositions

Retain the original blue dots on each actual closed facet while moving
the cut between the input and its complement
(BHPW l.458–464, 597–627, 728–774; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ComplementaryPrefoam

open PartialComposition

variable {W V U : BicoloredWeb} (F : WebPrefoam V) (G : WebPrefoam U)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
  (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam F G ι κ h).BlueCornersCompatible H)

/-- Corresponding facets of the two actual closed prefoams have the
same number of blue dots, with no restriction on the original
decorations (BHPW l.458–464, 597–627, 728–774). -/
theorem closed_dots (a : (webPrefoam F G ι κ h).GluedFacet H false) :
    ((webPrefoam F G ι κ h).closedWebComposite H hH).dots a =
      (F.closedWebComposite (prefoam F G ι κ h H hH)
        (blueCornersCompatible F G ι κ h H hH)).dots
          (closedFacetEquiv F G ι κ h H hH false a) :=
  FiberSum.reassociate
    (facetClass F G ι κ false) ((webPrefoam F G ι κ h).facetClass H false)
    (facetClass G.reverse H (ComplementaryWeb.selection κ)
      (ComplementaryWeb.closingSelection ι κ) false)
    (F.facetClass (prefoam F G ι κ h H hH) false)
    (closedFacetEquiv F G ι κ h H hH false)
    (closedFacetEquiv_input F G ι κ h H hH false)
    (closedFacetEquiv_exterior F G ι κ h H hH false)
    (closedFacetEquiv_test F G ι κ h H hH false)
    F.dots G.dots H.dots a

end ExoticS4.Gl2.Blanchet.ComplementaryPrefoam
