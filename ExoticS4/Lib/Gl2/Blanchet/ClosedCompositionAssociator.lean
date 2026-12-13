module

public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamIso
public import ExoticS4.Lib.Gl2.Blanchet.ClosedCompositionEuler

/-!
# Associativity of partial composition along closed common webs

For arbitrary distinct prefoams and two disjoint closed common webs in
the middle boundary, stacking in either order gives isomorphic oriented
prefoams (BHPW l.601–603). External boundaries and binding intervals may
be nonempty; input genera and dots are unrestricted. The common webs
here are closed: open marked common webs require a further construction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

/-- The canonical associator of the two actual partially composed
prefoams. The induced sewings and their ordered compatibility are
constructed from the original data. All boundary flags, ordered binding
sides, facet attachments, genera and dots are retained
(BHPW Figure 1, l.458–487, 601–603, 728–740; F l.1213–1219). -/
def closedAssociator {W Z V U T : BicoloredWeb.{0}}
    (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) :
    WebPrefoam.Iso (leftAssociated F G H ι κ σ μ hd hFG hGH)
      (rightAssociated F G H ι κ σ μ hd hFG hGH) where
  web := externalWebAssoc ι κ σ μ hd
  red_edge := externalWebAssoc_redEdge ι κ σ μ hd
  red_circle := externalWebAssoc_redCircle ι κ σ μ hd
  interval := intervalAssoc F G H ι κ σ μ hd hFG hGH
  endpoint := intervalAssoc_endpoint F G H ι κ σ μ hd hFG hGH
  bindingCircle := bindingCircleAssoc F G H ι κ σ μ hd hFG hGH
  next := segmentAssoc_next F G H ι κ σ μ hd hFG hGH
  facet := facetAssoc F G H ι κ σ μ hd hFG hGH
  attachment := cutBoundaryAssoc_attachment F G H ι κ σ μ hd hFG hGH
  genus := genus_assoc F G H ι κ σ μ hd hFG hGH
  dots := leftAssociated_dots_eq F G H ι κ σ μ hd hFG hGH

end ExoticS4.Gl2.Blanchet.PartialComposition
