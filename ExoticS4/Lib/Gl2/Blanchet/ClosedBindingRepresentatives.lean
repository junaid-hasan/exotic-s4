module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryBindingIncidence

/-!
# Original binding representatives in a closed composite

Every binding of a closed composite contains an original circular or
interval binding, with its two blue sides and red side retained
(BHPW Figure 1, l.478–487, 597–627, 728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

open PartialComposition

variable {W : BicoloredWeb} (F G : WebPrefoam W) (h : F.BlueCornersCompatible G)

/-- Include an original binding curve in the actual closed composite
(BHPW l.478–487, 597–627, 728–774). -/
def closedBindingClass (x : F.AllBinding ⊕ G.AllBinding) :
    (F.closedWebComposite G h).Binding :=
  (F.closedBindingNormalization G h).symm (FacetGraph.component _ _ x)

/-- Each closed binding contains an original binding curve
(BHPW l.478–487, 597–627, 728–774). -/
theorem closedBindingClass_surjective : Function.Surjective (F.closedBindingClass G h) :=
  (F.closedBindingNormalization G h).symm.surjective.comp Quot.mk_surjective

/-- Removing the empty external boundary retains each original binding
representative (BHPW l.478–487, 597–627, 728–774). -/
theorem closedBindingClass_allBinding (x : F.AllBinding ⊕ G.AllBinding) :
    Sum.inl (F.closedBindingClass G h x) =
      allBindingClass F G.reverse (.refl W) (.refl W.reverse)
        ((compatible_whole_iff F G).mpr h) x :=
  (allBindingQuotient F G.reverse (.refl W) (.refl W.reverse)
    ((compatible_whole_iff F G).mpr h)).injective
      (((F.closedBindingNormalization G h).apply_symm_apply _).trans
        (allBindingQuotient_class F G.reverse (.refl W) (.refl W.reverse)
          ((compatible_whole_iff F G).mpr h) x).symm)

/-- The ordered facet at an original binding representative is unchanged
by whole-web closing (BHPW Figure 1, l.478–487, 597–627, 728–774). -/
theorem closedBindingClass_attachment (red : Bool) (s : FacetSide red)
    (x : F.AllBinding ⊕ G.AllBinding) :
    ((webPrefoam F G.reverse (.refl W) (.refl W.reverse)
      ((compatible_whole_iff F G).mpr h)).surface red).boundary
        (.inl (F.closedBindingClass G h x, s)) =
      Sum.elim (fun a => F.facetClass G red (.inl (F.allBindingFacet red s a)))
        (fun b => F.facetClass G red (.inr (G.allBindingFacet red s b))) x :=
  (congrArg
    ((webPrefoam F G.reverse (.refl W) (.refl W.reverse)
      ((compatible_whole_iff F G).mpr h)).allBindingFacet red s)
    (F.closedBindingClass_allBinding G h x)).trans
    (allBindingFacet_class F G.reverse (.refl W) (.refl W.reverse)
      ((compatible_whole_iff F G).mpr h) red s x)

end ExoticS4.Gl2.Blanchet.WebPrefoam
