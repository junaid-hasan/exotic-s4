module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedBoundaryAttachments
public import ExoticS4.Lib.Gl2.Blanchet.FacetSumAssociativity

/-!
# Euler characteristic and genus under closed-web reassociation

The componentwise Euler corrections count each original sewing interval
once in either order (BHPW (2.18), l.597–613).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace FiberSum

open Classical in
/-- Fiber sums preserve subtraction of integer decorations
(BHPW (2.18), l.597–613). -/
theorem sub {A B : Type} [Fintype A] (p : A → B) (f g : A → ℤ) (b : B) :
    value p (fun a => f a - g a) b = value p f b - value p g b := by
  simp only [value, Finset.sum_sub_distrib]

open Classical in
/-- Fiber sums preserve addition of integer decorations
(BHPW (2.18), l.597–613). -/
theorem add {A B : Type} [Fintype A] (p : A → B) (f g : A → ℤ) (b : B) :
    value p (fun a => f a + g a) b = value p f b + value p g b := by
  simp only [value, Finset.sum_add_distrib]

/-- The two Euler formulas count both sets of original sewing intervals
on their actual connected facets (BHPW (2.18), l.597–613). -/
theorem reassociate_euler {A B C E D Q S L R : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype D] [Fintype Q] [Fintype S]
    (p : A ⊕ B → Q) (q : Q ⊕ C → L) (r : B ⊕ C → S) (s : A ⊕ S → R)
    (e : L ≃ R)
    (ha : ∀ a, e (q (.inl (p (.inl a)))) = s (.inl a))
    (hb : ∀ b, e (q (.inl (p (.inr b)))) = s (.inr (r (.inl b))))
    (hc : ∀ c, e (q (.inr c)) = s (.inr (r (.inr c))))
    (f : A → ℤ) (g : B → ℤ) (h : C → ℤ) (c : E → A) (d : D → B) (l : L) :
    value q (Sum.elim (fun k => value p (Sum.elim f g) k -
        value (fun x => p (.inl (c x))) (fun _ => 1) k) h) l -
      value (fun x => q (.inl (p (.inr (d x))))) (fun _ => 1) l =
    value s (Sum.elim f (fun k => value r (Sum.elim g h) k -
        value (fun x => r (.inl (d x))) (fun _ => 1) k)) (e l) -
      value (fun x => s (.inl (c x))) (fun _ => 1) (e l) := by
  simp_rw [sum, sub, add, comp]
  rw [equiv _ f e l, equiv _ g e l, equiv _ h e l,
    equiv _ (fun _ : E => (1 : ℤ)) e l, equiv _ (fun _ : D => (1 : ℤ)) e l]
  simp only [Function.comp_def, ha, hb, hc]
  omega

end FiberSum

namespace PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}

/-- Original cut-boundary segments are finite (BHPW l.478–487). -/
local instance eulerOriginalSegmentFintype {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    Fintype (P.intervals.Segment red) := Fintype.ofFinite _
/-- Unselected original boundary circles are finite (BHPW l.478–487). -/
local instance eulerUnsewnCircleFintype {A B : BicoloredWeb} (P : WebPrefoam A)
    (ι : B.Embedding A) (red : Bool) :
    Fintype (P.UnsewnCircle ι red) := Fintype.ofFinite _

/-- Each selected interval contributes one to the componentwise Euler
correction (BHPW (2.18), l.597–613). -/
theorem intervalCount_eq_fiberSum (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (red : Bool)
    (K : Facet F G ι κ red) :
    (PartialSewing.intervalCount (F.partialEdge ι red) (G.partialEdge κ red)
        (F.partialCutSurface ι red) (G.partialCutSurface κ red) K : ℤ) =
      FiberSum.value
        (fun e : {e : W.Edge // W.redEdge e = red} =>
          facetClass F G ι κ red (.inl (F.selectedFacet ι red (.inl e))))
        (fun _ => (1 : ℤ)) K := by
  classical
  simp only [PartialSewing.intervalCount, FiberSum.value, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  erw [Nat.card_eq_fintype_card]
  rfl

/-- The actual composite satisfies the original-facet Euler formula,
with the correction on exactly its selected interval facets
(BHPW (2.18), l.597–613). -/
theorem webPrefoam_euler_fiberSum (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (K : Facet F G ι κ red) :
    ((webPrefoam F G ι κ h).surface red).toNilPreFoam.eulerChar K =
      FiberSum.value (facetClass F G ι κ red)
        (Sum.elim (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar) K -
      FiberSum.value
        (fun e : {e : W.Edge // W.redEdge e = red} =>
          facetClass F G ι κ red (.inl (F.selectedFacet ι red (.inl e))))
        (fun _ => (1 : ℤ)) K := by
  rw [webPrefoam_eulerChar, eulerChar, PartialSewing.eulerChar, intervalCount_eq_fiberSum]
  have hF := funext ((F.surface red).reindexBoundary_eulerChar (F.partialBoundaryEquiv ι red))
  have hG := funext ((G.surface red).reindexBoundary_eulerChar (G.partialBoundaryEquiv κ red))
  change (PartialSewing.facetSum _ _ _ _
    ((F.surface red).reindexBoundary (F.partialBoundaryEquiv ι red)).toNilPreFoam.eulerChar
    ((G.surface red).reindexBoundary (G.partialBoundaryEquiv κ red)).toNilPreFoam.eulerChar K) - _ =
      _
  rw [hF, hG]
  rfl

/-- The componentwise Euler formula as an equality of decorations
(BHPW (2.18), l.597–613). -/
theorem webPrefoam_euler_fiberSum_fun (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ) (red : Bool) :
    ((webPrefoam F G ι κ h).surface red).toNilPreFoam.eulerChar =
      fun K => FiberSum.value (facetClass F G ι κ red)
        (Sum.elim (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar) K -
      FiberSum.value
        (fun e : {e : W.Edge // W.redEdge e = red} =>
          facetClass F G ι κ red (.inl (F.selectedFacet ι red (.inl e))))
        (fun _ => (1 : ℤ)) K :=
  funext (webPrefoam_euler_fiberSum F G ι κ h red)

variable (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- The actual corresponding facets have equal Euler characteristic
under either order of sewing, with both interval corrections included
(BHPW (2.18), l.597–613). -/
theorem eulerChar_assoc (red : Bool)
    (K : ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).Component) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).toNilPreFoam.eulerChar K =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).surface red).toNilPreFoam.eulerChar
        (facetAssoc F G H ι κ σ μ hd hFG hGH red K) := by
  unfold leftAssociated rightAssociated
  erw [webPrefoam_euler_fiberSum_fun (webPrefoam F G ι κ hFG) H
    (rightInduced ι κ σ hd) μ (rightInduced_compatible F G H ι κ σ μ hd hFG hGH),
    webPrefoam_euler_fiberSum_fun F (webPrefoam G H σ μ hGH)
      ι (leftInduced κ σ μ hd) (leftInduced_compatible F G H ι κ σ μ hd hFG hGH)]
  erw [webPrefoam_euler_fiberSum_fun F G ι κ hFG,
    webPrefoam_euler_fiberSum_fun G H σ μ hGH]
  simp only [rightInduced_selectedFacet F G ι κ σ hd hFG red]
  exact FiberSum.reassociate_euler
    (facetClass F G ι κ red)
    (facetClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ red)
    (facetClass G H σ μ red)
    (facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red)
    (facetAssoc F G H ι κ σ μ hd hFG hGH red)
    (facetAssoc_left F G H ι κ σ μ hd hFG hGH red)
    (facetAssoc_middle F G H ι κ σ μ hd hFG hGH red)
    (facetAssoc_right F G H ι κ σ μ hd hFG hGH red)
    (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar
    (H.surface red).toNilPreFoam.eulerChar
    (fun e : {e : W.Edge // W.redEdge e = red} => F.selectedFacet ι red (.inl e))
    (fun e : {e : Z.Edge // Z.redEdge e = red} => G.selectedFacet σ red (.inl e)) K

/-- Corresponding connected facets have the same nonnegative genus;
no genus bound or genus-zero hypothesis is assumed
(BHPW l.478–487, 601–603, 728–740). -/
theorem genus_assoc (red : Bool)
    (K : ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).Component) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).genus K =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).surface red).genus
        (facetAssoc F G H ι κ σ μ hd hFG hGH red K) := by
  have hχ := eulerChar_assoc F G H ι κ σ μ hd hFG hGH red K
  have hb := boundaryCount_assoc F G H ι κ σ μ hd hFG hGH red K
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar] at hχ
  omega

end PartialComposition

end ExoticS4.Gl2.Blanchet
