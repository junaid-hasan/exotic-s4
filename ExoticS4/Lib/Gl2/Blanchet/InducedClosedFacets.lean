module

public import ExoticS4.Lib.Gl2.Blanchet.ClosedCompositionBoundary
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphAssociativity

/-!
# Facets of induced closed-web sewings

The retained original regular edges and circles have their actual glued
facet attachments in each intermediate prefoam (BHPW l.601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb.Embedding

/-- Include regular components of either color (BHPW l.601–603). -/
def regular {W V : BicoloredWeb.{0}} (ι : W.Embedding V) (red : Bool) :
    W.Regular red ↪ V.Regular red :=
  (ι.edgeOf red).sumMap (ι.circleOf red)

end BicoloredWeb.Embedding

namespace WebPrefoam

/-- The actual cut facet incident to a selected regular interval or circle
(BHPW l.601–603). -/
def selectedFacet {W V : BicoloredWeb.{0}} (F : WebPrefoam V) (ι : W.Embedding V) (red : Bool) :
    W.Regular red → (F.surface red).Component :=
  F.regularFacet red ∘ ι.regular red

end WebPrefoam

namespace PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}

/-- Original segments are finite (BHPW l.458–487). -/
local instance {A : BicoloredWeb} (P : WebPrefoam A) (red : Bool) :
    Fintype (P.intervals.Segment red) := Fintype.ofFinite _
/-- Retained circles are finite (BHPW l.458–487). -/
local instance {A B : BicoloredWeb} (P : WebPrefoam A) (ι : B.Embedding A) (red : Bool) :
    Fintype (P.UnsewnCircle ι red) := Fintype.ofFinite _

/-- An unsewn first-input regular component keeps its actual facet
attachment in the intermediate prefoam (BHPW l.601–603). -/
theorem webPrefoam_regularFacet_left (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (e : ι.complementWeb.Regular red) :
    (webPrefoam F G ι κ h).selectedFacet (BicoloredWeb.inl _ _) red e =
      facetClass F G ι κ red (.inl (F.selectedFacet ι.complementInclusion red e)) := by
  cases e with
  | inl e =>
    change ((webPrefoam F G ι κ h).surface red).boundary
      (.inr (.inr ⟦Sum.inr ((BicoloredWeb.inl ι.complementWeb κ.complementWeb).edgeOf red e)⟧)) = _
    erw [webPrefoam_boundary_edge]
    rfl
  | inr c =>
    change ((webPrefoam F G ι κ h).surface red).boundary
      (.inr (.inl ((BicoloredWeb.inl ι.complementWeb κ.complementWeb).circleOf red c))) = _
    erw [webPrefoam_boundary_circle]
    rfl

/-- An unsewn second-input regular component keeps its actual facet
attachment in the intermediate prefoam (BHPW l.601–603). -/
theorem webPrefoam_regularFacet_right (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (e : κ.complementWeb.Regular red) :
    (webPrefoam F G ι κ h).selectedFacet (BicoloredWeb.inr _ _) red e =
      facetClass F G ι κ red (.inr (G.selectedFacet κ.complementInclusion red e)) := by
  cases e with
  | inl e =>
    change ((webPrefoam F G ι κ h).surface red).boundary
      (.inr (.inr ⟦Sum.inr ((BicoloredWeb.inr ι.complementWeb κ.complementWeb).edgeOf red e)⟧)) = _
    erw [webPrefoam_boundary_edge]
    rfl
  | inr c =>
    change ((webPrefoam F G ι κ h).surface red).boundary
      (.inr (.inl ((BicoloredWeb.inr ι.complementWeb κ.complementWeb).circleOf red c))) = _
    erw [webPrefoam_boundary_circle]
    rfl

/-- The first cut-surface incidence is the original selected regular
facet map (BHPW l.601–603). -/
theorem leftFacet_eq_selected (P : WebPrefoam V) (ι : W.Embedding V) (red : Bool) :
    PartialSewing.leftFacet (P.partialEdge ι red) (P.partialCutSurface ι red) =
      P.selectedFacet ι red := by
  funext e
  cases e <;> rfl

/-- The second cut-surface incidence is the original selected regular
facet map (BHPW l.601–603). -/
theorem rightFacet_eq_selected (P : WebPrefoam V) (ι : W.Embedding V) (red : Bool) :
    PartialSewing.rightFacet (P.partialEdge ι red) (P.partialCutSurface ι red) =
      P.selectedFacet ι red := by
  funext e
  cases e <;> rfl

/-- The selected second interface attaches to its original middle-input
facets after the first sewing (BHPW l.601–603). -/
theorem rightInduced_selectedFacet (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (σ : Z.Embedding U)
    (hd : κ.Disjoint σ) (h : Compatible F G ι κ) (red : Bool) (e : Z.Regular red) :
    (webPrefoam F G ι κ h).selectedFacet (rightInduced ι κ σ hd) red e =
      facetClass F G ι κ red (.inr (G.selectedFacet σ red e)) := by
  cases e with
  | inl e =>
    exact webPrefoam_regularFacet_right F G ι κ h red
      ((σ.intoComplement κ hd.symm).regular red (.inl e))
  | inr c =>
    exact webPrefoam_regularFacet_right F G ι κ h red
      ((σ.intoComplement κ hd.symm).regular red (.inr c))

/-- The selected first interface attaches to its original middle-input
facets after the other sewing (BHPW l.601–603). -/
theorem leftInduced_selectedFacet (G : WebPrefoam U) (H : WebPrefoam T)
    (κ : W.reverse.Embedding U) (σ : Z.Embedding U) (μ : Z.reverse.Embedding T)
    (hd : κ.Disjoint σ) (h : Compatible G H σ μ) (red : Bool) (e : W.Regular red) :
    (webPrefoam G H σ μ h).selectedFacet (leftInduced κ σ μ hd) red e =
      facetClass G H σ μ red (.inl (G.selectedFacet κ red e)) := by
  cases e with
  | inl e =>
    exact webPrefoam_regularFacet_left G H σ μ h red
      ((κ.intoComplement σ hd).regular red (.inl e))
  | inr c =>
    exact webPrefoam_regularFacet_left G H σ μ h red
      ((κ.intoComplement σ hd).regular red (.inr c))

/-- Pointwise first-side incidence, without changing the facet quotient
index types (BHPW l.601–603). -/
theorem leftFacet_apply_selected (P : WebPrefoam V) (ι : W.Embedding V) (red : Bool)
    (e : W.Regular red) :
    PartialSewing.leftFacet (P.partialEdge ι red) (P.partialCutSurface ι red) e =
      P.selectedFacet ι red e := congrFun (leftFacet_eq_selected P ι red) e

/-- Pointwise second-side incidence, retaining the facet quotient index
(BHPW l.601–603). -/
theorem rightFacet_apply_selected (P : WebPrefoam V) (ι : W.Embedding V) (red : Bool)
    (e : W.Regular red) :
    PartialSewing.rightFacet (P.partialEdge ι red) (P.partialCutSurface ι red) e =
      P.selectedFacet ι red e := congrFun (rightFacet_eq_selected P ι red) e

/-- Identify the actual left iterated facet quotient with the successive
quotient of the original facets (BHPW l.601–603). -/
def leftFacetNormalization (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (red : Bool) :
    Facet (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ red ≃
      FacetGraph.LeftAssociated
        (PartialSewing.leftFacet (F.partialEdge ι red) (F.partialCutSurface ι red))
        (PartialSewing.rightFacet (G.partialEdge κ red) (G.partialCutSurface κ red))
        (PartialSewing.leftFacet (G.partialEdge σ red) (G.partialCutSurface σ red))
        (PartialSewing.rightFacet (H.partialEdge μ red) (H.partialCutSurface μ red)) := by
  refine Quot.congrRight ?_
  intro x y
  simp only [FacetGraph.Identification, leftFacet_apply_selected,
    rightFacet_apply_selected, rightInduced_selectedFacet, facetClass, PartialSewing.component]
  rfl

/-- Identify the actual right iterated facet quotient with the other
successive quotient of original facets (BHPW l.601–603). -/
def rightFacetNormalization (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hGH : Compatible G H σ μ) (red : Bool) :
    Facet F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red ≃
      FacetGraph.RightAssociated
        (PartialSewing.leftFacet (F.partialEdge ι red) (F.partialCutSurface ι red))
        (PartialSewing.rightFacet (G.partialEdge κ red) (G.partialCutSurface κ red))
        (PartialSewing.leftFacet (G.partialEdge σ red) (G.partialCutSurface σ red))
        (PartialSewing.rightFacet (H.partialEdge μ red) (H.partialCutSurface μ red)) := by
  refine Quot.congrRight ?_
  intro x y
  simp only [FacetGraph.Identification, leftFacet_apply_selected,
    rightFacet_apply_selected, leftInduced_selectedFacet, facetClass, PartialSewing.component]
  rfl

/-- The connected cut facets of the two actual iterated output prefoams
are canonically equivalent, with all original facets retained
(BHPW l.601–603). -/
def facetAssoc (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) (red : Bool) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).Component ≃
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).surface red).Component :=
  (leftFacetNormalization F G H ι κ σ μ hd hFG red).trans
    ((FacetGraph.assoc _ _ _ _).trans
      (rightFacetNormalization F G H ι κ σ μ hd hGH red).symm)

variable (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- The facet associator preserves every original first-input facet
(BHPW l.601–603). -/
@[simp] theorem facetAssoc_left (red : Bool) (a : (F.surface red).Component) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
      (facetClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ red
        (.inl (facetClass F G ι κ red (.inl a)))) =
      facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red (.inl a) := rfl

/-- The facet associator preserves every original middle-input facet
(BHPW l.601–603). -/
@[simp] theorem facetAssoc_middle (red : Bool) (b : (G.surface red).Component) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
      (facetClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ red
        (.inl (facetClass F G ι κ red (.inr b)))) =
      facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
        (.inr (facetClass G H σ μ red (.inl b))) := rfl

/-- The facet associator preserves every original last-input facet
(BHPW l.601–603). -/
@[simp] theorem facetAssoc_right (red : Bool) (c : (H.surface red).Component) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
      (facetClass (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ red (.inr c)) =
      facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
        (.inr (facetClass G H σ μ red (.inr c))) := rfl

end PartialComposition

end ExoticS4.Gl2.Blanchet
