module

public import ExoticS4.Lib.Gl2.Blanchet.BindingAttachmentAssociativity

/-!
# Cut-boundary attachments under closed-web reassociation

The boundary circle equivalence retains the connected facet attached to
each ordered binding side and regular component (BHPW l.478–487, 601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}

/-- Each external regular component comes from one original regular
component (BHPW l.601–603). -/
def originalRegular (ι : W.Embedding V) (κ : W.reverse.Embedding U) (red : Bool) :
    (externalWeb ι κ).Regular red → V.Regular red ⊕ U.Regular red
  | .inl ⟨.inl e, h⟩ => .inl (.inl ⟨e.val, h⟩)
  | .inl ⟨.inr e, h⟩ => .inr (.inl ⟨e.val, h⟩)
  | .inr ⟨.inl c, h⟩ => .inl (.inr ⟨c.val, h⟩)
  | .inr ⟨.inr c, h⟩ => .inr (.inr ⟨c.val, h⟩)

/-- All retained regular components keep their original actual facet
attachments (BHPW l.478–487, 601–603). -/
theorem webPrefoam_regularFacet (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (red : Bool) (e : (externalWeb ι κ).Regular red) :
    (webPrefoam F G ι κ h).regularFacet red e =
      facetClass F G ι κ red
        (Sum.map (F.regularFacet red) (G.regularFacet red) (originalRegular ι κ red e)) := by
  rcases e with ⟨e | e, hc⟩ | ⟨c | c, hc⟩
  · exact webPrefoam_regularFacet_left F G ι κ h red (.inl ⟨e, hc⟩)
  · exact webPrefoam_regularFacet_right F G ι κ h red (.inl ⟨e, hc⟩)
  · exact webPrefoam_regularFacet_left F G ι κ h red (.inr ⟨c, hc⟩)
  · exact webPrefoam_regularFacet_right F G ι κ h red (.inr ⟨c, hc⟩)

variable (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- Reassociation preserves intervals and circles of each regular color
(BHPW l.601–603). -/
def regularAssoc (red : Bool) :
    (externalWeb (rightInduced ι κ σ hd) μ).Regular red ≃
      (externalWeb ι (leftInduced κ σ μ hd)).Regular red :=
  Equiv.sumCongr (coloredEdgeAssoc ι κ σ μ hd red) (coloredCircleAssoc ι κ σ μ hd red)

/-- Every external regular component retains its actual connected facet
under reassociation (BHPW l.478–487, 601–603). -/
theorem regularFacet_assoc (red : Bool)
    (e : (externalWeb (rightInduced ι κ σ hd) μ).Regular red) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).regularFacet red e) =
      (rightAssociated F G H ι κ σ μ hd hFG hGH).regularFacet red
        (regularAssoc ι κ σ μ hd red e) := by
  rcases e with ⟨(⟨e | e, he⟩ | e), hc⟩ | ⟨(⟨c | c, he⟩ | c), hc⟩
  all_goals simp only [leftAssociated, rightAssociated, webPrefoam_regularFacet]
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inl (F.regularFacet red (.inl ⟨e.val, hc⟩)))
    simp only [originalRegular, Sum.map_inl]
    erw [webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inl]
    exact facetAssoc_left F G H ι κ σ μ hd hFG hGH red _
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inr ((webPrefoam G H σ μ hGH).regularFacet red (.inl ⟨.inl ⟨e.val, _⟩, hc⟩)))
    simp only [originalRegular, Sum.map_inl]
    erw [webPrefoam_regularFacet, webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inl, Sum.map_inr]
    exact facetAssoc_middle F G H ι κ σ μ hd hFG hGH red _
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inr ((webPrefoam G H σ μ hGH).regularFacet red (.inl ⟨.inr e, hc⟩)))
    simp only [originalRegular, Sum.map_inr]
    erw [webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inr]
    exact facetAssoc_right F G H ι κ σ μ hd hFG hGH red _
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inl (F.regularFacet red (.inr ⟨c.val, hc⟩)))
    simp only [originalRegular, Sum.map_inl]
    erw [webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inl]
    exact facetAssoc_left F G H ι κ σ μ hd hFG hGH red _
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inr ((webPrefoam G H σ μ hGH).regularFacet red (.inr ⟨.inl ⟨c.val, _⟩, hc⟩)))
    simp only [originalRegular, Sum.map_inl]
    erw [webPrefoam_regularFacet, webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inl, Sum.map_inr]
    exact facetAssoc_middle F G H ι κ σ μ hd hFG hGH red _
  · change _ = facetClass F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) red
      (.inr ((webPrefoam G H σ μ hGH).regularFacet red (.inr ⟨.inr c, hc⟩)))
    simp only [originalRegular, Sum.map_inr]
    erw [webPrefoam_regularFacet]
    simp only [originalRegular, Sum.map_inr]
    exact facetAssoc_right F G H ι κ σ μ hd hFG hGH red _

/-- The entire cut-boundary equivalence preserves actual facet
attachments, including circular bindings and corner cycles
(BHPW Figure 1, l.478–487, 601–603). -/
theorem cutBoundaryAssoc_attachment (red : Bool)
    (b : ((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).Boundary
      (leftAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle) :
    facetAssoc F G H ι κ σ μ hd hFG hGH red
        (((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).boundary b) =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).surface red).boundary
        (cutBoundaryAssoc F G H ι κ σ μ hd hFG hGH red b) := by
  rcases b with ⟨c, s⟩ | (c | c)
  · have h := allBindingFacet_assoc F G H ι κ σ μ hd hFG hGH red s (.inl c)
    erw [allBindingAssoc_circle] at h
    exact h
  · exact regularFacet_assoc F G H ι κ σ μ hd hFG hGH red (.inr c)
  · induction c using Quotient.inductionOn with
    | h a =>
      cases a with
      | inl s =>
        have h := allBindingFacet_assoc F G H ι κ σ μ hd hFG hGH red s.2 (.inr s.1)
        erw [allBindingAssoc_interval] at h
        exact h
      | inr e => exact regularFacet_assoc F G H ι κ σ μ hd hFG hGH red (.inl e)

/-- Corresponding facets have equally many actual cut-boundary circles
(BHPW l.478–487, 601–603, 728–740). -/
theorem boundaryCount_assoc (red : Bool)
    (K : ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).Component) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).surface red).boundaryCount K =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).surface red).boundaryCount
        (facetAssoc F G H ι κ σ μ hd hFG hGH red K) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (cutBoundaryAssoc F G H ι κ σ μ hd hFG hGH red) ?_
  intro b
  rw [← cutBoundaryAssoc_attachment]
  exact (facetAssoc F G H ι κ σ μ hd hFG hGH red).injective.eq_iff.symm

end ExoticS4.Gl2.Blanchet.PartialComposition
