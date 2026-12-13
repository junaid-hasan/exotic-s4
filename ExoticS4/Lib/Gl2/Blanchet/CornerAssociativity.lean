module

public import ExoticS4.Lib.Gl2.Blanchet.BindingCurveAssociativity
public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv

/-!
# Corner permutations in successive closed-web composition

The canonical external vertex and edge equivalences retain the ordered
blue sides at every corner (BHPW Figure 1, l.478–487, 601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W Z V U T : BicoloredWeb.{0}}
  (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
  (ι : W.Embedding V) (κ : W.reverse.Embedding U)
  (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
  (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ)

/-- Ordered blue edges at the external vertices are preserved under
reassociation (BHPW Figure 1, l.478–487, 601–603). -/
theorem blueEdgeAt_assoc
    (v : (externalWeb (rightInduced ι κ σ hd) μ).Vertex) (s : Fin 2) :
    ((rightAssociated F G H ι κ σ μ hd hFG hGH).blueEdgeAt
        (externalVertexAssoc ι κ σ μ hd v) s).val =
      externalEdgeAssoc ι κ σ μ hd
        ((leftAssociated F G H ι κ σ μ hd hFG hGH).blueEdgeAt v s).val := by
  rcases v with (⟨v | v, hv⟩ | v)
  · change ((rightAssociated F G H ι κ σ μ hd hFG hGH).blueEdgeAt (.inl v) s).val = _
    erw [webPrefoam_blueEdgeAt_left, webPrefoam_blueEdgeAt_left]
    simp only [webPrefoam_blueEdgeAt_left F G ι κ hFG v s]
    rfl
  · let v' : {v : U.Vertex // v ∉ Set.range σ.vertex} :=
      ⟨v.val, fun ⟨a, ha⟩ => hv ⟨a, congrArg Sum.inr (Subtype.ext ha)⟩⟩
    erw [webPrefoam_blueEdgeAt_right F (webPrefoam G H σ μ hGH) ι
      (leftInduced κ σ μ hd) (leftInduced_compatible F G H ι κ σ μ hd hFG hGH) _ s,
      webPrefoam_blueEdgeAt_left (webPrefoam F G ι κ hFG) H
        (rightInduced ι κ σ hd) μ (rightInduced_compatible F G H ι κ σ μ hd hFG hGH) _ s]
    change (Sum.inr ⟨((webPrefoam G H σ μ hGH).blueEdgeAt (.inl v') s).val, _⟩ :
      (externalWeb ι (leftInduced κ σ μ hd)).Edge) = _
    simp only [webPrefoam_blueEdgeAt_left G H σ μ hGH v' s,
      webPrefoam_blueEdgeAt_right F G ι κ hFG v s]
    rfl
  · erw [webPrefoam_blueEdgeAt_right F (webPrefoam G H σ μ hGH) ι
      (leftInduced κ σ μ hd) (leftInduced_compatible F G H ι κ σ μ hd hFG hGH) _ s,
      webPrefoam_blueEdgeAt_right (webPrefoam F G ι κ hFG) H
        (rightInduced ι κ σ hd) μ (rightInduced_compatible F G H ι κ σ μ hd hFG hGH) _ s]
    change (Sum.inr ⟨((webPrefoam G H σ μ hGH).blueEdgeAt (.inr v) s).val, _⟩ :
      (externalWeb ι (leftInduced κ σ μ hd)).Edge) = _
    simp only [webPrefoam_blueEdgeAt_right G H σ μ hGH v s]
    rfl

/-- Reassociation restricts to regular edges of either color
(BHPW l.601–603). -/
def coloredEdgeAssoc (red : Bool) :
    {e : (externalWeb (rightInduced ι κ σ hd) μ).Edge //
      (externalWeb (rightInduced ι κ σ hd) μ).redEdge e = red} ≃
    {e : (externalWeb ι (leftInduced κ σ μ hd)).Edge //
      (externalWeb ι (leftInduced κ σ μ hd)).redEdge e = red} :=
  Equiv.subtypeEquiv (externalEdgeAssoc ι κ σ μ hd)
    (fun e => by rw [← externalWebAssoc_redEdge ι κ σ μ hd e]; rfl)

/-- The distinguished red edge at each external vertex is retained
(BHPW l.393–403, 601–603). -/
theorem redEdgeAt_assoc (v : (externalWeb (rightInduced ι κ σ hd) μ).Vertex) :
    ((externalWeb ι (leftInduced κ σ μ hd)).redEdgeAt
        (externalVertexAssoc ι κ σ μ hd v)).val =
      externalEdgeAssoc ι κ σ μ hd
        ((externalWeb (rightInduced ι κ σ hd) μ).redEdgeAt v).val := by
  rcases v with (⟨v | v, hv⟩ | v) <;> rfl

/-- The terminal corner of each ordered binding side is retained
(BHPW Figure 1, l.478–487, 601–603). -/
theorem edgeAfter_assoc (red : Bool)
    (i : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval) (s : FacetSide red) :
    ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeAfter
        (intervalAssoc F G H ι κ σ μ hd hFG hGH i, s) =
      coloredEdgeAssoc ι κ σ μ hd red
        (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeAfter (i, s)) := by
  cases red with
  | false =>
    have h := blueEdgeAt_assoc F G H ι κ σ μ hd hFG hGH
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, true)) s
    rw [← intervalAssoc_endpoint] at h
    apply Subtype.ext
    change _ = externalEdgeAssoc ι κ σ μ hd _
    simpa only [WebPrefoam.blueEdgeAt_endpoint, ite_true] using h
  | true =>
    cases s
    rw [FacetCorners.red_edgeAfter, FacetCorners.red_edgeAfter, intervalAssoc_endpoint]
    apply Subtype.ext
    exact redEdgeAt_assoc ι κ σ μ hd
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, false))

/-- The initial corner of each ordered binding side is retained
(BHPW Figure 1, l.478–487, 601–603). -/
theorem edgeBefore_assoc (red : Bool)
    (i : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Interval) (s : FacetSide red) :
    ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeBefore
        (intervalAssoc F G H ι κ σ μ hd hFG hGH i, s) =
      coloredEdgeAssoc ι κ σ μ hd red
        (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeBefore (i, s)) := by
  cases red with
  | false =>
    have h := blueEdgeAt_assoc F G H ι κ σ μ hd hFG hGH
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, false)) s
    rw [← intervalAssoc_endpoint] at h
    apply Subtype.ext
    change _ = externalEdgeAssoc ι κ σ μ hd _
    simpa only [WebPrefoam.blueEdgeAt_endpoint, Bool.false_eq_true, ite_false] using h
  | true =>
    cases s
    rw [FacetCorners.red_edgeBefore, FacetCorners.red_edgeBefore, intervalAssoc_endpoint]
    apply Subtype.ext
    exact redEdgeAt_assoc ι κ σ μ hd
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.endpoint (i, true))

/-- The binding-side and regular-edge segments of the two actual output
cut boundaries correspond (BHPW l.478–487, 601–603). -/
def segmentAssoc (red : Bool) :
    (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Segment red ≃
      (rightAssociated F G H ι κ σ μ hd hFG hGH).intervals.Segment red :=
  Equiv.sumCongr (Equiv.prodCongr (intervalAssoc F G H ι κ σ μ hd hFG hGH) (Equiv.refl _))
    (coloredEdgeAssoc ι κ σ μ hd red)

/-- The actual oriented cut-boundary successors commute with the
canonical segment equivalence (BHPW l.478–487, 601–603). -/
theorem segmentAssoc_next (red : Bool)
    (a : (leftAssociated F G H ι κ σ μ hd hFG hGH).intervals.Segment red) :
    segmentAssoc F G H ι κ σ μ hd hFG hGH red
        (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).next a) =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).next
        (segmentAssoc F G H ι κ σ μ hd hFG hGH red a) := by
  cases a with
  | inl s =>
    rw [FacetCorners.next_edgeAfter]
    change Sum.inr (coloredEdgeAssoc ι κ σ μ hd red _) =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).next
        (.inl (intervalAssoc F G H ι κ σ μ hd hFG hGH s.1, s.2))
    rw [FacetCorners.next_edgeAfter]
    exact congrArg Sum.inr (edgeAfter_assoc F G H ι κ σ μ hd hFG hGH red s.1 s.2).symm
  | inr e =>
    obtain ⟨s, rfl⟩ :=
      ((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeBeforeEquiv.surjective e
    change segmentAssoc F G H ι κ σ μ hd hFG hGH red
      (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).next
        (.inr (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeBefore s))) =
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).next
        (.inr (coloredEdgeAssoc ι κ σ μ hd red
          (((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).edgeBefore s)))
    rw [FacetCorners.next_edgeBefore, ← edgeBefore_assoc, FacetCorners.next_edgeBefore]
    rfl

/-- The actual corner boundary circles correspond, preserving their
oriented segment incidences (BHPW l.478–487, 601–603). -/
def cornerCycleAssoc (red : Bool) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).Circle ≃
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).Circle :=
  BoundaryCycles.congr _ _ (segmentAssoc F G H ι κ σ μ hd hFG hGH red)
    (segmentAssoc_next F G H ι κ σ μ hd hFG hGH red)

/-- Reassociation restricts to vertex-free regular circles of either
color (BHPW l.601–603). -/
def coloredCircleAssoc (red : Bool) :
    (externalWeb (rightInduced ι κ σ hd) μ).CircleOf red ≃
      (externalWeb ι (leftInduced κ σ μ hd)).CircleOf red :=
  Equiv.subtypeEquiv (externalCircleAssoc ι κ σ μ hd)
    (fun c => by rw [← externalWebAssoc_redCircle ι κ σ μ hd c]; rfl)

/-- The entire actual cut boundaries correspond, with circular binding
sides, regular circles and corner cycles kept distinct
(BHPW l.478–487, 601–603). -/
def cutBoundaryAssoc (red : Bool) :
    ((leftAssociated F G H ι κ σ μ hd hFG hGH).corners red).Boundary
        (leftAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle ≃
      ((rightAssociated F G H ι κ σ μ hd hFG hGH).corners red).Boundary
        (rightAssociated F G H ι κ σ μ hd hFG hGH).BindingCircle :=
  Equiv.sumCongr
    (Equiv.prodCongr (bindingCircleAssoc F G H ι κ σ μ hd hFG hGH) (Equiv.refl _))
    (Equiv.sumCongr (coloredCircleAssoc ι κ σ μ hd red)
      (cornerCycleAssoc F G H ι κ σ μ hd hFG hGH red))

end ExoticS4.Gl2.Blanchet.PartialComposition
