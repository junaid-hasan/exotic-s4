module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleElementaryFacets

/-!
# Ordered bindings in arbitrary elementary saddle closures

The sewn facets alone do not determine the evaluation. Identify the actual
new circular bindings, retaining their ordered blue sides, before applying
the closed evaluation comparison (BHPW (2.10), l.514–523, 728–747, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- The two local matchings close to two bindings when equal and one
binding otherwise (BHPW (2.10), l.514–523). -/
abbrev BindingIndex (s t : Bool) := Fin (if s = t then 2 else 1)

/-- Index the interval containing a binding by its initial row
(BHPW l.478–487, 514–523). -/
def bindingLabel (s t : Bool) : Bool ⊕ Bool → BindingIndex s t :=
  Sum.elim (fun i => ⟨if s = t then (if i then 1 else 0) else 0, by split_ifs <;> decide⟩)
    (fun i => ⟨if s = t then (if i then 1 else 0) else 0, by split_ifs <;> decide⟩)

/-- Labels agree at every common endpoint (BHPW l.478–487, 514–523). -/
theorem bindingLabel_vertex (s t : Bool) (v : web.Vertex) :
    bindingLabel s t (.inl ((intervals s).intervalAt v)) =
      bindingLabel s t (.inr ((intervals t).intervalAt v)) := by
  decide +revert

private def BindingStep (s t : Bool) (x y : Bool ⊕ Bool) : Prop :=
  x = y ∨ (∃ v : web.Vertex, x = .inl ((intervals s).intervalAt v) ∧
    y = .inr ((intervals t).intervalAt v)) ∨
    (∃ v : web.Vertex, y = .inl ((intervals s).intervalAt v) ∧
      x = .inr ((intervals t).intervalAt v))

private instance (s t : Bool) (x y : Bool ⊕ Bool) : Decidable (BindingStep s t x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem bindingRepresentative_path (s t : Bool) (x : Bool ⊕ Bool) :
    ∃ u v, BindingStep s t (.inl (decide ((bindingLabel s t x).val = 1))) u ∧
      BindingStep s t u v ∧ BindingStep s t v x := by decide +revert

private theorem bindingStep_component {s t : Bool} {x y : Bool ⊕ Bool}
    (h : BindingStep s t x y) :
    FacetGraph.component (intervals s).intervalAt (intervals t).intervalAt x =
      FacetGraph.component (intervals s).intervalAt (intervals t).intervalAt y := by
  rcases h with rfl | ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
  · rfl
  · exact FacetGraph.component_circle _ _ v
  · exact (FacetGraph.component_circle _ _ v).symm

/-- Actual connected bindings of the canonical matchings, with no
assumed circle count (BHPW l.458–487, 514–523). -/
def bindingComponentEquiv (s t : Bool) :
    FacetGraph.Component (intervals s).intervalAt (intervals t).intervalAt ≃ BindingIndex s t where
  toFun := Quot.lift (bindingLabel s t) (by
    rintro _ _ ⟨v, rfl, rfl⟩; exact bindingLabel_vertex s t v)
  invFun k := FacetGraph.component _ _ (.inl (decide (k.val = 1)))
  left_inv := by
    intro k
    induction k using Quot.ind with
    | mk x =>
      obtain ⟨u, v, h₁, h₂, h₃⟩ := bindingRepresentative_path s t x
      exact (bindingStep_component h₁).trans
        ((bindingStep_component h₂).trans (bindingStep_component h₃))
  right_inv := by decide +revert

/-- The interval normalization agrees with the actual interval at
every vertex, including terminal endpoints (BHPW l.478–487, 514–523). -/
theorem closing_intervalAt (G : WebPrefoam web) (v : web.Vertex) :
    (closingIntervalEquiv G.intervals).symm (G.intervals.intervalAt v) =
      (intervals (closingSaddle G)).intervalAt v := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (intervals (closingSaddle G)).endpoint.surjective v
  have he : G.intervals.endpoint (closingIntervalEquiv G.intervals i, b) =
      (intervals (closingSaddle G)).endpoint (i, b) := closingIntervalEquiv_endpoint _ i b
  conv_lhs => rw [← he]
  exact (congrArg (closingIntervalEquiv G.intervals).symm
    (G.intervals.intervalAt_endpoint (closingIntervalEquiv G.intervals i) b)).trans
      (((closingIntervalEquiv G.intervals).symm_apply_apply i).trans
        ((intervals (closingSaddle G)).intervalAt_endpoint i b).symm)

/-- Whole-boundary closing leaves no external endpoint on any continued
binding (BHPW l.458–487, 597–627). -/
theorem wholeBinding_closed (F G : WebPrefoam web)
    (k : PartialComposition.ContinuedBinding F G.reverse (.refl web) (.refl web.reverse)) :
    PartialComposition.externalEndpointCount F G.reverse (.refl web) (.refl web.reverse) k = 0 := by
  let : IsEmpty (PartialComposition.ExternalVertex (.refl web) (.refl web.reverse)) :=
    ⟨Sum.elim (fun v => v.property ⟨v.val, rfl⟩) (fun v => v.property ⟨v.val, rfl⟩)⟩
  unfold PartialComposition.externalEndpointCount
  exact Nat.card_of_isEmpty

/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleModelBindingIsEmpty (s c : Bool) : IsEmpty (foam s c).BindingCircle :=
  inferInstanceAs (IsEmpty Empty)
/-- Use the actual finite boundary indices (BHPW l.458–487, 728–747). -/
local instance saddleModelExternalBindingIsEmpty (G : WebPrefoam web) (b : (WebCutBoundary.ofPrefoam
  G).external.BlueIndex) :
    IsEmpty (externalElementary G b).BindingCircle := inferInstanceAs (IsEmpty Empty)

/-- The actual circular bindings of an arbitrary elementary closure,
with their interval normalization retained (BHPW l.514–523, 728–747). -/
def elementaryBindingEquiv (s c : Bool) (G : WebPrefoam web)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex)
    (hc : (foam s c).BlueCornersCompatible (externalElementary G b)) :
    ((foam s c).closedWebComposite (externalElementary G b) hc).Binding ≃
      BindingIndex s (closingSaddle G) :=
  (Equiv.emptySum _ _).trans ((Equiv.emptySum _ _).trans
    ((Equiv.subtypeUnivEquiv (wholeBinding_closed (foam s c) (externalElementary G b))).trans
      ((FacetGraph.relabel (Equiv.refl Bool) (closingIntervalEquiv G.intervals).symm
        (Equiv.refl web.Vertex) (fun _ => rfl) (closing_intervalAt G)).trans
          (bindingComponentEquiv s (closingSaddle G)))))

/-- Attachment of each ordered side to the corresponding finite sewn
facet. Both sides of a binding retain their order
(BHPW Figure 1, l.478–487, (2.10), l.514–523). -/
def modelAttachment (s t c red : Bool) (k : BindingIndex s t) (j : FacetSide red) :
    SewnIndex s t red :=
  sewnLabel s t red (.inl (sideDisk s c red (decide (k.val = 1), j)))

/-- A closed prefoam with exactly the computed facets, genera, dots
and ordered binding attachments of an elementary saddle closure
(BHPW l.514–523, 728–747). -/
def closureModel (s t c : Bool) (d : Fin 3 → Fin 2) : ClosedPrefoam where
  Binding := BindingIndex s t
  blue :=
    { Component := SewnIndex s t false
      genus := fun _ => 0
      boundary := fun z => modelAttachment s t c false z.1 z.2 }
  red :=
    { Component := SewnIndex s t true
      genus := fun _ => 0
      boundary := fun k => modelAttachment s t c true k () }
  dots := sewnDotCount s t d

/-- Every elementary closure inherits the local ordered compatibility,
for either saddle matching (BHPW l.478–487, 514–523, 728–747). -/
theorem elementary_compatible (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) :
    (foam s c).BlueCornersCompatible (externalElementary G b) :=
  fun v j => (foam_blueCornersCompatible s false c v j).trans (h v j)

/-- The actual closed blue binding sides attach to the finite facets
specified by their retained ordered sides (BHPW l.478–487, 514–523, 728–747). -/
theorem elementary_closed_blue_attachment (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex)
    (k : BindingIndex s (closingSaddle G)) (j : Fin 2) :
    elementarySewnFacetEquiv s c G h b false
      (((foam s c).closedWebComposite (externalElementary G b)
        (elementary_compatible s c G h b)).blue.boundary
          ((elementaryBindingEquiv s c G b (elementary_compatible s c G h b)).symm k, j)) =
      modelAttachment s (closingSaddle G) c false k j := by
  let k' : PartialComposition.ClosedContinuedBinding (foam s c) (externalElementary G b).reverse
      (.refl web) (.refl web.reverse) :=
    ⟨PartialComposition.bindingClass (foam s c) (externalElementary G b).reverse
      (.refl web) (.refl web.reverse) (.inl (decide (k.val = 1))), wholeBinding_closed _ _ _⟩
  change elementarySewnFacetEquiv s c G h b false
    (((PartialComposition.webPrefoam (foam s c) (externalElementary G b).reverse (.refl web) (.refl
      web.reverse)
      ((PartialComposition.compatible_whole_iff _ _).mpr (elementary_compatible s c G h b))).surface
        false).boundary (.inl (.inr (.inr k'), j))) = _
  rw [PartialComposition.webPrefoam_boundary_closed]
  change elementarySewnFacetEquiv s c G h b false
    (PartialComposition.facetClass (foam s c) (externalElementary G b).reverse (.refl web) (.refl
      web.reverse)
      false (.inl ((foam s c).segmentFacet false (.inl (decide (k.val = 1), j))))) = _
  rw [elementarySewnFacetEquiv_class]
  rfl

/-- The actual red binding circle attaches to its computed finite red
facet (BHPW l.478–487, 514–523, 728–747). -/
theorem elementary_closed_red_attachment (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex)
    (k : BindingIndex s (closingSaddle G)) :
    elementarySewnFacetEquiv s c G h b true
      (((foam s c).closedWebComposite (externalElementary G b)
        (elementary_compatible s c G h b)).red.boundary
          ((elementaryBindingEquiv s c G b (elementary_compatible s c G h b)).symm k)) =
      modelAttachment s (closingSaddle G) c true k () := by
  let k' : PartialComposition.ClosedContinuedBinding (foam s c) (externalElementary G b).reverse
      (.refl web) (.refl web.reverse) :=
    ⟨PartialComposition.bindingClass (foam s c) (externalElementary G b).reverse
      (.refl web) (.refl web.reverse) (.inl (decide (k.val = 1))), wholeBinding_closed _ _ _⟩
  change elementarySewnFacetEquiv s c G h b true
    (((PartialComposition.webPrefoam (foam s c) (externalElementary G b).reverse (.refl web) (.refl
      web.reverse)
      ((PartialComposition.compatible_whole_iff _ _).mpr (elementary_compatible s c G h b))).surface
        true).boundary (.inl (.inr (.inr k'), ()))) = _
  rw [PartialComposition.webPrefoam_boundary_closed]
  change elementarySewnFacetEquiv s c G h b true
    (PartialComposition.facetClass (foam s c) (externalElementary G b).reverse (.refl web) (.refl
      web.reverse)
      true (.inl ((foam s c).segmentFacet true (.inl (decide (k.val = 1), ()))))) = _
  rw [elementarySewnFacetEquiv_class]
  rfl

/-- The evaluation of every actual elementary saddle closure is the
finite model with its independently transported decorations. This
uses the proved facets, attachments, genera and dot sums, without a
saddle equation as input (BHPW l.514–523, 728–747, 774). -/
theorem elementary_closed_eval_model (R : Type*) [CommRing R] (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) :
    ((foam s c).closedWebComposite (externalElementary G b)
      (elementary_compatible s c G h b)).eval R =
      (closureModel s (closingSaddle G) c (closingDecoration c G h b)).eval R := by
  refine ClosedPrefoam.eval_congr R
    (elementaryBindingEquiv s c G b (elementary_compatible s c G h b))
    (elementarySewnFacetEquiv s c G h b false)
    (elementarySewnFacetEquiv s c G h b true) ?_ ?_ ?_ ?_ ?_
  · intro k j
    change elementarySewnFacetEquiv s c G h b false
      (((foam s c).closedWebComposite (externalElementary G b)
        (elementary_compatible s c G h b)).blue.boundary (k, j)) =
      modelAttachment s (closingSaddle G) c false
        (elementaryBindingEquiv s c G b (elementary_compatible s c G h b) k) j
    simpa only [Equiv.symm_apply_apply] using
      elementary_closed_blue_attachment s c G h b
        (elementaryBindingEquiv s c G b (elementary_compatible s c G h b) k) j
  · intro k
    change elementarySewnFacetEquiv s c G h b true
      (((foam s c).closedWebComposite (externalElementary G b)
        (elementary_compatible s c G h b)).red.boundary k) =
      modelAttachment s (closingSaddle G) c true
        (elementaryBindingEquiv s c G b (elementary_compatible s c G h b) k) ()
    simpa only [Equiv.symm_apply_apply] using
      elementary_closed_red_attachment s c G h b
        (elementaryBindingEquiv s c G b (elementary_compatible s c G h b) k)
  · exact elementarySewnGenus_zero s c G h b false
  · exact elementarySewnGenus_zero s c G h b true
  · exact elementarySewnDots_eq s c G h b

/-- There are finitely many elementary closing basis assignments
(BHPW l.728–747). -/
local instance saddleModelBlueIndexFintype (G : WebPrefoam web) :
    Fintype (WebCutBoundary.ofPrefoam G).external.BlueIndex :=
  WebCutBoundary.instFintypeBlueIndex _

/-- Every arbitrary closing prefoam evaluates as a finite sum of the
explicit closed models. Its original genera, dots and internal binding
signs remain in the independently computed coefficients. The only
remaining local saddle comparison is the finite model evaluation
identity (BHPW (2.10), l.514–523, 728–747, 774). -/
theorem foam_eval_sum_model (R : Type*) [CommRing R] (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) :
    ((foam s c).closedWebComposite G
      (fun v j => (foam_blueCornersCompatible s false c v j).trans (h v j))).eval R =
      ∑ b : (WebCutBoundary.ofPrefoam G).external.BlueIndex,
        WebPrefoam.boundaryState R G b *
          (closureModel s (closingSaddle G) c (closingDecoration c G h b)).eval R := by
  refine (foam_eval_sum_elementary R s c G
    (fun v j => (foam_blueCornersCompatible s false c v j).trans (h v j))).trans ?_
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact congrArg (WebPrefoam.boundaryState R G b * ·)
    (elementary_closed_eval_model R s c G h b)

end ExoticS4.Gl2.Blanchet.SignedSaddle
