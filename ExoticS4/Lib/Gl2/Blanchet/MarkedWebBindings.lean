module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebIncidence
public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewingSuppression

/-!
# Continued bindings for common webs with boundary points

The common open-web vertices determine the actual binding continuation.
Regular boundary points never identify binding endpoints. The generalized
closed-web proof supplies the interval/circle classification and the full
oriented endpoint bijection. Ordered side attachments are taken in the
actual sewn cut surfaces (BHPW Figure 1, l.458–487, (2.18)–(2.20),
l.597–627; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace MarkedSewing

variable {W V : BicoloredWeb.{0}} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked pieces (BHPW (2.19), l.616–620). -/
local instance : Fintype
    (WebPrefoam.MarkedBoundary.Segment F red D.circleLeft D.marksLeft) := Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW (2.19), l.616–620). -/
local instance : Fintype
    (WebPrefoam.MarkedBoundary.Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

/-- Sewing a selected regular interval identifies its two actual attached
cut facets, including intervals that end at regular boundary points
(BHPW (2.18)–(2.19), l.597–620). -/
theorem facetClass_interval (e : D.Interval) :
    D.facetClass (.inl (D.leftSurface.boundary (.inr (.inr ⟦D.leftPiece e⟧)))) =
      D.facetClass (.inr (D.rightSurface.boundary (.inr (.inr ⟦D.rightPiece e⟧)))) :=
  FacetGraph.component_circle
    (PartialSewing.leftFacet D.leftPiece D.leftSurface)
    (PartialSewing.rightFacet D.rightPiece D.rightSurface) (.inl e)

/-- The same sewn facet can be identified from the original web ends of
the selected interval. No whole rounded edge is assumed to be sewn
(BHPW Figure 1, l.458–487, (2.18)–(2.19), l.597–620). -/
theorem facetClass_interval_endpoint (e : D.Interval) (b t u : Bool)
    (a : {e : W.Edge // W.redEdge e = red}) (c : {e : V.Edge // V.redEdge e = red})
    (hl : D.endpointLeft e b = some (a.val, t))
    (hr : D.endpointRight e b = some (c.val, u)) :
    D.facetClass (.inl (F.segmentFacet red (.inr a))) =
      D.facetClass (.inr (G.segmentFacet red (.inr c))) := by
  rw [← WebPrefoam.MarkedBoundary.endpoint_facet F red D.circleLeft D.marksLeft hl,
    ← WebPrefoam.MarkedBoundary.endpoint_facet G red D.circleRight D.marksRight hr]
  exact D.facetClass_interval e

end MarkedSewing

namespace MarkedWebSewing

variable {W V : BicoloredWeb.{0}} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Actual bindings obtained by continuing through precisely the common
trivalent vertices (BHPW Figure 1, l.458–487, 597–627). -/
abbrev ContinuedBinding :=
  BindingGluing.ContinuedBinding F.intervals G.intervals D.vertexLeft D.vertexRight

/-- The actual external trivalent vertices after sewing the common open
web. Its regular boundary points are suppressed separately
(BHPW (2.18)–(2.19), l.597–620). -/
abbrev ExternalVertex := BindingGluing.ExternalVertex D.vertexLeft D.vertexRight

/-- The continued binding containing each original interval
(BHPW Figure 1, l.458–487). -/
def bindingClass : F.intervals.Interval ⊕ G.intervals.Interval → D.ContinuedBinding :=
  BindingGluing.bindingClass F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Original intervals are joined at every common trivalent vertex
(BHPW Figure 1, l.458–487). -/
theorem bindingClass_common (v : D.Vertex) :
    D.bindingClass (.inl (F.intervals.intervalAt (D.vertexLeft v))) =
      D.bindingClass (.inr (G.intervals.intervalAt (D.vertexRight v))) :=
  BindingGluing.bindingClass_common F.intervals G.intervals D.vertexLeft D.vertexRight v

/-- Every retained original vertex has its actual continued binding
(BHPW Figure 1, l.458–487, 597–627). -/
def externalBinding : D.ExternalVertex → D.ContinuedBinding :=
  BindingGluing.externalBinding F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Count external endpoints of each actual continued component
(BHPW Figure 1, l.458–487). -/
def externalEndpointCount (c : D.ContinuedBinding) : ℕ :=
  BindingGluing.externalEndpointCount F.intervals G.intervals D.vertexLeft D.vertexRight c

/-- Even with common regular boundary points, each continued binding is
a circle or has exactly two external endpoints. No classification is
assumed (BHPW Figure 1, l.458–487, (2.18)–(2.19), l.597–620). -/
theorem externalEndpointCount_eq_zero_or_two (c : D.ContinuedBinding) :
    D.externalEndpointCount c = 0 ∨ D.externalEndpointCount c = 2 :=
  BindingGluing.externalEndpointCount_eq_zero_or_two
    F.intervals G.intervals D.vertexLeft D.vertexRight c

/-- Newly closed binding circles (BHPW l.458–487, 728–740). -/
abbrev ClosedContinuedBinding :=
  BindingGluing.ClosedContinuedBinding F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Continued interval bindings (BHPW l.458–487, 597–627). -/
abbrev OpenContinuedBinding :=
  BindingGluing.OpenContinuedBinding F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Every actual continued binding occurs exactly once, either as a
circle or as an interval (BHPW l.458–487, 597–627). -/
def continuedBindingPartition :
    D.ClosedContinuedBinding ⊕ D.OpenContinuedBinding ≃ D.ContinuedBinding :=
  BindingGluing.continuedBindingPartition F.intervals G.intervals D.vertexLeft D.vertexRight

/-- All circular bindings, including both sets of old circles and all
newly closed continued components (BHPW l.458–487, 728–740). -/
abbrev CompositeBindingCircle :=
  F.BindingCircle ⊕ (G.BindingCircle ⊕ D.ClosedContinuedBinding)

/-- External endpoint orientations with the second boundary reflected
(BHPW Figure 1, l.478–487, (2.20), l.623–627). -/
def externalOrientation : D.ExternalVertex → Bool :=
  BindingGluing.externalOrientation F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Follow the continued interval to its other external endpoint
(BHPW Figure 1, l.458–487, 597–627). -/
def externalPairing : Equiv.Perm D.ExternalVertex :=
  BindingGluing.externalPairing F.intervals G.intervals D.vertexLeft D.vertexRight

/-- Every external vertex occurs once as the initial or terminal endpoint
of a unique actual continued interval (BHPW Figure 1, l.478–487). -/
def intervalEndpoints : D.OpenContinuedBinding × Bool ≃ D.ExternalVertex :=
  BindingGluing.intervalEndpoints F.intervals G.intervals D.vertexLeft D.vertexRight
    D.terminalAt_common

/-- The endpoint parametrization retains the actual binding component
(BHPW Figure 1, l.478–487). -/
theorem binding_intervalEndpoints (c : D.OpenContinuedBinding) (b : Bool) :
    D.externalBinding (D.intervalEndpoints (c, b)) = c.val :=
  BindingGluing.binding_intervalEndpoints F.intervals G.intervals D.vertexLeft D.vertexRight
    D.terminalAt_common c b

/-- The endpoint parametrization retains the reflected orientation
(BHPW Figure 1, l.478–487, (2.20), l.623–627). -/
theorem orientation_intervalEndpoints (c : D.OpenContinuedBinding) (b : Bool) :
    D.externalOrientation (D.intervalEndpoints (c, b)) = b :=
  BindingGluing.orientation_intervalEndpoints F.intervals G.intervals D.vertexLeft D.vertexRight
    D.terminalAt_common c b

/-- Continuation exchanges the two endpoints of the same actual binding
(BHPW Figure 1, l.478–487). -/
theorem externalPairing_intervalEndpoints (c : D.OpenContinuedBinding) (b : Bool) :
    D.externalPairing (D.intervalEndpoints (c, b)) = D.intervalEndpoints (c, !b) :=
  BindingGluing.externalPairing_intervalEndpoints
    F.intervals G.intervals D.vertexLeft D.vertexRight D.terminalAt_common c b

/-- The original facets incident to a common trivalent flag are joined
by its actual selected regular interval (BHPW Figure 1, l.458–487,
(2.18)–(2.19), l.597–620). -/
theorem facetClass_at (red : Bool) (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red)
    (a : {e : W.Edge // W.redEdge e = red}) (c : {e : V.Edge // V.redEdge e = red})
    (ha : a.val = (W.ends (D.vertexLeft v, k)).1)
    (hb : c.val = (V.ends (D.vertexRight v, k)).1) :
    (D.sewing red).facetClass (.inl (F.segmentFacet red (.inr a))) =
      (D.sewing red).facetClass (.inr (G.segmentFacet red (.inr c))) :=
  (D.sewing red).facetClass_interval_endpoint (D.flagAt red v k hc).1
    (D.flagAt red v k hc).2 (W.ends (D.vertexLeft v, k)).2
    (V.ends (D.vertexRight v, k)).2 a c
    ((D.endpointLeft_flagAt red v k hc).trans (congrArg some (Prod.ext ha.symm rfl)))
    ((D.endpointRight_flagAt red v k hc).trans (congrArg some (Prod.ext hb.symm rfl)))

/-- The red sides of the actual binding intervals agree at a common
vertex. The red edge is distinguished, so no side-order assumption is
needed (BHPW Figure 1, l.478–487). -/
theorem redSide_at (v : D.Vertex) :
    (D.sewing true).facetClass
      (.inl (F.segmentFacet true (.inl (F.intervals.intervalAt (D.vertexLeft v), ())))) =
    (D.sewing true).facetClass
      (.inr (G.segmentFacet true (.inl (G.intervals.intervalAt (D.vertexRight v), ())))) := by
  simpa only [F.segmentFacet_red_at, G.segmentFacet_red_at,
    WebPrefoam.regularFacet, Sum.elim_inl] using
    D.facetClass_at true v 0 (D.ends_color v 0)
      (W.redEdgeAt (D.vertexLeft v)) (V.redEdgeAt (D.vertexRight v)) rfl rfl

/-- The positive and negative blue sides use the same cyclically ordered
common flag on both inputs. This is local side compatibility at common
vertices, not a proposed output condition
(BHPW Figure 1, l.478–487). -/
def Compatible : Prop := ∀ v s, ∃ k : Fin 3,
  (D.ends (v, k)).1 = false ∧
    (F.blueEdgeAt (D.vertexLeft v) s).val = (W.ends (D.vertexLeft v, k)).1 ∧
    (G.blueEdgeAt (D.vertexRight v) s).val = (V.ends (D.vertexRight v, k)).1

/-- Ordered blue binding sides have the same actual sewn facet at every
common vertex (BHPW Figure 1, l.478–487). -/
theorem blueSide_at (h : D.Compatible) (v : D.Vertex) (s : Fin 2) :
    (D.sewing false).facetClass
      (.inl (F.segmentFacet false (.inl (F.intervals.intervalAt (D.vertexLeft v), s)))) =
    (D.sewing false).facetClass
      (.inr (G.segmentFacet false (.inl (G.intervals.intervalAt (D.vertexRight v), s)))) := by
  obtain ⟨k, hc, ha, hb⟩ := h v s
  simpa only [F.segmentFacet_blueEdgeAt, G.segmentFacet_blueEdgeAt,
    WebPrefoam.regularFacet, Sum.elim_inl] using
    D.facetClass_at false v k hc (F.blueEdgeAt (D.vertexLeft v) s)
      (G.blueEdgeAt (D.vertexRight v) s) ha hb

/-- Actual cut-facet attachments on each ordered side of an original
binding interval (BHPW Figure 1, l.478–487). -/
def intervalFacet (red : Bool) (s : FacetSide red) :
    F.intervals.Interval ⊕ G.intervals.Interval → (D.sewing red).Facet :=
  Sum.elim
    (fun i => (D.sewing red).facetClass (.inl (F.segmentFacet red (.inl (i, s)))))
    (fun j => (D.sewing red).facetClass (.inr (G.segmentFacet red (.inl (j, s)))))

/-- Each continued binding has its prescribed red side and two ordered
blue sides attached to actual sewn facets. Local blue compatibility is
consumed at the common vertices; no output attachment is assumed
(BHPW Figure 1, l.478–487, 597–627, 728–740). -/
def continuedAttachment (h : D.Compatible) (red : Bool) (s : FacetSide red) :
    D.ContinuedBinding → (D.sewing red).Facet :=
  Quot.lift (D.intervalFacet red s) (fun _ _ ⟨v, ha, hb⟩ =>
    ha ▸ hb ▸ match red, s with
    | false, s => D.blueSide_at h v s
    | true, () => D.redSide_at v)

/-- Old circular bindings and all actual continued binding curves
(BHPW Figure 1, l.458–487, 728–740). -/
abbrev Binding := F.BindingCircle ⊕ (G.BindingCircle ⊕ D.ContinuedBinding)

/-- Attach every ordered binding side to its actual sewn cut facet
(BHPW Figure 1, l.478–487, (2.23), l.730–740). -/
def bindingAttachment (h : D.Compatible) (red : Bool) :
    D.Binding × FacetSide red → (D.sewing red).Facet := fun (b, s) =>
  match b with
  | .inl k => (D.sewing red).facetClass (.inl ((F.surface red).boundary (.inl (k, s))))
  | .inr (.inl k) => (D.sewing red).facetClass (.inr ((G.surface red).boundary (.inl (k, s))))
  | .inr (.inr c) => D.continuedAttachment h red s c

/-- The side of each original first-side interval retains its actual
attachment after continuation (BHPW Figure 1, l.478–487). -/
@[simp] theorem continuedAttachment_left (h : D.Compatible) (red : Bool)
    (s : FacetSide red) (i : F.intervals.Interval) :
    D.continuedAttachment h red s (D.bindingClass (.inl i)) =
      (D.sewing red).facetClass (.inl (F.segmentFacet red (.inl (i, s)))) := rfl

/-- The second occurrence retains its actual ordered side as well
(BHPW Figure 1, l.478–487). -/
@[simp] theorem continuedAttachment_right (h : D.Compatible) (red : Bool)
    (s : FacetSide red) (i : G.intervals.Interval) :
    D.continuedAttachment h red s (D.bindingClass (.inr i)) =
      (D.sewing red).facetClass (.inr (G.segmentFacet red (.inl (i, s)))) := rfl

/-- Partitioning circular and interval bindings omits no binding curve
(BHPW Figure 1, l.458–487, 728–740). -/
def bindingPartition : D.CompositeBindingCircle ⊕ D.OpenContinuedBinding ≃ D.Binding :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) D.continuedBindingPartition)))

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
