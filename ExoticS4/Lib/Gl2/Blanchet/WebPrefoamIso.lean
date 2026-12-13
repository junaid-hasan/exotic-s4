module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryCycleEquiv
public import ExoticS4.Lib.Gl2.Blanchet.CircleGluing

/-!
# Isomorphisms of abstract web prefoams

An isomorphism preserves oriented boundary flags, ordered binding sides,
cut-facet incidences, genera and blue dots (BHPW Figure 1, l.458–487,
601–603, 728–740). It asserts no ambient isotopy of embedded foams.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W V : BicoloredWeb.{0}} (F : WebPrefoam W) (G : WebPrefoam V)

/-- An isomorphism of the oriented web, bindings and corner incidences
(BHPW Figure 1, l.458–487). -/
structure IncidenceIso where
  /-- All oriented web flags and cyclic slots are preserved. -/
  web : W.toClosedWeb.Iso V.toClosedWeb
  /-- Regular interval colors are preserved. -/
  red_edge : ∀ e, V.redEdge (web.edge e) = W.redEdge e
  /-- Regular circle colors are preserved. -/
  red_circle : ∀ c, V.redCircle (web.circle c) = W.redCircle c
  /-- Transport of binding intervals. -/
  interval : F.intervals.Interval ≃ G.intervals.Interval
  /-- Both oriented binding endpoints are preserved. -/
  endpoint : ∀ i b, G.intervals.endpoint (interval i, b) = web.vertex (F.intervals.endpoint (i, b))
  /-- Transport of circular bindings. -/
  bindingCircle : F.BindingCircle ≃ G.BindingCircle
  /-- Cut-boundary traversal preserves the ordered binding sides. -/
  next : ∀ red a,
    Sum.map (Prod.map interval id) (fun e => ⟨web.edge e.val, (red_edge e.val).trans e.property⟩)
      ((F.corners red).next a) =
    (G.corners red).next
      (Sum.map (Prod.map interval id)
        (fun e => ⟨web.edge e.val, (red_edge e.val).trans e.property⟩) a)

namespace IncidenceIso

variable {F G} (e : IncidenceIso F G)

/-- Regular edge transport at a fixed facet color (BHPW l.458–487). -/
def edge (red : Bool) : {a : W.Edge // W.redEdge a = red} ≃ {a : V.Edge // V.redEdge a = red} :=
  Equiv.subtypeEquiv e.web.edge (fun a => by rw [e.red_edge])

/-- Regular circle transport at a fixed facet color (BHPW l.458–487). -/
def circle (red : Bool) : W.CircleOf red ≃ V.CircleOf red :=
  Equiv.subtypeEquiv e.web.circle (fun a => by rw [e.red_circle])

/-- Canonical transport of ordered binding sides and regular segments
(BHPW Figure 1, l.458–487). -/
def segment (red : Bool) : F.intervals.Segment red ≃ G.intervals.Segment red :=
  Equiv.sumCongr (Equiv.prodCongr e.interval (Equiv.refl _)) (e.edge red)

/-- Canonical transport of corner boundary circles (BHPW l.458–487). -/
def cornerCircle (red : Bool) : (F.corners red).Circle ≃ (G.corners red).Circle :=
  BoundaryCycles.congr _ _ (e.segment red) (e.next red)

/-- The induced equivalence of the entire cut boundaries preserves
ordered circular sides, regular circles and corner cycles
(BHPW l.458–487, 728–740). -/
def boundary (red : Bool) : (F.corners red).Boundary F.BindingCircle ≃
    (G.corners red).Boundary G.BindingCircle :=
  Equiv.sumCongr (Equiv.prodCongr e.bindingCircle (Equiv.refl _))
    (Equiv.sumCongr (e.circle red) (e.cornerCircle red))

/-- Incidence isomorphisms preserve the initial and terminal orientation
of each endpoint (BHPW Figure 1, l.478–487). -/
theorem terminalAt (v : W.Vertex) :
    G.intervals.terminalAt (e.web.vertex v) = F.intervals.terminalAt v := by
  rw [BindingIntervals.terminalAt_eq_orientation, BindingIntervals.terminalAt_eq_orientation]
  exact congrArg Prod.snd (e.web.map_ends (v, 0))

/-- Incidence isomorphisms preserve the interval incident to a vertex
(BHPW Figure 1, l.478–487). -/
theorem intervalAt (v : W.Vertex) :
    G.intervals.intervalAt (e.web.vertex v) = e.interval (F.intervals.intervalAt v) := by
  have h := e.endpoint (F.intervals.intervalAt v) (F.intervals.terminalAt v)
  rw [BindingIntervals.endpoint_at] at h
  exact (congrArg (fun v => (G.intervals.endpoint.symm v).1) h).symm.trans
    (congrArg Prod.fst (G.intervals.endpoint.symm_apply_apply _))

end IncidenceIso

/-- An isomorphism of abstract oriented prefoams: the incidence
isomorphism extends to all cut facets with their genera and blue dots
(BHPW l.458–487, 601–603, 728–740). -/
structure Iso extends IncidenceIso F G where
  /-- Transport of connected cut facets of each color. -/
  facet : (red : Bool) → (F.surface red).Component ≃ (G.surface red).Component
  /-- Actual boundary attachments are preserved. -/
  attachment : ∀ red b, facet red ((F.surface red).boundary b) =
    (G.surface red).boundary (toIncidenceIso.boundary red b)
  /-- The oriented surface genus is preserved. -/
  genus : ∀ red K, (F.surface red).genus K = (G.surface red).genus (facet red K)
  /-- The blue dots are preserved. -/
  dots : ∀ K, F.dots K = G.dots (facet false K)

namespace Iso

variable {F G} (e : Iso F G)

/-- A prefoam isomorphism induces an actual TauCeti isomorphism of each
cut surface after its boundary is transported (BHPW l.728–740). -/
def surfaceIso (red : Bool) : (F.surface red).toNilPreFoam.Iso
    ((G.surface red).reindexBoundary (e.toIncidenceIso.boundary red)).toNilPreFoam where
  component := e.facet red
  surface_component K := congrArg TauCeti.SurfaceType.orientable (e.genus red K).symm
  component_eq b := (e.attachment red b).symm
  twist_eq _ _ := rfl

/-- Blue decoration transport uses the same component isomorphism as
the actual cut-surface isomorphism (BHPW l.458–464, 728–740). -/
theorem dots_surfaceIso (K : (F.surface false).Component) :
    F.dots K = G.dots ((e.surfaceIso false).component K) := e.dots K

end Iso

end ExoticS4.Gl2.Blanchet.WebPrefoam
