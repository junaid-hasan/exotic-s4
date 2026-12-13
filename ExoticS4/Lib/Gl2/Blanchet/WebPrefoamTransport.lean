module

public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamIso

/-!
# Transport of prefoams along oriented web isomorphisms

Transport all binding endpoints and cut-facet attachments, retaining their
ordered sides, genera and dots (BHPW Figure 1, l.458–487, 728–747).
This is used to put a complementary closing prefoam on the original web.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.Transport

variable {W V : BicoloredWeb} (F : WebPrefoam W)
  (e : W.toClosedWeb.Iso V.toClosedWeb)
  (he : ∀ a, V.redEdge (e.edge a) = W.redEdge a)

/-- Transport the oriented binding endpoints (BHPW Figure 1, l.478–487). -/
def intervals : BindingIntervals V where
  Interval := F.intervals.Interval
  endpoint := F.intervals.endpoint.trans e.vertex
  orientation i b := (congrArg Prod.snd (e.map_ends (F.intervals.endpoint (i, b), 0))).trans
    (F.intervals.orientation i b)

/-- Transport regular segments of one color (BHPW l.458–487). -/
def edge (red : Bool) : {a : W.Edge // W.redEdge a = red} ≃
    {a : V.Edge // V.redEdge a = red} :=
  Equiv.subtypeEquiv e.edge (fun a => by rw [he])

/-- Transport all cut-boundary segments without exchanging binding sides
(BHPW Figure 1, l.478–487). -/
def segment (red : Bool) : F.intervals.Segment red ≃ (intervals F e).Segment red :=
  Equiv.sumCongr (Equiv.refl _) (edge e he red)

/-- Segment endpoints follow the oriented web isomorphism
(BHPW Figure 1, l.478–487). -/
theorem vertex (red : Bool) (a : F.intervals.Segment red) (b : Bool) :
    (intervals F e).vertex red (segment F e he red a) b =
      e.vertex (F.intervals.vertex red a b) := by
  cases a <;> first | rfl | exact e.map_incident _ _

/-- Conjugate the boundary permutation by the segment transport
(BHPW l.458–487). -/
def corners (red : Bool) : FacetCorners V (intervals F e) red where
  next := (segment F e he red).symm.trans ((F.corners red).next.trans (segment F e he red))
  junction a := (vertex F e he red
    ((F.corners red).next ((segment F e he red).symm a)) false).trans
      ((congrArg e.vertex ((F.corners red).junction ((segment F e he red).symm a))).trans
        ((vertex F e he red ((segment F e he red).symm a) true).symm.trans
          (congrArg (fun z => (intervals F e).vertex red z true)
            ((segment F e he red).apply_symm_apply a))))

/-- The transported successor commutes with the segment bijection
(BHPW l.478–487). -/
theorem next (red : Bool) (a : F.intervals.Segment red) :
    segment F e he red ((F.corners red).next a) =
      (corners F e he red).next (segment F e he red a) := by
  simp only [corners, Equiv.trans_apply, Equiv.symm_apply_apply]

variable (hc : ∀ c, V.redCircle (e.circle c) = W.redCircle c)

/-- All cut boundary circles follow the same transport, including the
ordered sides of internal bindings (BHPW l.458–487, 728–747). -/
def boundary (red : Bool) : (F.corners red).Boundary F.BindingCircle ≃
    (corners F e he red).Boundary F.BindingCircle :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.subtypeEquiv e.circle (fun a => by rw [hc]))
      (BoundaryCycles.congr _ _ (segment F e he red) (next F e he red)))

/-- Transport the entire prefoam. No facet is added or removed and no
genus, decoration or binding-side order changes (BHPW l.458–487, 728–747). -/
def prefoam : WebPrefoam V where
  intervals := intervals F e
  BindingCircle := F.BindingCircle
  corners := corners F e he
  surface red := (F.surface red).reindexBoundary (boundary F e he hc red).symm
  dots := F.dots

/-- The constructed transport is an isomorphism of the actual prefoams,
including every boundary attachment (BHPW l.458–487, 728–747). -/
def iso : F.Iso (prefoam F e he hc) where
  web := e
  red_edge := he
  red_circle := hc
  interval := Equiv.refl _
  endpoint _ _ := rfl
  bindingCircle := Equiv.refl _
  next := next F e he
  facet _ := Equiv.refl _
  attachment red b := congrArg (F.surface red).boundary
    ((boundary F e he hc red).symm_apply_apply b).symm
  genus _ _ := rfl
  dots _ := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam.Transport

namespace ExoticS4.Gl2.Blanchet.WebPrefoam.IncidenceIso

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (e : IncidenceIso F G)

/-- Isomorphisms retain the ordered corner after every binding side
(BHPW Figure 1, l.478–487). -/
theorem edgeAfter (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    e.edge red ((F.corners red).edgeAfter s) =
      (G.corners red).edgeAfter (e.interval s.1, s.2) := by
  rcases s with ⟨i, s⟩
  simpa only [edge, Equiv.subtypeEquiv_apply, Prod.map_apply, id_eq, Sum.map_inl, Sum.map_inr,
    FacetCorners.next_edgeAfter, Sum.inr.injEq] using e.next red (.inl (i, s))

/-- Isomorphisms retain the ordered corner before every binding side
(BHPW Figure 1, l.478–487). -/
theorem edgeBefore (red : Bool) (s : F.intervals.Interval × FacetSide red) :
    e.edge red ((F.corners red).edgeBefore s) =
      (G.corners red).edgeBefore (e.interval s.1, s.2) := by
  apply @Sum.inr_injective (G.intervals.Interval × FacetSide red)
  apply (G.corners red).next.injective
  simpa only [edge, Equiv.subtypeEquiv_apply, Prod.map, id_eq, Sum.map_inl, Sum.map_inr,
    FacetCorners.next_edgeBefore] using
      (e.next red (.inr ((F.corners red).edgeBefore s))).symm

/-- Prefoam isomorphisms preserve the two ordered blue sides at every
boundary vertex (BHPW Figure 1, l.478–487). -/
theorem blueEdgeAt (v : W.Vertex) (s : Fin 2) :
    e.edge false (F.blueEdgeAt v s) = G.blueEdgeAt (e.web.vertex v) s := by
  simp only [WebPrefoam.blueEdgeAt, e.terminalAt, e.intervalAt]
  split <;> first | exact e.edgeAfter _ _ | exact e.edgeBefore _ _

end ExoticS4.Gl2.Blanchet.WebPrefoam.IncidenceIso
