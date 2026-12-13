module

public import ExoticS4.Lib.Gl2.Blanchet.PartialWebPrefoam

/-!
# Induced selections of closed common webs

Disjoint incoming and outgoing closed common webs in the middle foam
remain oriented subwebs of the two intermediate outputs. Both embeddings
retain all original external flags (BHPW l.601–603).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BicoloredWeb.Embedding

variable {W V U : BicoloredWeb}

/-- Compose full-incidence oriented web inclusions (BHPW l.601–603). -/
def trans (ι : W.Embedding V) (κ : V.Embedding U) : W.Embedding U where
  vertex := ι.vertex.trans κ.vertex
  edge := ι.edge.trans κ.edge
  circle := ι.circle.trans κ.circle
  map_ends v k := (κ.map_ends (ι.vertex v) k).trans
    (congrArg (fun z => (κ.edge z.1, z.2)) (ι.map_ends v k))
  red_edge e := (κ.red_edge (ι.edge e)).trans (ι.red_edge e)
  red_circle c := (κ.red_circle (ι.circle c)).trans (ι.red_circle c)

/-- Disjoint selected closed webs have no common vertices or circles.
Full incidence forces their regular edges to be disjoint as well
(BHPW l.601–603). -/
def Disjoint (ι : W.Embedding U) (κ : V.Embedding U) : Prop :=
  _root_.Disjoint (Set.range ι.vertex) (Set.range κ.vertex) ∧
    _root_.Disjoint (Set.range ι.circle) (Set.range κ.circle)

/-- Vertex-disjoint full subwebs have disjoint edges (BHPW l.601–603). -/
theorem Disjoint.edges {ι : W.Embedding U} {κ : V.Embedding U} (h : ι.Disjoint κ) :
    _root_.Disjoint (Set.range ι.edge) (Set.range κ.edge) := by
  refine Set.disjoint_left.mpr ?_
  rintro e ⟨w, hw⟩ ⟨v, hv⟩
  have he : ι.vertex (W.toClosedWeb.incident (w, false)) =
      κ.vertex (V.toClosedWeb.incident (v, false)) :=
    (ι.incident w false).symm.trans
      ((congrArg (fun d => U.toClosedWeb.incident (d, false)) (hw.trans hv.symm)).trans
        (κ.incident v false))
  exact Set.disjoint_left.mp h.1 ⟨_, rfl⟩ ⟨_, he.symm⟩

/-- Disjointness is symmetric (BHPW l.601–603). -/
theorem Disjoint.symm {ι : W.Embedding U} {κ : V.Embedding U} (h : ι.Disjoint κ) :
    κ.Disjoint ι := ⟨h.1.symm, h.2.symm⟩

/-- A disjoint selection is an actual subweb of the retained complement
(BHPW l.601–603). -/
def intoComplement (ι : W.Embedding U) (κ : V.Embedding U) (h : ι.Disjoint κ) :
    W.Embedding κ.complementWeb where
  vertex :=
    { toFun v := ⟨ι.vertex v, fun hv => Set.disjoint_left.mp h.1 ⟨v, rfl⟩ hv⟩
      inj' _ _ he := ι.vertex.injective (congrArg Subtype.val he) }
  edge :=
    { toFun e := ⟨ι.edge e, fun he => Set.disjoint_left.mp h.edges ⟨e, rfl⟩ he⟩
      inj' _ _ he := ι.edge.injective (congrArg Subtype.val he) }
  circle :=
    { toFun c := ⟨ι.circle c, fun hc => Set.disjoint_left.mp h.2 ⟨c, rfl⟩ hc⟩
      inj' _ _ he := ι.circle.injective (congrArg Subtype.val he) }
  map_ends v k := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (ι.map_ends v k))
    · exact congrArg (fun z : U.Edge × Bool => z.2) (ι.map_ends v k)
  red_edge := ι.red_edge
  red_circle := ι.red_circle

end ExoticS4.Gl2.Blanchet.BicoloredWeb.Embedding

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

/-- At an unsewn vertex, each ordered blue side meets an unsewn edge
(BHPW Figure 1, l.478–487, l.601–603). -/
theorem blueEdgeAt_not_selected {W V : BicoloredWeb} (F : WebPrefoam V)
    (ι : W.Embedding V) (v : {v : V.Vertex // v ∉ Set.range ι.vertex}) (s : Fin 2) :
    (F.blueEdgeAt v.val s).val ∉ Set.range ι.edge :=
  fun he => v.property ((F.blueEdgeAt_incident v.val s) ▸
    ((ι.incident_mem_range_iff _ _).mpr he))

/-- At a parametrized endpoint the ordered blue edge is given by the
corresponding initial or terminal corner (BHPW l.478–487). -/
theorem blueEdgeAt_endpoint {A : BicoloredWeb} (P : WebPrefoam A)
    (i : P.intervals.Interval) (b : Bool) (s : Fin 2) :
    P.blueEdgeAt (P.intervals.endpoint (i, b)) s =
      if b then (P.corners false).edgeAfter (i, s)
      else (P.corners false).edgeBefore (i, s) := by
  cases b <;> simp [blueEdgeAt, BindingIntervals.intervalAt_endpoint,
    BindingIntervals.terminalAt_endpoint]

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Gl2.Blanchet.PartialComposition

variable {W Z V U T : BicoloredWeb}

/-- The second common web remains in the first intermediate output,
with its original orientation (BHPW l.601–603). -/
def rightInduced (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (h : κ.Disjoint σ) : Z.Embedding (externalWeb ι κ) :=
  (σ.intoComplement κ h.symm).trans (BicoloredWeb.inr _ _)

/-- The first common web remains in the second intermediate output,
with its original orientation (BHPW l.601–603). -/
def leftInduced (κ : W.reverse.Embedding U) (σ : Z.Embedding U)
    (μ : Z.reverse.Embedding T) (h : κ.Disjoint σ) :
    W.reverse.Embedding (externalWeb σ μ) :=
  (κ.intoComplement σ h).trans (BicoloredWeb.inl _ _)

/-- The induced second selection retains each original directed flag
(BHPW l.601–603). -/
theorem rightInduced_direction (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (h : κ.Disjoint σ) (v : Z.Vertex) (k : Fin 3) :
    ((externalWeb ι κ).ends ((rightInduced ι κ σ h).vertex v, k)).2 =
      (U.ends (σ.vertex v, k)).2 := rfl

/-- The induced first selection retains each original directed flag
(BHPW l.601–603). -/
theorem leftInduced_direction (κ : W.reverse.Embedding U) (σ : Z.Embedding U)
    (μ : Z.reverse.Embedding T) (h : κ.Disjoint σ) (v : W.Vertex) (k : Fin 3) :
    ((externalWeb σ μ).ends ((leftInduced κ σ μ h).vertex v, k)).2 =
      (U.ends (κ.vertex v, k)).2 := rfl

/-- The external corner successor retains its constructed terminal edge
(BHPW Figure 1, l.478–487, l.601–603). -/
theorem externalCorners_edgeAfter (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (red : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    (externalCorners F G ι κ red).edgeAfter s = externalEdgeEquiv F G ι κ red true s :=
  Sum.inr_injective ((externalCorners F G ι κ red).next_edgeAfter s).symm

/-- The external corner predecessor retains its constructed initial edge
(BHPW Figure 1, l.478–487, l.601–603). -/
theorem externalCorners_edgeBefore (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (red : Bool)
    (s : OpenContinuedBinding F G ι κ × FacetSide red) :
    (externalCorners F G ι κ red).edgeBefore s = externalEdgeEquiv F G ι κ red false s :=
  Sum.inr_injective ((externalCorners F G ι κ red).next.injective
    (((externalCorners F G ι κ red).next_edgeBefore s).trans
      (by simp only [externalCorners_next_edge, Equiv.symm_apply_apply])))

/-- The actual output blue corner agrees with its external edge bijection
(BHPW l.478–487, l.601–603). -/
theorem webPrefoam_blueEdgeAt_endpoint (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (c : OpenContinuedBinding F G ι κ) (b : Bool) (s : Fin 2) :
    (webPrefoam F G ι κ h).blueEdgeAt (intervalEndpoints F G ι κ (c, b)) s =
      externalEdgeEquiv F G ι κ false b (c, s) := by
  erw [WebPrefoam.blueEdgeAt_endpoint]
  cases b
  · exact externalCorners_edgeBefore F G ι κ false (c, s)
  · exact externalCorners_edgeAfter F G ι κ false (c, s)

/-- The original ordered blue edge at a retained second-input vertex
is exactly its image in the output web (BHPW l.478–487, l.601–603). -/
theorem webPrefoam_blueEdgeAt_right (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (v : {v : U.Vertex // v ∉ Set.range κ.vertex}) (s : Fin 2) :
    ((webPrefoam F G ι κ h).blueEdgeAt (.inr v) s).val =
      .inr ⟨(G.blueEdgeAt v.val s).val, G.blueEdgeAt_not_selected κ v s⟩ := by
  let t := G.intervals.terminalAt v.val
  let x : ExternalOriginalSide F G ι κ false t := .inr
    ⟨(G.intervals.intervalAt v.val, s), by
      simpa only [Bool.xor_false, t, BindingIntervals.endpoint_at] using v.property⟩
  have hv : intervalEndpoints F G ι κ ((externalSideAt F G ι κ false t x).1, t) = .inr v := by
    simpa only [x, originalSideEndpoint, Bool.xor_false, t, BindingIntervals.endpoint_at]
      using endpoint_externalSideAt F G ι κ false t x
  erw [← hv, webPrefoam_blueEdgeAt_endpoint]
  change (externalEdgeEquiv F G ι κ false t (externalSideAt F G ι κ false t x)).val = _
  erw [externalEdgeEquiv_sideAt]
  cases ht : G.intervals.terminalAt v.val <;>
    simp [x, t, externalColoredEdgeEquiv, FacetCorners.externalEdgeAtEquiv,
      FacetCorners.edgeAtEquiv, WebPrefoam.blueEdgeAt, ht] <;> rfl

/-- The original ordered blue edge at a retained first-input vertex
is exactly its image in the output web (BHPW l.478–487, l.601–603). -/
theorem webPrefoam_blueEdgeAt_left (F : WebPrefoam V) (G : WebPrefoam U)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U) (h : Compatible F G ι κ)
    (v : {v : V.Vertex // v ∉ Set.range ι.vertex}) (s : Fin 2) :
    ((webPrefoam F G ι κ h).blueEdgeAt (.inl v) s).val =
      .inl ⟨(F.blueEdgeAt v.val s).val, F.blueEdgeAt_not_selected ι v s⟩ := by
  let t := F.intervals.terminalAt v.val
  let x : ExternalOriginalSide F G ι κ false t := .inl
    ⟨(F.intervals.intervalAt v.val, s), by
      simpa only [Bool.xor_false, t, BindingIntervals.endpoint_at] using v.property⟩
  have hv : intervalEndpoints F G ι κ ((externalSideAt F G ι κ false t x).1, t) = .inl v := by
    simpa only [x, originalSideEndpoint, Bool.xor_false, t, BindingIntervals.endpoint_at]
      using endpoint_externalSideAt F G ι κ false t x
  erw [← hv, webPrefoam_blueEdgeAt_endpoint]
  change (externalEdgeEquiv F G ι κ false t (externalSideAt F G ι κ false t x)).val = _
  erw [externalEdgeEquiv_sideAt]
  cases ht : F.intervals.terminalAt v.val <;>
    simp [x, t, externalColoredEdgeEquiv, FacetCorners.externalEdgeAtEquiv,
      FacetCorners.edgeAtEquiv, WebPrefoam.blueEdgeAt, ht] <;> rfl

/-- The actual second intermediate sewing inherits ordered blue-side
compatibility from the original sewings (BHPW l.478–487, l.601–603). -/
theorem rightInduced_compatible (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) :
    Compatible (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ := by
  intro v s
  obtain ⟨e, he, hh⟩ := hGH v s
  refine ⟨e, Subtype.ext ?_, hh⟩
  erw [webPrefoam_blueEdgeAt_right]
  exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : U.BlueEdge => a.val) he))


/-- The actual first intermediate sewing inherits ordered blue-side
compatibility from the original sewings (BHPW l.478–487, l.601–603). -/
theorem leftInduced_compatible (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) :
    Compatible F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd) := by
  intro v s
  obtain ⟨e, he, hh⟩ := hFG v s
  refine ⟨e, he, Subtype.ext ?_⟩
  erw [webPrefoam_blueEdgeAt_left]
  exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : U.BlueEdge => a.val) hh))

/-- The actual left-associated prefoam, using the constructed induced
second sewing (BHPW l.601–603). -/
def leftAssociated (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) :
    WebPrefoam (externalWeb (rightInduced ι κ σ hd) μ) :=
  webPrefoam (webPrefoam F G ι κ hFG) H (rightInduced ι κ σ hd) μ
    (rightInduced_compatible F G H ι κ σ μ hd hFG hGH)

/-- The actual right-associated prefoam, using the constructed induced
first sewing (BHPW l.601–603). -/
def rightAssociated (F : WebPrefoam V) (G : WebPrefoam U) (H : WebPrefoam T)
    (ι : W.Embedding V) (κ : W.reverse.Embedding U)
    (σ : Z.Embedding U) (μ : Z.reverse.Embedding T) (hd : κ.Disjoint σ)
    (hFG : Compatible F G ι κ) (hGH : Compatible G H σ μ) :
    WebPrefoam (externalWeb ι (leftInduced κ σ μ hd)) :=
  webPrefoam F (webPrefoam G H σ μ hGH) ι (leftInduced κ σ μ hd)
    (leftInduced_compatible F G H ι κ σ μ hd hFG hGH)

end ExoticS4.Gl2.Blanchet.PartialComposition
