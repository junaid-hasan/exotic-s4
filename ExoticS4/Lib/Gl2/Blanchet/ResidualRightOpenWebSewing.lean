module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualRightOpenSewing
public import ExoticS4.Lib.Gl2.Blanchet.MarkedOrderedBlueTransport

/-!
# Induced open sewings from disjoint original selections

The second common open web is specified on original inputs in a common
subdivision. Its vertices, cyclic flags and regular ports determine a full
marked sewing on the actual first composite. No intermediate incidence,
separation or sewing is supplied (BHPW Figure 1, l.478–487,
(2.19), l.616–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open WebPrefoam.MarkedBoundary

/-- A common open web for an additional sewing, expressed entirely on
original boundaries in a common subdivision (BHPW l.478–487, 616–620). -/
structure ResidualRightOpenWebSewing {W V U : BicoloredWeb}
    {F : WebPrefoam W} {G : WebPrefoam V} (D : MarkedWebSewing F G) (H : WebPrefoam U) where
  /-- Original interval and circle selections in each color. -/
  sewing : (red : Bool) → ResidualRightOpenSewing D H red
  /-- Trivalent vertices of the additional common web. -/
  Vertex : Type
  /-- There are finitely many common vertices. -/
  [finiteVertex : Finite Vertex]
  /-- The original source occurrences of the common vertices. -/
  vertexLeft : Vertex ↪ V.Vertex
  /-- Their original target occurrences. -/
  vertexRight : Vertex ↪ U.Vertex
  /-- The same three cyclically ordered flags on both boundaries. -/
  ends : Vertex × Fin 3 ↪ (Σ red, (sewing red).Interval × Bool)
  /-- Original source incidence of each cyclic flag. -/
  ends_left : ∀ v k,
    endpoint G (ends (v, k)).1 (D.sewing (ends (v, k)).1).circleRight
      (D.sewing (ends (v, k)).1).marksRight
      ((sewing (ends (v, k)).1).intervalLeft (ends (v, k)).2.1) (ends (v, k)).2.2 =
        some (V.ends (vertexLeft v, k))
  /-- Original target incidence, with the opposite boundary direction. -/
  ends_right : ∀ v k,
    endpoint H (ends (v, k)).1 (sewing (ends (v, k)).1).circleRight
      (sewing (ends (v, k)).1).marksRight
      ((sewing (ends (v, k)).1).intervalRight (ends (v, k)).2.1) (!(ends (v, k)).2.2) =
        some (U.ends (vertexRight v, k))
  /-- The other source endpoints are regular marked points. -/
  ports_left : ∀ p, p ∉ Set.range ends →
    endpoint G p.1 (D.sewing p.1).circleRight (D.sewing p.1).marksRight
      ((sewing p.1).intervalLeft p.2.1) p.2.2 = none
  /-- The same other target endpoints are regular marked points. -/
  ports_right : ∀ p, p ∉ Set.range ends →
    endpoint H p.1 (sewing p.1).circleRight (sewing p.1).marksRight
      ((sewing p.1).intervalRight p.2.1) (!p.2.2) = none

attribute [instance] ResidualRightOpenWebSewing.finiteVertex

namespace ResidualRightOpenWebSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} (E : ResidualRightOpenWebSewing D H)

/-- Disjoint source interval selections force the second common
vertices to be external to the first sewing (BHPW l.478–487, 616–620). -/
theorem sourceExternal (v : E.Vertex) : E.vertexLeft v ∉ Set.range D.vertexRight := by
  have hx := E.ends_left v 0
  have hd : (E.sewing (E.ends (v, 0)).1).intervalLeft (E.ends (v, 0)).2.1 ∉
      Set.range (D.sewing (E.ends (v, 0)).1).intervalRight :=
    fun hi => Set.disjoint_left.mp (E.sewing _).disjointLeft hi ⟨_, rfl⟩
  have he := D.endpointRight_external (E.ends (v, 0)).1 _ hd
    (E.ends (v, 0)).2.2 _ hx
  simpa only [V.toClosedWeb.incident_ends] using he

/-- Include the original source vertices as actual external output
vertices (BHPW Figure 1, l.478–487, 616–620). -/
def outputVertex : E.Vertex ↪ D.outputWeb.Vertex where
  toFun v := .inr ⟨E.vertexLeft v, E.sourceExternal v⟩
  inj' := fun _ _ he => E.vertexLeft.injective
    (congrArg Subtype.val (Sum.inr.inj he))

/-- The vertex inclusion retains its original occurrence
(BHPW Figure 1, l.478–487, 616–620). -/
@[simp] theorem outputVertex_apply (v : E.Vertex) :
    E.outputVertex v = .inr ⟨E.vertexLeft v, E.sourceExternal v⟩ := rfl

/-- The source incidence of every induced flag is the actual output
flag in the same cyclic position (BHPW l.478–487, 616–620). -/
theorem induced_ends_left (h : D.Compatible) (v : E.Vertex) (k : Fin 3) :
    ((E.sewing (E.ends (v, k)).1).induced h).endpointLeft
      (E.ends (v, k)).2.1 (E.ends (v, k)).2.2 =
        some (D.outputWeb.ends (E.outputVertex v, k)) := by
  have hx := E.ends_left v k
  have hb := (endpoint_color G (E.ends (v, k)).1 _ _ hx).2
  rw [E.outputVertex_apply]
  convert D.outputRightSelection_endpoint_ordered h (E.ends (v, k)).1
    (E.sewing _).circleIndices (E.sewing _).intervalLeft (E.sewing _).disjointLeft
    (E.sewing _).avoidsCircles (E.ends (v, k)).2.1
    ⟨E.vertexLeft v, E.sourceExternal v⟩ k (by simpa only [hb] using hx) using 1
  exact congrArg (fun b => ((E.sewing (E.ends (v, k)).1).induced h).endpointLeft
    (E.ends (v, k)).2.1 b) hb.symm

/-- Construct the full induced common open web on the actual first
composite. Both colors share its original cyclically ordered trivalent
flags and regular boundary points; no output sewing is assumed
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
def induced (h : D.Compatible) : MarkedWebSewing (D.webPrefoam h) H where
  sewing red := (E.sewing red).induced h
  Vertex := E.Vertex
  vertexLeft := E.outputVertex
  vertexRight := E.vertexRight
  ends := E.ends
  ends_left := E.induced_ends_left h
  ends_right := E.ends_right
  ports_left p hp := (D.outputRightSelection_port_iff h p.1
    (E.sewing p.1).circleIndices (E.sewing p.1).intervalLeft (E.sewing p.1).disjointLeft
    (E.sewing p.1).avoidsCircles p.2.1 p.2.2).mpr (E.ports_left p hp)
  ports_right := E.ports_right

/-- Original source and target ordered blue sides meet the same common
cyclic flag; this condition involves no intermediate output
(BHPW Figure 1, l.478–487, 616–620). -/
def Compatible : Prop := ∀ v s, ∃ k : Fin 3,
  (E.ends (v, k)).1 = false ∧
    (G.blueEdgeAt (E.vertexLeft v) s).val = (V.ends (E.vertexLeft v, k)).1 ∧
    (H.blueEdgeAt (E.vertexRight v) s).val = (U.ends (E.vertexRight v, k)).1

/-- The actual induced common open web inherits ordered blue-side
compatibility from original boundaries (BHPW l.478–487, 616–620). -/
theorem induced_compatible (h : D.Compatible) (hE : E.Compatible) :
    (E.induced h).Compatible := by
  intro v s
  change E.Vertex at v
  obtain ⟨k, hc, ha, hb⟩ := hE v s
  refine ⟨k, hc, ?_, hb⟩
  change ((D.webPrefoam h).blueEdgeAt (E.outputVertex v) s).val =
    (D.outputWeb.ends (E.outputVertex v, k)).1
  rw [E.outputVertex_apply]
  exact D.blueEdgeAt_right_flag h _ s k
    ((endpoint_color G _ _ _ (E.ends_left v k)).1.trans hc) ha

/-- The next actual composite prefoam is constructed from the proved
induced incidence and inherited ordered blue compatibility
(BHPW (2.19), l.616–620). -/
def iteratedPrefoam (h : D.Compatible) (hE : E.Compatible) :
    WebPrefoam (E.induced h).outputWeb :=
  (E.induced h).webPrefoam (E.induced_compatible h hE)

end ResidualRightOpenWebSewing

end ExoticS4.Gl2.Blanchet
