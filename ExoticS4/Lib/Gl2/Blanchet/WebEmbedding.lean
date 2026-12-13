module

public import ExoticS4.Lib.Gl2.Blanchet.GluedFacets
public import Mathlib.Logic.Equiv.Set

/-!
# Selection of a common web in a foam boundary

A common web is included with its full incidence, orientation, cyclic
orders and colors. Bindings of a foam may connect its vertices to vertices
outside the selected web. Thus selecting a common web does not restrict
the original binding intervals to stay inside it (BHPW l.458–487,
597–627; F l.1213–1219).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.BicoloredWeb

/-- Include an entire web in a boundary, preserving its oriented local
model. The complement is the boundary left unglued
(BHPW l.458–487, 597–627). -/
structure Embedding (W V : BicoloredWeb) where
  /-- Inclusion of boundary vertices. -/
  vertex : W.Vertex ↪ V.Vertex
  /-- Inclusion of oriented regular intervals. -/
  edge : W.Edge ↪ V.Edge
  /-- Inclusion of vertex-free circles. -/
  circle : W.Circle ↪ V.Circle
  /-- All three local edge ends, with orientations, are preserved. -/
  map_ends : ∀ v k, V.ends (vertex v, k) = ((edge (W.ends (v, k)).1), (W.ends (v, k)).2)
  /-- Regular intervals retain their facet color. -/
  red_edge : ∀ e, V.redEdge (edge e) = W.redEdge e
  /-- Vertex-free circles retain their facet color. -/
  red_circle : ∀ c, V.redCircle (circle c) = W.redCircle c

/-- Select the whole boundary web. This recovers the earlier
whole-boundary incidence construction (BHPW l.458–487, 597–627). -/
def Embedding.refl (W : BicoloredWeb) : Embedding W W where
  vertex := Function.Embedding.refl _
  edge := Function.Embedding.refl _
  circle := Function.Embedding.refl _
  map_ends _ _ := rfl
  red_edge _ := rfl
  red_circle _ := rfl

/-- Disjoint union retains all oriented web components. This permits
boundaries of morphisms from one closed web to another
(BHPW l.597–627; F l.1213–1219). -/
def sum (W V : BicoloredWeb) : BicoloredWeb where
  toClosedWeb := W.toClosedWeb.sum V.toClosedWeb
  redEdge := Sum.elim W.redEdge V.redEdge
  redCircle := Sum.elim W.redCircle V.redCircle
  red_ends v k := match v with
    | .inl v => W.red_ends v k
    | .inr v => V.red_ends v k

/-- Select the first web in a disjoint boundary (BHPW l.597–627). -/
def inl (W V : BicoloredWeb) : Embedding W (W.sum V) where
  vertex := Function.Embedding.inl
  edge := Function.Embedding.inl
  circle := Function.Embedding.inl
  map_ends _ _ := rfl
  red_edge _ := rfl
  red_circle _ := rfl

/-- Select the second web in a disjoint boundary (BHPW l.597–627). -/
def inr (W V : BicoloredWeb) : Embedding V (W.sum V) where
  vertex := Function.Embedding.inr
  edge := Function.Embedding.inr
  circle := Function.Embedding.inr
  map_ends _ _ := rfl
  red_edge _ := rfl
  red_circle _ := rfl

namespace Embedding

variable {W V : BicoloredWeb} (ι : Embedding W V)

/-- The selected intervals of either color (BHPW l.458–487). -/
def edgeOf (red : Bool) : {e : W.Edge // W.redEdge e = red} ↪
    {e : V.Edge // V.redEdge e = red} where
  toFun e := ⟨ι.edge e.val, (ι.red_edge e.val).trans e.property⟩
  inj' _ _ h := Subtype.ext (ι.edge.injective (congrArg Subtype.val h))

/-- The selected vertex-free circles of either color (BHPW l.458–487). -/
def circleOf (red : Bool) : W.CircleOf red ↪ V.CircleOf red where
  toFun c := ⟨ι.circle c.val, (ι.red_circle c.val).trans c.property⟩
  inj' _ _ h := Subtype.ext (ι.circle.injective (congrArg Subtype.val h))

/-- Inclusion preserves the vertex at each source or target end,
including loops and multiple edges (BHPW l.393–403, 458–487). -/
theorem incident (e : W.Edge) (b : Bool) :
    V.toClosedWeb.incident (ι.edge e, b) = ι.vertex (W.toClosedWeb.incident (e, b)) := by
  obtain ⟨k, hk⟩ := (W.toClosedWeb.incident_eq_iff (e, b)
    (W.toClosedWeb.incident (e, b))).mp rfl
  exact (V.toClosedWeb.incident_eq_iff _ _).mpr
    ⟨k, (ι.map_ends _ k).trans (congrArg (fun z => (ι.edge z.1, z.2)) hk)⟩

/-- The distinguished red edge at a selected vertex is the selected
red edge of the common web (BHPW Figure 1, l.478–487). -/
theorem redEdgeAt (v : W.Vertex) :
    ι.edgeOf true (W.redEdgeAt v) = V.redEdgeAt (ι.vertex v) :=
  Subtype.ext (congrArg Prod.fst (ι.map_ends v 0).symm)

open Classical in
/-- Separate the selected circles from those left on the external
boundary, without deleting any original circle (BHPW l.458–487, 597–627). -/
def circlePartition (red : Bool) :
    W.CircleOf red ⊕ {c : V.CircleOf red // c ∉ Set.range (ι.circleOf red)} ≃ V.CircleOf red :=
  (Equiv.sumCongr (Equiv.ofInjective (ι.circleOf red) (ι.circleOf red).injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (fun c => c ∈ Set.range (ι.circleOf red)))

end Embedding

end ExoticS4.Gl2.Blanchet.BicoloredWeb
