module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewing
public import ExoticS4.Lib.Gl2.Blanchet.PartialBindingOrientation

/-!
# Common open-web incidence in marked foam boundaries

A common regular interval may occupy only part of a rounded boundary edge
or circle. Its endpoints are either trivalent vertices of the common web
or regular boundary points. Both colors use the same trivalent vertices
and cyclically ordered flags. The remaining flags are the actual boundary
points, rather than trivalent vertices added to close the common web
(BHPW Figure 1, l.458–487, (2.18)–(2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace WebPrefoam.MarkedBoundary

variable {W : BicoloredWeb} (F : WebPrefoam W) (red : Bool)
  {C : Type} [Fintype C] (circle : C ↪ W.CircleOf red)
  (n : Regular red circle → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original corner segments (BHPW l.458–487). -/
local instance : Fintype (F.intervals.Segment red) := Fintype.ofFinite _

open Classical in
/-- An endpoint of a marked regular piece is an original web end exactly
when it is the first or last piece of an original regular edge. All other
endpoints are regular marked points, including every endpoint on a marked
vertex-free circle (BHPW (2.19), l.616–620). -/
def endpoint (x : RegularPiece F red circle n) (b : Bool) : Option (W.Edge × Bool) :=
  match x.val.1 with
  | .inl (.inl _) => none
  | .inl (.inr e) =>
      if x.val.2.val = (if b then n (.inl e) else 0) then some (e.val, b) else none
  | .inr _ => none

omit [Fintype C] in
/-- Every original web end reached by a selected piece has the color of
that piece and its given endpoint orientation
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem endpoint_color {x : RegularPiece F red circle n} {b : Bool} {e : W.Edge × Bool}
    (h : endpoint F red circle n x b = some e) : W.redEdge e.1 = red ∧ e.2 = b := by
  rcases x with ⟨⟨((s | d) | c), i⟩, hx⟩
  · simp only [endpoint, reduceCtorEq] at h
  · simp only [endpoint, ite_eq_iff, Option.some.injEq, reduceCtorEq,
      and_false, or_false] at h
    exact h.2 ▸ ⟨d.property, rfl⟩
  · simp only [endpoint, reduceCtorEq] at h

/-- A marked piece meeting an original vertex lies on the actual cut
facet of its incident regular edge. This retains the attachment needed to
continue a binding side through the common vertex
(BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem endpoint_facet {x : RegularPiece F red circle n} {b t : Bool}
    {e : {e : W.Edge // W.redEdge e = red}}
    (h : endpoint F red circle n x b = some (e.val, t)) :
    (surface F red circle n).boundary (.inr (.inr ⟦x.val⟧)) =
      F.segmentFacet red (.inr e) := by
  rcases x with ⟨⟨((s | d) | c), i⟩, hx⟩
  · simp only [endpoint, reduceCtorEq] at h
  · simp only [endpoint, ite_eq_iff, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false, or_false] at h
    exact (surface_boundary_segment F red circle n (.inr d) i).trans
      (congrArg (F.segmentFacet red ∘ Sum.inr) (Subtype.ext h.2.1))
  · simp only [endpoint, reduceCtorEq] at h

end WebPrefoam.MarkedBoundary

namespace MarkedSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Original web ends reached by the first occurrence of a sewing interval
(BHPW (2.18)–(2.19), l.597–620). -/
def endpointLeft (e : D.Interval) (b : Bool) : Option (W.Edge × Bool) :=
  WebPrefoam.MarkedBoundary.endpoint F red D.circleLeft D.marksLeft (D.intervalLeft e) b

/-- Original web ends reached by the oppositely oriented second occurrence
(BHPW (2.18)–(2.20), l.597–627). -/
def endpointRight (e : D.Interval) (b : Bool) : Option (V.Edge × Bool) :=
  WebPrefoam.MarkedBoundary.endpoint G red D.circleRight D.marksRight (D.intervalRight e) (!b)

/-- First-side endpoint incidence retains the actual edge color and
orientation (BHPW Figure 1, l.458–487). -/
theorem endpointLeft_color {e : D.Interval} {b : Bool} {a : W.Edge × Bool}
    (h : D.endpointLeft e b = some a) : W.redEdge a.1 = red ∧ a.2 = b :=
  WebPrefoam.MarkedBoundary.endpoint_color F red D.circleLeft D.marksLeft h

/-- The second endpoint has the opposite induced boundary direction
(BHPW Figure 1, l.458–487). -/
theorem endpointRight_color {e : D.Interval} {b : Bool} {a : V.Edge × Bool}
    (h : D.endpointRight e b = some a) : V.redEdge a.1 = red ∧ a.2 = !b :=
  WebPrefoam.MarkedBoundary.endpoint_color G red D.circleRight D.marksRight h

end MarkedSewing

/-- One common open web in two marked foam boundaries. Its oriented regular
intervals and circles are selected by color, but its trivalent vertices
and ordered flags are shared by both colors. Flags outside `ends` are
regular boundary points on both sides. No output web or cut-boundary
comparison is supplied (BHPW l.458–487, (2.18)–(2.19), l.597–620). -/
structure MarkedWebSewing {W V : BicoloredWeb} (F : WebPrefoam W) (G : WebPrefoam V) where
  /-- The actual regular intervals and whole circles to sew in each color. -/
  sewing : (red : Bool) → MarkedSewing F G red
  /-- Common trivalent vertices. -/
  Vertex : Type
  /-- Finitely many common trivalent vertices. -/
  [finiteVertex : Finite Vertex]
  /-- Their first-side occurrences. -/
  vertexLeft : Vertex ↪ W.Vertex
  /-- Their second-side occurrences. -/
  vertexRight : Vertex ↪ V.Vertex
  /-- Each common vertex has three distinct cyclically ordered flags. -/
  ends : Vertex × Fin 3 ↪ (Σ red, (sewing red).Interval × Bool)
  /-- First-side original incidence at every common vertex. -/
  ends_left : ∀ v k,
    (sewing (ends (v, k)).1).endpointLeft (ends (v, k)).2.1 (ends (v, k)).2.2 =
      some (W.ends (vertexLeft v, k))
  /-- Second-side incidence at the opposite induced endpoint. -/
  ends_right : ∀ v k,
    (sewing (ends (v, k)).1).endpointRight (ends (v, k)).2.1 (ends (v, k)).2.2 =
      some (V.ends (vertexRight v, k))
  /-- All remaining first-side endpoints are regular marked points. -/
  ports_left : ∀ p, p ∉ Set.range ends →
    (sewing p.1).endpointLeft p.2.1 p.2.2 = none
  /-- The same remaining endpoints are regular on the second side. -/
  ports_right : ∀ p, p ∉ Set.range ends →
    (sewing p.1).endpointRight p.2.1 p.2.2 = none

attribute [instance] MarkedWebSewing.finiteVertex

namespace MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Oriented flags of the common regular intervals (BHPW l.458–487). -/
abbrev End := Σ red, (D.sewing red).Interval × Bool

/-- Boundary points of the common open web are exactly its nontrivalent
flags. Their incidences and orientations are retained
(BHPW (2.18)–(2.19), l.597–620). -/
abbrev Port := {p : D.End // p ∉ Set.range D.ends}

/-- There are finitely many common regular flags (BHPW l.597–620). -/
instance : Finite D.End := inferInstanceAs (Finite (Σ red, (D.sewing red).Interval × Bool))

/-- The actual common boundary points are finite (BHPW l.597–620). -/
instance : Finite D.Port := inferInstance

/-- The first-side original endpoint of a common flag, if trivalent
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
def endpointLeft (p : D.End) := (D.sewing p.1).endpointLeft p.2.1 p.2.2

/-- The second-side original endpoint in the common flag coordinates
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
def endpointRight (p : D.End) := (D.sewing p.1).endpointRight p.2.1 p.2.2

/-- A common vertex has one red flag in position zero and two blue
flags, rather than two independent per-color vertices
(BHPW (2.1), l.393–403, Figure 1, l.478–487). -/
theorem ends_color (v : D.Vertex) (k : Fin 3) :
    (D.ends (v, k)).1 = decide (k = 0) :=
  ((D.sewing (D.ends (v, k)).1).endpointLeft_color (D.ends_left v k)).1.symm.trans
    (W.red_ends (D.vertexLeft v) k)

/-- Common flags have opposite induced orientations on the two boundaries (BHPW Figure 1,
l.478–487). -/
theorem ends_orientation (v : D.Vertex) (k : Fin 3) :
    (W.ends (D.vertexLeft v, k)).2 = !(V.ends (D.vertexRight v, k)).2 := by
  have hl := ((D.sewing (D.ends (v, k)).1).endpointLeft_color (D.ends_left v k)).2
  have hr := ((D.sewing (D.ends (v, k)).1).endpointRight_color (D.ends_right v k)).2
  rw [hl, hr, Bool.not_not]

/-- The common vertex matching reverses the induced binding endpoint orientation (BHPW Figure 1,
l.478–487). -/
theorem terminalAt_common (v : D.Vertex) :
    F.intervals.terminalAt (D.vertexLeft v) = !G.intervals.terminalAt (D.vertexRight v) := by
  simpa only [BindingIntervals.terminalAt_eq_orientation] using D.ends_orientation v 0

/-- The second common endpoint has the opposite induced direction
(BHPW l.601–603). -/
theorem terminalAt_common_right (v : D.Vertex) :
    G.intervals.terminalAt (D.vertexRight v) = !F.intervals.terminalAt (D.vertexLeft v) := by
  simpa only [Bool.not_not] using (congrArg Bool.not (D.terminalAt_common v)).symm

/-- A common flag, with its color made explicit, retains its interval
and endpoint orientation (BHPW Figure 1, l.458–487). -/
def flagAt (red : Bool) (v : D.Vertex) (k : Fin 3) (hc : (D.ends (v, k)).1 = red) :
    (D.sewing red).Interval × Bool := hc ▸ (D.ends (v, k)).2

/-- The first occurrence of a color-indexed common flag has its original
vertex incidence (BHPW Figure 1, l.458–487). -/
theorem endpointLeft_flagAt (red : Bool) (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.sewing red).endpointLeft (D.flagAt red v k hc).1 (D.flagAt red v k hc).2 =
      some (W.ends (D.vertexLeft v, k)) := by
  subst red
  exact D.ends_left v k

/-- The second occurrence of a color-indexed flag has the same common
vertex incidence with opposite induced endpoint orientation (BHPW Figure 1, l.458–487). -/
theorem endpointRight_flagAt (red : Bool) (v : D.Vertex) (k : Fin 3)
    (hc : (D.ends (v, k)).1 = red) :
    (D.sewing red).endpointRight (D.flagAt red v k hc).1 (D.flagAt red v k hc).2 =
      some (V.ends (D.vertexRight v, k)) := by
  subst red
  exact D.ends_right v k

/-- The two input presentations have exactly the same regular boundary
points. Neither occurrence is an original trivalent vertex
(BHPW (2.18)–(2.19), l.597–620). -/
theorem endpoint_port (p : D.Port) :
    D.endpointLeft p.val = none ∧ D.endpointRight p.val = none :=
  ⟨D.ports_left p.val p.property, D.ports_right p.val p.property⟩

/-- A selected endpoint meets an original first-side trivalent vertex
exactly when it is a flag of a common trivalent vertex. Thus the common
open web has no unrecorded trivalent incidence at its regular boundary
points (BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem endpointLeft_ne_none_iff (p : D.End) :
    D.endpointLeft p ≠ none ↔ p ∈ Set.range D.ends :=
  ⟨fun h => Classical.byContradiction (fun hn => h (D.ports_left p hn)),
    fun ⟨⟨v, k⟩, hp⟩ => hp ▸
      (fun hn => Option.some_ne_none _ ((D.ends_left v k).symm.trans hn))⟩

/-- The same classification holds on the second boundary, so the common
trivalent graph is shared by the two marked embeddings
(BHPW Figure 1, l.458–487, (2.19), l.616–620). -/
theorem endpointRight_ne_none_iff (p : D.End) :
    D.endpointRight p ≠ none ↔ p ∈ Set.range D.ends :=
  ⟨fun h => Classical.byContradiction (fun hn => h (D.ports_right p hn)),
    fun ⟨⟨v, k⟩, hp⟩ => hp ▸
      (fun hn => Option.some_ne_none _ ((D.ends_right v k).symm.trans hn))⟩

/-- All common regular ends are accounted for by the actual trivalent
flags and the actual regular boundary points
(BHPW l.458–487, (2.18)–(2.19), l.597–620). -/
def flagEquiv : (D.Vertex × Fin 3) ⊕ D.Port ≃ D.End :=
  (Equiv.sumComm _ _).trans (PartialComposition.complementPartition D.ends)

/-- The flag at a common vertex is the specified selected regular end
(BHPW l.458–487, (2.19), l.616–620). -/
@[simp] theorem flagEquiv_vertex (v : D.Vertex) (k : Fin 3) :
    D.flagEquiv (.inl (v, k)) = D.ends (v, k) := rfl

/-- Regular boundary points retain their actual selected regular end
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem flagEquiv_port (p : D.Port) : D.flagEquiv (.inr p) = p.val := rfl

/-- Counting flags includes every boundary point of the common open web.
Whole regular circles have no flags. This permits unequal numbers of
common merges and splits, balanced by the regular boundary points
(BHPW (2.18)–(2.19), l.597–620). -/
theorem card_ports : Nat.card D.Port + 3 * Nat.card D.Vertex =
    2 * (Nat.card (D.sewing false).Interval + Nat.card (D.sewing true).Interval) := by
  have h := Nat.card_congr D.flagEquiv
  simpa [End, Nat.card_sigma, Nat.card_prod, Nat.mul_add, Nat.mul_comm, Nat.add_comm] using h

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
