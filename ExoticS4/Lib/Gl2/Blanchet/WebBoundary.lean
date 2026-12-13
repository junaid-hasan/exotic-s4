module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Labeled
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# Bicolored web boundaries and binding intervals

The incidence graph, orientations and cyclic orders are those of TauCeti's
`ClosedWeb`. We restrict the labels to blue and red, with a red odd edge and
two blue edges at every vertex, as in BHPW §2.1, l.393–403. No planar embedding
is asserted. A binding interval joins a merge to a split, with both blue
boundary orientations agreeing with the binding and the red orientation
opposite (BHPW Figure 1, l.458–487). This is the boundary incidence needed
for open foams in F l.1213–1219.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

/-- An abstract bicolored web with the cyclic orders and orientations of
BHPW (2.1), l.393–403. `true` denotes red; the odd edge is red. -/
structure BicoloredWeb extends TauCeti.ClosedWeb where
  /-- Colors of interval edges. -/
  redEdge : Edge → Bool
  /-- Colors of vertex-free circles. -/
  redCircle : Circle → Bool
  /-- Precisely the odd edge is red at each vertex. -/
  red_ends : ∀ v i, redEdge (ends (v, i)).1 = decide (i = 0)

instance (W : BicoloredWeb) : Finite W.Vertex := W.toClosedWeb.finiteVertex
instance (W : BicoloredWeb) : Finite W.Edge := W.toClosedWeb.finiteEdge
instance (W : BicoloredWeb) : Finite W.Circle := W.toClosedWeb.finiteCircle

namespace BicoloredWeb

variable (W : BicoloredWeb)

/-- Reverse edge orientations, retaining colors and cyclic orders
(BHPW l.597–627). -/
abbrev reverse (W : BicoloredWeb) : BicoloredWeb where
  toClosedWeb := W.toClosedWeb.reverse
  redEdge := W.redEdge
  redCircle := W.redCircle
  red_ends := W.red_ends

/-- Blue interval edges (BHPW l.393–403). -/
abbrev BlueEdge := {e : W.Edge // W.redEdge e = false}

/-- Red interval edges (BHPW l.393–403). -/
abbrev RedEdge := {e : W.Edge // W.redEdge e = true}

/-- Blue vertex-free circles (BHPW l.430–432). -/
abbrev BlueCircle := {c : W.Circle // W.redCircle c = false}

/-- Red vertex-free circles (BHPW l.430–432). -/
abbrev RedCircle := {c : W.Circle // W.redCircle c = true}

/-- The edge label used in TauCeti: one for blue and two for red
(BHPW (2.1), l.393–403). -/
def edgeLabel (e : W.Edge) : ℕ := if W.redEdge e then 2 else 1

/-- Bicolored incidence satisfies TauCeti's ordered vertex rule
`1 + 1 = 2` (BHPW (2.1), l.393–403). -/
theorem isLabeling : W.toClosedWeb.IsLabeling W.edgeLabel := by
  rw [TauCeti.ClosedWeb.isLabeling_def]
  simp [edgeLabel, W.red_ends]

/-- The odd end agrees with a red edge orientation and is opposite to a
blue edge orientation. This determines the induced facet boundary
orientations at all corners (BHPW Figure 1, l.458–487). -/
theorem odd_orientation (d : W.toClosedWeb.End) :
    (W.ends (W.toClosedWeb.incident d, 0)).2 =
      if W.redEdge d.1 then d.2 else !d.2 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := W.ends.surjective d
  fin_cases i <;> simp [W.red_ends]

/-- The adapter retains the full TauCeti web incidence and the labels one
and two (BHPW (2.1), l.393–403). -/
def toLabeledClosedWeb : TauCeti.LabeledClosedWeb ℕ where
  toClosedWeb := W.toClosedWeb
  edgeLabel := W.edgeLabel
  circleLabel c := if W.redCircle c then 2 else 1
  isLabeling := W.isLabeling

/-- A web consisting of prescribed blue and red vertex-free circles
(BHPW l.430–432). -/
def circles (B C : Type) [Finite B] [Finite C] : BicoloredWeb where
  Vertex := Empty
  Edge := Empty
  Circle := B ⊕ C
  ends := (Equiv.equivEmpty _).trans (Equiv.equivEmpty _).symm
  orientation_one v := v.elim
  orientation_two v := v.elim
  redEdge := Empty.elim
  redCircle := Sum.elim (fun _ => false) (fun _ => true)
  red_ends v _ := v.elim

/-- The theta web, with the odd edge red and the other two edges blue
(BHPW (2.1), l.393–403). -/
abbrev theta : BicoloredWeb where
  toClosedWeb := TauCeti.ClosedWeb.theta
  redEdge e := decide (e = 0)
  redCircle := PEmpty.elim
  red_ends v i := by cases v <;> rfl

end BicoloredWeb

/-- The endpoints of all interval bindings, including the induced
orientation. An interval starts at a merge and ends at a split of the
boundary web. Circular bindings are recorded separately
(BHPW Figure 1, l.458–487; F l.1213–1219). -/
structure BindingIntervals (W : BicoloredWeb) where
  /-- Oriented binding intervals. -/
  Interval : Type
  /-- The set of intervals is finite. -/
  [finiteInterval : Finite Interval]
  /-- Every boundary vertex is the endpoint of exactly one binding. -/
  endpoint : Interval × Bool ≃ W.Vertex
  /-- Binding orientation agrees with the blue facet orientations. -/
  orientation : ∀ i b, (W.ends (endpoint (i, b), 0)).2 = b

attribute [instance] BindingIntervals.finiteInterval

namespace BindingIntervals

variable {W : BicoloredWeb} (I : BindingIntervals W)

/-- There are two boundary vertices per binding interval. In particular,
no boundary vertex is left unattached (BHPW l.458–487). -/
theorem card_vertex : Nat.card W.Vertex = 2 * Nat.card I.Interval := by
  rw [← Nat.card_congr I.endpoint]
  simp [Nat.card_prod, Nat.mul_comm]

/-- Each interval starts at a merge vertex (BHPW l.458–487). -/
theorem source_isMerge (i : I.Interval) :
    W.toClosedWeb.IsMerge (I.endpoint (i, false)) :=
  (W.toClosedWeb.isMerge_def _).mpr (I.orientation i false)

/-- Each interval ends at a split vertex (BHPW l.458–487). -/
theorem target_isSplit (i : I.Interval) :
    W.toClosedWeb.IsSplit (I.endpoint (i, true)) :=
  (W.toClosedWeb.isSplit_def _).mpr (I.orientation i true)

/-- The interval adjacent to a boundary vertex (BHPW l.458–487). -/
def intervalAt (v : W.Vertex) : I.Interval := (I.endpoint.symm v).1

/-- Whether a boundary vertex is the terminal endpoint of its binding
(BHPW l.458–487). -/
def terminalAt (v : W.Vertex) : Bool := (I.endpoint.symm v).2

/-- The endpoint reconstruction uses every boundary vertex exactly once
(BHPW l.458–487). -/
@[simp] theorem endpoint_at (v : W.Vertex) :
    I.endpoint (I.intervalAt v, I.terminalAt v) = v := I.endpoint.apply_symm_apply v

/-- The single binding interval bounded by the two vertices of the theta
web (BHPW Figure 1, l.458–487). -/
abbrev theta : BindingIntervals BicoloredWeb.theta where
  Interval := Unit
  endpoint := Equiv.punitProd Bool
  orientation _ b := by cases b <;> rfl

end BindingIntervals

/-- Boundary components obtained by traversing a finite set of oriented
boundary segments. Fixed points represent a circle with one segment;
vertex-free circles are included separately by the caller
(BHPW §2.2, l.458–487; F l.1213–1219). -/
abbrev BoundaryCycles {A : Type} (next : Equiv.Perm A) :=
  Quotient (Equiv.Perm.SameCycle.setoid next)

end ExoticS4.Gl2.Blanchet
