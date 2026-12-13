module

public import ExoticS4.Lib.Gl2.Blanchet.WebBoundary
public import ExoticS4.Lib.Gl2.Blanchet.OpenPrefoam

/-!
# Cut facet boundaries with corners

A cut boundary alternates binding intervals and regular web edges. Its
permutation cycles are boundary circles of the cut facet surfaces. This
retains the corners omitted by the regular-circle model. Bindings are oriented
as the blue boundaries, opposite to the red boundary (BHPW Figure 1,
l.458–487). The positive and negative blue sides remain distinct.
The surfaces are abstract oriented surfaces with boundary; embeddings and
invariance under embedded relations are separate from this incidence model
(F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

/-- A binding has two blue sides and one red side. The blue sides are
positive and negative in that order (BHPW l.478–487). -/
abbrev FacetSide (red : Bool) : Type := if red then Unit else Fin 2

instance (red : Bool) : Finite (FacetSide red) :=
  match red with
  | false => inferInstanceAs (Finite (Fin 2))
  | true => inferInstanceAs (Finite Unit)

namespace BindingIntervals

variable {W : BicoloredWeb} (I : BindingIntervals W)

/-- Oriented segments of a cut facet boundary: binding sides and regular
web edges of the indicated color (BHPW l.458–487). -/
abbrev Segment (red : Bool) :=
  (I.Interval × FacetSide red) ⊕ {e : W.Edge // W.redEdge e = red}

/-- The initial (`false`) or terminal (`true`) vertex of a boundary
segment. Red binding sides carry the opposite orientation
(BHPW Figure 1, l.478–487). -/
def vertex (red : Bool) (a : I.Segment red) (terminal : Bool) : W.Vertex :=
  match a with
  | .inl s => I.endpoint (s.1, terminal ^^ red)
  | .inr e => W.toClosedWeb.incident (e.val, terminal)

/-- The vertex orientation distinguishes binding sides from regular
edges. This prevents a cut boundary from joining two binding sides or
two regular edges at a corner (BHPW l.458–487). -/
theorem vertex_orientation (red : Bool) (a : I.Segment red) (terminal : Bool) :
    (W.ends (I.vertex red a terminal, 0)).2 =
      if a.isLeft then terminal ^^ red else !(terminal ^^ red) := by
  cases a with
  | inl s => simp [vertex, I.orientation]
  | inr e => cases red <;> simp [vertex, W.odd_orientation, e.property]

end BindingIntervals

/-- Cyclic orders of boundary segments around oriented cut facets,
with the corners joined at the prescribed web vertices
(BHPW l.458–487; F l.1213–1219). -/
structure FacetCorners (W : BicoloredWeb) (I : BindingIntervals W) (red : Bool) where
  /-- The next segment of the same oriented boundary circle. -/
  next : Equiv.Perm (I.Segment red)
  /-- Boundary segments meet at their common web vertex. -/
  junction : ∀ a, I.vertex red (next a) false = I.vertex red a true

namespace FacetCorners

variable {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}
  (C : FacetCorners W I red)

/-- Every corner alternates a binding side and a regular web edge.
The condition follows from the induced orientations, including for
loops and multiple edges (BHPW Figure 1, l.458–487). -/
theorem next_alternates (a : I.Segment red) :
    (C.next a).isLeft = !a.isLeft := by
  have h := congrArg (fun v => (W.ends (v, 0)).2) (C.junction a)
  simp only [I.vertex_orientation] at h
  cases red <;> cases h₁ : (C.next a).isLeft <;> cases h₂ : a.isLeft <;> simp_all

/-- Boundary circles of the cut surfaces meeting the web
(BHPW l.458–487; F l.1213–1219). -/
abbrev Circle := BoundaryCycles C.next

instance : Finite C.Circle := inferInstance

instance [IsEmpty (I.Segment red)] : IsEmpty C.Circle := inferInstance

instance : Fintype C.Circle := Fintype.ofFinite _

/-- Cut boundaries without vertices or interval bindings
(BHPW §2.5, l.730–747). -/
def circlesIntervals (B D : Type) [Finite B] [Finite D] :
    BindingIntervals (BicoloredWeb.circles B D) where
  Interval := Empty
  endpoint := Equiv.equivEmpty _
  orientation i _ := i.elim

instance (B D : Type) [Finite B] [Finite D] (red : Bool) :
    IsEmpty ((circlesIntervals B D).Segment red) :=
  ⟨Sum.elim (fun s => s.1.elim) (fun e => e.val.elim)⟩

/-- Vertex-free web boundaries have no boundary segments at corners.
The regular boundary circles remain separate
(BHPW §2.5, l.730–747). -/
def circles (B D : Type) [Finite B] [Finite D] (red : Bool) :
    FacetCorners (BicoloredWeb.circles B D) (circlesIntervals B D) red where
  next := Equiv.refl _
  junction a := isEmptyElim a

end FacetCorners

end ExoticS4.Gl2.Blanchet
