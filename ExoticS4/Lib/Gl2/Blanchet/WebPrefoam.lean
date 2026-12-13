module

public import ExoticS4.Lib.Gl2.Blanchet.FacetCorners

/-!
# Abstract prefoams bounded by bicolored webs

The cut facets have genera, blue dots and boundary circles. Those boundary
circles are either circular bindings, regular web circles, or cycles of
segments meeting at web vertices. In particular binding intervals need not
be whole boundary components. This extends the circular-binding data of
BHPW (2.23), l.730–747, to the incidence of Figure 1, l.458–487, required
for the foam category in F l.1213–1219. Embedded isotopy classes and their
composition are not asserted by this definition.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace BicoloredWeb

/-- Vertex-free boundary circles of a specified facet color
(BHPW l.458–487). -/
abbrev CircleOf (W : BicoloredWeb) (red : Bool) :=
  {c : W.Circle // W.redCircle c = red}

instance (W : BicoloredWeb) (red : Bool) : Fintype (W.CircleOf red) := Fintype.ofFinite _

instance (B C : Type) [Finite B] [Finite C] [IsEmpty B] [IsEmpty C] (red : Bool) :
    IsEmpty ((BicoloredWeb.circles B C).CircleOf red) :=
  ⟨fun c => Sum.elim isEmptyElim isEmptyElim c.val⟩

end BicoloredWeb

namespace FacetCorners

variable {W : BicoloredWeb} {I : BindingIntervals W} {red : Bool}

/-- All cut-facet boundary circles of the given color. A circular binding
contributes two blue circles or one red circle. Intervals and regular web
edges contribute the cycles of their boundary permutation
(BHPW l.458–487, 730–747). -/
abbrev Boundary (C : FacetCorners W I red) (BindingCircle : Type) :=
  (BindingCircle × FacetSide red) ⊕ (W.CircleOf red ⊕ C.Circle)

instance (C : FacetCorners W I red) (K : Type) [Finite K] :
    Fintype (C.Boundary K) := Fintype.ofFinite _

end FacetCorners

/-- An abstract oriented prefoam with both binding circles and binding
intervals. The web cyclic orders and the ordered blue binding sides are
retained. Realizability as an embedded foam in the ball is separate
(BHPW l.458–487; F l.1213–1219). -/
structure WebPrefoam (W : BicoloredWeb) where
  /-- Oriented interval bindings ending at every web vertex. -/
  intervals : BindingIntervals W
  /-- Internal circular bindings. -/
  BindingCircle : Type
  /-- There are finitely many circular bindings. -/
  [fintypeBindingCircle : Fintype BindingCircle]
  /-- Cut-facet boundary cycles, including all corners. -/
  corners : (red : Bool) → FacetCorners W intervals red
  /-- Connected oriented facet surfaces with all their boundary circles. -/
  surface : (red : Bool) → FacetSurface ((corners red).Boundary BindingCircle)
  /-- Dots are carried only by the blue connected components. -/
  dots : (surface false).Component → ℕ

attribute [instance] WebPrefoam.fintypeBindingCircle

namespace WebPrefoam

variable {W : BicoloredWeb} (F : WebPrefoam W)


/-- The cut blue surfaces, with their full boundary topological type
(BHPW l.458–487, 730–747). -/
def blueCutSurface := (F.surface false).toNilPreFoam

/-- The cut red surfaces, with their full boundary topological type
(BHPW l.458–487, 730–747). -/
def redCutSurface := (F.surface true).toNilPreFoam

/-- The Euler characteristic of a cut blue facet retains the boundary
circles formed through binding intervals and web edges
(BHPW (2.11), l.525–530; F l.1213–1219). -/
theorem blueCutSurface_eulerChar (K : (F.surface false).Component) :
    F.blueCutSurface.eulerChar K =
      2 - 2 * (F.surface false).genus K - (F.surface false).boundaryCount K :=
  (F.surface false).toNilPreFoam_eulerChar K

/-- The corresponding red cut-surface Euler characteristic
(BHPW l.458–487, 730–747; F l.1213–1219). -/
theorem redCutSurface_eulerChar (K : (F.surface true).Component) :
    F.redCutSurface.eulerChar K =
      2 - 2 * (F.surface true).genus K - (F.surface true).boundaryCount K :=
  (F.surface true).toNilPreFoam_eulerChar K

/-- The closed bicolored boundary, with no vertices, edges or circles
(BHPW l.463–464). -/
abbrev emptyWeb : BicoloredWeb := BicoloredWeb.circles Empty Empty

instance closedIntervalsIsEmpty (G : WebPrefoam emptyWeb) : IsEmpty G.intervals.Interval :=
  ⟨fun i => (G.intervals.endpoint (i, false)).elim⟩

instance closedSegmentsIsEmpty (G : WebPrefoam emptyWeb) (red : Bool) :
    IsEmpty (G.intervals.Segment red) :=
  ⟨Sum.elim (fun s => isEmptyElim s.1) (fun e => e.val.elim)⟩

/-- On an empty boundary every cut boundary circle is a circular binding.
This accounts for all cut circles when recovering the old closed model
(BHPW (2.23), l.730–747; F l.1213–1219). -/
def closedBoundaryEquiv (G : WebPrefoam emptyWeb) (red : Bool) :
    (G.corners red).Boundary G.BindingCircle ≃ G.BindingCircle × FacetSide red :=
  Equiv.sumEmpty _ _

/-- Forget the empty external boundary of an abstract closed web prefoam.
Its blue and red connected surfaces, genera, dots and circular bindings
are retained (BHPW (2.23), l.730–747; F l.1213–1219). -/
def toClosedPrefoam (G : WebPrefoam emptyWeb) : ClosedPrefoam where
  Binding := G.BindingCircle
  fintypeBinding := G.fintypeBindingCircle
  blue :=
    { Component := (G.surface false).Component
      fintypeComponent := (G.surface false).fintypeComponent
      genus := (G.surface false).genus
      boundary b := (G.surface false).boundary ((G.closedBoundaryEquiv false).symm b) }
  red :=
    { Component := (G.surface true).Component
      fintypeComponent := (G.surface true).fintypeComponent
      genus := (G.surface true).genus
      boundary b := (G.surface true).boundary ((G.closedBoundaryEquiv true).symm (b, ())) }
  dots := G.dots

/-- The unique circular-binding coordinate on a vertex-free closed cut
boundary. There are no omitted corner boundary circles
(BHPW (2.23), l.730–747). -/
def closedBoundary (K : Type) (red : Bool) :
    (FacetCorners.circles Empty Empty red).Boundary K → K × FacetSide red :=
  Sum.elim id isEmptyElim

/-- The old closed-prefoam model embeds in the model with corners.
All old facet and binding data are preserved
(BHPW (2.23), l.730–747; F l.1213–1219). -/
def ofClosedPrefoam (G : ClosedPrefoam) : WebPrefoam emptyWeb where
  intervals := FacetCorners.circlesIntervals Empty Empty
  BindingCircle := G.Binding
  fintypeBindingCircle := G.fintypeBinding
  corners := FacetCorners.circles Empty Empty
  surface red :=
    match red with
    | false =>
      { Component := G.blue.Component
        fintypeComponent := G.blue.fintypeComponent
        genus := G.blue.genus
        boundary b := G.blue.boundary (closedBoundary G.Binding false b) }
    | true =>
      { Component := G.red.Component
        fintypeComponent := G.red.fintypeComponent
        genus := G.red.genus
        boundary b := G.red.boundary (closedBoundary G.Binding true b).1 }
  dots := G.dots

/-- The new incidence model recovers each old closed prefoam exactly,
including its surface attachments and dots
(BHPW (2.23), l.730–747; F l.1213–1219). -/
@[simp] theorem toClosedPrefoam_ofClosedPrefoam (G : ClosedPrefoam) :
    (ofClosedPrefoam G).toClosedPrefoam = G := by
  cases G
  rfl

/-- Closed evaluation of the model with corners, through the full
circular-binding contraction of BHPW (2.23), l.730–747.
There are no binding intervals on an empty boundary
(F l.1213–1219). -/
def closedEval (R : Type*) [CommRing R] (G : WebPrefoam emptyWeb) : Coeff R :=
  G.toClosedPrefoam.eval R

/-- Closed evaluation agrees with the previously defined Blanchet
evaluation, over the full equivariant coefficient ring
(BHPW (2.23), l.730–747; F l.1213–1219). -/
@[simp] theorem closedEval_ofClosedPrefoam (R : Type*) [CommRing R] (G : ClosedPrefoam) :
    (ofClosedPrefoam G).closedEval R = G.eval R := by
  simp [closedEval]

end WebPrefoam

end ExoticS4.Gl2.Blanchet
