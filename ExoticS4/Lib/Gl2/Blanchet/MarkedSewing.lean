module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCutSurface

/-!
# Sewing marked regular intervals of web prefoams

Select disjoint regular pieces after inserting marked boundary points,
and keep whole regular circles separate. The actual sewn cut surfaces
have the quotient facet components, original genera through the exact
Euler formula, and summed blue dots. Binding sides cannot be selected.
This is the cut-surface part of the boundary-point adapter required by
BHPW (2.18)–(2.19), l.597–620, and F l.1213–1219, 1272–1283.
Identification with a prescribed external web is not asserted here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open WebPrefoam.MarkedBoundary

/-- A specified set of disjoint regular sewing intervals and whole
regular sewing circles in two marked rounded boundaries. Successive
selected pieces are excluded because the sewn intervals are disjoint
as closed intervals (BHPW (2.18)–(2.19), l.597–620). -/
structure MarkedSewing {W V : BicoloredWeb} (F : WebPrefoam W) (G : WebPrefoam V)
    (red : Bool) where
  /-- Whole regular sewing circles. -/
  Circle : Type
  /-- Finitely many whole circles are sewn. -/
  [fintypeCircle : Fintype Circle]
  /-- Disjoint regular sewing intervals. -/
  Interval : Type
  /-- Finitely many intervals are sewn. -/
  [fintypeInterval : Fintype Interval]
  /-- First-side whole circles. -/
  circleLeft : Circle ↪ W.CircleOf red
  /-- Second-side whole circles. -/
  circleRight : Circle ↪ V.CircleOf red
  /-- Marked points on the first regular boundary. -/
  marksLeft : Regular red circleLeft → ℕ
  /-- Marked points on the second regular boundary. -/
  marksRight : Regular red circleRight → ℕ
  /-- First-side selected regular pieces. -/
  intervalLeft : Interval ↪ RegularPiece F red circleLeft marksLeft
  /-- Second-side selected regular pieces. -/
  intervalRight : Interval ↪ RegularPiece G red circleRight marksRight
  /-- Selected closed intervals have disjoint endpoints on the first boundary. -/
  separatedLeft : ∀ a b, next F red circleLeft marksLeft (intervalLeft a).val ≠ (intervalLeft b).val
  /-- Selected closed intervals have disjoint endpoints on the second boundary. -/
  separatedRight : ∀ a b,
    next G red circleRight marksRight (intervalRight a).val ≠ (intervalRight b).val

attribute [instance] MarkedSewing.fintypeCircle MarkedSewing.fintypeInterval

namespace MarkedSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- The ordered binding sides are finite (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- The original corner segments are finite (BHPW l.458–487). -/
local instance (P : BicoloredWeb) (H : WebPrefoam P) :
    Fintype (H.intervals.Segment red) := Fintype.ofFinite _

/-- First-side regular subdivision is finite (BHPW (2.19), l.616–620). -/
local instance : Fintype (Segment F red D.circleLeft D.marksLeft) := Fintype.ofFinite _
/-- Second-side regular subdivision is finite (BHPW (2.19), l.616–620). -/
local instance : Fintype (Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

/-- The marked first-side cut surface, with all old genera and
boundary attachments retained (BHPW (2.18)–(2.19), l.597–620). -/
abbrev leftSurface := surface F red D.circleLeft D.marksLeft

/-- The second-side cut surface before reflection and sewing
(BHPW (2.18)–(2.20), l.597–627). -/
abbrev rightSurface := surface G red D.circleRight D.marksRight

/-- Include just the selected first-side regular pieces in the full
cut-boundary permutation (BHPW (2.19), l.616–620). -/
def leftPiece : D.Interval ↪ Segment F red D.circleLeft D.marksLeft :=
  D.intervalLeft.trans (Function.Embedding.subtype _)

/-- Include just the selected second-side regular pieces in the full
cut-boundary permutation (BHPW (2.19), l.616–620). -/
def rightPiece : D.Interval ↪ Segment G red D.circleRight D.marksRight :=
  D.intervalRight.trans (Function.Embedding.subtype _)

/-- Sewn boundary continuation, with the second cut boundary reflected
(BHPW (2.18)–(2.20), l.597–627). -/
abbrev sewnNext := PartialSewing.next (next F red D.circleLeft D.marksLeft)
  (next G red D.circleRight D.marksRight) D.leftPiece D.rightPiece

/-- Actual connected cut facets under the specified regular interval
and circle identifications (BHPW (2.18)–(2.19), l.597–620). -/
abbrev Facet := PartialSewing.Component D.leftPiece D.rightPiece D.leftSurface D.rightSurface

/-- The class of an original facet in the actual sewn surface
(BHPW (2.18)–(2.19), l.597–620). -/
def facetClass : (F.surface red).Component ⊕ (G.surface red).Component → D.Facet :=
  PartialSewing.component D.leftPiece D.rightPiece D.leftSurface D.rightSurface

/-- All actual remaining cut-boundary circles, including circles
formed through marked regular pieces (BHPW (2.19), l.616–620). -/
abbrev Boundary := PartialSewing.Boundary
  (p := next F red D.circleLeft D.marksLeft) (q := next G red D.circleRight D.marksRight)
  D.leftPiece D.rightPiece (B := F.BindingCircle × FacetSide red)
    (D := G.BindingCircle × FacetSide red)

/-- The sewn cut surface has a constructed nonnegative integral genus
on each actual component. No Euler-bound or genus hypothesis is supplied
(BHPW (2.18)–(2.19), l.597–620). -/
def sewnSurface : FacetSurface D.Boundary :=
  PartialSewing.sew D.leftPiece D.rightPiece D.leftSurface D.rightSurface

/-- The exact componentwise Euler formula uses the original facets,
subtracts one per selected interval, and zero per selected whole circle
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219). -/
theorem sewnSurface_eulerChar (K : D.Facet) :
    D.sewnSurface.toNilPreFoam.eulerChar K =
      PartialSewing.facetSum D.leftPiece D.rightPiece D.leftSurface D.rightSurface
        (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar K -
      PartialSewing.intervalCount D.leftPiece D.rightPiece D.leftSurface D.rightSurface K := by
  have hl : D.leftSurface.toNilPreFoam.eulerChar = (F.surface red).toNilPreFoam.eulerChar :=
    funext (surface_eulerChar F red D.circleLeft D.marksLeft)
  have hr : D.rightSurface.toNilPreFoam.eulerChar = (G.surface red).toNilPreFoam.eulerChar :=
    funext (surface_eulerChar G red D.circleRight D.marksRight)
  simpa only [PartialSewing.eulerChar, hl, hr, sewnSurface] using
    PartialSewing.sew_eulerChar D.leftPiece D.rightPiece D.leftSurface D.rightSurface K

/-- Every old ordered first-side circular binding retains its actual
sewn facet attachment (BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem sewnSurface_boundary_left (b : F.BindingCircle) (s : FacetSide red) :
    D.sewnSurface.boundary (.inl (.inl (b, s))) =
      D.facetClass (.inl ((F.surface red).boundary (.inl (b, s)))) := rfl

/-- Every old ordered second-side circular binding retains its actual
sewn facet attachment (BHPW Figure 1, l.478–487, (2.19), l.616–620). -/
theorem sewnSurface_boundary_right (b : G.BindingCircle) (s : FacetSide red) :
    D.sewnSurface.boundary (.inl (.inr (b, s))) =
      D.facetClass (.inr ((G.surface red).boundary (.inl (b, s)))) := rfl

/-- After crossing a selected first-side interval, boundary continuation
reaches an unselected segment. Disjointness on the second surface is
used here (BHPW (2.18)–(2.19), l.597–620). -/
theorem next_left_not_selected (e : D.Interval) :
    D.sewnNext (.inl (D.leftPiece e)) ∉ Set.range (D.leftPiece.sumMap D.rightPiece) := by
  rw [show D.sewnNext (.inl (D.leftPiece e)) =
    .inr ((next G red D.circleRight D.marksRight).symm (D.rightPiece e)) from
      by simp [sewnNext, PartialSewing.next]]
  rintro ⟨a | b, h⟩
  · exact Sum.inl_ne_inr h
  · have hh := congrArg (next G red D.circleRight D.marksRight) (Sum.inr.inj h)
    exact D.separatedRight b e (hh.trans
      ((next G red D.circleRight D.marksRight).apply_symm_apply (D.rightPiece e)))

/-- After crossing a selected second-side interval, boundary continuation
reaches an unselected segment. Disjointness on the first surface is
used here (BHPW (2.18)–(2.19), l.597–620). -/
theorem next_right_not_selected (e : D.Interval) :
    D.sewnNext (.inr (D.rightPiece e)) ∉ Set.range (D.leftPiece.sumMap D.rightPiece) := by
  rw [show D.sewnNext (.inr (D.rightPiece e)) =
    .inl (next F red D.circleLeft D.marksLeft (D.leftPiece e)) from
      by simp [sewnNext, PartialSewing.next]]
  rintro ⟨a | b, h⟩
  · exact D.separatedLeft e a (Sum.inl.inj h).symm
  · exact Sum.inr_ne_inl h

/-- Every sewn interval occurrence is followed by an actual unsewn
segment; suppressing the sewing symbols therefore loses no cut circle
(BHPW (2.18)–(2.19), l.597–620). -/
theorem next_selected_not_selected (e : D.Interval ⊕ D.Interval) :
    D.sewnNext ((D.leftPiece.sumMap D.rightPiece) e) ∉
      Set.range (D.leftPiece.sumMap D.rightPiece) :=
  match e with
  | .inl a => D.next_left_not_selected a
  | .inr b => D.next_right_not_selected b

variable (Dblue : MarkedSewing F G false)

/-- Dots add on each actual sewn blue facet
(BHPW l.458–464, (2.18)–(2.19), l.597–620). -/
def dots : Dblue.Facet → ℕ :=
  PartialSewing.facetSum Dblue.leftPiece Dblue.rightPiece Dblue.leftSurface Dblue.rightSurface
    F.dots G.dots

/-- Sewing retains the total number of blue dots, including dots on
facets disjoint from the selected common boundary
(BHPW l.458–464, (2.18)–(2.19), l.597–620). -/
theorem sum_dots : ∑ K, Dblue.dots K = ∑ a, F.dots a + ∑ b, G.dots b :=
  PartialSewing.sum_facetSum Dblue.leftPiece Dblue.rightPiece Dblue.leftSurface Dblue.rightSurface
    F.dots G.dots

end MarkedSewing

end ExoticS4.Gl2.Blanchet
