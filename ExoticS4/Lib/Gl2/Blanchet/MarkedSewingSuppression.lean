module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewing

/-!
# Suppressing the marked regular sewing symbols

Each sewn interval symbol is a subdivision of the remaining cut boundary.
Disjointness makes its next segment unsewn, so suppression retains all
actual cut-boundary circles. Reindexing the sewn surface by this proved
bijection retains each actual connected facet, genus and attachment
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- The ordered binding sides are finite (BHPW Figure 1, l.478–487). -/
local instance : Fintype (FacetSide red) := Fintype.ofFinite _
/-- First-side regular subdivision is finite (BHPW (2.19), l.616–620). -/
local instance : Fintype (Segment F red D.circleLeft D.marksLeft) := Fintype.ofFinite _
/-- Second-side regular subdivision is finite (BHPW (2.19), l.616–620). -/
local instance : Fintype (Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

/-- The marked segment occurrences before suppression
(BHPW (2.18)–(2.19), l.597–620). -/
abbrev AllSegment := Segment F red D.circleLeft D.marksLeft ⊕
  Segment G red D.circleRight D.marksRight

/-- The two occurrences of every selected regular sewing interval
(BHPW (2.18)–(2.19), l.597–620). -/
abbrev selection : D.Interval ⊕ D.Interval ↪ D.AllSegment := D.leftPiece.sumMap D.rightPiece

/-- Actual unsewn segments, including every ordered binding side and
all unselected regular pieces (BHPW (2.19), l.616–620). -/
abbrev RemainingSegment := {x : D.AllSegment // x ∉ Set.range D.selection}

open Classical in
/-- Partition the actual segment occurrences into those remaining and
those that only mark the sewn intervals (BHPW (2.19), l.616–620). -/
def partition : D.RemainingSegment ⊕ (D.Interval ⊕ D.Interval) ≃ D.AllSegment :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective D.selection D.selection.injective)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun x => x ∈ Set.range D.selection)))

/-- A retained segment is included as its original actual occurrence
(BHPW (2.19), l.616–620). -/
@[simp] theorem partition_inl (x : D.RemainingSegment) : D.partition (.inl x) = x.val := rfl

/-- Each selected interval occurrence is included at its actual old
position (BHPW (2.19), l.616–620). -/
@[simp] theorem partition_inr (x : D.Interval ⊕ D.Interval) :
    D.partition (.inr x) = D.selection x := rfl

/-- The sewn boundary successor with the selected symbols separated
for suppression (BHPW (2.19), l.616–620). -/
abbrev suppressionNext := D.partition.symm.permCongr D.sewnNext

/-- Separating the symbols changes no actual boundary step
(BHPW (2.19), l.616–620). -/
theorem partition_next (x : D.RemainingSegment ⊕ (D.Interval ⊕ D.Interval)) :
    D.partition (D.suppressionNext x) = D.sewnNext (D.partition x) := by
  simp [suppressionNext, Equiv.permCongr_apply]

/-- Every selected sewing symbol exits immediately to an unsewn
segment. This uses disjointness on both original boundaries
(BHPW (2.18)–(2.19), l.597–620). -/
theorem suppressionNext_exits (x : D.Interval ⊕ D.Interval) :
    (D.suppressionNext (.inr x)).isLeft = true := by
  cases hx : D.suppressionNext (.inr x) with
  | inl a => rfl
  | inr y =>
    have hs : D.sewnNext (D.selection x) = D.selection y := by
      simpa only [hx, partition_inr] using (D.partition_next (.inr x)).symm
    exact (D.next_selected_not_selected x ⟨y, hs.symm⟩).elim

/-- The first-return successor on the actual unsewn segments
(BHPW (2.19), l.616–620). -/
abbrev remainingNext := D.suppressionNext.trace

/-- Suppression of the selected sewing symbols retains every actual
cut-boundary circle. No cycle equivalence is assumed as input
(BHPW (2.18)–(2.19), l.597–620). -/
def remainingCircleEquiv : BoundaryCycles D.sewnNext ≃ BoundaryCycles D.remainingNext :=
  (Quotient.congr D.partition.symm (fun _ _ =>
    (Equiv.Perm.sameCycle_permCongr D.sewnNext D.partition.symm).symm)).trans
      (BoundaryTrace.circleEquivOfExiting D.suppressionNext D.suppressionNext_exits)

/-- Each retained actual segment belongs to its same cut-boundary
circle after suppression (BHPW (2.19), l.616–620). -/
@[simp] theorem remainingCircleEquiv_mk (x : D.RemainingSegment) :
    D.remainingCircleEquiv ⟦x.val⟧ = ⟦x⟧ := by
  have hp : D.partition.symm x.val = .inl x :=
    (Equiv.symm_apply_eq _).mpr (D.partition_inl x).symm
  simp [remainingCircleEquiv, hp]

/-- The remaining boundary circles, including old circular-binding
sides and the actual cycles on unsewn segments
(BHPW (2.19), l.616–620, (2.23), l.730–740). -/
abbrev RemainingBoundary :=
  ((F.BindingCircle × FacetSide red) ⊕ (G.BindingCircle × FacetSide red)) ⊕
    BoundaryCycles D.remainingNext

/-- The actual sewn cut surface after suppressing its regular sewing
symbols. Its connected facets and genera are retained
(BHPW (2.18)–(2.19), l.597–620). -/
def remainingSurface : FacetSurface D.RemainingBoundary :=
  D.sewnSurface.reindexBoundary (Equiv.sumCongr (Equiv.refl _) D.remainingCircleEquiv.symm)

/-- Suppression retains the constructed nonnegative genus on each
actual sewn facet (BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem remainingSurface_genus (K : D.Facet) :
    D.remainingSurface.genus K = D.sewnSurface.genus K := rfl

/-- Suppression preserves the number of actual boundary circles on
each sewn facet (BHPW (2.18)–(2.19), l.597–620). -/
theorem remainingSurface_boundaryCount (K : D.Facet) :
    D.remainingSurface.boundaryCount K = D.sewnSurface.boundaryCount K :=
  D.sewnSurface.reindexBoundary_boundaryCount
    (Equiv.sumCongr (Equiv.refl _) D.remainingCircleEquiv.symm) K

/-- The exact sewn Euler characteristic survives suppression of
regular sewing symbols (BHPW (2.18)–(2.19), l.597–620). -/
theorem remainingSurface_eulerChar (K : D.Facet) :
    D.remainingSurface.toNilPreFoam.eulerChar K = D.sewnSurface.toNilPreFoam.eulerChar K :=
  D.sewnSurface.reindexBoundary_eulerChar
    (Equiv.sumCongr (Equiv.refl _) D.remainingCircleEquiv.symm) K

/-- Every unsewn regular piece or ordered binding side retains its
actual sewn facet attachment (BHPW Figure 1, l.478–487,
(2.18)–(2.19), l.597–620). -/
theorem remainingSurface_boundary (x : D.RemainingSegment) :
    D.remainingSurface.boundary (.inr ⟦x⟧) = D.sewnSurface.boundary (.inr ⟦x.val⟧) := by
  exact congrArg (fun c => D.sewnSurface.boundary (.inr c))
    ((Equiv.symm_apply_eq _).mpr (D.remainingCircleEquiv_mk x).symm)

/-- Suppression retains each old first-side ordered circular binding
and its actual facet attachment (BHPW Figure 1, l.478–487,
(2.19), l.616–620). -/
theorem remainingSurface_boundary_left (b : F.BindingCircle) (s : FacetSide red) :
    D.remainingSurface.boundary (.inl (.inl (b, s))) =
      D.facetClass (.inl ((F.surface red).boundary (.inl (b, s)))) := rfl

/-- Suppression retains each old second-side ordered circular binding
and its actual facet attachment (BHPW Figure 1, l.478–487,
(2.19), l.616–620). -/
theorem remainingSurface_boundary_right (b : G.BindingCircle) (s : FacetSide red) :
    D.remainingSurface.boundary (.inl (.inr (b, s))) =
      D.facetClass (.inr ((G.surface red).boundary (.inl (b, s)))) := rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing
