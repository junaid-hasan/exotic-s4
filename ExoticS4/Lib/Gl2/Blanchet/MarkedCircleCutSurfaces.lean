module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedCircleCutSewing

/-!
# Sewn cut surfaces are independent of regular circle cuts

The explicit conjugacy of boundary permutations gives every actual
boundary circle and its connected-facet attachment. Boundary counts and
the Euler formula then prove equality of the constructed genera. No
boundary-count or genus comparison is assumed
(BHPW l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red) (k : UnselectedCircle red D.circleLeft → ℕ)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance circleCutSurfaceFintype1 : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance circleCutSurfaceFintype2 : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance circleCutSurfaceFintype3 : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _

/-- Every actual sewn boundary circle survives a change of circle cuts
(BHPW l.597–620). -/
def shiftCircleCutsCycleEquiv : BoundaryCycles D.sewnNext ≃
    BoundaryCycles (D.shiftCircleCuts k).sewnNext :=
  BoundaryCycles.congr _ _
    (Equiv.sumCongr (circleCutShift F red D.circleLeft D.marksLeft k) (Equiv.refl _))
    (D.shiftCircleCuts_next k)

/-- The boundary comparison also retains all original ordered circular
binding sides (BHPW Figure 1, l.478–487, l.616–620). -/
def shiftCircleCutsBoundaryEquiv : D.Boundary ≃ (D.shiftCircleCuts k).Boundary :=
  Equiv.sumCongr (Equiv.refl _) (D.shiftCircleCutsCycleEquiv k)

/-- Each actual segment keeps its sewn connected-facet attachment after
a cut shift, including every ordered binding side (BHPW l.478–487, l.616–620). -/
theorem shiftCircleCuts_segmentFacet
    (x : Segment F red D.circleLeft D.marksLeft ⊕
      Segment G red D.circleRight D.marksRight) :
    D.shiftCircleCutsFacetEquiv k
      (PartialSewing.segmentFacet D.leftPiece D.rightPiece D.leftSurface D.rightSurface x) =
      PartialSewing.segmentFacet (D.shiftCircleCuts k).leftPiece
        (D.shiftCircleCuts k).rightPiece (D.shiftCircleCuts k).leftSurface
        (D.shiftCircleCuts k).rightSurface
        ((Equiv.sumCongr (circleCutShift F red D.circleLeft D.marksLeft k) (Equiv.refl _)) x) := by
  cases x with
  | inl x =>
    exact (D.shiftCircleCutsFacetEquiv_class k
      (.inl (D.leftSurface.boundary (.inr (.inr ⟦x⟧))))).trans
        (congrArg (fun c => (D.shiftCircleCuts k).facetClass (.inl c))
          (surface_circleCutShift F red D.circleLeft D.marksLeft k x).symm)
  | inr x => exact D.shiftCircleCutsFacetEquiv_class k _

/-- The constructed bijection preserves every actual boundary attachment,
rather than only the number of boundary circles (BHPW l.478–487, l.597–620). -/
theorem shiftCircleCuts_boundary (b : D.Boundary) :
    D.shiftCircleCutsFacetEquiv k (D.sewnSurface.boundary b) =
      (D.shiftCircleCuts k).sewnSurface.boundary (D.shiftCircleCutsBoundaryEquiv k b) := by
  rcases b with (b | b) | c
  · exact D.shiftCircleCutsFacetEquiv_class k _
  · exact D.shiftCircleCutsFacetEquiv_class k _
  · induction c using Quotient.inductionOn with
    | h x => exact D.shiftCircleCuts_segmentFacet k x

/-- The actual number of boundary circles on each sewn facet is independent
of every first-side regular circle cut (BHPW l.597–620). -/
theorem shiftCircleCuts_boundaryCount (K : D.Facet) :
    D.sewnSurface.boundaryCount K =
      (D.shiftCircleCuts k).sewnSurface.boundaryCount (D.shiftCircleCutsFacetEquiv k K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (D.shiftCircleCutsBoundaryEquiv k) ?_)
  intro b
  rw [← D.shiftCircleCuts_boundary k]
  exact (D.shiftCircleCutsFacetEquiv k).injective.eq_iff.symm

/-- The constructed nonnegative integral genus on every sewn facet is
independent of the circle cuts, by the actual Euler and boundary-count
comparisons (BHPW l.597–620). -/
theorem shiftCircleCuts_genus (K : D.Facet) :
    D.sewnSurface.genus K =
      (D.shiftCircleCuts k).sewnSurface.genus (D.shiftCircleCutsFacetEquiv k K) := by
  have h := D.sewnSurface.toNilPreFoam_eulerChar K
  have h' := (D.shiftCircleCuts k).sewnSurface.toNilPreFoam_eulerChar
    (D.shiftCircleCutsFacetEquiv k K)
  have he := D.shiftCircleCuts_eulerChar k K
  have hb := D.shiftCircleCuts_boundaryCount k K
  omega

/-- An actual TauCeti isomorphism of the sewn cut surfaces, with boundary
circles transported by the proved bijection (BHPW l.597–620). -/
def shiftCircleCutsSurfaceIso : D.sewnSurface.toNilPreFoam.Iso
    (((D.shiftCircleCuts k).sewnSurface.reindexBoundary
      (D.shiftCircleCutsBoundaryEquiv k)).toNilPreFoam) where
  component := D.shiftCircleCutsFacetEquiv k
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (D.shiftCircleCuts_genus k K).symm
  component_eq b := (D.shiftCircleCuts_boundary k b).symm
  twist_eq _ _ := rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

/-- Each actual blue facet retains its full sum of original dots after
changing circle cuts (BHPW l.458–464, l.597–620). -/
theorem shiftCircleCuts_dots {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
    (D : MarkedSewing F G false) (k : UnselectedCircle false D.circleLeft → ℕ)
    (K : D.Facet) :
    D.dots K = (D.shiftCircleCuts k).dots (D.shiftCircleCutsFacetEquiv k K) :=
  D.remarkLeft_facetSum D.marksLeft (D.cutShiftIntervals k)
    (D.cutShiftIntervals_separated k) (D.shiftCircleCuts_component k) F.dots G.dots K

end ExoticS4.Gl2.Blanchet.MarkedSewing
