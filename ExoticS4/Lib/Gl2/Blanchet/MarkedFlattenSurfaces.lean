module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenFacets

/-!
# Sewn cut-surface isomorphisms after flattening

The actual boundary-circle bijection preserves every ordered binding
side and every boundary attachment. Boundary counts and the independently
computed genera consequently agree, giving a cut-surface isomorphism
(BHPW Figure 1, l.478–487, (2.18)–(2.19), l.597–620;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (m : RegularPiece F red D.circleLeft D.marksLeft → ℕ)
  (n : RegularPiece G red D.circleRight D.marksRight → ℕ)
  (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance flattenSurfaceSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance flattenSurfaceLeftFintype (k : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft k) := Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance flattenSurfaceRightFintype (k : Regular red D.circleRight → ℕ) :
    Fintype (Segment G red D.circleRight k) := Fintype.ofFinite _

/-- Every flattened actual segment has the sewn facet of its original
occurrence (BHPW l.478–487, l.597–620). -/
theorem flatten_segmentFacet (x : RegularSubdivision.Segment (D.extraMarks m n)) :
    D.flattenFacetEquiv m n hm hn
      (PartialSewing.segmentFacet D.leftPiece D.rightPiece D.leftSurface D.rightSurface x.1) =
      PartialSewing.segmentFacet (D.flatten m n hm hn).leftPiece
        (D.flatten m n hm hn).rightPiece (D.flatten m n hm hn).leftSurface
        (D.flatten m n hm hn).rightSurface (D.flattenAllSegment m n hm hn x) := by
  rcases x with ⟨x | y, i⟩
  · exact (D.flattenFacetEquiv_class m n hm hn
      (.inl (D.leftSurface.boundary (.inr (.inr ⟦x⟧))))).trans
      (congrArg (fun c => (D.flatten m n hm hn).facetClass (.inl c))
        (surface_flattenSegment F red D.circleLeft D.marksLeft m ⟨x, i⟩).symm)
  · exact (D.flattenFacetEquiv_class m n hm hn
      (.inr (D.rightSurface.boundary (.inr (.inr ⟦y⟧))))).trans
      (congrArg (fun c => (D.flatten m n hm hn).facetClass (.inr c))
        (surface_flattenSegment G red D.circleRight D.marksRight n ⟨y, i⟩).symm)

/-- All actual sewn boundaries after flattening correspond to the
original sewn boundaries; old ordered circular-binding sides stay fixed
(BHPW Figure 1, l.478–487, l.597–620). -/
def flattenBoundaryEquiv : (D.flatten m n hm hn).Boundary ≃ D.Boundary :=
  Equiv.sumCongr (Equiv.refl _) (D.flattenCircleEquiv m n hm hn)

/-- The explicit boundary comparison preserves every actual sewn
facet attachment (BHPW l.478–487, l.597–620). -/
theorem flatten_boundary (b : (D.flatten m n hm hn).Boundary) :
    D.flattenFacetEquiv m n hm hn (D.sewnSurface.boundary (D.flattenBoundaryEquiv m n hm hn b)) =
      (D.flatten m n hm hn).sewnSurface.boundary b := by
  rcases b with (b | c) | c
  · exact D.flattenFacetEquiv_class m n hm hn _
  · exact D.flattenFacetEquiv_class m n hm hn _
  · induction c using Quotient.inductionOn with
    | h y =>
      obtain ⟨x, rfl⟩ := (D.flattenAllSegment m n hm hn).surjective y
      change D.flattenFacetEquiv m n hm hn (D.sewnSurface.boundary
        (.inr (D.flattenCircleEquiv m n hm hn ⟦D.flattenAllSegment m n hm hn x⟧))) = _
      rw [D.flattenCircleEquiv_mk m n hm hn]
      exact D.flatten_segmentFacet m n hm hn x

/-- Every corresponding connected facet has the same actual number
of cut-boundary circles after flattening (BHPW l.597–620). -/
theorem flatten_boundaryCount (K : D.Facet) :
    D.sewnSurface.boundaryCount K =
      (D.flatten m n hm hn).sewnSurface.boundaryCount (D.flattenFacetEquiv m n hm hn K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (D.flattenBoundaryEquiv m n hm hn).symm ?_)
  intro b
  rw [← D.flatten_boundary m n hm hn, Equiv.apply_symm_apply]
  exact (D.flattenFacetEquiv m n hm hn).injective.eq_iff.symm

/-- The independently constructed nonnegative genus is unchanged on
every actual connected sewn facet (BHPW l.597–620). -/
theorem flatten_genus (K : D.Facet) :
    D.sewnSurface.genus K =
      (D.flatten m n hm hn).sewnSurface.genus (D.flattenFacetEquiv m n hm hn K) := by
  have h := D.sewnSurface.toNilPreFoam_eulerChar K
  have h' := (D.flatten m n hm hn).sewnSurface.toNilPreFoam_eulerChar
    (D.flattenFacetEquiv m n hm hn K)
  have he := D.flatten_eulerChar m n hm hn K
  have hb := D.flatten_boundaryCount m n hm hn K
  omega

/-- An actual TauCeti cut-surface isomorphism after inserting arbitrary
extra regular marks outside the selected interval interiors and flattening
both original boundaries (BHPW l.597–620). -/
def flattenSurfaceIso : D.sewnSurface.toNilPreFoam.Iso
    (((D.flatten m n hm hn).sewnSurface.reindexBoundary
      (D.flattenBoundaryEquiv m n hm hn).symm).toNilPreFoam) where
  component := D.flattenFacetEquiv m n hm hn
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (D.flatten_genus m n hm hn K).symm
  component_eq b :=
    (D.flatten_boundary m n hm hn ((D.flattenBoundaryEquiv m n hm hn).symm b)).symm.trans
      (congrArg (fun c => D.flattenFacetEquiv m n hm hn (D.sewnSurface.boundary c))
        ((D.flattenBoundaryEquiv m n hm hn).apply_symm_apply b))
  twist_eq _ _ := rfl

end ExoticS4.Gl2.Blanchet.MarkedSewing
