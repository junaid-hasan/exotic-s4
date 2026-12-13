module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedFlattenBoundary

/-!
# Connected sewn facets under flattened subdivision

Both independently subdivided boundaries retain their original facet
attachments. The constructed connected-component equivalence preserves
all original contributions, the exact interval count, Euler
characteristics and dots (BHPW l.458–464, 597–620;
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
local instance flattenFacetSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first-side marked pieces (BHPW l.616–620). -/
local instance flattenFacetLeftFintype (k : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft k) := Fintype.ofFinite _
/-- Finite second-side marked pieces (BHPW l.616–620). -/
local instance flattenFacetRightFintype (k : Regular red D.circleRight → ℕ) :
    Fintype (Segment G red D.circleRight k) := Fintype.ofFinite _

/-- Every selected interval and whole circle retains its first-side
original facet (BHPW l.597–620). -/
theorem flatten_leftFacet (i : D.Interval ⊕ D.Circle) :
    PartialSewing.leftFacet D.leftPiece D.leftSurface i =
      PartialSewing.leftFacet (D.flatten m n hm hn).leftPiece
        (D.flatten m n hm hn).leftSurface i := by
  cases i with
  | inl i => exact (surface_flattenSegment F red D.circleLeft D.marksLeft m
      (RegularSubdivision.first (extraCount F red D.circleLeft D.marksLeft m)
        (D.intervalLeft i).val)).symm
  | inr _ => rfl

/-- Every selected interval and whole circle retains its second-side
original facet (BHPW l.597–620). -/
theorem flatten_rightFacet (i : D.Interval ⊕ D.Circle) :
    PartialSewing.rightFacet D.rightPiece D.rightSurface i =
      PartialSewing.rightFacet (D.flatten m n hm hn).rightPiece
        (D.flatten m n hm hn).rightSurface i := by
  cases i with
  | inl i => exact (surface_flattenSegment G red D.circleRight D.marksRight n
      (RegularSubdivision.first (extraCount G red D.circleRight D.marksRight n)
        (D.intervalRight i).val)).symm
  | inr _ => rfl

/-- The explicit equivalence of actual connected sewn facets after
flattening both original marked boundaries (BHPW l.597–620). -/
def flattenFacetEquiv : D.Facet ≃ (D.flatten m n hm hn).Facet :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (D.flatten_leftFacet m n hm hn) (D.flatten_rightFacet m n hm hn)

/-- Every original facet keeps its actual connected sewn component
(BHPW l.597–620). -/
@[simp] theorem flattenFacetEquiv_class
    (v : (F.surface red).Component ⊕ (G.surface red).Component) :
    D.flattenFacetEquiv m n hm hn (D.facetClass v) =
      (D.flatten m n hm hn).facetClass v := by
  cases v <;> rfl

/-- Original facets belong to exactly the corresponding flattened
connected component (BHPW l.597–620). -/
theorem flatten_facetClass_iff
    (v : (F.surface red).Component ⊕ (G.surface red).Component) (K : D.Facet) :
    D.facetClass v = K ↔ (D.flatten m n hm hn).facetClass v =
      D.flattenFacetEquiv m n hm hn K :=
  (D.flattenFacetEquiv m n hm hn).injective.eq_iff.symm.trans
    (iff_of_eq (congrArg (· = D.flattenFacetEquiv m n hm hn K)
      (D.flattenFacetEquiv_class m n hm hn v)))

open Classical in
/-- All original additive facet contributions survive flattening on
both sides (BHPW l.458–464, l.597–620). -/
theorem flatten_facetSum {A : Type} [AddCommMonoid A]
    (f : (F.surface red).Component → A) (g : (G.surface red).Component → A) (K : D.Facet) :
    PartialSewing.facetSum D.leftPiece D.rightPiece D.leftSurface D.rightSurface f g K =
      PartialSewing.facetSum (D.flatten m n hm hn).leftPiece
        (D.flatten m n hm hn).rightPiece (D.flatten m n hm hn).leftSurface
        (D.flatten m n hm hn).rightSurface f g (D.flattenFacetEquiv m n hm hn K) :=
  Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _)
    (fun v => D.flatten_facetClass_iff m n hm hn v K)) _ _ (fun _ => rfl)

/-- The actual sewing-interval count on each connected facet is
unchanged by flattening (BHPW (2.18)–(2.19), l.597–620). -/
theorem flatten_intervalCount (K : D.Facet) :
    PartialSewing.intervalCount D.leftPiece D.rightPiece D.leftSurface D.rightSurface K =
      PartialSewing.intervalCount (D.flatten m n hm hn).leftPiece
        (D.flatten m n hm hn).rightPiece (D.flatten m n hm hn).leftSurface
        (D.flatten m n hm hn).rightSurface (D.flattenFacetEquiv m n hm hn K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)
  exact fun a => (D.flatten_facetClass_iff m n hm hn
    (.inl (PartialSewing.leftFacet D.leftPiece D.leftSurface (.inl a))) K).trans
      (iff_of_eq (congrArg (fun v => (D.flatten m n hm hn).facetClass (.inl v) =
        D.flattenFacetEquiv m n hm hn K) (D.flatten_leftFacet m n hm hn (.inl a))))

/-- The componentwise Euler characteristic of the actual sewn surface
is invariant under flattening both inputs (BHPW l.597–620). -/
theorem flatten_eulerChar (K : D.Facet) :
    D.sewnSurface.toNilPreFoam.eulerChar K =
      (D.flatten m n hm hn).sewnSurface.toNilPreFoam.eulerChar
        (D.flattenFacetEquiv m n hm hn K) :=
  (D.sewnSurface_eulerChar K).trans
    ((congrArg₂ (fun (a : ℤ) (b : ℕ) => a - b)
      (D.flatten_facetSum m n hm hn
        (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar K)
      (D.flatten_intervalCount m n hm hn K)).trans
        ((D.flatten m n hm hn).sewnSurface_eulerChar _).symm)

/-- Blue-dot sums on every connected sewn facet survive arbitrary
extra regular subdivision away from selected interiors (BHPW l.458–464, l.597–620). -/
theorem flatten_dots {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
    (D : MarkedSewing F G false)
    (m : RegularPiece F false D.circleLeft D.marksLeft → ℕ)
    (n : RegularPiece G false D.circleRight D.marksRight → ℕ)
    (hm : ∀ i, m (D.intervalLeft i) = 0) (hn : ∀ i, n (D.intervalRight i) = 0)
    (K : D.Facet) :
    D.dots K = (D.flatten m n hm hn).dots (D.flattenFacetEquiv m n hm hn K) :=
  D.flatten_facetSum m n hm hn F.dots G.dots K

end ExoticS4.Gl2.Blanchet.MarkedSewing
