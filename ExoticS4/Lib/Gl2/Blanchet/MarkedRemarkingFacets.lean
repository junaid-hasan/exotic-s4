module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedRemarking
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# Connected facets under changes of marked regular positions

When every selected interval stays on its original regular component,
re-marking preserves the actual connected cut-facet quotient, all additive
original facet contributions and the componentwise Euler correction
(BHPW (2.18)–(2.19), l.597–620; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)
  (n : Regular red D.circleLeft → ℕ)
  (ι : D.Interval ↪ RegularPiece F red D.circleLeft n)
  (hsep : ∀ a b, next F red D.circleLeft n (ι a).val ≠ (ι b).val)
  (hcomp : ∀ i, (regularPieceEquiv F red D.circleLeft n (ι i)).1 =
    (regularPieceEquiv F red D.circleLeft D.marksLeft (D.intervalLeft i)).1)

/-- The actual finite original ordered binding sides (BHPW l.478–487). -/
local instance remarkingSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _

/-- The actual finite first-side marked positions (BHPW l.616–620). -/
local instance remarkingLeftSegmentFintype (m : Regular red D.circleLeft → ℕ) :
    Fintype (Segment F red D.circleLeft m) := Fintype.ofFinite _

/-- The actual finite second-side marked positions (BHPW l.616–620). -/
local instance remarkingRightSegmentFintype :
    Fintype (Segment G red D.circleRight D.marksRight) := Fintype.ofFinite _

include hcomp

/-- Every selected interval and whole circle has the same original
first-side cut facet after re-marking (BHPW l.597–620). -/
theorem remarkLeft_leftFacet (x : D.Interval ⊕ D.Circle) :
    PartialSewing.leftFacet D.leftPiece D.leftSurface x =
      PartialSewing.leftFacet (D.remarkLeft n ι hsep).leftPiece
        (D.remarkLeft n ι hsep).leftSurface x := by
  cases x with
  | inl i =>
    exact (attachment_regularPiece F red D.circleLeft D.marksLeft (D.intervalLeft i)).trans
      ((congrArg (componentFacet F red D.circleLeft) (hcomp i).symm).trans
        (attachment_regularPiece F red D.circleLeft n (ι i)).symm)
  | inr c => rfl

/-- The constructed bijection of actual connected cut facets retains
both original facet families (BHPW l.597–620). -/
def remarkLeftFacetEquiv : D.Facet ≃ (D.remarkLeft n ι hsep).Facet :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (D.remarkLeft_leftFacet n ι hsep hcomp) (fun _ => rfl)

/-- Every original facet class is preserved by the quotient bijection
(BHPW l.597–620). -/
theorem remarkLeftFacetEquiv_class
    (v : (F.surface red).Component ⊕ (G.surface red).Component) :
    D.remarkLeftFacetEquiv n ι hsep hcomp (D.facetClass v) =
      (D.remarkLeft n ι hsep).facetClass v := by
  cases v <;> rfl

/-- The quotient bijection detects exactly the same original facet classes
(BHPW l.597–620). -/
theorem remarkLeft_facetClass_iff
    (v : (F.surface red).Component ⊕ (G.surface red).Component) (K : D.Facet) :
    D.facetClass v = K ↔ (D.remarkLeft n ι hsep).facetClass v =
      D.remarkLeftFacetEquiv n ι hsep hcomp K := by
  rw [← D.remarkLeftFacetEquiv_class n ι hsep hcomp,
    (D.remarkLeftFacetEquiv n ι hsep hcomp).injective.eq_iff]

open Classical in
/-- All additive contributions from original facets are preserved on
the corresponding actual connected cut facets (BHPW l.597–620). -/
theorem remarkLeft_facetSum {A : Type} [AddCommMonoid A]
    (f : (F.surface red).Component → A) (g : (G.surface red).Component → A) (K : D.Facet) :
    PartialSewing.facetSum D.leftPiece D.rightPiece D.leftSurface D.rightSurface f g K =
      PartialSewing.facetSum (D.remarkLeft n ι hsep).leftPiece
        (D.remarkLeft n ι hsep).rightPiece (D.remarkLeft n ι hsep).leftSurface
        (D.remarkLeft n ι hsep).rightSurface f g (D.remarkLeftFacetEquiv n ι hsep hcomp K) :=
  Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _)
    (fun v => D.remarkLeft_facetClass_iff n ι hsep hcomp v K)) _ _ (fun _ => rfl)

/-- The actual sewing intervals in corresponding components are bijective;
every interval still contributes exactly one to the Euler correction
(BHPW (2.18)–(2.19), l.597–620). -/
theorem remarkLeft_intervalCount (K : D.Facet) :
    PartialSewing.intervalCount D.leftPiece D.rightPiece D.leftSurface D.rightSurface K =
      PartialSewing.intervalCount (D.remarkLeft n ι hsep).leftPiece
        (D.remarkLeft n ι hsep).rightPiece (D.remarkLeft n ι hsep).leftSurface
        (D.remarkLeft n ι hsep).rightSurface (D.remarkLeftFacetEquiv n ι hsep hcomp K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)
  intro a
  exact (D.remarkLeft_facetClass_iff n ι hsep hcomp
    (.inl (PartialSewing.leftFacet D.leftPiece D.leftSurface (.inl a))) K).trans
      (iff_of_eq (congrArg (fun v => (D.remarkLeft n ι hsep).facetClass (.inl v) =
        D.remarkLeftFacetEquiv n ι hsep hcomp K)
        (D.remarkLeft_leftFacet n ι hsep hcomp (.inl a))))

/-- The actual componentwise Euler characteristic is invariant under
re-marking that retains original regular components
(BHPW (2.18)–(2.19), l.597–620). -/
theorem remarkLeft_eulerChar (K : D.Facet) :
    D.sewnSurface.toNilPreFoam.eulerChar K =
      (D.remarkLeft n ι hsep).sewnSurface.toNilPreFoam.eulerChar
        (D.remarkLeftFacetEquiv n ι hsep hcomp K) :=
  (D.sewnSurface_eulerChar K).trans
    ((congrArg₂ (fun (a : ℤ) (b : ℕ) => a - b)
      (D.remarkLeft_facetSum n ι hsep hcomp
        (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar K)
      (D.remarkLeft_intervalCount n ι hsep hcomp K)).trans
        ((D.remarkLeft n ι hsep).sewnSurface_eulerChar _).symm)

end ExoticS4.Gl2.Blanchet.MarkedSewing
