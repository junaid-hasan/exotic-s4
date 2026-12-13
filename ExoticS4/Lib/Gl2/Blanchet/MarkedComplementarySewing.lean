module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCoarsenedSurfaces
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryEndpoints
public import ExoticS4.Lib.Gl2.Blanchet.FacetGraphRelabeling

/-!
# Actual complementary marked sewing in each color

Construct the actual two-color cut-surface sewings from the complete
complementary interval and circle selections. Their connected facet
quotients agree with the contracted presentations on every original
facet. Shared cyclically ordered trivalent flags across both colors
are not yet assembled (BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Actual finite whole complementary circles (BHPW l.430–432, 616–627). -/
local instance complementaryMarkedCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Actual finite maximal complementary intervals (BHPW l.616–627, 774). -/
local instance complementaryMarkedIntervalFintype : Fintype (D.ComplementaryInterval red) :=
  Fintype.ofFinite _

/-- The actual complementary marked sewing on both actual prefoam
boundaries in one color. All original circle cuts and separation
conditions have been constructed (BHPW l.430–432, 616–627, 774). -/
def complementaryMarkedSewing : MarkedSewing G.reverse H red where
  Circle := D.ComplementaryCircle red
  Interval := D.ComplementaryInterval red
  circleLeft := D.complementaryExteriorCircle red
  circleRight := D.complementaryClosingCircle h H red
  marksLeft := D.complementaryExteriorCoarsenedMarks red
  marksRight := D.complementaryClosingCoarsenedMarks h H red
  intervalLeft := D.complementaryExteriorSelection red
  intervalRight := D.complementaryClosingSelection h H red
  separatedLeft := D.complementaryExteriorSelection_separated red
  separatedRight := D.complementaryClosingSelection_separated h H red

/-- Finite ordered binding sides (BHPW Figure 1, l.478–487). -/
local instance complementaryMarkedSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite actual exterior marked pieces (BHPW l.616–627). -/
local instance complementaryMarkedLeftFintype : Fintype
    (Segment G.reverse red (D.complementaryMarkedSewing h H red).circleLeft
      (D.complementaryMarkedSewing h H red).marksLeft) := Fintype.ofFinite _
/-- Finite actual closing marked pieces (BHPW l.616–627). -/
local instance complementaryMarkedRightFintype : Fintype
    (Segment H red (D.complementaryMarkedSewing h H red).circleRight
      (D.complementaryMarkedSewing h H red).marksRight) := Fintype.ofFinite _
/-- Finite retained exterior interfaces (BHPW l.616–627). -/
local instance complementaryMarkedLeftInterfaceFintype :
    Fintype {x // ¬ D.ComplementaryRegular red x} := Fintype.ofFinite _
/-- Finite retained closing interfaces (BHPW l.616–627). -/
local instance complementaryMarkedRightInterfaceFintype :
    Fintype {x // ¬ D.ComplementaryTestRegular h H red x} := Fintype.ofFinite _
/-- Actual original reflected boundary indexing (BHPW l.478–487, 621–627). -/
local instance complementaryMarkedReverseBoundaryFintype :
    Fintype ((G.reverse.corners red).Boundary G.reverse.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite G.reverse.BindingCircle
/-- Actual original closing boundary indexing (BHPW l.478–487, 616–627). -/
local instance complementaryMarkedClosingBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- Each actual original exterior interval or whole-circle attachment
agrees with the contracted presentation (BHPW l.616–627, 728–740). -/
theorem complementaryMarkedSewing_leftFacet
    (x : D.ComplementaryInterval red ⊕ D.ComplementaryCircle red) :
    PartialSewing.leftFacet (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).leftSurface x =
      PartialSewing.leftFacet (D.complementaryLeftSelection red)
        (D.complementaryLeftSurface red) x := by
  cases x with
  | inl a => exact D.complementaryExteriorSelection_facet red a
  | inr c => exact D.complementaryExteriorCoarsenedSurface_circle red c

/-- Each actual arbitrary closing attachment agrees with the
contracted presentation (BHPW l.616–627, 728–740). -/
theorem complementaryMarkedSewing_rightFacet
    (x : D.ComplementaryInterval red ⊕ D.ComplementaryCircle red) :
    PartialSewing.rightFacet (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).rightSurface x =
      PartialSewing.rightFacet (D.complementaryRightSelection h H red)
        (D.complementaryRightSurface h H red) x := by
  cases x with
  | inl a => exact D.complementaryClosingSelection_facet h H red a
  | inr c => exact D.complementaryClosingCoarsenedSurface_circle h H red c

/-- The actual complementary marked sewing has exactly the connected
facets of the contracted complementary surface
(BHPW l.597–627, 728–740, 774). -/
def complementaryMarkedFacetEquiv : (D.complementaryMarkedSewing h H red).Facet ≃
    (D.complementaryCutSurface h H red).Component :=
  FacetGraph.relabel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (D.complementaryMarkedSewing_leftFacet h H red)
    (D.complementaryMarkedSewing_rightFacet h H red)

/-- The connected-facet bijection preserves every actual original
exterior and closing facet class (BHPW l.478–487, 597–627, 728–740). -/
theorem complementaryMarkedFacetEquiv_class
    (v : (G.reverse.surface red).Component ⊕ (H.surface red).Component) :
    D.complementaryMarkedFacetEquiv h H red
        ((D.complementaryMarkedSewing h H red).facetClass v) =
      PartialSewing.component (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) v := by
  cases v <;> rfl

/-- The actual original facets in corresponding components agree
exactly (BHPW l.597–627, 728–740). -/
theorem complementaryMarkedFacetClass_iff
    (v : (G.reverse.surface red).Component ⊕ (H.surface red).Component)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    (D.complementaryMarkedSewing h H red).facetClass v = K ↔
      PartialSewing.component (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) v = D.complementaryMarkedFacetEquiv h H red K := by
  exact (D.complementaryMarkedFacetEquiv h H red).injective.eq_iff.symm.trans
    (iff_of_eq (congrArg (fun v => v = D.complementaryMarkedFacetEquiv h H red K)
      (D.complementaryMarkedFacetEquiv_class h H red v)))

open Classical in
/-- All additive original facet contributions are retained component
by component, including Euler contributions and blue dots
(BHPW l.458–464, 597–627, 728–740). -/
theorem complementaryMarkedFacetSum {A : Type} [AddCommMonoid A]
    (f : (G.reverse.surface red).Component → A) (g : (H.surface red).Component → A)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    PartialSewing.facetSum (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).leftSurface
        (D.complementaryMarkedSewing h H red).rightSurface f g K =
      PartialSewing.facetSum (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) f g (D.complementaryMarkedFacetEquiv h H red K) :=
  Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _)
    (fun v => D.complementaryMarkedFacetClass_iff h H red v K)) _ _ (fun _ => rfl)

/-- Each maximal complementary interval contributes exactly once to
the same sewn component in both presentations
(BHPW l.597–627, 728–740). -/
theorem complementaryMarkedIntervalCount (K : (D.complementaryMarkedSewing h H red).Facet) :
    PartialSewing.intervalCount (D.complementaryMarkedSewing h H red).leftPiece
        (D.complementaryMarkedSewing h H red).rightPiece
        (D.complementaryMarkedSewing h H red).leftSurface
        (D.complementaryMarkedSewing h H red).rightSurface K =
      PartialSewing.intervalCount (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) (D.complementaryMarkedFacetEquiv h H red K) := by
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)
  intro a
  exact (D.complementaryMarkedFacetClass_iff h H red
    (.inl (PartialSewing.leftFacet (D.complementaryMarkedSewing h H red).leftPiece
      (D.complementaryMarkedSewing h H red).leftSurface (.inl a))) K).trans
    (iff_of_eq (congrArg (fun v =>
      PartialSewing.component (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) (.inl v) = D.complementaryMarkedFacetEquiv h H red K)
      (D.complementaryMarkedSewing_leftFacet h H red (.inl a))))

/-- Corresponding connected facets of the actual marked sewing and
contracted complementary cut surface have the same Euler characteristic.
Boundary counts are still required to identify their genera
(BHPW l.597–627, 728–740, 774). -/
theorem complementaryMarkedSewing_eulerChar
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    (D.complementaryMarkedSewing h H red).sewnSurface.toNilPreFoam.eulerChar K =
      (D.complementaryCutSurface h H red).toNilPreFoam.eulerChar
        (D.complementaryMarkedFacetEquiv h H red K) := by
  have he := (D.complementaryMarkedSewing h H red).sewnSurface_eulerChar K
  simp only [funext (WebPrefoam.reverse_surface_eulerChar G red)] at he
  exact he.trans ((congrArg₂ (fun (a : ℤ) (b : ℕ) => a - b)
    (D.complementaryMarkedFacetSum h H red (G.surface red).toNilPreFoam.eulerChar
      (H.surface red).toNilPreFoam.eulerChar K)
    (D.complementaryMarkedIntervalCount h H red K)).trans
      (D.complementaryCutSurface_eulerChar h H red _).symm)

/-- The actual complementary marked sewing retains the same blue-dot
sum on every corresponding connected facet (BHPW l.458–464, 728–740). -/
theorem complementaryMarkedSewing_dots
    (K : (D.complementaryMarkedSewing h H false).Facet) :
    (D.complementaryMarkedSewing h H false).dots K =
      D.complementaryCutDots h H (D.complementaryMarkedFacetEquiv h H false K) :=
  D.complementaryMarkedFacetSum h H false G.dots H.dots K

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
