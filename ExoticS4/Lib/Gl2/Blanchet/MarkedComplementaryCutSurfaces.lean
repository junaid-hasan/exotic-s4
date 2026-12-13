module

public import ExoticS4.Lib.Gl2.Blanchet.ContractedCutSurface
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryTests

/-!
# The actual cut surfaces for complementary marked sewing

Suppress only internal marks of the exterior's maximal complementary
intervals. Reflect that cut surface and match its intervals and whole
circles to an arbitrary actual closing prefoam. The original facets and
genera are retained; no genus bound or proposed sewn surface is supplied
(BHPW l.597–627, 728–774; F l.1213–1219).

This constructs the per-color cut-surface sewing data. The common
trivalent flags and ordered blue sides still have to be assembled into
a complementary `MarkedWebSewing`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Maximal regular intervals in the actual complementary support
(BHPW l.616–620, 774). -/
abbrev ComplementaryInterval :=
  Initial (D.complementaryInputNext red) (D.ComplementaryRegular red)

/-- Every actual whole complementary regular circle (BHPW l.430–432, 616–620). -/
abbrev ComplementaryCircle :=
  Circle (D.complementaryInputNext red) (D.ComplementaryRegular red)

/-- Finite ordered cut-facet sides (BHPW l.478–487). -/
local instance complementaryCutSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite original exterior corner segments (BHPW l.616–620). -/
local instance complementaryCutExteriorFintype :
    Fintype (G.intervals.Segment red) := Fintype.ofFinite _
/-- Finite original test corner segments (BHPW l.616–620). -/
local instance complementaryCutTestFintype :
    Fintype (H.intervals.Segment red) := Fintype.ofFinite _
/-- Finite retained exterior interfaces (BHPW l.616–620). -/
local instance complementaryCutLeftInterfaceFintype :
    Fintype {x // ¬ D.ComplementaryRegular red x} := Fintype.ofFinite _
/-- Finite retained test interfaces (BHPW l.616–620). -/
local instance complementaryCutRightInterfaceFintype :
    Fintype {x // ¬ D.ComplementaryTestRegular h H red x} := Fintype.ofFinite _
/-- Finitely many complementary whole circles (BHPW l.430–432, 616–620). -/
local instance complementaryCutCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Finitely many complementary intervals (BHPW l.616–620). -/
local instance complementaryCutIntervalFintype : Fintype (D.ComplementaryInterval red) :=
  Fintype.ofFinite _
/-- Finitely many complementary test circles (BHPW l.616–620). -/
local instance complementaryCutTestCircleFintype :
    Fintype (Circle (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :=
  Fintype.ofFinite _

/-- Retained exterior cut-boundary circles include both ordered binding
sides and the whole circles used in the first sewing (BHPW l.616–627). -/
abbrev ComplementaryLeftRetained :=
  (G.BindingCircle × FacetSide red) ⊕ (D.sewing red).Circle

/-- Retained test cut-boundary circles (BHPW l.616–627). -/
abbrev ComplementaryRightRetained := (H.BindingCircle × FacetSide red) ⊕ Empty

/-- Original exterior cut surface, with no change of facet or genus
(BHPW l.616–627, 728–740). -/
def complementaryLeftOriginal :
    FacetSurface (D.ComplementaryLeftRetained red ⊕
      BoundaryCycles (D.complementaryInputNext red)) :=
  (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).reindexBoundary
    (Equiv.sumAssoc _ _ _)

/-- Original actual closing-test cut surface (BHPW l.616–627, 728–740). -/
def complementaryRightOriginal :
    FacetSurface (D.ComplementaryRightRetained H red ⊕
      BoundaryCycles (D.complementaryTestNext H red)) :=
  (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).reindexBoundary
    (Equiv.sumAssoc _ _ _)

/-- Reflect the exterior after suppressing only its internal complementary
marks; all whole complementary circles remain explicit (BHPW l.616–627, 774). -/
def complementaryLeftSurface :
    FacetSurface (D.ComplementaryLeftRetained red ⊕ (D.ComplementaryCircle red ⊕
      BoundaryCycles (contractedNext (D.complementaryInputNext red)
        (D.ComplementaryRegular red)).symm)) :=
  reverseContractedSurface (D.complementaryInputNext red) (D.ComplementaryRegular red)
    (D.complementaryLeftOriginal red)

/-- Suppress internal complementary marks in the arbitrary actual closing
test and index whole circles by their original exterior components
(BHPW l.616–627, 774). -/
def complementaryRightSurface :
    FacetSurface (D.ComplementaryRightRetained H red ⊕ (D.ComplementaryCircle red ⊕
      BoundaryCycles (contractedNext (D.complementaryTestNext H red)
        (D.ComplementaryTestRegular h H red)))) :=
  (contractedSurface (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
    (D.complementaryRightOriginal H red)).reindexBoundary
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (D.complementaryTestCircleEquiv h H red) (Equiv.refl _)))

/-- Select the reflected maximal complementary intervals, one symbol
per interval (BHPW l.616–627, 774). -/
def complementaryLeftSelection : D.ComplementaryInterval red ↪
    ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red) :=
  contractedSelection (D.complementaryInputNext red) (D.ComplementaryRegular red)

/-- Select exactly the corresponding maximal intervals in the actual
closing test (BHPW l.616–627, 774). -/
def complementaryRightSelection : D.ComplementaryInterval red ↪
    ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red) :=
  (D.complementaryTestIntervalEquiv h H red).toEmbedding.trans
    (contractedSelection (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))

/-- The reflected exterior selection is separated after suppression of
internal marks (BHPW l.616–627, 774). -/
theorem complementaryLeftSelection_separated (a b : D.ComplementaryInterval red) :
    (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm
      (D.complementaryLeftSelection red a) ≠ D.complementaryLeftSelection red b :=
  contractedSelection_reverse_separated _ _ a b

/-- The arbitrary closing-test selection is also separated, without
assuming a separated residual marking (BHPW l.616–627, 774). -/
theorem complementaryRightSelection_separated (a b : D.ComplementaryInterval red) :
    contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
      (D.complementaryRightSelection h H red a) ≠ D.complementaryRightSelection h H red b :=
  contractedSelection_separated _ _ (D.complementaryTestIntervalEquiv h H red a)
    (D.complementaryTestIntervalEquiv h H red b)

/-- Sew the actual reflected exterior cut surface to the actual closing
test along all maximal complementary intervals and whole circles. The
actual facet quotient and every nonnegative genus are constructed
(BHPW l.597–627, 728–774; F l.1213–1219). -/
def complementaryCutSurface :
    FacetSurface (PartialSewing.Boundary (D.complementaryLeftSelection red)
      (D.complementaryRightSelection h H red)
      (p := (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm)
      (q := contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
      (B := D.ComplementaryLeftRetained red) (D := D.ComplementaryRightRetained H red)) :=
  PartialSewing.sew (D.complementaryLeftSelection red) (D.complementaryRightSelection h H red)
    (D.complementaryLeftSurface red) (D.complementaryRightSurface h H red)

/-- Original closing-test boundary indexing (BHPW l.478–487, 616–620). -/
local instance complementaryCutTestBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- The reflected and contracted exterior retains every original genus
(BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryLeftSurface_genus (K : (G.surface red).Component) :
    (D.complementaryLeftSurface red).genus K = (G.surface red).genus K := rfl

/-- Every actual closing-test genus is retained (BHPW l.616–627, 728–740). -/
@[simp] theorem complementaryRightSurface_genus (K : (H.surface red).Component) :
    (D.complementaryRightSurface h H red).genus K = (H.surface red).genus K := rfl

/-- Every exterior facet has its original Euler characteristic before
complementary sewing (BHPW l.616–627, 728–740). -/
theorem complementaryLeftSurface_eulerChar (K : (G.surface red).Component) :
    (D.complementaryLeftSurface red).toNilPreFoam.eulerChar K =
      (G.surface red).toNilPreFoam.eulerChar K :=
  (reverseContractedSurface_eulerChar (D.complementaryInputNext red)
    (D.ComplementaryRegular red) (D.complementaryLeftOriginal red) K).trans
    (((surface G red (D.sewing red).circleRight (D.sewing red).marksRight).reindexBoundary_eulerChar
      (Equiv.sumAssoc _ _ _) K).trans
        (surface_eulerChar G red (D.sewing red).circleRight (D.sewing red).marksRight K))

/-- Every test facet has its original Euler characteristic before
complementary sewing (BHPW l.616–627, 728–740). -/
theorem complementaryRightSurface_eulerChar (K : (H.surface red).Component) :
    (D.complementaryRightSurface h H red).toNilPreFoam.eulerChar K =
      (H.surface red).toNilPreFoam.eulerChar K :=
  ((contractedSurface (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
    (D.complementaryRightOriginal H red)).reindexBoundary_eulerChar
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (D.complementaryTestCircleEquiv h H red) (Equiv.refl _))) K).trans
    ((contractedSurface_eulerChar (D.complementaryTestNext H red)
      (D.ComplementaryTestRegular h H red) (D.complementaryRightOriginal H red) K).trans
      (((surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).reindexBoundary_eulerChar
        (Equiv.sumAssoc _ _ _) K).trans
          (surface_eulerChar H red (D.subdivisionCircle red) (D.subdivisionMarks red) K)))

/-- The reflected complementary interval retains its original exterior
facet attachment (BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryLeftSurface_interval (a : D.ComplementaryInterval red) :
    (D.complementaryLeftSurface red).boundary
        (.inr (.inr ⟦D.complementaryLeftSelection red a⟧)) =
      (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
        (.inr (.inr ⟦a.val.val⟧)) :=
  reverseContractedSurface_interval _ _ (D.complementaryLeftOriginal red) a

/-- The actual complementary test interval retains its actual closing
facet attachment (BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryRightSurface_interval (a : D.ComplementaryInterval red) :
    (D.complementaryRightSurface h H red).boundary
        (.inr (.inr ⟦D.complementaryRightSelection h H red a⟧)) =
      (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦(D.complementaryTestIntervalEquiv h H red a).val.val⟧)) :=
  contractedSurface_interval _ _ (D.complementaryRightOriginal H red)
    (D.complementaryTestIntervalEquiv h H red a)

/-- Every reflected whole complementary circle keeps its original
exterior facet attachment (BHPW l.430–432, 616–627, 728–740). -/
theorem complementaryLeftSurface_circle
    (u : (suppressionNext (D.complementaryInputNext red)
      (D.ComplementaryRegular red)).traceLoop) :
    (D.complementaryLeftSurface red).boundary (.inr (.inl ⟦u⟧)) =
      (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
        (.inr (.inr ⟦u.val.val⟧)) :=
  reverseContractedSurface_circle _ _ (D.complementaryLeftOriginal red) u

/-- Every whole complementary circle in the actual closing test keeps
its actual test-facet attachment (BHPW l.430–432, 616–627, 728–740). -/
theorem complementaryRightSurface_circle
    (u : (suppressionNext (D.complementaryTestNext H red)
      (D.ComplementaryTestRegular h H red)).traceLoop) :
    (D.complementaryRightSurface h H red).boundary
        (.inr (.inl ((D.complementaryTestCircleEquiv h H red).symm ⟦u⟧))) =
      (surface H red (D.subdivisionCircle red) (D.subdivisionMarks red)).boundary
        (.inr (.inr ⟦u.val.val⟧)) :=
  (congrArg (fun c => (contractedSurface (D.complementaryTestNext H red)
    (D.ComplementaryTestRegular h H red) (D.complementaryRightOriginal H red)).boundary
      (.inr (.inl c))) ((D.complementaryTestCircleEquiv h H red).apply_symm_apply ⟦u⟧)).trans
        (contractedSurface_circle _ _ (D.complementaryRightOriginal H red) u)

/-- Every component of the complementary cut sewing has the exact Euler
formula: sum the original exterior and test Euler characteristics and
subtract one per maximal complementary interval, zero per whole circle
(BHPW l.597–627, 728–774; F l.1213–1219). -/
theorem complementaryCutSurface_eulerChar
    (K : (D.complementaryCutSurface h H red).Component) :
    (D.complementaryCutSurface h H red).toNilPreFoam.eulerChar K =
      PartialSewing.facetSum (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) (G.surface red).toNilPreFoam.eulerChar
        (H.surface red).toNilPreFoam.eulerChar K -
      PartialSewing.intervalCount (D.complementaryLeftSelection red)
        (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
        (D.complementaryRightSurface h H red) K := by
  have hl := funext (D.complementaryLeftSurface_eulerChar red)
  have hr := funext (D.complementaryRightSurface_eulerChar h H red)
  simpa only [complementaryCutSurface, PartialSewing.eulerChar, hl, hr] using
    PartialSewing.sew_eulerChar (D.complementaryLeftSelection red)
      (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
      (D.complementaryRightSurface h H red) K

/-- Blue dots on the actual complementary sewn components are the sums
of the original exterior and closing-test dots (BHPW l.458–464, 728–740). -/
def complementaryCutDots : (D.complementaryCutSurface h H false).Component → ℕ :=
  PartialSewing.facetSum (D.complementaryLeftSelection false)
    (D.complementaryRightSelection h H false) (D.complementaryLeftSurface false)
    (D.complementaryRightSurface h H false) G.dots H.dots

/-- Complementary cut sewing retains all exterior and test dots,
including facets disjoint from its sewing components (BHPW l.458–464, 728–740). -/
theorem complementaryCutDots_sum :
    ∑ K, D.complementaryCutDots h H K = ∑ a, G.dots a + ∑ b, H.dots b :=
  PartialSewing.sum_facetSum (D.complementaryLeftSelection false)
    (D.complementaryRightSelection h H false) (D.complementaryLeftSurface false)
    (D.complementaryRightSurface h H false) G.dots H.dots

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
