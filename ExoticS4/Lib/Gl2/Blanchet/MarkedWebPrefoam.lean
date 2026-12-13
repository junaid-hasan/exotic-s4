module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedOutputBoundary

/-!
# Prefoam composition along common webs with boundary points

Assemble the actual continued external web, interval and circular
bindings, ordered boundary attachments, sewn facet surfaces and summed
blue dots. No output prefoam, boundary comparison, or genus condition is
assumed (BHPW Figure 1, l.458–487, (2.18)–(2.20), l.597–627,
(2.23), l.728–740; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {red : Bool}
  (D : MarkedSewing F G red)

/-- Finite ordered sides (BHPW Figure 1, l.478–487). -/
local instance markedPrefoamSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first marked boundary (BHPW l.616–620). -/
local instance markedPrefoamLeftFintype : Fintype (Segment F red D.circleLeft D.marksLeft) :=
  Fintype.ofFinite _
/-- Finite second marked boundary (BHPW l.616–620). -/
local instance markedPrefoamRightFintype : Fintype (Segment G red D.circleRight D.marksRight) :=
  Fintype.ofFinite _

/-- Each retained first-side binding occurrence has its original sewn
facet attachment (BHPW Figure 1, l.478–487, 597–620). -/
theorem remainingFacet_bindingLeft (s : F.intervals.Interval × FacetSide red) :
    D.remainingFacet (D.originalBindingPiece (.inl s)).val =
      D.facetClass (.inl (F.segmentFacet red (.inl s))) := by
  rw [remainingFacet, D.remainingSurface_boundary]
  change D.facetClass (.inl (D.leftSurface.boundary
    (.inr (.inr ⟦bindingPiece F red D.circleLeft D.marksLeft s⟧)))) = _
  rw [show D.leftSurface.boundary
      (.inr (.inr ⟦bindingPiece F red D.circleLeft D.marksLeft s⟧)) =
        F.segmentFacet red (.inl s) from
    surface_boundary_segment F red D.circleLeft D.marksLeft (.inl s) 0]

/-- Each retained second-side binding occurrence has its original sewn
facet attachment (BHPW Figure 1, l.478–487, 597–620). -/
theorem remainingFacet_bindingRight (s : G.intervals.Interval × FacetSide red) :
    D.remainingFacet (D.originalBindingPiece (.inr s)).val =
      D.facetClass (.inr (G.segmentFacet red (.inl s))) := by
  rw [remainingFacet, D.remainingSurface_boundary]
  change D.facetClass (.inr (D.rightSurface.boundary
    (.inr (.inr ⟦bindingPiece G red D.circleRight D.marksRight s⟧)))) = _
  rw [show D.rightSurface.boundary
      (.inr (.inr ⟦bindingPiece G red D.circleRight D.marksRight s⟧)) =
        G.segmentFacet red (.inl s) from
    surface_boundary_segment G red D.circleRight D.marksRight (.inl s) 0]

end ExoticS4.Gl2.Blanchet.MarkedSewing

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G)

/-- Finite composite circular bindings (BHPW l.478–487, 728–740). -/
local instance compositeBindingFintype : Fintype D.CompositeBindingCircle := Fintype.ofFinite _

/-- Finite ordered sides (BHPW Figure 1, l.478–487). -/
local instance compositeSideFintype (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite first marked boundary (BHPW l.616–620). -/
local instance compositeLeftFintype (red : Bool) : Fintype (WebPrefoam.MarkedBoundary.Segment F red
    (D.sewing red).circleLeft (D.sewing red).marksLeft) := Fintype.ofFinite _
/-- Finite second marked boundary (BHPW l.616–620). -/
local instance compositeRightFintype (red : Bool) : Fintype (WebPrefoam.MarkedBoundary.Segment G red
    (D.sewing red).circleRight (D.sewing red).marksRight) := Fintype.ofFinite _
/-- Finite retained boundary circles (BHPW l.616–620). -/
local instance compositeRegularBoundaryFintype (red : Bool) :
    Fintype (D.sewing red).RegularBoundary :=
  Fintype.ofFinite _
/-- Use the actual prefoam boundary indexing (BHPW l.478–487, 616–620). -/
local instance compositeOutputBoundaryFintype (red : Bool) :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite D.CompositeBindingCircle

/-- Every continued ordered binding cycle has exactly its actual sewn
facet attachment (BHPW Figure 1, l.478–487, 597–627, 728–740). -/
theorem regularSurface_boundary_continuedCycle (h : D.Compatible) (red : Bool)
    (c : D.ContinuedBinding) (s : FacetSide red) :
    (D.sewing red).regularSurface.boundary (.inr (.inl (D.continuedCycle red h s c))) =
      D.continuedAttachment h red s c := by
  induction c using Quot.inductionOn with
  | h i =>
    cases i with
    | inl i =>
      change (D.sewing red).regularSurface.boundary
        (.inr (.inl ⟦(D.sewing red).originalBindingPiece (.inl (i, s))⟧)) = _
      rw [(D.sewing red).regularSurface_boundary_binding,
        (D.sewing red).remainingFacet_bindingLeft]
      rfl
    | inr j =>
      change (D.sewing red).regularSurface.boundary
        (.inr (.inl ⟦(D.sewing red).originalBindingPiece (.inr (j, s))⟧)) = _
      rw [(D.sewing red).regularSurface_boundary_binding,
        (D.sewing red).remainingFacet_bindingRight]
      rfl

/-- The first old circular binding keeps every ordered attachment
(BHPW Figure 1, l.478–487, 728–740). -/
theorem outputSurface_bindingLeft (h : D.Compatible) (red : Bool)
    (b : F.BindingCircle) (s : FacetSide red) :
    (D.outputSurface red h).boundary (.inl (.inl b, s)) =
      (D.sewing red).facetClass (.inl ((F.surface red).boundary (.inl (b, s)))) := rfl

/-- The second old circular binding keeps every ordered attachment
(BHPW Figure 1, l.478–487, 728–740). -/
theorem outputSurface_bindingRight (h : D.Compatible) (red : Bool)
    (b : G.BindingCircle) (s : FacetSide red) :
    (D.outputSurface red h).boundary (.inl (.inr (.inl b), s)) =
      (D.sewing red).facetClass (.inr ((G.surface red).boundary (.inl (b, s)))) := rfl

/-- A newly closed binding retains the actual attachment of each of
its ordered sides (BHPW Figure 1, l.478–487, 728–740). -/
theorem outputSurface_bindingClosed (h : D.Compatible) (red : Bool)
    (c : D.ClosedContinuedBinding) (s : FacetSide red) :
    (D.outputSurface red h).boundary (.inl (.inr (.inr c), s)) =
      D.continuedAttachment h red s c.val :=
  D.regularSurface_boundary_continuedCycle h red c.val s

/-- A regular output circle attaches to the facet containing its actual
regular pieces (BHPW l.430–432, 616–620, 728–740). -/
theorem outputSurface_regularCircle (h : D.Compatible) (red : Bool)
    (c : D.outputWeb.CircleOf red) :
    (D.outputSurface red h).boundary (.inr (.inl c)) =
      (D.sewing red).regularCircleFacet (D.outputCircleEquiv red c) :=
  (D.sewing red).regularSurface_boundary_circle _

/-- An output corner cycle retains the actual facet attachment of each
ordered open continued binding side (BHPW l.478–487, 616–627). -/
theorem outputSurface_cornerSide (h : D.Compatible) (red : Bool)
    (c : D.OpenContinuedBinding) (s : FacetSide red) :
    (D.outputSurface red h).boundary (.inr (.inr ⟦Sum.inl (c, s)⟧)) =
      D.continuedAttachment h red s c.val :=
  D.regularSurface_boundary_continuedCycle h red c.val s

/-- At an external interface, each continued ordered side attaches to
its actual retained original binding occurrence (BHPW l.478–487, 616–627). -/
theorem continuedAttachment_external (h : D.Compatible) (red terminal : Bool)
    (x : D.ExternalOriginalSide red terminal) :
    D.continuedAttachment h red (D.externalSideAt red terminal x).2
      (D.externalSideAt red terminal x).1.val =
    (D.sewing red).remainingFacet ((D.sewing red).originalBindingPiece
      ((D.externalOriginalSideEquiv red terminal x).val)).val := by
  have he := congrArg (fun z : D.ContinuedBinding × FacetSide red =>
    D.continuedAttachment h red z.2 z.1) (D.externalSideAt_component red terminal x)
  rw [he]
  cases x with
  | inl x => exact ((D.sewing red).remainingFacet_bindingLeft x.val).symm
  | inr x => exact ((D.sewing red).remainingFacet_bindingRight x.val).symm

/-- Every actual continued regular interval retains the sewn facet of
its initial piece (BHPW Figure 1, l.478–487, 616–627). -/
theorem initialSide_facet (h : D.Compatible) (red : Bool)
    (s : D.OpenContinuedBinding × FacetSide red) :
    (D.sewing red).remainingFacet (D.initialSideEquiv red s).val.val =
      D.continuedAttachment h red s.2 s.1.val := by
  obtain ⟨x, rfl⟩ := D.externalSideAt_bijective red true |>.surjective s
  have hs : D.initialSideEquiv red (D.externalSideAt red true x) =
      D.regularInitialEquiv red x := by
    change (D.regularInitialEquiv red)
      ((D.externalSideEquiv red true).symm ((D.externalSideEquiv red true) x)) = _
    rw [Equiv.symm_apply_apply]
  rw [hs, D.continuedAttachment_external]
  have hf := (D.sewing red).remainingFacet_next
    (RegularContinuation.before (D.sewing red).remainingNext (D.sewing red).IsRegular
      (D.regularInitialEquiv red x)).val
  simp only [RegularContinuation.before, Equiv.apply_symm_apply] at hf
  rw [← D.before_regularInitialEquiv red x]
  exact hf

/-- The output corner circle of every actual regular interval retains
its actual sewn facet attachment (BHPW Figure 1, l.478–487, 616–627). -/
theorem outputSurface_cornerEdge (h : D.Compatible) (red : Bool)
    (e : {e : D.outputWeb.Edge // D.outputWeb.redEdge e = red}) :
    (D.outputSurface red h).boundary (.inr (.inr ⟦Sum.inr e⟧)) =
      (D.sewing red).remainingFacet (D.outputEdgeEquiv red e).val.val := by
  obtain ⟨s, rfl⟩ := (D.outputEdgeAfterEquiv red).surjective e
  have hc : (⟦Sum.inr (D.outputEdgeAfterEquiv red s)⟧ : (D.outputCorners red).Circle) =
      ⟦Sum.inl s⟧ := (D.outputCorners red).circle_next (.inl s)
  rw [hc, D.outputSurface_cornerSide]
  have he : D.outputEdgeEquiv red (D.outputEdgeAfterEquiv red s) =
      D.initialSideEquiv red s := by
    simp only [outputEdgeAfterEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [he]
  exact (D.initialSide_facet h red s).symm

/-- Actual composition of prefoams along a marked common web with
boundary points. The output web, ordered bindings, facets, nonnegative
genera and dots are all constructed (BHPW l.458–487, 597–627, 728–740;
F l.1213–1219, 1272–1283). -/
def webPrefoam (h : D.Compatible) : WebPrefoam D.outputWeb where
  intervals := D.outputIntervals
  BindingCircle := D.CompositeBindingCircle
  corners := D.outputCorners
  surface red := D.outputSurface red h
  dots := (D.sewing false).dots

/-- The constructed prefoam uses its own boundary indexing
(BHPW Figure 1, l.478–487, 616–620). -/
local instance compositePrefoamBoundaryFintype (h : D.Compatible) (red : Bool) :
    Fintype (((D.webPrefoam h).corners red).Boundary (D.webPrefoam h).BindingCircle) :=
  ((D.webPrefoam h).corners red).instFintypeBoundaryOfFinite (D.webPrefoam h).BindingCircle

/-- The composed prefoam retains every actual sewn facet genus
(BHPW (2.18)–(2.19), l.597–620). -/
@[simp] theorem webPrefoam_genus (h : D.Compatible) (red : Bool) (K : (D.sewing red).Facet) :
    ((D.webPrefoam h).surface red).genus K = (D.sewing red).sewnSurface.genus K := rfl

/-- The actual componentwise Euler formula for the output prefoam:
original genera are retained, with one correction per common regular
interval and zero per common whole circle (BHPW l.597–620). -/
theorem webPrefoam_eulerChar (h : D.Compatible) (red : Bool) (K : (D.sewing red).Facet) :
    ((D.webPrefoam h).surface red).toNilPreFoam.eulerChar K =
      PartialSewing.facetSum (D.sewing red).leftPiece (D.sewing red).rightPiece
        (D.sewing red).leftSurface (D.sewing red).rightSurface
        (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar K -
      PartialSewing.intervalCount (D.sewing red).leftPiece (D.sewing red).rightPiece
        (D.sewing red).leftSurface (D.sewing red).rightSurface K :=
  (D.outputSurface_eulerChar red h K).trans ((D.sewing red).sewnSurface_eulerChar K)

/-- Each actual composed blue facet has the existing sum of its
original blue dots (BHPW l.458–464, 597–620). -/
@[simp] theorem webPrefoam_dots (h : D.Compatible) (K : (D.sewing false).Facet) :
    (D.webPrefoam h).dots K = (D.sewing false).dots K := rfl

/-- Open-web composition retains the total blue dot count, including
facets disjoint from the common web (BHPW l.458–464, 597–620). -/
theorem webPrefoam_sum_dots (h : D.Compatible) :
    ∑ K, (D.webPrefoam h).dots K = ∑ a, F.dots a + ∑ b, G.dots b :=
  (D.sewing false).sum_dots

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
