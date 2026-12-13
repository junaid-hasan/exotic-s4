module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryGlobalSewnBoundary
public import ExoticS4.Lib.Gl2.Blanchet.ContractedBoundaryAttachments
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedPrefoam

/-!
# Facet attachments of the sewn complementary boundary bijection

Compare the original facets at every global boundary representative,
including reflected exterior pieces, closing pieces and restored old
whole circles (BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Finite ordered binding sides (BHPW l.478–487). -/
local instance globalBoundarySideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite exterior corner segments (BHPW l.616–627). -/
local instance globalBoundaryExteriorFintype : Fintype (G.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite closing corner segments (BHPW l.616–627). -/
local instance globalBoundaryClosingFintype : Fintype (H.intervals.Segment red) :=
  Fintype.ofFinite _
/-- Finite whole complementary circles (BHPW l.430–432, 616–627). -/
local instance globalBoundaryCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Finite reflected original boundary (BHPW l.621–627). -/
local instance globalBoundaryReverseFintype :
    Fintype ((G.reverse.corners red).Boundary G.reverse.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite G.reverse.BindingCircle
/-- Finite actual closing boundary (BHPW l.616–627). -/
local instance globalBoundaryClosingBoundaryFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite H.BindingCircle

/-- Finite original contracted exterior pieces (BHPW l.616–627). -/
local instance globalBoundaryContractedLeftFintype : Fintype
    (ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red)) :=
  Fintype.ofFinite _
/-- Finite original contracted closing pieces (BHPW l.616–627). -/
local instance globalBoundaryContractedRightFintype : Fintype
    (ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :=
  Fintype.ofFinite _
/-- Finite selected complementary intervals (BHPW l.616–627). -/
local instance globalBoundaryIntervalFintype : Fintype (D.ComplementaryInterval red) :=
  Fintype.ofFinite _

/-- The original contracted exterior initial occurrence reflects to
its original terminal occurrence (BHPW l.621–627, 774). -/
theorem complementaryReflectedContractionEquiv_start
    (z : ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red)) :
    contractedStart (D.complementaryReverseNext red) (D.ComplementaryReverseRegular red)
        (D.complementaryReflectedContractionEquiv red z) =
      reverseSegment G red (D.sewing red).circleRight (D.sewing red).marksRight
        (contractedEnd (D.complementaryInputNext red) (D.ComplementaryRegular red) z) := by
  simp only [complementaryReflectedContractionEquiv, Equiv.trans_apply,
    contractionEquiv_start, contractionReverse_start]

/-- Every actual coarsened exterior piece has precisely its original
contracted facet attachment (BHPW l.621–627, 728–740, 774). -/
theorem complementaryExteriorGlobalEquiv_facet
    (z : ContractedSegment (D.complementaryInputNext red) (D.ComplementaryRegular red)) :
    (D.complementaryExteriorCoarsenedSurface red).boundary
        (.inr (.inr ⟦D.complementaryExteriorGlobalEquiv red (.inl z)⟧)) =
      (D.complementaryLeftSurface red).boundary (.inr (.inr ⟦z⟧)) := by
  have hg := globalCoarseningEquiv_facet G.reverse red (D.sewing red).circleRight
    (D.sewing red).marksRight (D.ComplementaryReverseRegular red)
    (D.complementaryReverse_regular_support red) (D.complementaryExteriorCircle red)
    (D.complementaryExteriorCircle_range red) (D.complementaryReflectedContractionEquiv red z)
  rw [D.complementaryReflectedContractionEquiv_start red,
    reverseSegment_facet] at hg
  exact hg.trans ((congrArg (fun c =>
    (surface G red (D.sewing red).circleRight (D.sewing red).marksRight).boundary
      (.inr (.inr c)))
    (contractedStart_end_boundary (D.complementaryInputNext red)
      (D.ComplementaryRegular red) z).symm).trans
      (reverseContractedSurface_start (D.complementaryInputNext red) (D.ComplementaryRegular red)
        (D.complementaryLeftOriginal red) z).symm)

/-- Every actual coarsened closing piece has precisely its original
contracted facet attachment (BHPW l.616–627, 728–740, 774). -/
theorem complementaryClosingGlobalEquiv_facet
    (z : ContractedSegment (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)) :
    (D.complementaryClosingCoarsenedSurface h H red).boundary
        (.inr (.inr ⟦D.complementaryClosingGlobalEquiv h H red z⟧)) =
      (D.complementaryRightSurface h H red).boundary (.inr (.inr ⟦z⟧)) :=
  (globalCoarseningEquiv_facet H red (D.subdivisionCircle red) (D.subdivisionMarks red)
    (D.ComplementaryTestRegular h H red) (D.complementaryTest_regular h H red)
    (D.complementaryClosingCircle h H red) (D.complementaryClosingCircle_range h H red) z).trans
      (contractedSurface_start (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red)
        (D.complementaryRightOriginal H red) z).symm

/-- A restored old whole exterior circle retains its original facet
attachment in the complete sewn comparison (BHPW l.430–432, 616–627, 728–740, 774). -/
theorem complementaryExteriorGlobalEquiv_restored_facet (c : (D.sewing red).Circle) :
    (D.complementaryExteriorCoarsenedSurface red).boundary
        (.inr (.inr ⟦D.complementaryExteriorGlobalEquiv red (.inr c)⟧)) =
      (D.complementaryLeftSurface red).boundary (.inl (.inr c)) :=
  coarsenedRestoredPiece_facet G.reverse red (D.sewing red).circleRight (D.sewing red).marksRight
    (D.ComplementaryReverseRegular red) (D.complementaryReverse_regular_support red)
    (D.complementaryExteriorCircle red) (D.complementaryExteriorCircle_range red) c

/-- Every original sewn boundary circle keeps its attached connected
facet under the complete actual comparison (BHPW l.616–627, 728–740, 774). -/
theorem complementarySewnCycleEquiv_facet
    (c : BoundaryCycles (D.complementaryContractedSewnNext h H red)) :
    D.complementaryMarkedFacetEquiv h H red
        ((D.complementaryMarkedSewing h H red).sewnSurface.boundary
          (.inr (D.complementarySewnCycleEquiv h H red (.inl c)))) =
      (D.complementaryCutSurface h H red).boundary (.inr c) := by
  induction c using Quotient.inductionOn with
  | h z =>
    rw [complementarySewnCycleEquiv_original]
    cases z with
    | inl z =>
      exact (D.complementaryMarkedFacetEquiv_class h H red
        (.inl ((D.complementaryExteriorCoarsenedSurface red).boundary
          (.inr (.inr ⟦D.complementaryExteriorGlobalEquiv red (.inl z)⟧))))).trans
            (congrArg (fun v => PartialSewing.component (D.complementaryLeftSelection red)
              (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
              (D.complementaryRightSurface h H red) (.inl v))
                (D.complementaryExteriorGlobalEquiv_facet red z))
    | inr z =>
      exact (D.complementaryMarkedFacetEquiv_class h H red
        (.inr ((D.complementaryClosingCoarsenedSurface h H red).boundary
          (.inr (.inr ⟦D.complementaryClosingGlobalEquiv h H red z⟧))))).trans
            (congrArg (fun v => PartialSewing.component (D.complementaryLeftSelection red)
              (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
              (D.complementaryRightSurface h H red) (.inr v))
                (D.complementaryClosingGlobalEquiv_facet h H red z))

/-- A restored old whole exterior circle has precisely its original
connected sewn facet (BHPW l.430–432, 616–627, 728–740, 774). -/
theorem complementarySewnCycleEquiv_restored_attachment (c : (D.sewing red).Circle) :
    D.complementaryMarkedFacetEquiv h H red
        ((D.complementaryMarkedSewing h H red).sewnSurface.boundary
          (.inr (D.complementarySewnCycleEquiv h H red (.inr c)))) =
      (D.complementaryCutSurface h H red).boundary (.inl (.inl (.inr c))) := by
  rw [complementarySewnCycleEquiv_restored]
  exact (D.complementaryMarkedFacetEquiv_class h H red
    (.inl ((D.complementaryExteriorCoarsenedSurface red).boundary
      (.inr (.inr ⟦D.complementaryExteriorGlobalEquiv red (.inr c)⟧))))).trans
        (congrArg (fun v => PartialSewing.component (D.complementaryLeftSelection red)
          (D.complementaryRightSelection h H red) (D.complementaryLeftSurface red)
          (D.complementaryRightSurface h H red) (.inl v))
            (D.complementaryExteriorGlobalEquiv_restored_facet red c))

/-- The complete sewn boundary-circle bijection preserves every
connected facet attachment (BHPW l.478–487, 616–627, 728–740, 774). -/
theorem complementaryFullBoundaryEquiv_attachment
    (b : PartialSewing.Boundary (D.complementaryLeftSelection red)
      (D.complementaryRightSelection h H red)
      (p := (contractedNext (D.complementaryInputNext red) (D.ComplementaryRegular red)).symm)
      (q := contractedNext (D.complementaryTestNext H red) (D.ComplementaryTestRegular h H red))
      (B := D.ComplementaryLeftRetained red) (D := D.ComplementaryRightRetained H red)) :
    D.complementaryMarkedFacetEquiv h H red
        ((D.complementaryMarkedSewing h H red).sewnSurface.boundary
          (D.complementaryFullBoundaryEquiv h H red b)) =
      (D.complementaryCutSurface h H red).boundary b := by
  rcases b with (((b | c) | (b | e)) | c)
  · exact D.complementaryMarkedFacetEquiv_class h H red
      (.inl ((G.surface red).boundary (.inl b)))
  · exact D.complementarySewnCycleEquiv_restored_attachment h H red c
  · exact D.complementaryMarkedFacetEquiv_class h H red
      (.inr ((H.surface red).boundary (.inl b)))
  · exact e.elim
  · exact D.complementarySewnCycleEquiv_facet h H red c

/-- Corresponding connected facets have exactly the same number of
sewn boundary circles (BHPW l.616–627, 728–740, 774). -/
theorem complementaryMarkedSewing_boundaryCount
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    (D.complementaryMarkedSewing h H red).sewnSurface.boundaryCount K =
      (D.complementaryCutSurface h H red).boundaryCount
        (D.complementaryMarkedFacetEquiv h H red K) := by
  exact (Nat.card_congr ((D.complementaryFullBoundaryEquiv h H red).subtypeEquiv
    (fun b => ((congrArg (· = D.complementaryMarkedFacetEquiv h H red K)
      (D.complementaryFullBoundaryEquiv_attachment h H red b).symm).to_iff.trans
        (D.complementaryMarkedFacetEquiv h H red).injective.eq_iff)))).symm

/-- Corresponding connected facets of the actual and contracted
complementary sewings have equal genera (BHPW l.616–627, 728–740, 774). -/
theorem complementaryMarkedSewing_genus
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    (D.complementaryMarkedSewing h H red).sewnSurface.genus K =
      (D.complementaryCutSurface h H red).genus
        (D.complementaryMarkedFacetEquiv h H red K) := by
  have hc := D.complementaryMarkedSewing_boundaryCount h H red K
  have he := D.complementaryMarkedSewing_eulerChar h H red K
  have hs := (D.complementaryMarkedSewing h H red).sewnSurface.toNilPreFoam_eulerChar K
  have ht := (D.complementaryCutSurface h H red).toNilPreFoam_eulerChar
    (D.complementaryMarkedFacetEquiv h H red K)
  omega

/-- The actual complementary output prefoam has the independently
constructed contracted genera, component by component
(BHPW l.616–627, 728–740, 774). -/
theorem complementarySewnPrefoam_contracted_genus
    (hH : (D.webPrefoam h).BlueCornersCompatible H)
    (K : (D.complementaryMarkedSewing h H red).Facet) :
    ((D.complementarySewnPrefoam h H hH).surface red).genus K =
      (D.complementaryCutSurface h H red).genus
        (D.complementarySewnFacetEquiv h H hH red K) :=
  D.complementaryMarkedSewing_genus h H red K

/-- The complete actual complementary sewn cut surface is isomorphic
to the independently constructed contracted cut surface after the proved
boundary reindexing (BHPW l.616–627, 728–740, 774). -/
def complementaryCutSurfaceIso :
    (D.complementaryMarkedSewing h H red).sewnSurface.toNilPreFoam.Iso
      (((D.complementaryCutSurface h H red).reindexBoundary
        (D.complementaryFullBoundaryEquiv h H red).symm).toNilPreFoam) where
  component := D.complementaryMarkedFacetEquiv h H red
  surface_component K := congrArg TauCeti.SurfaceType.orientable
    (D.complementaryMarkedSewing_genus h H red K).symm
  component_eq b := by
    change (D.complementaryCutSurface h H red).boundary
      ((D.complementaryFullBoundaryEquiv h H red).symm b) =
        D.complementaryMarkedFacetEquiv h H red
          ((D.complementaryMarkedSewing h H red).sewnSurface.boundary b)
    simpa only [Equiv.apply_symm_apply] using
      (D.complementaryFullBoundaryEquiv_attachment h H red
        ((D.complementaryFullBoundaryEquiv h H red).symm b)).symm
  twist_eq _ _ := rfl

/-- The same sewn cut-surface isomorphism retains all blue dots
(BHPW l.458–464, 728–740). -/
theorem complementaryCutSurfaceIso_dots
    (K : (D.complementaryMarkedSewing h H false).Facet) :
    (D.complementaryMarkedSewing h H false).dots K =
      D.complementaryCutDots h H ((D.complementaryCutSurfaceIso h H false).component K) :=
  D.complementaryMarkedSewing_dots h H K

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
