module

public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryMarkedPrefoam

/-!
# Boundary counts before complementary sewing

The actual coarsened exterior and closing surfaces retain all boundary
circles on each original facet, including original ordered binding sides
and restored old whole circles. Compare these counts with the contracted
presentations before sewing. This does not infer sewn genus equality
(BHPW l.478–487, 616–627, 728–740, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.FacetSurface

/-- Equal genus and Euler characteristic determine the number of
boundary circles of a connected oriented surface (BHPW l.728–740). -/
theorem boundaryCount_eq_of_genus_eulerChar {A B : Type} [Fintype A] [Fintype B]
    (S : FacetSurface A) (T : FacetSurface B) (K : S.Component) (L : T.Component)
    (hg : S.genus K = T.genus L)
    (he : S.toNilPreFoam.eulerChar K = T.toNilPreFoam.eulerChar L) :
    S.boundaryCount K = T.boundaryCount L := by
  have hs := S.toNilPreFoam_eulerChar K
  have ht := T.toNilPreFoam_eulerChar L
  rw [hg, he] at hs
  omega

end ExoticS4.Gl2.Blanchet.FacetSurface

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary RegularContinuation

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (H : WebPrefoam D.outputWeb) (red : Bool)

/-- Finite ordered sides of actual binding circles (BHPW l.478–487). -/
local instance coarsenedCountSideFintype : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Finite actual complementary whole circles (BHPW l.430–432, 616–627). -/
local instance coarsenedCountCircleFintype : Fintype (D.ComplementaryCircle red) :=
  Fintype.ofFinite _
/-- Finite actual exterior boundary cycles (BHPW l.616–627). -/
local instance coarsenedCountExteriorCyclesFintype :
    Fintype (BoundaryCycles (next G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red))) := Fintype.ofFinite _
/-- Finite actual closing boundary cycles (BHPW l.616–627). -/
local instance coarsenedCountClosingCyclesFintype :
    Fintype (BoundaryCycles (next H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red))) := Fintype.ofFinite _
/-- Finite contracted exterior boundary cycles (BHPW l.616–627). -/
local instance coarsenedCountLeftCyclesFintype :
    Fintype (BoundaryCycles (contractedNext (D.complementaryInputNext red)
      (D.ComplementaryRegular red)).symm) := Fintype.ofFinite _
/-- Finite contracted closing boundary cycles (BHPW l.616–627). -/
local instance coarsenedCountRightCyclesFintype :
    Fintype (BoundaryCycles (contractedNext (D.complementaryTestNext H red)
      (D.ComplementaryTestRegular h H red))) := Fintype.ofFinite _
/-- Original exterior surface boundary indexing (BHPW l.478–487). -/
local instance coarsenedCountOriginalExteriorFintype :
    Fintype ((G.corners red).Boundary G.BindingCircle) :=
  (G.corners red).instFintypeBoundaryOfFinite _
/-- Reflected original surface boundary indexing (BHPW l.478–487). -/
local instance coarsenedCountReverseExteriorFintype :
    Fintype ((G.reverse.corners red).Boundary G.BindingCircle) :=
  (G.reverse.corners red).instFintypeBoundaryOfFinite _
/-- Original closing surface boundary indexing (BHPW l.478–487). -/
local instance coarsenedCountOriginalClosingFintype :
    Fintype ((H.corners red).Boundary H.BindingCircle) :=
  (H.corners red).instFintypeBoundaryOfFinite _

/-- Reflection retains the Euler characteristic of each original
exterior facet (BHPW (2.20), l.621–627, 728–740). -/
theorem complementaryReverseSurface_eulerChar (K : (G.surface red).Component) :
    (G.reverse.surface red).toNilPreFoam.eulerChar K =
      (G.surface red).toNilPreFoam.eulerChar K :=
  (G.surface red).reindexBoundary_eulerChar
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
      (G.corners red).reverseCircleEquiv)) K

/-- The entire actual coarsened exterior retains every original facet
boundary circle, before any complementary sewing (BHPW l.616–627, 728–740). -/
theorem complementaryExteriorCoarsenedSurface_boundaryCount (K : (G.surface red).Component) :
    (D.complementaryExteriorCoarsenedSurface red).boundaryCount K =
      (G.surface red).boundaryCount K :=
  FacetSurface.boundaryCount_eq_of_genus_eulerChar
    (D.complementaryExteriorCoarsenedSurface red) (G.surface red) K K rfl
    ((surface_eulerChar G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red) K).trans
        (complementaryReverseSurface_eulerChar (G := G) red K))

/-- The entire coarsened closing test retains every original facet
boundary circle before sewing (BHPW l.616–627, 728–740). -/
theorem complementaryClosingCoarsenedSurface_boundaryCount (K : (H.surface red).Component) :
    (D.complementaryClosingCoarsenedSurface h H red).boundaryCount K =
      (H.surface red).boundaryCount K :=
  surface_boundaryCount H red (D.complementaryClosingCircle h H red)
    (D.complementaryClosingCoarsenedMarks h H red) K

/-- The actual coarsened exterior and the contracted exterior have
the same full boundary count on every original facet. This includes
all retained binding circles (BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryExteriorCoarsenedSurface_contracted_boundaryCount
    (K : (G.surface red).Component) :
    (D.complementaryExteriorCoarsenedSurface red).boundaryCount K =
      (D.complementaryLeftSurface red).boundaryCount K :=
  FacetSurface.boundaryCount_eq_of_genus_eulerChar
    (D.complementaryExteriorCoarsenedSurface red) (D.complementaryLeftSurface red) K K rfl
    ((surface_eulerChar G.reverse red (D.complementaryExteriorCircle red)
      (D.complementaryExteriorCoarsenedMarks red) K).trans
        ((complementaryReverseSurface_eulerChar (G := G) red K).trans
          (D.complementaryLeftSurface_eulerChar red K).symm))

/-- All closing-test facet boundary counts agree with the contracted
presentation, including facets disjoint from the sewing support
(BHPW l.478–487, 616–627, 728–740). -/
theorem complementaryClosingCoarsenedSurface_contracted_boundaryCount
    (K : (H.surface red).Component) :
    (D.complementaryClosingCoarsenedSurface h H red).boundaryCount K =
      (D.complementaryRightSurface h H red).boundaryCount K :=
  FacetSurface.boundaryCount_eq_of_genus_eulerChar
    (D.complementaryClosingCoarsenedSurface h H red) (D.complementaryRightSurface h H red) K K rfl
    ((surface_eulerChar H red (D.complementaryClosingCircle h H red)
      (D.complementaryClosingCoarsenedMarks h H red) K).trans
        (D.complementaryRightSurface_eulerChar h H red K).symm)

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
