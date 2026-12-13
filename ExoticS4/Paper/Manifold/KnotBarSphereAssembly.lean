/-
Closed four-manifold assembly: torus caps, `KnotBarSphere`, `SphereGroupMarking`,
and `DetectionManifold` from the four-bar exterior and polygon cap attachments.
-/
import ExoticS4.Paper.Detection
import ExoticS4.Paper.Manifold.FourBarEuler
import ExoticS4.Paper.Manifold.FourBarMeridianSubdivision
import ExoticS4.Paper.Manifold.FourBarPolygonWords
import ExoticS4.Paper.Manifold.FourBarSmoothAtlas
import ExoticS4.Paper.Manifold.FourBarStationaryClosure
import ExoticS4.Paper.Manifold.PolygonAttachedExterior
import ExoticS4.Paper.Manifold.PolygonMeridianReading
import ExoticS4.Paper.Manifold.CapExteriorMeridians
import ExoticS4.Paper.Manifold.SatelliteBarGroups
import ExoticS4.Paper.Manifold.PolygonCapSphereAssembly

/-!
# Closed four-manifold assembly (C6)

This file assembles the closed smooth four-manifold of Paper X Section 2
(`X = W ∪ (four caps T² × D²)`, X l.457–462, 692–715, 815–963) into the
downstream detection interfaces `TorusCap`, `KnotBarSphere`,
`SphereGroupMarking`, and `DetectionManifold`:

1. **Smooth radial rescaling & `TorusCap` construction** (`PolygonCap`):
   `radialDiskRescale` rescales `E2` onto the open unit disk `PolygonCap.disk`
   by `x ↦ x / √(3 + ‖x‖²)`, sending `{‖x‖ ≤ 1}` onto `{‖z‖ ≤ 1 / 2}`.
   Crossing with `Circle × Circle` yields
   `capRescaleDiffeomorph : ((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ Cap`,
   producing `capOfCollar : Fin 4 → TorusCap (closedAttachedFour ...)` with
   pairwise disjoint full ranges (`capOfCollar_disjoint`) and exact radius-one
   disk image `(capOfCollar j).closedDisk = includeCap C j '' capTruncation (1 / 2)`.

2. **Generic four-cap closure & meridian reading** (`PolygonCapClosureData`):
   For any closed four-cap assembly on a smooth four-manifold exterior `W`,
   transports free fundamental group isomorphisms across
   `PolygonCap.attachedExteriorHomeomorph` to every basepoint of `capExterior`,
   wires `PolygonMeridianReading.attachedFour_simplyConnected` and
   `closedAttachedFour_euler`, and aligns the product-framed cap meridians with
   `SphereGroupMarking.normal_circle` via `map_based_exteriorMeridian`.

3. **Four-bar closed manifold & conditional C6 constructors**:
   `FourBarAttachment.FourBarClosedManifold`, `FourBarAttachment.FourBarClosedSphere`,
   `KnotBarSphere.ofFourBarClosed`, `SphereGroupMarking.ofFourBarClosed` (evaluating
   the product-framed cap meridians via `FourBarPolygonWords.polygonWordValue_freeBasis`),
   and `DetectionManifold.ofFourBarClosed` (given `FourBarClosedSphere` and the closed-manifold
   compatibility data).
-/

set_option autoImplicit false

noncomputable section

open Set Topology Metric
open OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff unitInterval OAI.AlgebraicTopology.VanKampen


/-! ### Part 3: Four-bar handle inclusions & closed manifold assembly -/

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment BarFourModel ProductBar PolygonCap

section FourBarInclusions

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

/-- The four-bar exterior is path connected
(using any point of `CableBar.Section × CableBar.Band`). -/
theorem pathConnectedSpace (p : CableBar.Section × CableBar.Band) :
    PathConnectedSpace (Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p).starCover.connected

/-- Inclusion of bar `03` into the four-bar exterior. -/
def barZeroThreeInclusion :
    C(H₀₃.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  BarAttachment.barMap (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃

/-- Inclusion of bar `12` into the four-bar exterior. -/
def barTwelveInclusion :
    C(H₁₂.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp <|
    (CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
      CableBar.taperedEndCollars).comp <|
      (BarAttachment.coreMap
        (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
        roundedProductBarPiece a₄₅ b₄₅).comp
        (BarAttachment.barMap barTwelveSeamPair H₁₂ a₁₂ b₁₂)

/-- Inclusion of the rounded product bar `45` into the four-bar exterior. -/
def barFortyFiveInclusion :
    C(roundedProductBarPiece.Bar, Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).comp <|
    (CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
      CableBar.taperedEndCollars).comp
      (BarAttachment.barMap
        (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
        roundedProductBarPiece a₄₅ b₄₅)

theorem isOpenEmbedding_barZeroThreeInclusion :
    IsOpenEmbedding (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  BarAttachment.isOpenEmbedding_bar _ H₀₃ a₀₃ b₀₃

theorem isOpenEmbedding_barTwelveInclusion :
    IsOpenEmbedding (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (BarAttachment.isOpenEmbedding_core _ H₀₃ a₀₃ b₀₃).comp <|
    OpenGlue.isOpenEmbedding_inl.comp <|
      (BarAttachment.isOpenEmbedding_core _ roundedProductBarPiece a₄₅ b₄₅).comp
        (BarAttachment.isOpenEmbedding_bar barTwelveSeamPair H₁₂ a₁₂ b₁₂)

theorem isOpenEmbedding_barFortyFiveInclusion :
    IsOpenEmbedding (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) :=
  (BarAttachment.isOpenEmbedding_core _ H₀₃ a₀₃ b₀₃).comp <|
    OpenGlue.isOpenEmbedding_inl.comp
      (BarAttachment.isOpenEmbedding_bar _ roundedProductBarPiece a₄₅ b₄₅)

private theorem inverse_chart_smooth_local {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Four M] [ChartedSpace Four N] [Nonempty M] {f : M → N}
    (ho : IsOpenEmbedding f) (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (ho.toOpenPartialHomeomorph f).symm
      (ho.toOpenPartialHomeomorph f).target := by
  rintro _ ⟨x, -, rfl⟩
  apply (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt (hf x) ?_).contMDiffWithinAt
  exact contMDiffAt_id.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ho.toOpenPartialHomeomorph_left_inv)

/-- Bar `03` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barZeroThreeInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace H₀₃
  have hbar :=
    BarFourModel.isLocalDiffeomorph_bar (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge H₀₃).symm.isLocalDiffeomorph
  intro p
  exact (hbr p).comp (hg := hbar _)

/-- Bar `12` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barTwelveInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := coreIsManifold
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ : IsManifold (𝓡 4) ∞
      (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ := oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ := barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment
      (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      roundedProductBarPiece a₄₅ b₄₅)) :=
    twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := twoHandleBarsSpace_isManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableBar.cylinderChartedSpace
  have _ := CableBar.cylinderIsManifold
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ : ChartedSpace Four
      (OpenGlue (BarAttachment.attachment (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃)) :=
    chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have h12 := core_seam_smooth _ barTwelveSeamPair_smooth
  have h12' := core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth
  have h45 := barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
    (core_seam_smooth _ barFortyFiveSeamPair_smooth)
  have h45' := barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
    h12 h12' (core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth)
  have htap := CableHandleAttachment.tapered_attachment_smooth H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace H₁₂
  have hs1 := BarFourModel.isLocalDiffeomorph_bar barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
  have hs2 := BarFourModel.isLocalDiffeomorph_core
    (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅ h45 h45'
  have hs3 := OpenGlue.isLocalDiffeomorph_inl htap.1 htap.2
  have hs4 :=
    BarFourModel.isLocalDiffeomorph_core (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge H₁₂).symm.isLocalDiffeomorph
  intro p
  exact (((hbr p).comp (hg := hs1 _)).comp (hg := hs2 _)).comp
    (hg := (hs3 _).comp (hg := hs4 _))

/-- The rounded product bar `45` enters the four-bar exterior by a smooth local diffeomorphism
in its native product model. -/
theorem isLocalDiffeomorph_barFortyFiveInclusion :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞
      (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) := by
  let _ := coreChartedSpace
  let _ := coreIsManifold
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ : IsManifold (𝓡 4) ∞
      (OpenGlue (BarAttachment.attachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)) :=
    barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ := oChartedSpace barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have _ := barTwelveSpace_isManifold H₁₂ a₁₂ b₁₂
  let _ : ChartedSpace Four (OpenGlue (BarAttachment.attachment
      (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      roundedProductBarPiece a₄₅ b₄₅)) :=
    twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := twoHandleBarsChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := twoHandleBarsSpace_isManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ := CableBar.cylinderChartedSpace
  have _ := CableBar.cylinderIsManifold
  let _ := CableHandleAttachment.taperedChartedSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have _ := CableHandleAttachment.taperedIsManifold H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  let _ : ChartedSpace Four
      (OpenGlue (BarAttachment.attachment (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃)) :=
    chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  have h12 := core_seam_smooth _ barTwelveSeamPair_smooth
  have h12' := core_seam_symm_smooth _ barTwelveSeamPair_symm_smooth
  have h45 := barFortyFiveSeamPair.liftToAttachment_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂ h12 h12'
    (core_seam_smooth _ barFortyFiveSeamPair_smooth)
  have h45' := barFortyFiveSeamPair.liftToAttachment_symm_smooth barTwelveSeamPair H₁₂ a₁₂ b₁₂
    h12 h12' (core_seam_symm_smooth _ barFortyFiveSeamPair_symm_smooth)
  have htap := CableHandleAttachment.tapered_attachment_smooth H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅
  have hcore :=
    CableHandleAttachment.tapered_core_isLocalDiffeomorph H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅
  have hS : ContMDiff BarPantsCollar.model (𝓡 4) ∞ (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart :=
    hcore.contMDiff.comp (core_seam_smooth _ barZeroThreeMarkedSeamPair_smooth)
  have hS' : ContMDiffOn (𝓡 4) BarPantsCollar.model ∞
      (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.symm (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅).chart.target :=
    (core_seam_symm_smooth _ barZeroThreeMarkedSeamPair_symm_smooth).comp'
      (inverse_chart_smooth_local _ hcore)
  let _ := barChartedSpace roundedProductBarPiece
  have hs2 := BarFourModel.isLocalDiffeomorph_bar
    (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
    roundedProductBarPiece a₄₅ b₄₅ h45 h45'
  have hs3 := OpenGlue.isLocalDiffeomorph_inl htap.1 htap.2
  have hs4 :=
    BarFourModel.isLocalDiffeomorph_core (seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅) H₀₃ a₀₃ b₀₃ hS hS'
  have hbr := (barBridge roundedProductBarPiece).symm.isLocalDiffeomorph
  intro p
  exact ((hbr p).comp (hg := hs2 _)).comp (hg := (hs3 _).comp (hg := hs4 _))

end FourBarInclusions

/-- Complete closed four-manifold assembly data from the sequential four-bar exterior
and four smooth polygon cap collars (X l.692–715, 815–907). -/
structure FourBarClosedManifold
    (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
    (p : CableBar.Section × CableBar.Band) : Type where
  /-- Shear-sum condition on bar `12` for core collapse. -/
  shearTwelve : a₁₂ 1 + b₁₂ 1 = 0
  /-- Shear-sum condition on bar `45` for core collapse. -/
  shearFortyFive : a₄₅ 1 + b₄₅ 1 = 1
  /-- Shear-sum condition on bar `03` for core collapse. -/
  shearZeroThree : a₀₃ 1 + b₀₃ 1 = 0
  /-- Closed outward collar rays on bar `12` (Hausdorff criterion). -/
  closedRaysTwelve : H₁₂.space.IsClosedRays
  /-- Closed outward collar rays on bar `03` (Hausdorff criterion). -/
  closedRaysZeroThree : H₀₃.space.IsClosedRays
  /-- Rational singular Euler characteristic of bar `12`'s 3-manifold factor. -/
  eulerTwelve : ℤ
  /-- Proof of the rational singular Euler characteristic for bar `12`. -/
  hasEulerTwelve : HasEulerCharacteristic ℚ H₁₂.space.carrier eulerTwelve
  /-- Rational singular Euler characteristic of bar `03`'s 3-manifold factor. -/
  eulerZeroThree : ℤ
  /-- Proof of the rational singular Euler characteristic for bar `03`. -/
  hasEulerZeroThree : HasEulerCharacteristic ℚ H₀₃.space.carrier eulerZeroThree
  /-- The four-cap closure and meridian-reading data on the four-bar exterior. -/
  caps :
    letI := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
    PolygonCapClosureData (Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
      (coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ oBase)
      (polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)

namespace FourBarClosedManifold

variable {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
  {p : CableBar.Section × CableBar.Band}
  (M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)

/-- The four-bar exterior space `W`. -/
abbrev exterior (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) : Type :=
  Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The core basepoint in the four-bar exterior `W`. -/
abbrev basepoint (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) :
    Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ :=
  coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ oBase

/-- The four-bar exterior is Hausdorff. -/
theorem exterior_t2Space : T2Space M.exterior :=
  t2Space_of_closedRays H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ M.closedRaysTwelve M.closedRaysZeroThree

/-- The four-bar exterior is path connected. -/
theorem exterior_pathConnectedSpace : PathConnectedSpace M.exterior :=
  FourBarAttachment.pathConnectedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- The closed smooth four-manifold obtained by attaching the four polygon caps to the
four-bar exterior (X l.692–715). -/
def closedManifold : ClosedSmooth4 :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.closedManifold

/-- The four framed `TorusCap` embeddings into `M.closedManifold`. -/
def cap (j : Fin 4) : TorusCap M.closedManifold :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.cap j

/-- The four torus caps have pairwise disjoint full ranges. -/
theorem cap_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (M.cap i).ι) (range (M.cap j).ι) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.cap_disjoint i j hij

/-- The four polygon cap collars on `M.exterior`, projected without requiring
`ChartedSpace E4 M.exterior` in the local context. -/
def collar : Fin 4 → Collar M.exterior :=
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.collar

/-- Each closed radius-one cap disk equals `includeCap M.collar j '' capTruncation (1 / 2)`. -/
theorem cap_closedDisk (j : Fin 4) :
    letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
    (M.cap j).closedDisk = includeCap M.collar j '' capTruncation (1 / 2) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.cap_closedDisk j

/-- Homeomorphism identifying `M.exterior` with the complement of the four
closed radius-one caps. -/
def exteriorHomeomorph : M.exterior ≃ₜ ↥(⋃ j, (M.cap j).closedDisk)ᶜ :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  M.caps.exteriorHomeomorph

/-- **Theorem 2.2 (free exterior fundamental group)**: at every basepoint of the cap exterior,
the fundamental group is free of rank four (X l.816–856). -/
theorem exterior_free (w : ↥(⋃ j, (M.cap j).closedDisk)ᶜ) :
    Nonempty (FundamentalGroup ↥(⋃ j, (M.cap j).closedDisk)ᶜ w ≃* FreeGroup (Fin 4)) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  obtain ⟨E, -⟩ := exists_mulEquiv_freeGroup H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
    M.shearTwelve M.shearFortyFive M.shearZeroThree
  exact M.caps.exterior_free E w

/-- **Proposition 2.3 (simple connectivity)**: filling the four polygon caps produces a
simply connected closed four-manifold (X l.889–907). -/
theorem simplyConnected : SimplyConnectedSpace M.closedManifold := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.simplyConnected
    (normalClosure_polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
      M.shearTwelve M.shearFortyFive M.shearZeroThree)

/-- **Euler characteristic two**: `eulerChar4 M.closedManifold = 2` (X l.705–715, 902–904). -/
theorem euler : eulerChar4 M.closedManifold = 2 := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  exact M.caps.euler
    (FourBarAttachment.hasEulerCharacteristic H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      M.hasEulerTwelve M.hasEulerZeroThree)

/-- The three-dimensional collared handle-bar factor for index `0` (bar `03`), `1` (bar `12`),
and `2` (the rounded product bar `45`). -/
def handleBarSpace (_ : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) :
    Fin 3 → CollaredGenusTwoEnd
  | ⟨0, _⟩ => H₀₃.space
  | ⟨1, _⟩ => H₁₂.space
  | ⟨_ + 2, _⟩ => roundedProductBarPiece.space

/-- The smooth open inclusion of each handle bar `S¹ × H` into `M.closedManifold`. -/
def handleBarPlace : ∀ i : Fin 3, C(Circle × (M.handleBarSpace i).carrier, M.closedManifold)
  | ⟨0, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨1, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨_ + 2, _⟩ =>
      letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
      (includeExteriorMap M.collar).comp
        (barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)

/-- Each handle-bar placement into `M.closedManifold` is an open embedding. -/
theorem handleBarPlace_isOpenEmbedding (i : Fin 3) :
    IsOpenEmbedding (M.handleBarPlace i) := by
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  match i with
  | ⟨0, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨1, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
  | ⟨_ + 2, _⟩ =>
      exact (isOpenEmbedding_includeExterior M.collar).comp
        (isOpenEmbedding_barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)

/-- Each handle-bar placement into `M.closedManifold` is a smooth local diffeomorphism. -/
theorem handleBarPlace_isLocalDiffeomorph (i : Fin 3) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞ (M.handleBarPlace i) := by
  let _ : T2Space M.exterior := M.exterior_t2Space
  let _ : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  let _ : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let _ : ChartedSpace E4 (AttachedFour M.collar) := attachedFourChartedSpace M.collar
  have hext : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeExterior M.collar) :=
    isLocalDiffeomorph_includeExterior M.collar M.caps.collarSmooth
  match i with
  | ⟨0, _⟩ =>
      have hb := isLocalDiffeomorph_barZeroThreeInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)
  | ⟨1, _⟩ =>
      have hb := isLocalDiffeomorph_barTwelveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)
  | ⟨_ + 2, _⟩ =>
      have hb := isLocalDiffeomorph_barFortyFiveInclusion H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
      intro q
      exact (hb q).comp (hg := hext _)

/-- Each handle-bar placement into `M.closedManifold` is smooth. -/
theorem handleBarPlace_contMDiff (i : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞ (M.handleBarPlace i) :=
  (M.handleBarPlace_isLocalDiffeomorph i).contMDiff

/-- Each handle-bar placement into `M.closedManifold` is an immersion. -/
theorem handleBarPlace_immersive (i : Fin 3) (q : Circle × (M.handleBarSpace i).carrier) :
    Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) (M.handleBarPlace i) q) :=
  ((M.handleBarPlace_isLocalDiffeomorph i q).mfderivToContinuousLinearEquiv (by simp)).injective

end FourBarClosedManifold

/-- Orientation, separating cut along `Y`, cut-sign compatibility on the four caps and three
placed handle bars, and satellite peripheral identifications on bars `03` and `12`,
parameterized over an abstract closed manifold `X` to keep structure elaboration lightweight. -/
structure ClosedCutAndBarData (p₁ p₂ : ℕ) (X : ClosedSmooth4)
    (cap : Fin 4 → TorusCap X) (barSpace : Fin 3 → CollaredGenusTwoEnd)
    (barPlace : ∀ i, C(Circle × (barSpace i).carrier, X)) : Type where
  /-- Oddness of the first torus-knot companion parameter `p₁`. -/
  oddOne : Odd p₁
  /-- Oddness of the second torus-knot companion parameter `p₂`. -/
  oddTwo : Odd p₂
  /-- Orientation of the closed smooth four-manifold. -/
  orientation : X.Orientation
  /-- Smooth separating cut along `Y = ∂O`. -/
  cutY : Cut X
  /-- All four polygon caps lie strictly on the positive (`Z`) side of `cutY`. -/
  capPos : ∀ j p, 0 < cutY.f ((cap j).ι p)
  /-- Marked group comparison for bar `03` with `SatelliteBarGroup p₁`. -/
  barZeroThreeEquiv :
    PathGroup (barSpace 0).carrier (barSpace 0).basepoint ≃* Satellite.SatelliteBarGroup p₁
  /-- The first self cuff of bar `03` maps to `satelliteSelfA p₁`. -/
  barZeroThreeSelfA :
    barZeroThreeEquiv ((barSpace 0).cuffClass 0) = Satellite.satelliteSelfA p₁
  /-- The second self cuff of bar `03` maps to `satelliteSelfB p₁`. -/
  barZeroThreeSelfB :
    barZeroThreeEquiv ((barSpace 0).cuffClass 1) = Satellite.satelliteSelfB p₁
  /-- The external cuff of bar `03` maps to `satelliteExternal p₁`. -/
  barZeroThreeExt :
    barZeroThreeEquiv ((barSpace 0).cuffClass 2) = Satellite.satelliteExternal p₁
  /-- Marked group comparison for bar `12` with `SatelliteBarGroup p₂`. -/
  barTwelveEquiv :
    PathGroup (barSpace 1).carrier (barSpace 1).basepoint ≃* Satellite.SatelliteBarGroup p₂
  /-- The first self cuff of bar `12` maps to `satelliteSelfA p₂`. -/
  barTwelveSelfA :
    barTwelveEquiv ((barSpace 1).cuffClass 0) = Satellite.satelliteSelfA p₂
  /-- The second self cuff of bar `12` maps to `satelliteSelfB p₂`. -/
  barTwelveSelfB :
    barTwelveEquiv ((barSpace 1).cuffClass 1) = Satellite.satelliteSelfB p₂
  /-- The external cuff of bar `12` maps to `satelliteExternal p₂`. -/
  barTwelveExt :
    barTwelveEquiv ((barSpace 1).cuffClass 2) = Satellite.satelliteExternal p₂
  /-- The compact piece of each placed handle bar lies on the nonnegative side of `cutY`. -/
  closedPieceNonneg : ∀ (i : Fin 3) (z : Circle) (q : (barSpace i).carrier),
    q ∈ (barSpace i).closedPiece → 0 ≤ cutY.f (barPlace i (z, q))
  /-- The interior of the compact piece of each placed handle bar lies on the positive side. -/
  interiorPos : ∀ (i : Fin 3) (z : Circle) (q : (barSpace i).carrier),
    q ∈ interior (barSpace i).closedPiece → 0 < cutY.f (barPlace i (z, q))

/-- Closed four-manifold assembly data equipped with orientation, cut along `Y`,
cut-sign compatibility on the caps and handle bars, and satellite peripheral
identifications on the two knot bars `03` and `12` (the product bar `45` is marked
via `roundedEndGroupEquiv`). -/
abbrev FourBarClosedSphere (p₁ p₂ : ℕ)
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    (M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) : Type :=
  ClosedCutAndBarData p₁ p₂ M.closedManifold M.cap M.handleBarSpace M.handleBarPlace

namespace FourBarClosedSphere

variable {p₁ p₂ : ℕ} {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
  {p : CableBar.Section × CableBar.Band}
  {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
  (S : FourBarClosedSphere p₁ p₂ M)

/-- The marked bar space for each of the three handle bars, using `barZeroThreeEquiv`,
`barTwelveEquiv`, and `roundedEndGroupEquiv` for product bar `45`. -/
def markedBarSpace :
    ∀ i : Fin 3, MarkedBarSpace (Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo) i
  | ⟨0, _⟩ =>
      { space := H₀₃.space
        groupEquiv := S.barZeroThreeEquiv
        selfA_eq := S.barZeroThreeSelfA
        selfB_eq := S.barZeroThreeSelfB
        external_eq := S.barZeroThreeExt }
  | ⟨1, _⟩ =>
      { space := H₁₂.space
        groupEquiv := S.barTwelveEquiv
        selfA_eq := S.barTwelveSelfA
        selfB_eq := S.barTwelveSelfB
        external_eq := S.barTwelveExt }
  | ⟨_ + 2, _⟩ =>
      { space := roundedProductBarPiece.space
        groupEquiv := roundedEndGroupEquiv
        selfA_eq := roundedEnd_cuffWords.1
        selfB_eq := roundedEnd_cuffWords.2.1
        external_eq := roundedEnd_cuffWords.2.2 }

/-- The placed handle bar for each of the three handle bars in `M.closedManifold`. -/
def placedHandleBar (i : Fin 3) :
    PlacedHandleBar S.cutY (Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo) i :=
  match i with
  | ⟨0, _⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S 0
        place := M.handleBarPlace 0
        place_embedding := M.handleBarPlace_isOpenEmbedding 0
        place_smooth := M.handleBarPlace_contMDiff 0
        place_immersive := M.handleBarPlace_immersive 0
        closedPiece_nonneg := S.closedPieceNonneg 0
        interior_pos := S.interiorPos 0 }
  | ⟨1, _⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S 1
        place := M.handleBarPlace 1
        place_embedding := M.handleBarPlace_isOpenEmbedding 1
        place_smooth := M.handleBarPlace_contMDiff 1
        place_immersive := M.handleBarPlace_immersive 1
        closedPiece_nonneg := S.closedPieceNonneg 1
        interior_pos := S.interiorPos 1 }
  | ⟨n + 2, hn⟩ =>
      { marked := FourBarClosedSphere.markedBarSpace S ⟨n + 2, hn⟩
        place := M.handleBarPlace ⟨n + 2, hn⟩
        place_embedding := M.handleBarPlace_isOpenEmbedding ⟨n + 2, hn⟩
        place_smooth := M.handleBarPlace_contMDiff ⟨n + 2, hn⟩
        place_immersive := M.handleBarPlace_immersive ⟨n + 2, hn⟩
        closedPiece_nonneg := S.closedPieceNonneg ⟨n + 2, hn⟩
        interior_pos := S.interiorPos ⟨n + 2, hn⟩ }

end FourBarClosedSphere

end ExoticS4.KnotBar.FourBarAttachment

/-! ### Part 4: Conditional `KnotBarSphere`, `SphereGroupMarking`, and `DetectionManifold` -/

namespace ExoticS4

open KnotBar KnotBar.PolygonCap KnotBar.FourBarAttachment

/-- Identity marked equivalence of `BarGroups` (local helper). -/
private def barGroupsMarkedEquivId (A : BarGroups) : BarGroups.MarkedEquiv A A where
  group _ := MulEquiv.refl _
  piece _ _ := MulEquiv.refl _
  incl_eq _ _ _ := rfl
  selfA_eq _ := rfl
  selfB_eq _ := rfl
  external_eq _ := rfl
  longitude_eq _ := rfl
  meridian_eq _ := rfl

/-- **C6 `KnotBarSphere` assembly**: construct a `KnotBarSphere p₁ p₂` from the closed
four-bar + four-cap smooth manifold data (X l.692–715, 815–963). -/
def KnotBarSphere.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M) :
    KnotBarSphere p₁ p₂ where
  X := M.closedManifold
  o := S.orientation
  cutY := S.cutY
  cap := M.cap
  cap_pos := S.capPos
  cap_disjoint := M.cap_disjoint
  bars := KnotBar.Satellite.satelliteBarGroups p₁ p₂ S.oddOne S.oddTwo
  placedBar := FourBarClosedSphere.placedHandleBar S
  companion₁ := KnotBar.Satellite.satelliteBarGroups_companion₁ p₁ p₂ S.oddOne S.oddTwo
  companion₂ := KnotBar.Satellite.satelliteBarGroups_companion₂ p₁ p₂ S.oddOne S.oddTwo
  exterior_free := M.exterior_free
  simplyConnected := M.simplyConnected
  euler := M.euler

/-- **C6 `SphereGroupMarking` assembly**: read the actual product-framed cap meridians of
`KnotBarSphere.ofFourBarClosed S` onto the free basis of `FreeGroup (Fin 4)` via
`PolygonCap.map_based_exteriorMeridian` and `FourBarPolygonWords.polygonWordValue_freeBasis`
(X l.658–715, 815–856). -/
def SphereGroupMarking.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (S : FourBarClosedSphere p₁ p₂ M) :
    SphereGroupMarking (KnotBarSphere.ofFourBarClosed S) :=
  letI : T2Space M.exterior := M.exterior_t2Space
  letI : PathConnectedSpace M.exterior := M.exterior_pathConnectedSpace
  letI : ChartedSpace E4 M.exterior := chartedSpace H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  letI : IsManifold (𝓡 4) ∞ M.exterior :=
    FourBarAttachment.isManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let hB := polygonWordValue_freeBasis H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p
    M.shearTwelve M.shearFortyFive M.shearZeroThree
  let B : FreeGroupBasis (Fin 4) (Loops M.exterior M.basepoint) := hB.choose
  { odd₁ := S.oddOne
    odd₂ := S.oddTwo
    bars := barGroupsMarkedEquivId _
    base := M.caps.exteriorHomeomorph M.basepoint
    foot := M.caps.meridianFoot
    tail := M.caps.meridianTail
    loop := M.caps.meridianLoop
    torusPoint := fun i ↦ (M.caps.meridianReading.point i).1
    radius := M.caps.meridianRadius
    outside := M.caps.meridianRadius_gt_one
    normal_circle := M.caps.meridianLoop_normal_circle
    basis := M.caps.meridianFreeBasis B
    basis_eq := M.caps.meridianFreeBasis_apply B hB.choose_spec }

/-- **C6 `DetectionManifold` assembly**: assemble a complete `DetectionManifold` for distinct
primes `p₁, p₂ ≥ 5` from the closed four-bar + four-cap smooth manifold data
(X l.815–963, 1103–1116). -/
def DetectionManifold.ofFourBarClosed {p₁ p₂ : ℕ}
    {H₁₂ H₀₃ : KnotBarPiece} {a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ}
    {p : CableBar.Section × CableBar.Band}
    {M : FourBarClosedManifold H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (h5₁ : 5 ≤ p₁) (h5₂ : 5 ≤ p₂)
    (S : FourBarClosedSphere p₁ p₂ M) :
    DetectionManifold where
  p₁ := p₁
  p₂ := p₂
  prime₁ := hp₁
  prime₂ := hp₂
  distinct := hne
  five_le₁ := h5₁
  five_le₂ := h5₂
  sphere := KnotBarSphere.ofFourBarClosed S
  groups := SphereGroupMarking.ofFourBarClosed S

end ExoticS4
