module

import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import all Mathlib.Topology.OpenPartialHomeomorph.Basic
import all ExoticS4.Paper.Manifold.ProductBarBasedCuffs
import all ExoticS4.Paper.Manifold.ProductBarExternalBasedCuff

import all ExoticS4.Paper.Manifold.ProductBarSelf
import all ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarExternal
import all ExoticS4.Paper.Manifold.ProductBarPantsLegs
import all TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import all TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import all Mathlib.Geometry.Manifold.Diffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-
The rounded product bar as a marked collared genus-two end.
-/
public import ExoticS4.Paper.Manifold.ProductBarOppositeBoundary
public import ExoticS4.Paper.Manifold.ProductBarMarkedPants
public import ExoticS4.Paper.Manifold.PantsCollarEuler
public import ExoticS4.Paper.Manifold.ProductBarExternalBasedCuff
public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# The rounded product bar as a collared end

The actual boundary of the rounded core has Euler characteristic minus two.
Its two smooth pants and three annular collars assemble into the marking of
X l.649–656. The open collar runs toward the boundary as its real coordinate
increases and uses the original half-depth slice at zero. The compact core
and positive collar cover the open bar. The chosen basing paths give the two
free generators and their commutator on the three marked cuffs (X l.624–632,
l.720–721).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open TauCeti TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff unitInterval commutatorElement
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- The two self circles followed by the external circle of the rounded product bar. -/
def roundedMarkedCuff (r : Fin 3) : C(Circle, RoundedBoundary) :=
  if r = 0 then selfCuff true else if r = 1 then selfCuff false else externalCuff

private abbrev cuffAnnulus (r : Fin 3) :=
  (roundedCuffCollarAt 1 one_pos r).toOpenPartialHomeomorph

private theorem cuffAnnulus_source (r : Fin 3) : (cuffAnnulus r).source = univ :=
  roundedCuffCollarAt_source 1 one_pos r

private theorem cuffAnnulus_isOpenEmbedding (r : Fin 3) :
    IsOpenEmbedding (cuffAnnulus r) :=
  (cuffAnnulus r).isOpenEmbedding (cuffAnnulus_source r)

private theorem cuffAnnulus_range (r : Fin 3) : range (cuffAnnulus r) = (cuffAnnulus r).target := by
  rw [← image_univ, ← cuffAnnulus_source r]
  exact (cuffAnnulus r).image_source_eq_target

private theorem cuffAnnulus_zero (r : Fin 3) (u : Circle) :
    cuffAnnulus r (u, 0) = roundedMarkedCuff r u := by
  change roundedCuffCollarAt 1 one_pos r (u, 0) = roundedMarkedCuff r u
  rw [roundedMarkedCuff, roundedCuffCollarAt_zero]
  split_ifs <;> rfl

private theorem roundedMarkedCuff_in_annulus (r : Fin 3) :
    range (roundedMarkedCuff r) ⊆ (cuffAnnulus r).target := by
  rintro _ ⟨u, rfl⟩
  rw [← cuffAnnulus_zero, ← cuffAnnulus_range]
  exact mem_range_self _

private theorem roundedAnnuli_disjoint : Pairwise fun r s : Fin 3 ↦
    Disjoint (cuffAnnulus r).target (cuffAnnulus s).target := by
  intro r s hne
  change Disjoint (roundedCuffCollarAt 1 one_pos r).target
    (roundedCuffCollarAt 1 one_pos s).target
  rw [roundedCuffCollarAt_target, roundedCuffCollarAt_target]
  fin_cases r <;> fin_cases s
  all_goals
    first
    | exact (hne rfl).elim
    | exact selfStrips_disjoint
    | exact selfStrips_disjoint.symm
    | exact selfStrip_disjoint_externalStrip _
    | exact (selfStrip_disjoint_externalStrip _).symm

private def pantsRanges : Set RoundedBoundary :=
  (roundedPantsChart true).source ∪ (roundedPantsChart false).source

private theorem pantsRanges_eq : pantsRanges = (⋃ r, range (roundedMarkedCuff r))ᶜ := by
  rw [pantsRanges, roundedPantsChart_complement]
  congr 1
  ext x
  simp [Fin.exists_fin_succ, roundedMarkedCuff, or_assoc]

private theorem euler_pantsRanges : HasEulerCharacteristic ℚ pantsRanges (-2) := by
  let p (b : Bool) := (roundedPantsChart b).toOpenPartialHomeomorph
  have he (b : Bool) : HasEulerCharacteristic ℚ (p b).source (-1) := by
    apply HasEulerCharacteristic.homeomorph (p b).toHomeomorphSourceTarget.symm
    change HasEulerCharacteristic ℚ (roundedPantsChart b).target (-1)
    rw [roundedPantsChart_target]
    exact StandardMarking.euler_planarPants
  change HasEulerCharacteristic ℚ ((p true).source ∪ (p false).source : Set RoundedBoundary) (-2)
  have hd : Disjoint (p true).source (p false).source :=
    signedSheets_disjoint.mono
      (fun x hx ↦ ((roundedPantsChart_mem_source true x).1 hx).1)
      (fun x hx ↦ ((roundedPantsChart_mem_source false x).1 hx).1)
  exact StandardMarking.euler_disjoint_union (p true).open_source (p false).open_source hd
    (he true) (he false)

/-- The actual rounded boundary has rational singular Euler characteristic minus two
(X l.652–656). Cutting along its three annular collars gives the two open pants. -/
theorem roundedBoundary_euler : HasEulerCharacteristic ℚ RoundedBoundary (-2) :=
  StandardMarking.euler_of_cuff_complement cuffAnnulus cuffAnnulus_source roundedMarkedCuff
    cuffAnnulus_zero roundedAnnuli_disjoint ((roundedPantsChart true).open_source.union
      (roundedPantsChart false).open_source) pantsRanges_eq euler_pantsRanges

/-! ### The marked boundary in its complex manifold model -/

private def boundaryModelEquiv :
    (EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ ℂ :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp) : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ).toDiffeomorph

private instance : ChartedSpace ℂ RoundedBoundary :=
  boundaryModelEquiv.toHomeomorph.chartedSpaceComp RoundedBoundary

private instance : IsManifold 𝓘(ℝ, ℂ) ∞ RoundedBoundary :=
  boundaryModelEquiv.isManifold_chartedSpaceComp RoundedBoundary

private instance : CompactSpace RoundedBoundary :=
  isCompact_iff_compactSpace.mp
    ((𝓡∂ 3).isClosed_boundary_of_finiteDimensional roundedCore).isCompact

private instance : PathConnectedSpace RoundedBoundary :=
  roundedBoundary_pathConnected

private def boundaryCoordinates : RoundedBoundary ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ RoundedBoundary :=
  boundaryModelEquiv.chartedSpaceCompDiffeomorph RoundedBoundary

private theorem boundaryCoordinates_apply (p : RoundedBoundary) : boundaryCoordinates p = p := rfl

private theorem boundaryCoordinates_symm_apply (p : RoundedBoundary) :
    boundaryCoordinates.symm p = p := rfl

private def roundedBoundaryComplexOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) RoundedBoundary (Fin 2) :=
  roundedBoundaryOrientation.pullback (boundaryCoordinates.contMDiff.of_le (by simp))
    (fun x ↦ (boundaryCoordinates.isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp)) (by simp)

private theorem roundedMarkedCuff_embedding (r : Fin 3) : IsEmbedding (roundedMarkedCuff r) := by
  have h := (cuffAnnulus_isOpenEmbedding r).isEmbedding.comp
    (isEmbedding_prodMkLeft (X := Circle) (0 : ℝ))
  convert h using 1
  funext u
  exact (cuffAnnulus_zero r u).symm

private theorem roundedMarkedCuff_smooth (r : Fin 3) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (roundedMarkedCuff r) := by
  have h : ContMDiff (𝓡 1) (𝓡 2) ∞ (roundedMarkedCuff r) := by
    fin_cases r
    · exact selfCuff_contMDiff true
    · exact selfCuff_contMDiff false
    · exact externalCuff_contMDiff
  simpa only [Function.comp_def, boundaryCoordinates_symm_apply] using
    boundaryCoordinates.symm.contMDiff.comp h

private theorem realCollar_to_complex_smooth {s : ℝ} (hs : 0 < s) (r : Fin 3) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (roundedCuffCollarAt s hs r)
      (roundedCuffCollarAt s hs r).source := by
  simpa only [Function.comp_def, boundaryCoordinates_symm_apply] using
    boundaryCoordinates.symm.contMDiff.comp_contMDiffOn (roundedCuffCollarAt s hs r).contMDiffOn

private theorem realCollar_from_complex_smooth {s : ℝ} (hs : 0 < s) (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (roundedCuffCollarAt s hs r).symm
      (roundedCuffCollarAt s hs r).target := by
  simpa only [Function.comp_def, boundaryCoordinates_apply] using
    (roundedCuffCollarAt s hs r).symm.contMDiffOn.comp boundaryCoordinates.contMDiff.contMDiffOn
      (fun x hx ↦ show boundaryCoordinates x ∈ _ by rwa [boundaryCoordinates_apply])

private theorem realPants_to_complex_smooth
    (p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p p.source := by
  simpa only [Function.comp_def, boundaryCoordinates_apply] using
    p.contMDiffOn.comp boundaryCoordinates.contMDiff.contMDiffOn
      (fun x hx ↦ show boundaryCoordinates x ∈ _ by rwa [boundaryCoordinates_apply])

private theorem realPants_from_complex_smooth
    (p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p.symm p.target := by
  have h := boundaryCoordinates.symm.contMDiff.comp_contMDiffOn p.symm.contMDiffOn
  exact h.congr (fun x _ ↦ (boundaryCoordinates_symm_apply (p.symm x)).symm)

private theorem pants_self_eq_sheet (b : Bool) :
    (roundedPantsChart b).source ∪ range (selfCuff b) = signedSheet (sheetSign b) := by
  ext p
  rw [mem_union, roundedPantsChart_mem_source]
  have hmem : p ∈ range (selfCuff b) → p ∈ signedSheet (sheetSign b) :=
    fun h ↦ ((mem_range_selfCuff b p).1 h).1
  exact ⟨fun h ↦ h.elim And.left hmem, fun h ↦
    (em (p ∈ range (selfCuff b))).elim Or.inr (fun hn ↦ Or.inl ⟨h, hn⟩)⟩

private def roundedTorusRegion (i : Fin 2) : Opens RoundedBoundary :=
  signedSheet (sheetSign (decide (i = 0)))

private theorem roundedTorusRegion_disjoint :
    Disjoint (roundedTorusRegion 0 : Set RoundedBoundary)
      (roundedTorusRegion 1 : Set RoundedBoundary) :=
  signedSheets_disjoint

private theorem roundedTorusRegion_cuff (i : Fin 2) :
    roundedMarkedCuff i.castSucc = selfCuff (decide (i = 0)) := by
  fin_cases i <;> rfl

/-- The actual oriented rounded boundary, carrying its two pants and three cuffs
(X l.649–656). -/
def roundedGenusTwoMarking : GenusTwoMarking := by
  let s := exists_markedRoundedPantsCharts.choose
  have hs : 0 < s := exists_markedRoundedPantsCharts.choose_spec.choose
  let p := exists_markedRoundedPantsCharts.choose_spec.choose_spec.choose
  obtain ⟨hSource, hTarget, hLeg⟩ :=
    exists_markedRoundedPantsCharts.choose_spec.choose_spec.choose_spec
  have hDisjoint : Pairwise fun r t : Fin 3 ↦
      Disjoint (roundedCuffCollarAt s hs r).target (roundedCuffCollarAt s hs t).target := by
    intro r t hne
    rw [roundedCuffCollarAt_target, roundedCuffCollarAt_target]
    have h := roundedAnnuli_disjoint hne
    change Disjoint (roundedCuffCollarAt 1 one_pos r).target
      (roundedCuffCollarAt 1 one_pos t).target at h
    rwa [roundedCuffCollarAt_target, roundedCuffCollarAt_target] at h
  refine {
    carrier := RoundedBoundary
    orientation := roundedBoundaryComplexOrientation
    euler := roundedBoundary_euler
    cuff := roundedMarkedCuff
    cuff_embedding := roundedMarkedCuff_embedding
    cuff_smooth := roundedMarkedCuff_smooth
    cuffCollar := fun r ↦ (roundedCuffCollarAt s hs r).toOpenPartialHomeomorph
    cuffCollar_source := roundedCuffCollarAt_source s hs
    cuffCollar_zero := ?_
    cuffCollar_smooth := realCollar_to_complex_smooth hs
    cuffCollar_symm_smooth := realCollar_from_complex_smooth hs
    disjoint_cuffCollars := hDisjoint
    disjoint_cuffs := fun r t hne ↦ (roundedAnnuli_disjoint hne).mono
      (roundedMarkedCuff_in_annulus r) (roundedMarkedCuff_in_annulus t)
    pantsChart := fun i ↦ (p i).toOpenPartialHomeomorph
    pants_target := hTarget
    pants_smooth := fun i ↦ realPants_to_complex_smooth (p i)
    pants_symm_smooth := fun i ↦ realPants_from_complex_smooth (p i)
    pants_leg_collar := hLeg
    pants_complement := ?_
    torusRegion := roundedTorusRegion
    torusRegion_eq := ?_
    disjoint_torusRegions := roundedTorusRegion_disjoint
    connected_torusRegion := fun i ↦
      (signedSheet_isPathConnected _ (sheetSign_sq (decide (i = 0)))).isConnected
    external_complement := externalCuff_complement }
  · intro r u
    change roundedCuffCollarAt s hs r (u, 0) = roundedMarkedCuff r u
    rw [roundedCuffCollarAt_zero, roundedMarkedCuff]
    split_ifs <;> rfl
  · change (p 0).source ∪ (p 1).source = _
    rw [hSource 0, hSource 1]
    exact pantsRanges_eq
  · intro i
    change _ = (p i).source ∪ range (roundedMarkedCuff i.castSucc)
    rw [hSource i, roundedTorusRegion_cuff]
    exact (pants_self_eq_sheet _).symm

/-- In the actual genus-two marking, both normalized charts cover the corresponding
rounded pants, and the external chart uses a common positive normal scale. -/
theorem roundedGenusTwoMarking_coordinates :
    (∀ i, (roundedGenusTwoMarking.pantsChart i).source =
      (roundedPantsChart (decide (i = 0))).source) ∧
    ∃ s > 0, (∀ t : ℝ, roundedGenusTwoMarking.cuffCollar 2 (1, t) =
      externalCuffCollar (1, -(s * t))) ∧
      ∀ t : ℝ, roundedGenusTwoMarking.cuffCollar 1 (1, t) = selfCuffCollar false (1, t) := by
  let s := exists_markedRoundedPantsCharts.choose
  have hs : 0 < s := exists_markedRoundedPantsCharts.choose_spec.choose
  refine ⟨exists_markedRoundedPantsCharts.choose_spec.choose_spec.choose_spec.1,
    s, hs, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### The whole-core collar on the open interior -/

private abbrev intrinsicInterior := (𝓡∂ 3).interior roundedCore

private def interiorComparison : roundedInterior ≃ₜ intrinsicInterior where
  toFun p := ⟨⟨p.val, show coreEquation p.val ≤ 0 from p.property.le⟩,
    (Set.ext_iff.mp roundedCore_interior _).mpr p.property⟩
  invFun p := ⟨p.val.val, (Set.ext_iff.mp roundedCore_interior _).mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private instance : PathConnectedSpace intrinsicInterior :=
  haveI := roundedProductHomeomorph.symm.pathConnectedSpace
  interiorComparison.pathConnectedSpace

private def interiorModelEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℂ × ℝ)).toDiffeomorph

private instance : ChartedSpace (ℂ × ℝ) intrinsicInterior :=
  interiorModelEquiv.toHomeomorph.chartedSpaceComp intrinsicInterior

private instance : IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ intrinsicInterior :=
  interiorModelEquiv.isManifold_chartedSpaceComp intrinsicInterior

private def interiorCoordinates : intrinsicInterior ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓡 3⟯ intrinsicInterior :=
  interiorModelEquiv.chartedSpaceCompDiffeomorph intrinsicInterior

private theorem intrinsicInteriorLocalInclusion :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞
      (Subtype.val : intrinsicInterior → roundedCore) :=
  fun x ↦ (interiorCoordinates.isLocalDiffeomorph x).comp
    (hg := (𝓡∂ 3).isLocalDiffeomorph_subtypeVal_interior (interiorCoordinates x))

private def roundedEndOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) intrinsicInterior (Fin 3) :=
  roundedCoreOrientation.pullback (intrinsicInteriorLocalInclusion.contMDiff.of_le (by simp))
    (fun x ↦ (intrinsicInteriorLocalInclusion x).isInvertible_mfderiv (by simp))
    (by simp [Module.finrank_prod])

private def depthChange : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := (1 - t) / 2
  invFun z := 1 - 2 * z
  left_inv t := by ring
  right_inv z := by ring
  contMDiff_toFun := (contMDiff_const.sub contMDiff_id).div_const 2
  contMDiff_invFun := contMDiff_const.sub (contMDiff_const.mul contMDiff_id)

private def endDepthReal (t : ℝ) : ℝ := depthChange (externalHeightDiffeomorph t).val

private theorem endDepthReal_mem (t : ℝ) : endDepthReal t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := (externalHeightDiffeomorph t).property
  change -1 < (externalHeightDiffeomorph t).val at hl
  change (externalHeightDiffeomorph t).val < 1 at hu
  change 0 < (1 - (externalHeightDiffeomorph t).val) / 2 ∧
      (1 - (externalHeightDiffeomorph t).val) / 2 < 1
  constructor <;> linarith

private def endDepth (t : ℝ) : normalIioOpens 1 :=
  ⟨normalRay (endDepthReal t), by
    rw [mem_normalIioOpens, normalRay_coe_apply_of_nonneg (endDepthReal_mem t).1.le]
    exact (endDepthReal_mem t).2⟩

private theorem endDepth_coordinate (t : ℝ) : (endDepth t).val.val 0 = endDepthReal t :=
  normalRay_coe_apply_of_nonneg (endDepthReal_mem t).1.le

private theorem endDepthReal_zero : endDepthReal 0 = 1 / 2 := by
  change (1 - (externalHeightDiffeomorph 0).val) / 2 = _
  rw [externalHeightDiffeomorph_zero_val, sub_zero]

private theorem endDepthReal_strictAnti : StrictAnti endDepthReal := by
  intro s t h
  change (1 - (externalHeightDiffeomorph t).val) / 2 <
    (1 - (externalHeightDiffeomorph s).val) / 2
  rw [externalHeightDiffeomorph_val, externalHeightDiffeomorph_val]
  linarith only [div_lt_div_of_pos_right (Real.arctan_strictMono h)
    (by positivity : 0 < Real.pi / 2)]

private theorem endDepthReal_le_half (t : ℝ) : endDepthReal t ≤ 1 / 2 ↔ 0 ≤ t := by
  rw [← endDepthReal_zero]
  exact endDepthReal_strictAnti.le_iff_ge

private theorem endDepthReal_lt_half {t : ℝ} (ht : 0 < t) : endDepthReal t < 1 / 2 :=
  endDepthReal_zero ▸ endDepthReal_strictAnti ht

private theorem endDepth_real_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ endDepthReal :=
  fun t ↦ ((externalHeightDiffeomorph.isLocalDiffeomorph t).comp
    (hg := isLocalDiffeomorph_subtype_val (externalHeightDiffeomorph t))).comp
      (hg := depthChange.isLocalDiffeomorph (externalHeightDiffeomorph t).val)

private theorem endDepth_isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ endDepth := by
  have hc : Continuous endDepth :=
    (continuous_normalRay.comp endDepth_real_isLocalDiffeomorph.contMDiff.continuous).subtype_mk _
  intro t
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (Subtype.val ∘ endDepth) t :=
    (endDepth_real_isLocalDiffeomorph t).comp
      (hg := isLocalDiffeomorphAt_normalRay (endDepthReal_mem t).1)
  exact h.of_comp_left (f := Subtype.val) (e := endDepth)
    (isLocalDiffeomorph_subtype_val _) hc.continuousAt

private theorem endDepth_injective : Function.Injective endDepth := by
  intro t s h
  have hh := congrArg (fun z : normalIioOpens 1 ↦ z.val.val 0) h
  rw [endDepth_coordinate, endDepth_coordinate] at hh
  exact externalHeightDiffeomorph.injective
    (Subtype.ext (depthChange.injective hh))

private theorem endDepth_exists (z : normalIioOpens 1) (hz : 0 < z.val.val 0) :
    ∃ t, endDepth t = z := by
  let x : externalHeightInterval := ⟨1 - 2 * z.val.val 0, by
    have hlt := (mem_normalIioOpens.mp z.property)
    change -1 < 1 - 2 * z.val.val 0 ∧ 1 - 2 * z.val.val 0 < 1
    constructor <;> linarith⟩
  refine ⟨externalHeightDiffeomorph.symm x, ?_⟩
  apply (homeomorphNormalIioOpens 1).injective
  apply Subtype.ext
  rw [coe_homeomorphNormalIioOpens, coe_homeomorphNormalIioOpens, endDepth_coordinate]
  change (1 - (externalHeightDiffeomorph (externalHeightDiffeomorph.symm x)).val) / 2 = _
  rw [Diffeomorph.apply_symm_apply]
  change (1 - (1 - 2 * z.val.val 0)) / 2 = _
  ring

private def roundedEndCollarFun (p : RoundedBoundary × ℝ) : intrinsicInterior :=
  ⟨roundedCoreCollar (p.1, endDepth p.2),
    (roundedCoreCollar.apply_mem_interior_iff _).2
      ((endDepth_coordinate p.2).trans_ne (endDepthReal_mem p.2).1.ne')⟩

private theorem roundedEndCollarFun_continuous : Continuous roundedEndCollarFun :=
  let hd := endDepth_isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_snd : Continuous (Prod.snd : RoundedBoundary × ℝ → ℝ))
  (roundedCoreCollar.continuous.comp (continuous_fst.prodMk hd)).subtype_mk _

private theorem roundedEndCollarFun_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ roundedEndCollarFun := by
  intro p
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) ∞
      (Subtype.val ∘ roundedEndCollarFun) p :=
    ((boundaryCoordinates.isLocalDiffeomorph.prodMap endDepth_isLocalDiffeomorph) p).comp
      (hg := roundedCoreCollar.isLocalDiffeomorph (p.1, endDepth p.2))
  exact h.of_comp_left (f := Subtype.val) (e := roundedEndCollarFun)
    (intrinsicInteriorLocalInclusion _) roundedEndCollarFun_continuous.continuousAt

private theorem roundedEndCollarFun_injective : Function.Injective roundedEndCollarFun := by
  intro p q h
  have he := roundedCoreCollar.injective (congrArg Subtype.val h)
  exact Prod.ext (congrArg (fun x : RoundedBoundary × normalIioOpens 1 ↦ x.1) he)
    (endDepth_injective (congrArg Prod.snd he))

private def roundedEndCollar :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ)
      (RoundedBoundary × ℝ) intrinsicInterior ∞ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
    (fun p : (univ : Set (RoundedBoundary × ℝ)) ↦ roundedEndCollarFun_isLocalDiffeomorph p.val)
    isOpen_univ
    roundedEndCollarFun_injective.injOn

private theorem roundedEndCollar_source : roundedEndCollar.source = univ := rfl

private theorem roundedEndCollar_apply (p : RoundedBoundary × ℝ) :
    roundedEndCollar p = roundedEndCollarFun p := rfl

private def shallowCoreCollar : Set roundedCore :=
  roundedCoreCollar '' {p | p.2.val.val 0 < 1 / 2}

private theorem shallowCoreCollar_open : IsOpen shallowCoreCollar := by
  have h : Continuous (fun z : normalIioOpens 1 ↦ z.val.val 0) :=
    (EuclideanHalfSpace.contMDiff_val_zero (k := ∞)).continuous.comp continuous_subtypeVal
  exact roundedCoreCollar.isOpenEmbedding.isOpenMap _ (isOpen_lt
    (h.comp continuous_snd) continuous_const)

private theorem closedCore_inside :
    shallowCoreCollarᶜ ⊆ (𝓡∂ 3).interior roundedCore := by
  rw [← ModelWithCorners.compl_boundary]
  intro p hp hpB
  apply hp
  exact ⟨(⟨p, hpB⟩, normalIioOpensZero one_pos), by simp, roundedCoreCollar.apply_zero _⟩

private def roundedEndCore : Set intrinsicInterior := Subtype.val ⁻¹' shallowCoreCollarᶜ

private theorem roundedEndCore_compact : IsCompact roundedEndCore := by
  apply IsEmbedding.subtypeVal.isCompact_iff.2
  rw [roundedEndCore, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.mpr closedCore_inside]
  exact shallowCoreCollar_open.isClosed_compl.isCompact

private theorem roundedEndCore_cover :
    roundedEndCore ∪ roundedEndCollar '' {p | 0 ≤ p.2} = univ := by
  apply eq_univ_of_forall
  intro q
  by_cases h : q.val ∈ shallowCoreCollar
  · right
    obtain ⟨⟨b, d⟩, hd, hq⟩ := h
    have hpos : 0 < d.val.val 0 := by
      have he := (roundedCoreCollar.apply_mem_interior_iff (b, d)).mp (hq.symm ▸ q.property)
      exact lt_of_le_of_ne d.val.property (Ne.symm he)
    obtain ⟨t, ht⟩ := endDepth_exists d hpos
    refine ⟨(b, t), (endDepthReal_le_half t).mp ?_, ?_⟩
    · have h : d.val.val 0 < 1 / 2 := hd
      rw [← ht, endDepth_coordinate] at h
      exact h.le
    · rw [roundedEndCollar_apply]
      apply Subtype.ext
      change roundedCoreCollar (b, endDepth t) = q.val
      rw [ht, hq]
  · exact Or.inl h

private theorem roundedEndCore_disjoint_tail :
    Disjoint roundedEndCore (roundedEndCollar '' {p | 1 < p.2}) := by
  refine disjoint_left.mpr ?_
  rintro q h ⟨p, hp, rfl⟩
  apply h
  rw [roundedEndCollar_apply]
  refine ⟨(p.1, endDepth p.2), ?_, rfl⟩
  change (endDepth p.2).val.val 0 < 1 / 2
  rw [endDepth_coordinate]
  exact endDepthReal_lt_half ((show (0 : ℝ) < 1 by norm_num).trans hp)

/-! ### The based cuff words of the collared interior -/

private theorem endDepth_zero : endDepth 0 = roundedCoreHalfDepth := by
  apply (homeomorphNormalIioOpens 1).injective
  apply Subtype.ext
  rw [coe_homeomorphNormalIioOpens, coe_homeomorphNormalIioOpens, endDepth_coordinate,
    endDepthReal_zero, roundedCoreHalfDepth_coordinate]

private theorem roundedEndCollar_self_zero (b : Bool) (t : I) :
    roundedEndCollar (selfCuff b (Circle.expLoop t), 0) =
      interiorComparison (selfCuffAtDepth b t) := by
  apply Subtype.ext
  apply Subtype.ext
  change (roundedCoreCollar (selfCuff b (Circle.expLoop t), endDepth 0)).val =
    (selfCuffAtDepth b t).val
  rw [endDepth_zero, selfCuffAtDepth_val]

private theorem roundedEndCollar_self_base (b : Bool) :
    roundedEndCollar (selfCuff b 1, 0) = interiorComparison (selfCuffAtDepth b 0) := by
  have h := roundedEndCollar_self_zero b (0 : I)
  rw [show Circle.expLoop 0 = 1 from Circle.expLoop.source] at h
  exact h

private theorem roundedEndCollar_external_zero (u : Circle) :
    roundedEndCollar (externalCuff u, 0) = interiorComparison (externalCuffAtDepth u) := by
  apply Subtype.ext
  apply Subtype.ext
  change (roundedCoreCollar (externalCuff u, endDepth 0)).val = (externalCuffAtDepth u).val
  rw [endDepth_zero, externalCuffAtDepth_val]

private def roundedEndSelfTail (b : Bool) : Path roundedBase (selfCuffAtDepth b 0) :=
  (roundedGroupEquiv_selfCuffDepth b).choose

private def roundedEndExternalTail : Path roundedBase (externalCuffAtDepth 1) :=
  roundedGroupEquiv_externalCuffDepthLoop.choose

private def roundedEndTail (r : Fin 3) :
    Path (interiorComparison roundedBase)
      (roundedEndCollar (roundedGenusTwoMarking.cuff r 1, 0)) := by
  refine if h₀ : r = 0 then ?_ else if h₁ : r = 1 then ?_ else ?_
  · subst r
    exact ((roundedEndSelfTail true).map interiorComparison.continuous).cast rfl
      (roundedEndCollar_self_base true)
  · subst r
    exact ((roundedEndSelfTail false).map interiorComparison.continuous).cast rfl
      (roundedEndCollar_self_base false)
  · have h₂ : r = 2 := by omega
    subst r
    exact (roundedEndExternalTail.map interiorComparison.continuous).cast rfl
      (roundedEndCollar_external_zero 1)

/-- The rounded product bar is a three-manifold with a collared genus-two end.
The zero slice lies halfway into the original collar, directed outwards
as the collar parameter increases (X l.649–656). -/
def roundedCollaredGenusTwoEnd : CollaredGenusTwoEnd where
  carrier := intrinsicInterior
  orientation := roundedEndOrientation
  boundary := roundedGenusTwoMarking
  collar := roundedEndCollar.toOpenPartialHomeomorph
  collar_source := roundedEndCollar_source
  collar_smooth := roundedEndCollar.contMDiffOn
  collar_symm_smooth := roundedEndCollar.symm.contMDiffOn
  core := roundedEndCore
  compact_core := roundedEndCore_compact
  core_cover := roundedEndCore_cover
  core_disjoint_tail := roundedEndCore_disjoint_tail
  basepoint := interiorComparison roundedBase
  tail := roundedEndTail

/-- The carrier of the collared end is the open rounded product interior. -/
def roundedCollaredGenusTwoEndHomeomorph : roundedInterior ≃ₜ roundedCollaredGenusTwoEnd.carrier :=
  interiorComparison

private theorem compact_depthBand {d : ℝ} (hd : d < 1) :
    IsCompact {z : normalIioOpens 1 | z.val.val 0 ≤ d} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.2
  have hs : Subtype.val '' {z : normalIioOpens 1 | z.val.val 0 ≤ d} =
      normalRay '' Icc 0 d := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val.val 0, ⟨q.val.property, hq⟩, normalRay_normalCoord q.val⟩
    · rintro ⟨u, hu, rfl⟩
      have he := normalRay_coe_apply_of_nonneg hu.1
      refine ⟨⟨normalRay u, ?_⟩, ?_, rfl⟩
      · rw [mem_normalIioOpens, he]
        exact hu.2.trans_lt hd
      · change (normalRay u).val 0 ≤ d
        rw [he]
        exact hu.2
  rw [hs]
  exact isCompact_Icc.image continuous_normalRay

/-- Closed outward rays of the actual rounded end are closed in the open bar. Their
only additional points in the compact rounded core lie on its boundary. -/
theorem roundedEnd_isClosed_ray (R : ℝ) :
    IsClosed (roundedCollaredGenusTwoEnd.collar '' {p | R ≤ p.2}) := by
  let D : Set (normalIioOpens 1) := {z | z.val.val 0 ≤ endDepthReal R}
  let U : Set (RoundedBoundary × normalIioOpens 1) := univ ×ˢ D
  have hcompact : IsCompact (roundedCoreCollar '' U) :=
    (isCompact_univ.prod (compact_depthBand (endDepthReal_mem R).2)).image
      roundedCoreCollar.continuous
  have he : roundedCollaredGenusTwoEnd.collar '' {p | R ≤ p.2} =
      Subtype.val ⁻¹' (roundedCoreCollar '' U) := by
    ext q
    change q ∈ roundedEndCollar '' {p | R ≤ p.2} ↔ q.val ∈ roundedCoreCollar '' U
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1, endDepth p.2), ⟨trivial, ?_⟩, rfl⟩
      change (endDepth p.2).val.val 0 ≤ endDepthReal R
      rw [endDepth_coordinate]
      exact endDepthReal_strictAnti.antitone hp
    · rintro ⟨⟨b, z⟩, ⟨-, hz⟩, hq⟩
      have hi := (roundedCoreCollar.apply_mem_interior_iff (b, z)).mp (hq.symm ▸ q.property)
      obtain ⟨t, ht⟩ := endDepth_exists z (lt_of_le_of_ne z.val.property (Ne.symm hi))
      refine ⟨(b, t), ?_, Subtype.ext ?_⟩
      · change z.val.val 0 ≤ endDepthReal R at hz
        rw [← ht, endDepth_coordinate] at hz
        exact endDepthReal_strictAnti.le_iff_ge.mp hz
      · change roundedCoreCollar (b, endDepth t) = q.val
        rw [ht, hq]
  rw [he]
  exact hcompact.isClosed.preimage continuous_subtypeVal

/-- Inclusion of the open product bar in the ambient torus times the real line
(X l.624–632, 1619–1620). -/
def roundedEndAmbient (x : roundedCollaredGenusTwoEnd.carrier) : Ambient := x.val.val

theorem roundedEndAmbient_injective : Function.Injective roundedEndAmbient :=
  Subtype.val_injective.comp Subtype.val_injective

/-- Identify the regular open sublevel model with the marked product-bar interior. -/
def roundedInteriorToEnd : C(roundedInterior, roundedCollaredGenusTwoEnd.carrier) :=
  interiorComparison.toContinuousMap

/-- Normal coordinate zero in the marked end is the half-depth slice of the whole-core collar. -/
theorem roundedInteriorToEnd_halfDepth (p : RoundedBoundary) (x : roundedInterior)
    (hx : x.val = (roundedCoreCollar (p, roundedCoreHalfDepth)).val) :
    roundedInteriorToEnd x = roundedCollaredGenusTwoEnd.collar (p, 0) := by
  apply roundedEndAmbient_injective
  change x.val = (roundedCoreCollar (p, endDepth 0)).val
  exact endDepth_zero ▸ hx

/-- The ambient inclusion uses the regular-sublevel smooth structure, also in the
complex-times-real coordinates of the marked end (X l.1619–1620). -/
theorem roundedEndAmbient_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) ambientModel ∞ roundedEndAmbient := by
  let j := (Subtype.val : roundedCore → Ambient)
  have hs : ContMDiff (𝓡∂ 3) ambientModel ∞ j :=
    contMDiff_subtypeVal_scalarRegularSublevel coreEquation_regular ambient_dim (by simp)
      coreEquation_contMDiff
  have hj (x : roundedCore) : (mfderiv (𝓡∂ 3) ambientModel j x).IsInvertible :=
    isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      (coreEquation_contMDiff.of_le (by simp)) coreEquation_regular ambient_dim x
  change IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) ambientModel ∞
    (j ∘ (Subtype.val : intrinsicInterior → roundedCore))
  exact fun x => isLocalDiffeomorphAt_of_injective_mfderiv
    (hs.comp intrinsicInteriorLocalInclusion.contMDiff).contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint (by simp)
    (isInvertible_mfderiv_comp (f := (Subtype.val : intrinsicInterior → roundedCore))
      (g := j) (hj x.val)
      ((intrinsicInteriorLocalInclusion x).isInvertible_mfderiv (by simp))).injective
    (by simp [Module.finrank_prod])

/-- Each height of the marked open end is one constant depth of the original
compact collar, with the same boundary parameter (X l.1619–1620). -/
theorem roundedEndAmbient_collar_depth (h : ℝ) :
    ∃ d : normalIioOpens 1, ∀ b : RoundedBoundary,
      roundedEndAmbient (roundedCollaredGenusTwoEnd.collar (b, h)) =
        (roundedCoreCollar (b, d)).val :=
  ⟨endDepth h, fun _ => rfl⟩

/-- The fundamental group of the collared end in the marked free basis of the rounded bar. -/
def roundedEndGroupEquiv :
    PathGroup roundedCollaredGenusTwoEnd.carrier roundedCollaredGenusTwoEnd.basepoint ≃*
      FreeGroup (Fin 2) :=
  pathGroupEquiv.trans
    ((FundamentalGroup.homeomorphMulEquivOfEq interiorComparison.symm
      (interiorComparison.symm_apply_apply roundedBase)).trans
      (pathGroupEquiv.symm.trans roundedGroupEquiv))

private theorem roundedEndGroupEquiv_map (γ : Path roundedBase roundedBase) :
    roundedEndGroupEquiv (pathClass (γ.map interiorComparison.continuous)) =
      roundedGroupEquiv (pathClass γ) := by
  let e := FundamentalGroup.homeomorphMulEquivOfEq interiorComparison.symm
    (interiorComparison.symm_apply_apply roundedBase)
  have he : e.symm (FundamentalGroup.fromPath (.mk γ.symm)) =
      FundamentalGroup.fromPath (.mk (γ.map interiorComparison.continuous).symm) := by
    dsimp [e]
    rw [FundamentalGroup.homeomorphMulEquivOfEq_symm_apply]
    change FundamentalGroup.mapOfEq interiorComparison.toContinuousMap rfl _ = _
    rw [FundamentalGroup.mapOfEq_rfl]
    exact (TauCeti.FundamentalGroup.map_fromPath interiorComparison.toContinuousMap
      roundedBase γ.symm).trans (by rfl)
  change roundedGroupEquiv (pathGroupEquiv.symm (e
    (FundamentalGroup.fromPath (.mk (γ.map interiorComparison.continuous).symm)))) = _
  rw [← he, MulEquiv.apply_symm_apply, ← pathGroupEquiv_pathClass, MulEquiv.symm_apply_apply]

private theorem basedLoop_eq_of_eq_cast {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (l : Path y y) (m : Path z z) (h : z = y) (hm : ∀ t, m t = l t) :
    (((p.cast rfl h).trans m).trans (p.cast rfl h).symm) = (p.trans l).trans p.symm := by
  subst z
  have he : m = l := Path.ext (funext hm)
  subst m
  rfl

private theorem endSelf_cuff_word (b : Bool) :
    roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass (if b then 0 else 1)) =
      FreeGroup.of (if b then (0 : Fin 2) else 1) := by
  let p := roundedEndSelfTail b
  let γ := (p.trans (selfCuffDepthLoop b)).trans p.symm
  have hb : roundedCollaredGenusTwoEnd.basedCuff (if b then 0 else 1) =
      γ.map interiorComparison.continuous := by
    rw [show γ = (p.trans (selfCuffDepthLoop b)).trans p.symm from rfl,
      Path.map_trans, Path.map_trans, ← Path.map_symm]
    have h : ∀ t : I, roundedCollaredGenusTwoEnd.cuffLoop (if b then 0 else 1) t =
        (selfCuffDepthLoop b).map interiorComparison.continuous t := by
      intro t
      cases b <;> exact roundedEndCollar_self_zero _ _
    cases b
    · exact basedLoop_eq_of_eq_cast (p.map interiorComparison.continuous) _
        (roundedCollaredGenusTwoEnd.cuffLoop 1)
        (roundedEndCollar_self_base false) h
    · exact basedLoop_eq_of_eq_cast (p.map interiorComparison.continuous) _
        (roundedCollaredGenusTwoEnd.cuffLoop 0)
        (roundedEndCollar_self_base true) h
  rw [CollaredGenusTwoEnd.cuffClass, hb, roundedEndGroupEquiv_map]
  exact (roundedGroupEquiv_selfCuffDepth b).choose_spec

private theorem endExternal_cuff_word :
    roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 2) =
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  let p := roundedEndExternalTail
  let γ := (p.trans externalCuffDepthLoop).trans p.symm
  have hb : roundedCollaredGenusTwoEnd.basedCuff 2 = γ.map interiorComparison.continuous := by
    rw [show γ = (p.trans externalCuffDepthLoop).trans p.symm from rfl,
      Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact basedLoop_eq_of_eq_cast (p.map interiorComparison.continuous) _
      (roundedCollaredGenusTwoEnd.cuffLoop 2) (roundedEndCollar_external_zero 1)
      (fun t ↦ roundedEndCollar_external_zero (Circle.expLoop t))
  rw [CollaredGenusTwoEnd.cuffClass, hb, roundedEndGroupEquiv_map]
  exact roundedGroupEquiv_externalCuffDepthLoop.choose_spec

/-- The actual end's two self cuffs give the free generators and its external cuff
gives their commutator (X l.624–632, l.720–721). -/
theorem roundedEnd_cuffWords :
    roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 0) = FreeGroup.of 0 ∧
    roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 1) = FreeGroup.of 1 ∧
    roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 2) =
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ :=
  ⟨endSelf_cuff_word true, endSelf_cuff_word false, endExternal_cuff_word⟩

/-- The actual self circles normally generate the rounded product bar's fundamental group
(X l.718–721). -/
theorem roundedEnd_normallyGenerated :
    Subgroup.normalClosure {roundedCollaredGenusTwoEnd.cuffClass 0,
      roundedCollaredGenusTwoEnd.cuffClass 1} = ⊤ := by
  let f := roundedEndGroupEquiv.toMonoidHom
  apply Subgroup.map_injective (f := f) roundedEndGroupEquiv.injective
  rw [Subgroup.map_normalClosure _ f roundedEndGroupEquiv.surjective,
    Subgroup.map_top_of_surjective f roundedEndGroupEquiv.surjective,
    Set.image_insert_eq, Set.image_singleton]
  change Subgroup.normalClosure
    {roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 0),
      roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass 1)} = ⊤
  rw [roundedEnd_cuffWords.1, roundedEnd_cuffWords.2.1, eq_top_iff,
    ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> exact Subgroup.subset_normalClosure (by simp)

/-- Each real level has one basing path comparing all projected words there with
the free basis of the marked end (X l.1619–1624). -/
theorem roundedEnd_wordTail {p : RoundedBoundary}
    (hp : roundedBoundaryTorusProjection p = torusBase) (h : ℝ) :
    let j : C(RoundedBoundary, roundedCollaredGenusTwoEnd.carrier) :=
      ⟨fun q => roundedCollaredGenusTwoEnd.collar (q, h),
        roundedCollaredGenusTwoEnd.continuous_collar.comp (continuous_id.prodMk continuous_const)⟩
    ∃ t : Path roundedCollaredGenusTwoEnd.basepoint (j p), ∀ l : Path p p,
      roundedEndGroupEquiv (pathClass ((t.trans (l.map j.continuous)).trans t.symm)) =
        torusGroupEquiv (PathGroup.mapOfEq roundedBoundaryTorusProjection hp (pathClass l)) := by
  let d := endDepth h
  have hd : d.val.val 0 ≠ 0 := (endDepth_coordinate h).trans_ne (endDepthReal_mem h).1.ne'
  let : PathConnectedSpace (Ico (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ico (𝕜 := ℝ) 0 1).isPathConnected ⟨0, le_rfl, zero_lt_one⟩)
  let : PathConnectedSpace (normalIioOpens 1) :=
    (homeomorphNormalIioOpens 1).symm.pathConnectedSpace
  obtain ⟨t, ht⟩ := roundedCollarPush_wordTail hp d hd
    (PathConnectedSpace.somePath (normalIioOpensZero one_pos) d)
  refine ⟨t.map interiorComparison.continuous, fun l => ?_⟩
  rw [← ht, ← roundedEndGroupEquiv_map, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

end

end ExoticS4.KnotBar.ProductBar
