module

import all ExoticS4.Paper.Manifold.ProductBarExternal

import all ExoticS4.Paper.Manifold.ProductBarSelf
import all ExoticS4.Paper.Manifold.ProductBarCore
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

public import ExoticS4.Paper.Manifold.ProductBarOppositePaths
public import ExoticS4.Paper.Manifold.ProductBarProjection

/-!
# Opposite-pants paths on the rounded boundary

The two actual transverse strips at their angular basepoints have the foot
and return arc used in the slit torus calculation (X l.750–756).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open TauCeti.EuclideanHalfSpace
open scoped unitInterval Manifold

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private def boundaryExternal : C(ℝ, RoundedBoundary) :=
  ⟨fun s ↦ externalCuffCollar (1, s), by
    have h : Continuous externalCuffCollar := by
      rw [← continuousOn_univ, ← externalCuffCollar_source]
      exact externalCuffCollar.toOpenPartialHomeomorph.continuousOn
    exact h.comp (continuous_const.prodMk continuous_id)⟩

private def boundarySelf : C(ℝ, RoundedBoundary) :=
  ⟨fun s ↦ selfCuffCollar false (1, s), by
    have h : Continuous (selfCuffCollar false) := by
      rw [← continuousOn_univ, ← selfCuffCollar_source]
      exact (selfCuffCollar false).toOpenPartialHomeomorph.continuousOn
    exact h.comp (continuous_const.prodMk continuous_id)⟩

private def normalPath (a b : ℝ) : Path a b where
  toFun t := (1 - (t : ℝ)) * a + (t : ℝ) * b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The transverse arc from the positive external parallel to the negative one. -/
def externalBoundaryArcAt (s : ℝ) : Path (boundaryExternal s) (boundaryExternal (-s)) :=
  (normalPath s (-s)).map boundaryExternal.continuous

/-- The actual transverse arc at angular parameter one, from B to C (X l.750). -/
def externalBoundaryArc : Path (boundaryExternal 1) (boundaryExternal (-1)) :=
  externalBoundaryArcAt 1

/-- The actual transverse arc at angular parameter one across the C self cuff (X l.751). -/
def selfBoundaryArc : Path (boundarySelf (-1)) (boundarySelf 1) :=
  (normalPath (-1) 1).map boundarySelf.continuous

/-- The two actual external basepoints have equal punctured-torus projection. -/
theorem externalBoundaryArc_projected_endpoints :
    roundedBoundaryTorusProjection (boundaryExternal 1) =
      roundedBoundaryTorusProjection (boundaryExternal (-1)) :=
  Subtype.ext (externalCuffCollar_torus_neg 1 1).symm

private theorem externalProjection_abs (s : ℝ) :
    roundedBoundaryTorusProjection (boundaryExternal |s|) =
      roundedBoundaryTorusProjection (boundaryExternal s) := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (lt_of_not_ge hs)]
    exact Subtype.ext (externalCuffCollar_torus_neg 1 s)

/-- The projection of the actual external strip arc contracts relative to its
common projected basepoint (X l.750–756). -/
theorem externalBoundaryArcAt_projection_contracts (s : ℝ) (hs : 0 ≤ s) :
    (((externalBoundaryArcAt s).map roundedBoundaryTorusProjection.continuous).cast rfl
      (Subtype.ext (externalCuffCollar_torus_neg 1 s).symm)).Homotopic (Path.refl _) := by
  let radius : Path s s :=
    ⟨⟨fun t ↦ |normalPath s (-s) t|, (normalPath s (-s)).continuous.abs⟩,
      by simp [abs_of_nonneg hs], by simp [abs_of_nonneg hs]⟩
  let f := roundedBoundaryTorusProjection.comp boundaryExternal
  have h : (radius.map f.continuous).Homotopic ((Path.refl s).map f.continuous) :=
    (SimplyConnectedSpace.paths_homotopic radius (Path.refl s)).map f
  have hpath : radius.map f.continuous =
      ((externalBoundaryArcAt s).map roundedBoundaryTorusProjection.continuous).cast rfl
        (Subtype.ext (externalCuffCollar_torus_neg 1 s).symm) :=
    Path.ext (funext fun t ↦ externalProjection_abs (normalPath s (-s) t))
  rwa [hpath, Path.map_refl] at h

/-- At unit scale the projected transverse arc contracts at the common foot. -/
theorem externalBoundaryArc_projection_contracts :
    ((externalBoundaryArc.map roundedBoundaryTorusProjection.continuous).cast rfl
      externalBoundaryArc_projected_endpoints).Homotopic (Path.refl _) :=
  externalBoundaryArcAt_projection_contracts 1 zero_le_one

private theorem self_in_strip (s : ℝ) : boundarySelf s ∈ (selfStrip false : Set RoundedBoundary) := by
  rw [← selfCuffCollar_target]
  exact (selfCuffCollar false).map_source (by simp)

private def transverseCircle : C(ℝ, Circle) :=
  ⟨fun s ↦ (boundarySelf s).val.val.1.1, by fun_prop⟩

private theorem transverse_real (s : ℝ) : (1 / 2 : ℝ) < (transverseCircle s : ℂ).re :=
  (self_in_strip s).2

private theorem self_snd_one (s : ℝ) : (boundarySelf s).val.val.1.2 = (1 : Circle) := by
  have h := congrArg Prod.fst ((selfStripDiffeomorph false).apply_symm_apply (1, s))
  change (((selfStripDiffeomorph false).symm (1, s)).val.val.val.1).2 = 1 at h
  change (selfCuffCollar false (1, s)).val.val.1.2 = 1
  rw [selfCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  exact h

private theorem transverse_ne_one {s : ℝ} (hs : s ≠ 0) : transverseCircle s ≠ 1 := by
  intro h
  obtain ⟨u, hu⟩ :=
    (mem_range_selfCuff false (boundarySelf s)).mpr ⟨(self_in_strip s).1, h⟩
  have hu' := (selfCuffCollar_zero false u).trans hu
  have hp := (selfCuffCollar false).toOpenPartialHomeomorph.injOn (by simp) (by simp) hu'
  exact hs (congrArg Prod.snd hp).symm

private def firstTransverse : slitCircle := ⟨transverseCircle (-1), transverse_ne_one (by norm_num)⟩
private def lastTransverse : slitCircle := ⟨transverseCircle 1, transverse_ne_one (by norm_num)⟩

private def footTransverse : Path firstTransverse.val lastTransverse.val :=
  (normalPath (-1) 1).map transverseCircle.continuous

private def cutToPunctured : C(cutTorus, puncturedTorus) :=
  ⟨fun q ↦ ⟨q.val, (torusRadiusSq_pos_iff _).mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans q.property)⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- The boundary realization of the horizontal pants torus coordinates. -/
def upperBoundary : C(horizontalPantsFeet, RoundedBoundary) :=
  ⟨fun p ↦ (horizontalPantsFeetHomeomorph.symm p).val.val, by fun_prop⟩

/-- The boundary realization of the vertical pants torus coordinates. -/
def lowerBoundary : C(verticalPantsFeet, RoundedBoundary) :=
  ⟨fun p ↦ (verticalPantsFeetHomeomorph.symm p).val.val, by fun_prop⟩

private theorem upperBoundary_torus (p : horizontalPantsFeet) :
    (upperBoundary p).val.val.1 = p.val.val := by
  have h := congrArg (fun q : horizontalPantsFeet ↦ q.val.val)
    (horizontalPantsFeetHomeomorph.apply_symm_apply p)
  exact h

private theorem lowerBoundary_torus (p : verticalPantsFeet) :
    (lowerBoundary p).val.val.1 = p.val.val := by
  have h := congrArg (fun q : verticalPantsFeet ↦ q.val.val)
    (verticalPantsFeetHomeomorph.apply_symm_apply p)
  exact h

private theorem externalFoot_eq (s : ℝ) :
    (((boundaryExternal s).val.val.1.1 : Circle) : ℂ).re =
      (externalHeightDiffeomorph s).val ^ 2 - 1 / 2 := by
  let b := boundaryExternal s
  have hb := (Set.ext_iff.mp roundedCore_boundary b.val).mp b.property
  change b.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq b.val.val.1 = 0 at hb
  have ht : b.val.val.2 = (externalHeightDiffeomorph s).val := externalCuffCollar_height 1 s
  have hv : b.val.val.1.2 = (-1 : Circle) := externalCuffCollar_one_torus_snd s
  simp only [torusRadiusSq, hv, ht, Circle.coe_neg, Circle.coe_one, Complex.neg_re,
    Complex.one_re] at hb
  change (b.val.val.1.1 : ℂ).re = _
  linarith

private theorem externalHeight_pos {s : ℝ} (hs : 0 < s) : 0 < (externalHeightDiffeomorph s).val :=
  div_pos (Real.arctan_pos.mpr hs) (by positivity)

private def externalFootAt (s : ℝ) (hs : 0 < s) : slitCircle :=
  ⟨(boundaryExternal s).val.val.1.1, fun h ↦ by
    have hf := externalFoot_eq s
    rw [h] at hf
    have hlt : (externalHeightDiffeomorph s).val < 1 := (externalHeightDiffeomorph s).property.2
    norm_num at hf
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos (externalHeight_pos hs) one_pos)]⟩

private theorem externalFootAt_radius (s : ℝ) (hs : 0 < s) :
    (1 / 2 : ℝ) < 1 + ((externalFootAt s hs).val : ℂ).re := by
  change (1 / 2 : ℝ) < 1 + (((boundaryExternal s).val.val.1.1 : Circle) : ℂ).re
  rw [externalFoot_eq]
  linarith [sq_pos_of_pos (externalHeight_pos hs)]

private def externalFeetAt (s : ℝ) (hs : 0 < s) : cutTorus :=
  ⟨((externalFootAt s hs).val, -1), by
    change 1 / 2 < torusRadiusSq ((externalFootAt s hs).val, -1)
    simp only [torusRadiusSq, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    linarith [externalFootAt_radius s hs]⟩

private def selfFeet (s : ℝ) : cutTorus :=
  ⟨(transverseCircle s, 1), by
    change 1 / 2 < torusRadiusSq (transverseCircle s, 1)
    unfold torusRadiusSq
    simp only [Circle.coe_one, Complex.one_re]
    linarith [transverse_real s]⟩

/-- The B-side foot of the external parallel at positive scale. -/
def upperExternalAt (s : ℝ) (hs : 0 < s) : horizontalPantsFeet :=
  ⟨externalFeetAt s hs, slitCenter.property⟩

/-- The C-side foot of the external parallel at positive scale. -/
def lowerExternalAt (s : ℝ) (hs : 0 < s) : verticalPantsFeet :=
  ⟨externalFeetAt s hs, (externalFootAt s hs).property⟩

/-- The B-side external basepoint in the coordinates of the horizontal pants. -/
def upperExternal : horizontalPantsFeet := upperExternalAt 1 one_pos

/-- The C-side external basepoint in the coordinates of the vertical pants. -/
def lowerExternal : verticalPantsFeet := lowerExternalAt 1 one_pos

/-- A nonzero C-side self-collar level, in the coordinates of the vertical pants. -/
def lowerSelf (s : ℝ) (hs : s ≠ 0) : verticalPantsFeet :=
  ⟨selfFeet s, transverse_ne_one hs⟩

private theorem boundary_of_torus_in_sheet (sign : ℝ) (hSign : sign ^ 2 = 1)
    {a b : RoundedBoundary} (ha : a ∈ signedSheet sign) (hb : b ∈ signedSheet sign)
    (h : a.val.val.1 = b.val.val.1) : a = b := by
  exact congrArg (fun p : signedSheet sign ↦ p.val)
    ((signedSheetDiffeomorph sign hSign).injective
      (show signedSheetDiffeomorph sign hSign ⟨a, ha⟩ =
        signedSheetDiffeomorph sign hSign ⟨b, hb⟩ from Subtype.ext h))

/-- The upper pants foot realizes the external cuff at level `s`. -/
theorem upperExternalAt_boundary (s : ℝ) (hs : 0 < s) :
    upperBoundary (upperExternalAt s hs) = externalCuffCollar (1, s) := by
  apply boundary_of_torus_in_sheet (1 : ℝ) (by norm_num)
  · exact (horizontalPantsFeetHomeomorph.symm _).val.property
  · change 0 < 1 * (externalCuffCollar (1, s)).val.val.2
    rw [one_mul, externalCuffCollar_height]
    exact externalHeight_pos hs
  · rw [upperBoundary_torus]
    exact Prod.ext rfl (externalCuffCollar_one_torus_snd s).symm

/-- The lower pants foot realizes the external cuff at the reflected level. -/
theorem lowerExternalAt_boundary (s : ℝ) (hs : 0 < s) :
    lowerBoundary (lowerExternalAt s hs) = externalCuffCollar (1, -s) := by
  apply boundary_of_torus_in_sheet (-1 : ℝ) (by norm_num)
  · exact (verticalPantsFeetHomeomorph.symm _).val.property
  · change 0 < (-1) * (externalCuffCollar (1, -s)).val.val.2
    rw [externalCuffCollar_height, Real.arctan_neg, neg_div, neg_one_mul, neg_neg]
    exact externalHeight_pos hs
  · rw [lowerBoundary_torus, externalCuffCollar_torus_neg]
    exact Prod.ext rfl (externalCuffCollar_one_torus_snd s).symm

/-- The marked vertical foot at a nonzero self-collar level lies on that parallel. -/
theorem lowerSelf_boundary (s : ℝ) (hs : s ≠ 0) :
    lowerBoundary (lowerSelf s hs) = selfCuffCollar false (1, s) := by
  apply boundary_of_torus_in_sheet (-1 : ℝ) (by norm_num)
  · exact (verticalPantsFeetHomeomorph.symm (lowerSelf s hs)).val.property
  · exact (self_in_strip s).1
  · rw [lowerBoundary_torus]
    exact (Prod.ext rfl (self_snd_one s)).symm

/-- The common punctured-torus projection from either pants coordinate space. -/
def projectedPants (S : Set cutTorus) : C(S, puncturedTorus) :=
  cutToPunctured.comp ⟨Subtype.val, continuous_subtypeVal⟩

private theorem projected_upper (p : horizontalPantsFeet) :
    projectedPants horizontalPantsFeet p = roundedBoundaryTorusProjection (upperBoundary p) :=
  Subtype.ext (upperBoundary_torus p).symm

private theorem projected_lower (p : verticalPantsFeet) :
    projectedPants verticalPantsFeet p = roundedBoundaryTorusProjection (lowerBoundary p) :=
  Subtype.ext (lowerBoundary_torus p).symm

private theorem selfProjected_base (s : ℝ) (hs : s ≠ 0) :
    projectedPants verticalPantsFeet (lowerSelf s hs) =
      roundedBoundaryTorusProjection (boundarySelf s) :=
  (projected_lower _).trans (congrArg roundedBoundaryTorusProjection (lowerSelf_boundary s hs))

set_option backward.isDefEq.respectTransparency false in
/-- The projected self-cuff return is in the projected B pants image when based
by the chosen paths in the actual C pants. Both external endpoints have the
same projected basepoint, and the projected external strip contracts there
(X l.750–756). -/
theorem oppositePants_roundedBoundaryAt (s : ℝ) (hs : 0 < s) :
    let p₀ := lowerSelf (-1) (by norm_num)
    let p₁ := lowerSelf 1 (by norm_num)
    let projC := projectedPants verticalPantsFeet
    let arc := (selfBoundaryArc.map roundedBoundaryTorusProjection.continuous).cast
      (selfProjected_base (-1) (by norm_num)) (selfProjected_base 1 (by norm_num))
    ∃ (ρ : Path (lowerExternalAt s hs) p₀) (δ : Path p₀ p₁),
      PathGroup.conjPath (ρ.map projC.continuous)
        (pathClass ((δ.map projC.continuous).trans arc.symm)) ∈
          (PathGroup.map (projectedPants horizontalPantsFeet) (upperExternalAt s hs)).range := by
  intro p₀ p₁ projC arc
  obtain ⟨ρ, δ, g, hg⟩ := oppositePants_torusPaths (externalFootAt s hs)
    firstTransverse lastTransverse (externalFootAt_radius s hs)
    (transverse_real (-1)) (transverse_real 1) footTransverse
    (fun t ↦ transverse_real (normalPath (-1) 1 t))
  refine ⟨ρ, δ, g, ?_⟩
  let incB : C(horizontalPantsFeet, cutTorus) := ⟨Subtype.val, continuous_subtypeVal⟩
  let incC : C(verticalPantsFeet, cutTorus) := ⟨Subtype.val, continuous_subtypeVal⟩
  let γ : Path (incC p₀) (incC p₁) :=
    ⟨⟨fun t ↦ selfFeet (normalPath (-1) 1 t), by
      exact ((transverseCircle.continuous.comp (normalPath (-1) 1).continuous).prodMk
        continuous_const).subtype_mk _⟩, by simp [selfFeet, incC, p₀, lowerSelf],
      by simp [selfFeet, incC, p₁, lowerSelf]⟩
  change PathGroup.map incB (upperExternalAt s hs) g =
    PathGroup.conjPath (ρ.map incC.continuous)
      (pathClass ((δ.map incC.continuous).trans γ.symm)) at hg
  let ρ' : Path (lowerExternalAt s hs) p₀ := ρ
  let δ' : Path p₀ p₁ := δ
  let tail := ρ'.map incC.continuous
  let returnPath := (δ'.map incC.continuous).trans γ.symm
  have h := (congrArg (PathGroup.map cutToPunctured (incB (upperExternalAt s hs))) hg).trans
    (PathGroup.map_conjPath cutToPunctured tail (pathClass returnPath))
  have hReturn : returnPath.map cutToPunctured.continuous =
      (δ'.map projC.continuous).trans arc.symm := by
    apply Path.ext
    funext t
    simp only [returnPath, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs
    · rfl
    · apply Subtype.ext
      exact Prod.ext rfl (self_snd_one _).symm
  have ht : tail.map cutToPunctured.continuous = ρ'.map projC.continuous :=
    Path.ext (funext fun _ ↦ rfl)
  have hm : PathGroup.map cutToPunctured (incC p₀) (pathClass returnPath) =
      pathClass ((δ'.map projC.continuous).trans arc.symm) :=
    (PathGroup.map_pathClass cutToPunctured returnPath).trans (congrArg pathClass hReturn)
  have hmap := congrArg
    (fun f : PathGroup horizontalPantsFeet (upperExternalAt s hs) →*
      PathGroup puncturedTorus (projectedPants horizontalPantsFeet (upperExternalAt s hs)) ↦ f g)
    (PathGroup.map_comp cutToPunctured incB (upperExternalAt s hs))
  exact hmap.trans (h.trans (congrArg₂ (fun p g ↦ PathGroup.conjPath p g) ht hm))

/-- The projected return for the unit external parallels. -/
theorem oppositePants_roundedBoundary :
    let p₀ := lowerSelf (-1) (by norm_num)
    let p₁ := lowerSelf 1 (by norm_num)
    let projC := projectedPants verticalPantsFeet
    let arc := (selfBoundaryArc.map roundedBoundaryTorusProjection.continuous).cast
      (selfProjected_base (-1) (by norm_num)) (selfProjected_base 1 (by norm_num))
    ∃ (ρ : Path lowerExternal p₀) (δ : Path p₀ p₁),
      PathGroup.conjPath (ρ.map projC.continuous)
        (pathClass ((δ.map projC.continuous).trans arc.symm)) ∈
          (PathGroup.map (projectedPants horizontalPantsFeet) upperExternal).range :=
  oppositePants_roundedBoundaryAt 1 one_pos

/-- The torus projection after inserting a boundary point at a specified normal depth
of the actual smooth rounded-core collar. -/
def projectionAtDepth (d : normalIioOpens 1) : C(RoundedBoundary, puncturedTorus) :=
  ⟨fun p ↦ roundedCoreTorusProjection (roundedCoreCollar (p, d)),
    roundedCoreTorusProjection.continuous.comp
      (roundedCoreCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- The projected track of the marked point during a normal collar push. -/
def projectionDepthTrack {d₀ d₁ : normalIioOpens 1} (r : Path d₀ d₁) (p : RoundedBoundary) :
    Path (projectionAtDepth d₀ p) (projectionAtDepth d₁ p) :=
  r.map (roundedCoreTorusProjection.continuous.comp
    (roundedCoreCollar.continuous.comp (continuous_const.prodMk continuous_id)))

/-- Moving a rounded-boundary loop inward through the whole-core collar preserves
its projected class after using the track of the basepoint (X l.750–756). -/
theorem projectionAtDepth_conj {d₀ d₁ : normalIioOpens 1} (r : Path d₀ d₁)
    (p : RoundedBoundary) (g : PathGroup RoundedBoundary p) :
    PathGroup.conjPath (projectionDepthTrack r p) (PathGroup.map (projectionAtDepth d₁) p g) =
      PathGroup.map (projectionAtDepth d₀) p g := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective p g
  simp only [PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let S : C(I × I, puncturedTorus) :=
    ⟨fun st ↦ roundedCoreTorusProjection (roundedCoreCollar (γ st.1, r st.2)),
      roundedCoreTorusProjection.continuous.comp (roundedCoreCollar.continuous.comp
        ((γ.continuous.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)))⟩
  apply homotopic_of_square S (γ.map (projectionAtDepth d₀).continuous)
    (projectionDepthTrack r p) (projectionDepthTrack r p) (γ.map (projectionAtDepth d₁).continuous)
  · intro t
    change roundedCoreTorusProjection (roundedCoreCollar (γ t, d₀)) =
      roundedCoreTorusProjection (roundedCoreCollar (γ t, r 0))
    rw [r.source]
  · intro t
    change roundedCoreTorusProjection (roundedCoreCollar (p, r t)) =
      roundedCoreTorusProjection (roundedCoreCollar (γ 1, r t))
    rw [γ.target]
  · intro t
    change roundedCoreTorusProjection (roundedCoreCollar (p, r t)) =
      roundedCoreTorusProjection (roundedCoreCollar (γ 0, r t))
    rw [γ.source]
  · intro t
    change roundedCoreTorusProjection (roundedCoreCollar (γ t, d₁)) =
      roundedCoreTorusProjection (roundedCoreCollar (γ t, r 1))
    rw [r.target]


private theorem projectionAtDepth_zero :
    projectionAtDepth (normalIioOpensZero one_pos) = roundedBoundaryTorusProjection := by
  apply ContinuousMap.ext
  intro p
  change roundedCoreTorusProjection (roundedCoreCollar (p, normalIioOpensZero one_pos)) =
    roundedCoreTorusProjection p.val
  simp

private theorem roundedCollar_interior (d : normalIioOpens 1) (hd : d.val.val 0 ≠ 0)
    (p : RoundedBoundary) : (roundedCoreCollar (p, d)).val ∈ roundedInterior := by
  have h := (roundedCoreCollar.apply_mem_interior_iff (p, d)).2 hd
  rw [roundedCore_interior] at h
  exact h

/-- The actual inward push from the rounded boundary into the rounded interior. -/
def roundedCollarPush (d : normalIioOpens 1) (hd : d.val.val 0 ≠ 0) :
    C(RoundedBoundary, roundedInterior) :=
  ⟨fun p ↦ ⟨_, roundedCollar_interior d hd p⟩,
    (continuous_subtypeVal.comp (roundedCoreCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

/-- To recognize a pushed-in boundary loop in the image of pushed-in pants,
it suffices to compare the loop and the pants in their boundary torus
projection (X l.750–756). -/
theorem roundedCollarPush_mem_range_iff {A : Type*} [TopologicalSpace A]
    (f : C(A, RoundedBoundary)) (a : A)
    (d : normalIioOpens 1) (hd : d.val.val 0 ≠ 0) (r : Path (normalIioOpensZero one_pos) d)
    (g : PathGroup RoundedBoundary (f a)) :
    PathGroup.map (roundedCollarPush d hd) (f a) g ∈
        (PathGroup.map ((roundedCollarPush d hd).comp f) a).range ↔
      PathGroup.map roundedBoundaryTorusProjection (f a) g ∈
        (PathGroup.map (roundedBoundaryTorusProjection.comp f) a).range := by
  rw [← projectionAtDepth_zero]
  let push := roundedCollarPush d hd
  let p := f a
  let π := PathGroup.map (projectionAtDepth (normalIioOpensZero one_pos)) p
  let π' := PathGroup.map roundedTorusProjection (push p)
  let η := projectionDepthTrack r p
  have h (u : PathGroup RoundedBoundary p) :
      PathGroup.conjPath η (π' (PathGroup.map push p u)) = π u := by
    rw [show π' (PathGroup.map push p u) =
      PathGroup.map (roundedTorusProjection.comp push) p u from
      (congrFun (congrArg DFunLike.coe (PathGroup.map_comp _ _ p)) u).symm]
    exact projectionAtDepth_conj r p u
  rw [PathGroup.map_comp, PathGroup.map_comp]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change π (PathGroup.map f a u) = π g
    rw [← h, ← h]
    exact congrArg (fun v ↦ PathGroup.conjPath η (π' v)) hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply roundedTorusProjection_injective (push p)
    apply (PathGroup.conjPath η).injective
    change PathGroup.conjPath η (π' (PathGroup.map push p (PathGroup.map f a u))) =
      PathGroup.conjPath η (π' (PathGroup.map push p g))
    rw [h, h]
    exact hu

/-- A prescribed path downstairs can be lifted up to homotopy if loops at the
starting point lift and the two points upstairs are joined. -/
private theorem realize_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x z : X} (j : Path x z)
    (hf : Function.Surjective (PathGroup.map f x)) (p : Path (f x) (f z)) :
    ∃ t : Path x z, (t.map f.continuous).Homotopic p := by
  obtain ⟨g, hg⟩ := hf (pathClass (p.trans (j.map f.continuous).symm))
  obtain ⟨l, rfl⟩ := pathClass_surjective x g
  rw [PathGroup.map_pathClass] at hg
  refine ⟨l.trans j, ?_⟩
  rw [Path.map_trans]
  exact ((((pathClass_eq_iff.mp hg).hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_assoc _ _ _)).trans
      ((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _))).trans
        (Path.Homotopic.trans_refl _)

private theorem uncast_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (hs : Function.Surjective (PathGroup.mapOfEq f h)) :
    Function.Surjective (PathGroup.map f x) := by
  subst y
  intro g
  obtain ⟨v, hv⟩ := hs g
  obtain ⟨l, rfl⟩ := pathClass_surjective x v
  refine ⟨pathClass l, ?_⟩
  rw [PathGroup.map_pathClass]
  rw [PathGroup.mapOfEq_pathClass] at hv
  exact hv

/-- A single access path from the marked interior basepoint reads every boundary
word through the same torus marking after an inward push (X l.1619–1624). -/
theorem roundedCollarPush_wordTail {p : RoundedBoundary}
    (hp : roundedBoundaryTorusProjection p = torusBase)
    (d : normalIioOpens 1) (hd : d.val.val 0 ≠ 0) (r : Path (normalIioOpensZero one_pos) d) :
    ∃ t : Path roundedBase (roundedCollarPush d hd p), ∀ l : Path p p,
      roundedGroupEquiv (pathClass ((t.trans (l.map (roundedCollarPush d hd).continuous)).trans
        t.symm)) =
      torusGroupEquiv (PathGroup.mapOfEq roundedBoundaryTorusProjection hp (pathClass l)) := by
  let πT := roundedTorusProjection
  let push := roundedCollarPush d hd
  let d₀ := normalIioOpensZero (show (0 : ℝ) < 1 from one_pos)
  let trk := projectionDepthTrack r p
  have hzero (q : RoundedBoundary) : projectionAtDepth d₀ q = roundedBoundaryTorusProjection q :=
    DFunLike.congr_fun projectionAtDepth_zero q
  have h₀ : πT roundedBase = projectionAtDepth d₀ p :=
    roundedProjection_base.trans (hp.symm.trans (hzero p).symm)
  have hs : Function.Surjective (PathGroup.mapOfEq πT roundedProjection_base) := by
    intro g
    refine ⟨roundedGroupEquiv.symm (torusGroupEquiv g), torusGroupEquiv.injective ?_⟩
    rw [roundedProjection_word, MulEquiv.apply_symm_apply]
  let : PathConnectedSpace roundedInterior := roundedProductHomeomorph.symm.pathConnectedSpace
  obtain ⟨t, ht⟩ := realize_path πT (PathConnectedSpace.somePath roundedBase (push p))
    (uncast_surjective _ _ hs) (trk.cast h₀ rfl)
  refine ⟨t, fun l => ?_⟩
  rw [← roundedProjection_word, PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass]
  apply congrArg torusGroupEquiv
  let top := l.map (projectionAtDepth d).continuous
  let bot := l.map (projectionAtDepth d₀).continuous
  have H := projectionAtDepth_conj r p (pathClass l)
  simp only [PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at H
  have H' : ((trk.trans top).trans trk.symm).Homotopic bot := pathClass_eq_iff.mp H
  let baseEq := hp.symm.trans (hzero p).symm
  let desired := (trk.cast baseEq rfl)
  let actual := (t.map πT.continuous).cast roundedProjection_base.symm rfl
  have htail : actual.Homotopic desired := ht.pathCast roundedProjection_base.symm rfl
  have hbot : (bot.cast baseEq baseEq) =
      ((l.map roundedBoundaryTorusProjection.continuous).cast hp.symm hp.symm) :=
    Path.ext (funext fun s => hzero _)
  have hcast : (((desired.trans top).trans desired.symm)).Homotopic (bot.cast baseEq baseEq) :=
    H'.pathCast baseEq baseEq
  have Hmap := ((htail.hcomp (Path.Homotopic.refl top)).hcomp htail.symm₂).trans hcast
  rw [← hbot]
  apply pathClass_eq
  convert Hmap using 1
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- The marked transverse external path between the two pants at scale `s`. -/
def externalPantsArc (s : ℝ) (hs : 0 < s) :
    Path (upperBoundary (upperExternalAt s hs)) (lowerBoundary (lowerExternalAt s hs)) :=
  (externalBoundaryArcAt s).cast (upperExternalAt_boundary s hs) (lowerExternalAt_boundary s hs)

/-- The transverse path between the two marked self legs in the lower pants. -/
def selfPantsArc :
    Path (lowerBoundary (lowerSelf (-1) (by norm_num))) (lowerBoundary (lowerSelf 1 one_ne_zero)) :=
  selfBoundaryArc.cast (lowerSelf_boundary (-1) (by norm_num)) (lowerSelf_boundary 1 one_ne_zero)

private theorem compare_loops_across {X : Type*} [TopologicalSpace X] {z x y : X}
    (hx : z = x) (hy : z = y) (β : Path x y) (a : Path x x) (c : Path y y)
    (hβ : (β.cast hx hy).Homotopic (Path.refl z))
    (h : pathClass (a.cast hx hx) = pathClass (c.cast hy hy)) :
    pathClass a = PathGroup.conjPath β (pathClass c) := by
  subst x
  subst y
  change β.Homotopic (Path.refl z) at hβ
  change pathClass a = pathClass c at h
  rw [h, PathGroup.conjPath_loop_apply, pathClass_eq hβ]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- At any positive scale and inward depth, take the actual external strip to C,
cross the self cuff, and return. With suitable paths through C the resulting loop
lies in the image of the pushed-in B pants (X l.750–756). -/
theorem oppositePants_inwardReturn (s : ℝ) (hs : 0 < s) :
    ∃ (ρ : Path (lowerExternalAt s hs) (lowerSelf (-1) (by norm_num)))
      (δ : Path (lowerSelf (-1) (by norm_num)) (lowerSelf 1 one_ne_zero)),
      let μ := PathGroup.conjPath (ρ.map lowerBoundary.continuous)
        (pathClass ((δ.map lowerBoundary.continuous).trans selfPantsArc.symm))
      ∀ (d : normalIioOpens 1) (hd : d.val.val 0 ≠ 0),
        PathGroup.map (roundedCollarPush d hd) _ (PathGroup.conjPath (externalPantsArc s hs) μ) ∈
          (PathGroup.map ((roundedCollarPush d hd).comp upperBoundary)
            (upperExternalAt s hs)).range := by
  obtain ⟨ρ, δ, g, hg⟩ := oppositePants_roundedBoundaryAt s hs
  obtain ⟨a, rfl⟩ := pathClass_surjective _ g
  refine ⟨ρ, δ, ?_⟩
  intro μ d hd
  let : PathConnectedSpace (Ico (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ico 0 1).isPathConnected ⟨0, by simp⟩)
  let := (homeomorphNormalIioOpens 1).symm.pathConnectedSpace
  let r := PathConnectedSpace.somePath (normalIioOpensZero one_pos) d
  apply (roundedCollarPush_mem_range_iff upperBoundary _ d hd r _).2
  refine ⟨pathClass a, ?_⟩
  let π := roundedBoundaryTorusProjection
  let B := upperExternalAt s hs
  let C := lowerExternalAt s hs
  let qB := projectedPants horizontalPantsFeet
  let qC := projectedPants verticalPantsFeet
  let β := externalPantsArc s hs
  let tail := ρ.map lowerBoundary.continuous
  let ret := (δ.map lowerBoundary.continuous).trans selfPantsArc.symm
  let γ := (tail.trans ret).trans tail.symm
  let α := a.map upperBoundary.continuous
  have hB := projected_upper B
  have hC := projected_lower C
  have hβ : ((β.map π.continuous).cast hB hC).Homotopic (Path.refl (qB B)) := by
    have lift {x z : puncturedTorus} (h : z = x) (p : Path x x)
        (hp : p.Homotopic (Path.refl x)) : (p.cast h h).Homotopic (Path.refl z) := by
      subst x
      exact hp
    have h := lift (hB.trans (congrArg π (upperExternalAt_boundary s hs))) _
      (externalBoundaryArcAt_projection_contracts s hs.le)
    exact h
  rw [PathGroup.map_pathClass, PathGroup.map_conjPath]
  change pathClass (α.map π.continuous) =
    PathGroup.conjPath (β.map π.continuous) (PathGroup.map π _ μ)
  have hμ : μ = pathClass γ := PathGroup.conjPath_pathClass tail ret
  rw [hμ, PathGroup.map_pathClass]
  apply compare_loops_across hB hC _ _ _ hβ
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at hg
  convert hg using 1
  · apply congrArg pathClass
    exact Path.ext (funext fun t ↦ (projected_upper (a t)).symm)
  · apply congrArg pathClass
    apply Path.ext
    funext t
    simp only [γ, tail, ret, selfPantsArc, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.trans_apply, Path.symm_apply, π]
    split_ifs <;> first | exact (projected_lower _).symm | rfl

end

end ExoticS4.KnotBar.ProductBar
