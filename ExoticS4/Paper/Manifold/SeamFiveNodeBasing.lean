module

public import ExoticS4.Paper.Manifold.SeamBasing

/-!
# The based C node section

The stationary leg toward the C node is the regular fiber plus the positive
enclosing section (X l.505–509, 589, 734–743, 804–811). The enclosing section is
read as `q y` with the common external and puncture basings on seam 5.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment
open SeamFiveStationary (StationaryProduct Radius embedCollar collarRadius)

private noncomputable def nodePhase : Path seamFiveStationaryReference.1 (-1) :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def nodeBasePhase : Path seamFiveStationaryReference.1 1 :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def nodeFiberMotion (s t : I) : ℂ :=
  2 + (9 / 4 : ℂ) * (↑(nodePhase s * Circle.expLoop t) : ℂ)

private theorem continuous_nodeFiberMotion :
    Continuous (fun p : I × I ↦ nodeFiberMotion p.1 p.2) := by
  unfold nodeFiberMotion
  fun_prop

private theorem nodeFiberMotion_radius (s t : I) : ‖nodeFiberMotion s t - 2‖ = 9 / 4 := by
  rw [nodeFiberMotion, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
  norm_num [norm_div]

private theorem nodeFiberMotion_stationary (s t : I) : 2 < ‖nodeFiberMotion s t - 2‖ := by
  rw [nodeFiberMotion_radius]
  norm_num

private theorem nodeFiberMotion_notMem (s t : I) : nodeFiberMotion s t ∉ punctures := by
  intro h
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at h
  have hr := nodeFiberMotion_radius s t
  rcases h with h | h | h <;> norm_num [h, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub] at hr

private theorem nodeFiberMotion_zero (t : I) : nodeFiberMotion 0 t = cNodeCircle t := by
  rw [nodeFiberMotion, cNodeCircle_apply, nodePhase.source, Circle.coe_mul]
  rfl

private theorem nodeFiberMotion_one (t : I) :
    nodeFiberMotion 1 t = seamFiveFiberMap (PantsShear.legLoop 0 t) := by
  have hn : ‖PantsShear.legLoop 0 t‖ = 1 / 4 := by
    change ‖PantsShear.circleLoop 0 (1 / 4) t‖ = 1 / 4
    simpa only [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using
      PantsShear.norm_circleLoop_sub 0 (1 / 4) t
  rw [seamFiveFiberMap, outerFiberMap, hn, nodeFiberMotion, nodePhase.target, Circle.coe_mul]
  change 2 + (9 / 4 : ℂ) * ((-1 : ℂ) * (Circle.expLoop t : ℂ)) =
    2 - (↑(1 + 2 / (1 / 4) : ℝ) : ℂ) * (0 + (↑(1 / 4 : ℝ) : ℂ) * (Circle.expLoop t : ℂ))
  push_cast
  ring

private noncomputable def nodeRadius (s t : I) : Radius :=
  ⟨AffineMap.lineMap seamFiveStationaryReference.2.2.val
    (collarRadius (legSectionLoop 0 t)).val (s : ℝ),
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).lineMap_mem seamFiveStationaryReference.2.2.property
      (collarRadius (legSectionLoop 0 t)).property s.property⟩

private theorem continuous_nodeRadius : Continuous (fun p : I × I ↦ nodeRadius p.1 p.2) := by
  have hr : Continuous (fun t : I ↦ (collarRadius (legSectionLoop 0 t)).val) := by
    change Continuous (fun t : I ↦ baseSeamRadius (PantsShear.legLoop 0 t) 0)
    exact continuous_const.mul
      (contDiff_pantsTaper.continuous.comp (PantsShear.legLoop 0).continuous)
  have h₂ := hr.comp (continuous_snd : Continuous fun st : I × I ↦ st.2)
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_ring]
  fun_prop

private noncomputable def nodeMotion (s t : I) : StationaryProduct :=
  (nodeBasePhase s,
    (⟨nodeFiberMotion s t, nodeFiberMotion_notMem s t, nodeFiberMotion_stationary s t⟩,
      nodeRadius s t))

private theorem continuous_nodeMotion : Continuous (fun p : I × I ↦ nodeMotion p.1 p.2) :=
  (nodeBasePhase.continuous.comp continuous_fst).prodMk
    ((continuous_nodeFiberMotion.subtype_mk _).prodMk continuous_nodeRadius)

private theorem nodeMotion_close (s : I) : nodeMotion s 1 = nodeMotion s 0 :=
  Prod.ext (rfl : nodeBasePhase s = nodeBasePhase s)
    (Prod.ext
      (Subtype.ext (show nodeFiberMotion s 1 = nodeFiberMotion s 0 by simp [nodeFiberMotion]))
      (Subtype.ext (show (nodeRadius s 1).val = (nodeRadius s 0).val by simp [nodeRadius])))

private theorem nodeMotion_zero (t : I) :
    seamFiveStationaryCoord (nodeMotion 0 t) = (cNodeCircle t, meridianTop 1) := by
  apply Prod.ext (nodeFiberMotion_zero t)
  change 1 + ((nodeRadius 0 t).val : ℂ) * (nodeBasePhase 0 : ℂ) = _
  rw [nodeBasePhase.source]
  norm_num [nodeRadius, show seamFiveStationaryReference.2.2.val = 1 / 8 from rfl,
    show (seamFiveStationaryReference.1 : ℂ) = Complex.I from rfl, meridianTop,
    div_eq_mul_inv, mul_comm]

private theorem nodeMotion_one (t : I) : nodeMotion 1 t = embedCollar (legSectionLoop 0 t) :=
  Prod.ext nodeBasePhase.target
    (Prod.ext (Subtype.ext (nodeFiberMotion_one t))
      (Subtype.ext (AffineMap.lineMap_apply_one _ _)))

private noncomputable def nodeStart : StationaryProduct := nodeMotion 0 0

private noncomputable def nodeWhisker : Path seamFiveStationaryReference nodeStart where
  toFun t := (seamFiveStationaryReference.1,
    (⟨cNodeCircleTail t, cNodeCircleTail_notMem t,
      (show 2 < (cNodeCircleTail t - 2).im by
        simp only [Complex.sub_im, Complex.im_ofNat, sub_zero]
        linarith [cNodeCircleTail_im t]).trans_le (Complex.im_le_norm _)⟩,
      seamFiveStationaryReference.2.2))
  continuous_toFun := continuous_const.prodMk
    ((cNodeCircleTail.continuous.subtype_mk _).prodMk continuous_const)
  source' := Prod.ext rfl (Prod.ext (Subtype.ext cNodeCircleTail.source) rfl)
  target' := Prod.ext nodeBasePhase.source.symm
    (Prod.ext (Subtype.ext (cNodeCircleTail.target.trans
      ((nodeFiberMotion_zero 0).trans cNodeCircle.source).symm))
      (Subtype.ext (AffineMap.lineMap_apply_zero _ _).symm))

private noncomputable def nodeMove : Path nodeStart (embedCollar (legParamBase 0)) where
  toFun s := nodeMotion s 0
  continuous_toFun := continuous_nodeMotion.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := (nodeMotion_one 0).trans (congrArg embedCollar (legSectionLoop 0).source)

private noncomputable abbrev nodeCoreMap : C(Domain, OSpace) :=
  seamInCore barFortyFiveSeamPair 1

private theorem nodeMotion_start (t : I) :
    seamFiveStationaryMap (nodeMotion 0 t) =
      bundleInclusion (ptA (cNodeCircle t, meridianTop 1)) := by
  have h := seamFiveStationaryCoord_mem (nodeMotion 0 t)
  rw [nodeMotion_zero, seamFiveChart_target] at h
  exact (congrArg seamFiveChart.symm (nodeMotion_zero t)).trans
    (stationaryRegionOSpaceChart_symm_ptA ⟨h.1.1, cornerBaseTop_mem⟩ ⟨h.1.2, h.2⟩)

private theorem nodeStart_inO :
    seamFiveStationaryMap nodeStart = bundleInclusion (ptA (cNodeCircleTop, meridianTop 1)) :=
  (nodeMotion_start 0).trans
    (congrArg (fun f ↦ bundleInclusion (ptA (f, meridianTop 1))) cNodeCircle.source)

private noncomputable def nodeMoveInO :
    Path (bundleInclusion (ptA (cNodeCircleTop, meridianTop 1))) (nodeCoreMap (legParamBase 0)) :=
  (nodeMove.map seamFiveStationaryMap.continuous).cast nodeStart_inO.symm
    (seamFiveStationaryMap_embedCollar (legParamBase 0)).symm

private noncomputable def nodeCircleInO :
    Path (bundleInclusion (ptA (cNodeCircleTop, meridianTop 1)))
      (bundleInclusion (ptA (cNodeCircleTop, meridianTop 1))) :=
  (fibA cNodeCircle cNodeCircle_notMem cornerBaseTop_mem).map bundleInclusion.continuous

private theorem nodeMove_transport :
    PathGroup.conjPath nodeMoveInO (PathGroup.map nodeCoreMap (legParamBase 0)
      (pathClass (legSectionLoop 0))) = pathClass nodeCircleInO := by
  rw [PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun p ↦ seamFiveStationaryMap (nodeMotion p.2 p.1),
      seamFiveStationaryMap.continuous.comp (continuous_nodeMotion.comp continuous_swap)⟩
  exact homotopic_of_square H _ _ _ _
    (fun t ↦ (nodeMotion_start t).symm)
    (fun s ↦ congrArg seamFiveStationaryMap (nodeMotion_close s).symm)
    (fun _ ↦ rfl)
    (fun t ↦ ((congrArg seamFiveStationaryMap (nodeMotion_one t)).trans
      (seamFiveStationaryMap_embedCollar (legSectionLoop 0 t))).symm)


private noncomputable def nodeWhiskerInO :
    Path (bundleInclusion (ptA (fiberBase, meridianTop 1)))
      (bundleInclusion (ptA (cNodeCircleTop, meridianTop 1))) :=
  (fibA cNodeCircleTail cNodeCircleTail_notMem cornerBaseTop_mem).map bundleInclusion.continuous

private theorem nodeWhisker_apply (t : I) :
    seamFiveStationaryMap (nodeWhisker t) = nodeWhiskerInO t := by
  have hc : seamFiveStationaryCoord (nodeWhisker t) = (cNodeCircleTail t, meridianTop 1) :=
    Prod.ext rfl (by
      norm_num [seamFiveStationaryCoord, nodeWhisker, meridianTop, div_eq_mul_inv, mul_comm,
        show seamFiveStationaryReference.2.2.val = 1 / 8 from rfl,
        show (seamFiveStationaryReference.1 : ℂ) = Complex.I from rfl])
  have ht := seamFiveStationaryCoord_mem (nodeWhisker t)
  rw [hc, seamFiveChart_target] at ht
  exact (congrArg seamFiveChart.symm hc).trans
    (stationaryRegionOSpaceChart_symm_ptA ⟨ht.1.1, cornerBaseTop_mem⟩ ⟨ht.1.2, ht.2⟩)

private noncomputable def nodePlaneLoop : Path fiberBase fiberBase :=
  basedLoop cNodeCircleTail cNodeCircle

private theorem nodePlaneLoop_notMem (t : I) : nodePlaneLoop t ∉ punctures :=
  basedLoop_mem (S := puncturesᶜ) cNodeCircleTail cNodeCircle cNodeCircleTail_notMem
    cNodeCircle_notMem t

private theorem nodePlaneLoop_fibA {w : ℂ} (hw : w ∈ baseA) :
    fibA nodePlaneLoop nodePlaneLoop_notMem hw =
      basedLoop (fibA cNodeCircleTail cNodeCircleTail_notMem hw)
        (fibA cNodeCircle cNodeCircle_notMem hw) :=
  fibA_basedLoop cNodeCircleTail cNodeCircle cNodeCircleTail_notMem cNodeCircle_notMem hw

private theorem nodeLocal_basing :
    PathGroup.conjPath nodeWhiskerInO (pathClass nodeCircleInO) =
      pathClass ((fibA nodePlaneLoop nodePlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous) := by
  rw [PathGroup.conjPath_pathClass, nodePlaneLoop_fibA, basedLoop, Path.map_trans, Path.map_trans]
  rfl

private noncomputable def nodeUpperTail :
    Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 1))) :=
  (basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion.continuous

private theorem nodeGlobal_basing :
    PathGroup.conjPath nodeUpperTail
      (pathClass ((fibA nodePlaneLoop nodePlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous)) =
        pathClass oLoopQ * pathClass oLoopY := by
  have h := (square_A nodePlaneLoop nodePlaneLoop_notMem fiberBase_notMem fiberBase_notMem
    cornerBaseTail cornerBaseTail_mem).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at h
  refine (conjPath_eq_of_homotopic h).trans ?_
  rw [nodePlaneLoop_fibA]
  exact (pathClass_eq (cNodeCircle_basing.map bundleInclusion)).trans
    ((congrArg pathClass (Path.map_trans bundleQ bundleY bundleInclusion.continuous)).trans
      (pathClass_trans oLoopQ oLoopY))

private theorem nodeStationary_basing :
    PathGroup.conjPath
      (seamFiveStationaryApproach.trans (seamFiveStationaryLegPath 0 (nodeWhisker.trans nodeMove)))
      (PathGroup.map nodeCoreMap (legParamBase 0) (pathClass (legSectionLoop 0))) =
        pathClass oLoopQ * pathClass oLoopY := by
  have h : seamFiveStationaryApproach.trans (seamFiveStationaryLegPath 0
      (nodeWhisker.trans nodeMove)) =
      nodeUpperTail.trans (nodeWhiskerInO.trans nodeMoveInO) := by
    apply Path.ext
    funext t
    change ((nodeUpperTail.cast rfl seamFiveStationaryReference_eq).trans
        (seamFiveStationaryLegPath 0 (nodeWhisker.trans nodeMove))) t =
      (nodeUpperTail.trans (nodeWhiskerInO.trans nodeMoveInO)) t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · rfl
    · rename_i ht
      let t' : I := ⟨2 * (t : ℝ) - 1, by
        exact ⟨by linarith [le_of_not_ge ht], by linarith [t.property.2]⟩⟩
      change seamFiveStationaryMap ((nodeWhisker.trans nodeMove) t') =
        (nodeWhiskerInO.trans nodeMoveInO) t'
      rw [Path.trans_apply, Path.trans_apply]
      split
      · exact nodeWhisker_apply _
      · rfl
  rw [h, PathGroup.conjPath_trans, PathGroup.conjPath_trans, nodeMove_transport, nodeLocal_basing]
  exact nodeGlobal_basing

/-- The three seam-5 leg comparisons have one external approach in O. The node section
with one regular fiber turn reads `x₇`, the puncture reads `p`, and the external
section is the clockwise outer meridian (X l.505–509, 589, 734–743, 800–811). -/
theorem seamFive_tableOneBasing :
    let C := seamInCore barFortyFiveSeamPair 1
    ∃ (η : Path oBase (C (legParamBase 2))) (ρ : Path (legParamBase 2) (legParamBase 0))
      (δ : Path (legParamBase 0) (legParamBase 1)),
      let rebase := PathGroup.conjPath η
      let F := rebase (PathGroup.map C (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2))))
      let L₀ := rebase (PathGroup.conjPath (ρ.map C.continuous)
        (PathGroup.map C (legParamBase 0) (pathClass (legSectionLoop 0))))
      let L₁ := rebase (PathGroup.conjPath ((ρ.trans δ).map C.continuous)
        (PathGroup.map C (legParamBase 1) (pathClass (legSectionLoop 1))))
      let Z := rebase (PathGroup.map C (legParamBase 2) (pathClass (legSectionLoop 2)))
      F = pathClass oLoopX5 ∧ F * L₀ = pathClass oLoopX7 ∧ L₁ = pathClass oLoopP ∧
        Z = (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ := by
  obtain ⟨ρ, hρ⟩ := seamFive_basing_via_stationaryPath 0 (nodeWhisker.trans nodeMove)
    (PathGroup.map nodeCoreMap (legParamBase 0) (pathClass (legSectionLoop 0)))
  obtain ⟨puncturePath, hPuncture⟩ := seamFive_punctureBasing
  refine ⟨seamFiveExternalApproach, ρ, ρ.symm.trans puncturePath,
    seamFiveExternalApproach_basing.1, ?_, ?_, seamFiveExternalApproach_basing.2⟩
  · rw [seamFiveExternalApproach_basing.1, ← PathGroup.conjPath_trans, hρ, nodeStationary_basing,
      ← pathClass_trans, ← pathClass_trans]
    exact pathClass_eq loopX7_homotopic_loopC_QY_inO.symm
  · rw [Path.map_trans, Path.map_trans, ← Path.map_symm, PathGroup.conjPath_trans,
      PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.apply_symm_apply,
      ← PathGroup.conjPath_trans]
    exact hPuncture

end ExoticS4.KnotBar
