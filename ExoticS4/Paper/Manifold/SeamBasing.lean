module

public import ExoticS4.Paper.Manifold.BarSelfTransport
public import ExoticS4.Paper.Manifold.OSpaceBundleRel
public import ExoticS4.Paper.Manifold.SeamBarCollars
public import ExoticS4.Paper.Manifold.OuterMeridian
public import ExoticS4.Paper.Manifold.SeamFivePuncture
public import ExoticS4.Paper.Manifold.SeamFiveStationaryProduct

/-!
# Based loops on the stationary ends

The regular fiber of the stationary C end is the based loop `x₅` of
Table 1 (X l.509–512, 589, 733–743). The comparison uses the positive
circle and the actual tapered collar used to attach bar 45. At the external leg,
a deformation in the stationary region reads the clockwise outer meridian as
`(p * q * y)⁻¹` using the same basing (X l.734–735, 800–811). A path within the tapered collar
continues this approach to the puncture leg and reads the marked loop `p` there.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment
open SeamFiveStationary (collarRadius embedCollar path_from_collar)

variable {U : TopologicalSpace.Opens (ℂ × ℂ)}
  {hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f}

/-- On the first bundle slit, the inverse stationary coordinates have the original
bundle point as their value (X l.500–512). -/
theorem stationaryRegionOSpaceChart_symm_ptA {q : ℂ × ℂ} (hA : q ∈ blockA) (hU : q ∈ U) :
    (stationaryRegionOSpaceChart U hfix).symm q = bundleInclusion (ptA q) :=
  let ht : q ∈ (stationaryRegionBlockChart blockA U).target :=
    (stationaryRegionBlockChart_target blockA U).symm ▸ ⟨hA, hU⟩
  Eq.trans
    (congrArg bundleOpenInclusion
      (OpenGlue.partialHomeomorph_symm_left
        (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
        (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
        ht))
    (congrArg bundleInclusion
      ((congrArg (OpenGlue.inl bundleGlue)
        (Subtype.ext ((stationaryRegionBlockChart blockA U).right_inv ht))).trans
          (ptA_of_mem hA).symm))

/-- On the second bundle slit, the inverse stationary coordinates have the original
bundle point as their value (X l.500–512). -/
theorem stationaryRegionOSpaceChart_symm_ptB {q : ℂ × ℂ} (hB : q ∈ blockB) (hU : q ∈ U) :
    (stationaryRegionOSpaceChart U hfix).symm q = bundleInclusion (ptB q) :=
  let ht : q ∈ (stationaryRegionBlockChart blockB U).target :=
    (stationaryRegionBlockChart_target blockB U).symm ▸ ⟨hB, hU⟩
  Eq.trans
    (congrArg bundleOpenInclusion
      (OpenGlue.partialHomeomorph_symm_right
        (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
        (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
        ht))
    (congrArg bundleInclusion
      ((congrArg (OpenGlue.inr bundleGlue)
        (Subtype.ext ((stationaryRegionBlockChart blockB U).right_inv ht))).trans
          (ptB_of_mem hB).symm))

private theorem fiberBase_seamFive : 2 < ‖fiberBase - 2‖ :=
  lt_of_lt_of_le (by norm_num [fiberBase] : (2 : ℝ) < |(fiberBase - 2).im|)
    (Complex.abs_im_le_norm _)

private noncomputable abbrev BaseRadius := SeamFiveStationary.Radius

/-- The C-end base annulus over the stationary global fiber basepoint,
written as a circle times its positive radius. -/
private noncomputable def cCircleCoord (p : Circle × BaseRadius) : ℂ × ℂ :=
  (fiberBase, 1 + (p.2.val : ℂ) * (p.1 : ℂ))

private theorem cCircleCoord_region (p : Circle × BaseRadius) : cCircleCoord p ∈ seamFiveRegion :=
  ⟨fiberBase_seamFive,
    show (0 < ‖(cCircleCoord p).2 - 1‖) ∧ (‖(cCircleCoord p).2 - 1‖ < 1 / 4) from
      by
        simpa only [cCircleCoord, add_sub_cancel_left, norm_mul, Circle.norm_coe,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property.1] using
          (show 0 < p.2.val ∧ p.2.val < 1 / 4 from p.2.property)⟩

private noncomputable def cCircleMap : C(Circle × BaseRadius, OSpace) :=
  ⟨fun p ↦ seamFiveChart.symm (cCircleCoord p),
    seamFiveChart.continuousOn_symm.comp_continuous (by unfold cCircleCoord; fun_prop)
      (fun p ↦ (seamFiveChart_target.symm ▸
        ⟨⟨fiberBase_notMem, (cCircleCoord_region p).1⟩, (cCircleCoord_region p).2⟩))⟩

private noncomputable def upperDirection : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

private noncomputable def cReference : Circle × BaseRadius :=
  (upperDirection, ⟨1 / 8, by norm_num⟩)

private theorem cReference_eq :
    cCircleMap cReference = bundleInclusion (ptA (fiberBase, meridianTop 1)) :=
  Eq.trans
    (congrArg seamFiveChart.symm (show cCircleCoord cReference = (fiberBase, meridianTop 1) from
      by
        norm_num [cCircleCoord, cReference, upperDirection, meridianTop, div_eq_mul_inv, mul_comm]))
    (stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, cornerBaseTop_mem⟩
      ⟨fiberBase_seamFive, by norm_num [baseEndAnnulus, meridianTop, Complex.norm_div]⟩)

private noncomputable def cCollarPoint : Domain :=
  (upperDirection,
    (⟨seamFiveFiberInv fiberBase, seamFiveFiberInv_mem fiberBase_notMem fiberBase_seamFive⟩, 0))

private noncomputable def cCollarRadius : BaseRadius :=
  ⟨baseSeamRadius cCollarPoint.2.1 0,
    baseSeamRadius_pos cCollarPoint.2.1.property 0,
    (baseSeamRadius_lt_bound cCollarPoint.2.1.property 0).trans
      (by nlinarith [pantsTaper_lt_one (cCollarPoint.2.1 : ℂ)])⟩

private theorem cCircleMap_eq_seamFiveCollar (v : Circle) :
    cCircleMap (v, cCollarRadius) = seamFiveCollar (v, cCollarPoint.2) :=
  congrArg seamFiveChart.symm (calc
    cCircleCoord (v, cCollarRadius) = seamFiveCoord (v, cCollarPoint.2) :=
      Prod.ext (seamFiveFiberMap_inv fiberBase_seamFive).symm rfl
    _ = seamFiveParam (v, cCollarPoint.2) := (seamFiveParam_apply _).symm)

private theorem cReference_baseCircle (t : I) :
    (cCircleCoord (circleFiberAt cReference t)).2 =
      (cornerBaseLeft.trans cornerBaseRight) t := by
  change 1 + ((1 / 8 : ℝ) : ℂ) * (↑(Circle.expLoop t * upperDirection) : ℂ) =
    (cornerBaseLeft.trans cornerBaseRight) t
  simp only [Path.trans_apply, Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  split
  · exact (show 1 + (1 / 8 : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) *
        Complex.I) = 1 + Complex.I / 8 * Complex.exp (↑(Real.pi * (2 * (t : ℝ))) * Complex.I) from
      by
        rw [show Real.pi * (2 * (t : ℝ)) = 2 * Real.pi * (t : ℝ) by ring]
        ring)
  · exact (show 1 + (1 / 8 : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) *
        Complex.I) =
        1 - Complex.I / 8 * Complex.exp (↑(Real.pi * (2 * (t : ℝ) - 1)) * Complex.I) from
      by
        rw [show 2 * Real.pi * (t : ℝ) = Real.pi + Real.pi * (2 * (t : ℝ) - 1) by ring,
          Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring)

private theorem cReference_left (t : I) :
    seamFiveChart.symm (fiberBase, cornerBaseLeft t) =
      bundleInclusion (ptA (fiberBase, cornerBaseLeft t)) :=
  stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, cornerBaseLeft_mem t⟩
    ⟨fiberBase_seamFive,
      show 0 < ‖cornerBaseLeft t - 1‖ ∧ ‖cornerBaseLeft t - 1‖ < 1 / 4 from
        by rw [cornerBaseLeft_radius]; norm_num⟩

private theorem cReference_right (t : I) :
    seamFiveChart.symm (fiberBase, cornerBaseRight t) =
      bundleInclusion (ptB (fiberBase, cornerBaseRight t)) :=
  stationaryRegionOSpaceChart_symm_ptB
    ⟨fiberBase_notMem, nodeBaseB_subset (cornerBaseRight_mem t)⟩
    ⟨fiberBase_seamFive,
      show 0 < ‖cornerBaseRight t - 1‖ ∧ ‖cornerBaseRight t - 1‖ < 1 / 4 from
        by rw [cornerBaseRight_radius]; norm_num⟩

private theorem cReference_loop :
    (circleFiberAt cReference).map cCircleMap.continuous =
      ((cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).map
        bundleInclusion.continuous).cast cReference_eq cReference_eq :=
  Path.ext (funext fun t ↦ by
    change seamFiveChart.symm (fiberBase, (cCircleCoord (circleFiberAt cReference t)).2) =
      bundleInclusion (cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1) t)
    rw [cReference_baseCircle]
    simp only [cornerBaseLoop, Path.trans_apply]
    split
    · exact cReference_left _
    · exact cReference_right _)

private noncomputable def cReferenceTail : Path oBase (cCircleMap cReference) :=
  ((basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map
    bundleInclusion.continuous).cast rfl cReference_eq

private theorem cReference_basing :
    PathGroup.conjPath cReferenceTail (PathGroup.map cCircleMap cReference
      (pathClass (circleFiberAt cReference))) = pathClass oLoopX5 := by
  rw [PathGroup.map_pathClass, cReference_loop]
  apply conjPath_eq_of_homotopic
  let α : Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 1))) :=
    (basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion.continuous
  let β := (cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).map
    bundleInclusion.continuous
  have h : ((oLoopX5.trans α).cast rfl cReference_eq).Homotopic
      ((α.trans β).cast rfl cReference_eq) := by
    have h₀ := (loopCAt_cornerBaseLoop fiberBase_notMem (fullTwist_fiberBase 1)).symm.map
      bundleInclusion
    rw [Path.map_trans, Path.map_trans] at h₀
    exact h₀.pathCast rfl cReference_eq
  rw [Path.cast_trans oLoopX5 α rfl rfl cReference_eq,
    Path.cast_trans α β rfl cReference_eq cReference_eq, Path.cast_rfl_rfl] at h
  exact h

private noncomputable abbrev cCoreMap : C(Domain, OSpace) :=
  seamInCore barFortyFiveSeamPair 1

private theorem cCollarPoint_eq :
    cCircleMap (upperDirection, cCollarRadius) = cCoreMap cCollarPoint :=
  cCircleMap_eq_seamFiveCollar upperDirection

private noncomputable def cRadialPath : Path cReference (upperDirection, cCollarRadius) :=
  letI : PathConnectedSpace BaseRadius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).isPathConnected
        ⟨cReference.2.val, cReference.2.property⟩)
  (Path.refl upperDirection).prod (PathConnectedSpace.joined cReference.2 cCollarRadius).somePath

private noncomputable def cCollarTail : Path (cCircleMap cReference) (cCoreMap cCollarPoint) :=
  (cRadialPath.map cCircleMap.continuous).cast rfl cCollarPoint_eq.symm

private theorem cCollar_transport :
    PathGroup.conjPath cCollarTail (PathGroup.map cCoreMap cCollarPoint
      (pathClass (circleFiberAt cCollarPoint))) =
        PathGroup.map cCircleMap cReference (pathClass (circleFiberAt cReference)) := by
  have h := congrArg (PathGroup.map cCircleMap cReference) (conjPath_circleFiberAt cRadialPath)
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at h
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, ← h]
  apply congrArg pathClass
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.symm_apply, cCollarTail, Path.cast_coe,
    Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (cCircleMap_eq_seamFiveCollar _).symm

/-- There is a path in `O` from its global basepoint to any seam-5 collar point
which carries the positive regular fiber there to `x₅` (X l.509–512, 589, 740).
In particular this applies at the external leg of the actual bar 45 collar. -/
theorem seamFive_regularFiber_basing (p : Domain) :
    ∃ η : Path oBase (seamInCore barFortyFiveSeamPair 1 p),
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) p
        (pathClass (circleFiberAt p))) = pathClass oLoopX5 := by
  let γ := (PathConnectedSpace.joined cCollarPoint p).somePath
  refine ⟨cReferenceTail.trans (cCollarTail.trans (γ.map cCoreMap.continuous)), ?_⟩
  simp only [PathGroup.conjPath_trans]
  rw [← PathGroup.map_conjPath, conjPath_circleFiberAt, cCollar_transport]
  exact cReference_basing

/-- In the attached bar, the same basing identifies its C-end fiber with the image of
`x₅`, supplying the first marking in `barFortyFive_globalTransport` (X l.800–811). -/
theorem barFortyFive_regularFiber_basing (H : KnotBarPiece) (a b : Fin 2 → ℤ) (p : Domain) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    ∃ η : Path oBase (seamInCore S 1 p),
      PathGroup.conjPath (η.map f.continuous) (seamFiberClass S H a b 1 p) =
        PathGroup.map f oBase (pathClass oLoopX5) := by
  obtain ⟨η, hη⟩ := seamFive_regularFiber_basing p
  refine ⟨η, ?_⟩
  have h := congrArg (PathGroup.map (coreMap barFortyFiveSeamPair H a b) oBase) hη
  rw [PathGroup.map_conjPath, ← MonoidHom.comp_apply, ← PathGroup.map_comp,
    PathGroup.map_pathClass] at h
  exact h

/-! ### The common basing of the external seam-5 cuff -/

private noncomputable def outerPhase : Path upperDirection (-1) :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def outerFamily (s t : I) : ℂ :=
  (↑(2 * (s : ℝ)) : ℂ) + (↑(6 - 2 * (s : ℝ)) : ℂ) *
    (↑(outerPhase s * Circle.expLoop (unitInterval.symm t)) : ℂ)

private theorem continuous_outerFamily : Continuous (fun st : I × I ↦ outerFamily st.1 st.2) := by
  unfold outerFamily
  fun_prop

private theorem outerFamily_radius (s t : I) :
    ‖outerFamily s t - (↑(2 * (s : ℝ)) : ℂ)‖ = 6 - 2 * (s : ℝ) :=
  by
    simp only [outerFamily, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 6 - 2 * (s : ℝ) by linarith [s.property.2])]

private theorem outerFamily_stationary (s t : I) :
    2 < ‖outerFamily s t - 2‖ := by
  have h := norm_sub_le (outerFamily s t - 2) ((↑(2 * (s : ℝ)) : ℂ) - 2)
  rw [sub_sub_sub_cancel_right, outerFamily_radius] at h
  have hc : ‖(↑(2 * (s : ℝ)) : ℂ) - 2‖ = 2 - 2 * (s : ℝ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [s.property.2])]
    ring
  linarith

private theorem outerFamily_ne (s t : I) {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 3) :
    outerFamily s t ≠ x := by
  intro h
  have hlarge := outerFamily_radius s t
  rw [h, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlarge
  have hd : |x - 2 * (s : ℝ)| ≤ 3 :=
    abs_le.mpr ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
  linarith [s.property.2]

private theorem outerFamily_notMem (s t : I) : outerFamily s t ∉ punctures := by
  intro h
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at h
  exact h.elim (by simpa using (outerFamily_ne s t (x := -1) (by norm_num) (by norm_num)))
    (fun h' ↦ h'.elim (outerFamily_ne s t (x := 1) (by norm_num) (by norm_num))
      (outerFamily_ne s t (x := 3) (by norm_num) (by norm_num)))

private theorem enclosingCircle_apply (t : I) :
    enclosingCircle t = 48 * meridianCircle 0 t := calc
  enclosingCircle t =
      (((meridianLeft 0).trans (meridianRight 0)).map
        (continuous_const.mul continuous_id)) t :=
    congrArg (fun γ : Path outerMeridianTop outerMeridianTop ↦ γ t)
      (Path.map_trans (meridianLeft 0) (meridianRight 0)
        (continuous_const.mul continuous_id)).symm
  _ = 48 * meridianCircle 0 t :=
    congrArg (fun γ : Path (meridianTop 0) (meridianTop 0) ↦ 48 * γ t)
      (meridianCircle_eq_trans 0).symm

private theorem outerFamily_zero (t : I) : outerFamily 0 t = enclosingCircle.symm t := by
  change outerFamily 0 t = enclosingCircle (unitInterval.symm t)
  rw [enclosingCircle_apply, outerFamily, outerPhase.source, Circle.coe_mul,
    Circle.expLoop_apply, Circle.coe_exp]
  change (↑(2 * 0 : ℝ) : ℂ) + (↑(6 - 2 * 0 : ℝ) : ℂ) * (Complex.I *
      Complex.exp (↑(2 * Real.pi * ((unitInterval.symm t : I) : ℝ)) * Complex.I)) =
    48 * (↑(0 : ℝ) + Complex.I / 8 *
      Complex.exp (↑(2 * Real.pi * ((unitInterval.symm t : I) : ℝ)) * Complex.I))
  push_cast
  ring

private theorem outerFamily_one (t : I) :
    outerFamily 1 t = seamFiveFiberMap (PantsShear.legLoop 2 t) := by
  have hn : ‖PantsShear.legLoop 2 t‖ = 2 := by
    change ‖(PantsShear.circleLoop 0 2).symm t‖ = 2
    simpa only [Path.symm_apply, Function.comp_apply, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      PantsShear.norm_circleLoop_sub 0 2 (unitInterval.symm t)
  rw [seamFiveFiberMap, outerFiberMap, hn]
  rw [outerFamily, outerPhase.target, Circle.coe_mul]
  change (↑(2 * 1 : ℝ) : ℂ) + (↑(6 - 2 * 1 : ℝ) : ℂ) *
      ((-1 : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ)) =
    2 - (↑(1 + 2 / 2 : ℝ) : ℂ) * (0 + (2 : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ))
  norm_num
  ring

private noncomputable abbrev CStationaryProduct := SeamFiveStationary.StationaryProduct

/-- The stationary C coordinates of a phase, fiber and radius (X l.505–512). -/
noncomputable def seamFiveStationaryCoord (p : CStationaryProduct) : ℂ × ℂ :=
  (p.2.1.val, 1 + (p.2.2.val : ℂ) * (p.1 : ℂ))

/-- The stationary product lies in the C bundle chart (X l.505–512). -/
theorem seamFiveStationaryCoord_mem (p : CStationaryProduct) :
    seamFiveStationaryCoord p ∈ seamFiveChart.target := by
  rw [seamFiveChart_target]
  refine ⟨p.2.1.property, ?_⟩
  change 0 < ‖(seamFiveStationaryCoord p).2 - 1‖ ∧ ‖(seamFiveStationaryCoord p).2 - 1‖ < 1 / 4
  simpa only [seamFiveStationaryCoord, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.2.property.1] using
    (show 0 < p.2.2.val ∧ p.2.2.val < 1 / 4 from p.2.2.property)

/-- The stationary product included in the geometric core (X l.505–512). -/
noncomputable def seamFiveStationaryMap : C(CStationaryProduct, OSpace) :=
  ⟨seamFiveChart.symm ∘ seamFiveStationaryCoord, seamFiveChart.continuousOn_symm.comp_continuous
    (by unfold seamFiveStationaryCoord; fun_prop) seamFiveStationaryCoord_mem⟩

private noncomputable def cProductBasePhase : Path upperDirection 1 :=
  (PathConnectedSpace.joined _ _).somePath

private noncomputable def legEndRadius (r : Fin 3) (t : I) : ℝ :=
  baseSeamRadius (PantsShear.legLoop r t) 0

private theorem legEndRadius_mem (r : Fin 3) (t : I) : legEndRadius r t ∈ BaseRadius :=
  ⟨baseSeamRadius_pos (PantsShear.legLoop_mem r t) 0,
    (baseSeamRadius_lt_bound (PantsShear.legLoop_mem r t) 0).trans
      (by nlinarith [pantsTaper_lt_one (PantsShear.legLoop r t)])⟩

private noncomputable def legRadius (r : Fin 3) (s t : I) : BaseRadius :=
  ⟨AffineMap.lineMap (1 / 8 : ℝ) (legEndRadius r t) (s : ℝ),
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).lineMap_mem
      (by norm_num) (legEndRadius_mem r t) s.property⟩

private theorem continuous_legRadius (r : Fin 3) :
    Continuous (fun p : I × I ↦ legRadius r p.1 p.2) := by
  have hr : Continuous (legEndRadius r) :=
    continuous_const.mul (contDiff_pantsTaper.continuous.comp (PantsShear.legLoop r).continuous)
  apply Continuous.subtype_mk
  fun_prop [AffineMap.lineMap_apply]

private noncomputable def cOuterProductFamily (s t : I) : CStationaryProduct :=
  (cProductBasePhase s,
    (⟨outerFamily s t, outerFamily_notMem s t, outerFamily_stationary s t⟩, legRadius 2 s t))

private theorem continuous_cOuterProductFamily :
    Continuous (fun p : I × I ↦ cOuterProductFamily p.1 p.2) :=
  (cProductBasePhase.continuous.comp continuous_fst).prodMk
    ((continuous_outerFamily.subtype_mk (fun p ↦
      ⟨outerFamily_notMem p.1 p.2, outerFamily_stationary p.1 p.2⟩)).prodMk
      (continuous_legRadius 2))

private theorem cOuterProductFamily_close (s : I) :
    cOuterProductFamily s 1 = cOuterProductFamily s 0 :=
  Prod.ext (rfl : cProductBasePhase s = cProductBasePhase s)
    (Prod.ext
      (Subtype.ext (show outerFamily s 1 = outerFamily s 0 by simp [outerFamily]))
      (Subtype.ext (show (legRadius 2 s 1).val = (legRadius 2 s 0).val by
        norm_num [legRadius, legEndRadius])))

private theorem cOuterProduct_zero (t : I) :
    seamFiveStationaryCoord (cOuterProductFamily 0 t) =
      (enclosingCircle.symm t, meridianTop 1) := by
  apply Prod.ext (outerFamily_zero t)
  change 1 + ((legRadius 2 0 t).val : ℂ) * (cProductBasePhase 0 : ℂ) = _
  norm_num [legRadius, cProductBasePhase.source, upperDirection, meridianTop,
    div_eq_mul_inv, mul_comm]

private theorem cOuterProduct_one (t : I) :
    seamFiveStationaryCoord (cOuterProductFamily 1 t) =
      seamFiveCoord (BarAttachment.legSectionLoop 2 t) := by
  apply Prod.ext (outerFamily_one t)
  change 1 + ((legRadius 2 1 t).val : ℂ) * (cProductBasePhase 1 : ℂ) =
    1 + (legEndRadius 2 t : ℂ) * (1 : ℂ)
  norm_num [legRadius, cProductBasePhase.target]

private theorem cOuterFamily_start (t : I) :
    seamFiveStationaryMap (cOuterProductFamily 0 t) =
      bundleInclusion (ptA (enclosingCircle.symm t, meridianTop 1)) := by
  have h := seamFiveStationaryCoord_mem (cOuterProductFamily 0 t)
  rw [cOuterProduct_zero, seamFiveChart_target] at h
  exact (congrArg seamFiveChart.symm (cOuterProduct_zero t)).trans
    (stationaryRegionOSpaceChart_symm_ptA ⟨h.1.1, cornerBaseTop_mem⟩ ⟨h.1.2, h.2⟩)

private theorem cOuterFamily_end (t : I) :
    seamFiveStationaryMap (cOuterProductFamily 1 t) =
      seamInCore barFortyFiveSeamPair 1 (BarAttachment.legSectionLoop 2 t) :=
  congrArg seamFiveChart.symm
    ((cOuterProduct_one t).trans (seamFiveParam_apply (BarAttachment.legSectionLoop 2 t)).symm)

private noncomputable def cOuterStart : CStationaryProduct := cOuterProductFamily 0 0
private noncomputable def cOuterEnd : CStationaryProduct := cOuterProductFamily 1 0

private theorem cOuterStart_eq :
    seamFiveStationaryMap cOuterStart = bundleInclusion (ptA (outerMeridianTop, meridianTop 1)) :=
  (cOuterFamily_start 0).trans
    (congrArg (fun f ↦ bundleInclusion (ptA (f, meridianTop 1))) enclosingCircle.symm.source)

private theorem cOuterEnd_eq :
    seamFiveStationaryMap cOuterEnd = cCoreMap (legParamBase 2) :=
  (cOuterFamily_end 0).trans (congrArg cCoreMap (legSectionLoop 2).source)

private noncomputable def cOuterMove : Path cOuterStart cOuterEnd where
  toFun s := cOuterProductFamily s 0
  continuous_toFun := continuous_cOuterProductFamily.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

private noncomputable def cOuterMoveInO :
    Path (bundleInclusion (ptA (outerMeridianTop, meridianTop 1)))
      (cCoreMap (legParamBase 2)) :=
  (cOuterMove.map seamFiveStationaryMap.continuous).cast cOuterStart_eq.symm cOuterEnd_eq.symm

private noncomputable def cOuterCircleInO :
    Path (bundleInclusion (ptA (outerMeridianTop, meridianTop 1)))
      (bundleInclusion (ptA (outerMeridianTop, meridianTop 1))) :=
  ((fibA enclosingCircle enclosingCircle_notMem cornerBaseTop_mem).symm).map
    bundleInclusion.continuous

private theorem cOuterMove_transport :
    PathGroup.conjPath cOuterMoveInO (PathGroup.map cCoreMap (legParamBase 2)
      (pathClass (legSectionLoop 2))) = pathClass cOuterCircleInO := by
  rw [PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun p ↦ seamFiveStationaryMap (cOuterProductFamily p.2 p.1),
      seamFiveStationaryMap.continuous.comp (continuous_cOuterProductFamily.comp continuous_swap)⟩
  exact homotopic_of_square H _ _ _ _
    (fun t ↦ (cOuterFamily_start t).symm)
    (fun s ↦ congrArg seamFiveStationaryMap (cOuterProductFamily_close s).symm)
    (fun _ ↦ rfl) (fun t ↦ (cOuterFamily_end t).symm)

private noncomputable def cOuterWhisker :
    Path (bundleInclusion (ptA (fiberBase, meridianTop 1)))
      (bundleInclusion (ptA (outerMeridianTop, meridianTop 1))) :=
  (fibA outerMeridianTail outerMeridianTail_notMem cornerBaseTop_mem).map
    bundleInclusion.continuous

private noncomputable def outerPlaneLoop : Path fiberBase fiberBase :=
  basedLoop outerMeridianTail enclosingCircle.symm

private theorem outerPlaneLoop_notMem (t : I) : outerPlaneLoop t ∉ punctures :=
  basedLoop_mem (S := puncturesᶜ) outerMeridianTail enclosingCircle.symm outerMeridianTail_notMem
    (fun s ↦ enclosingCircle_notMem (unitInterval.symm s)) t

private theorem outerPlaneLoop_fibA {w : ℂ} (hw : w ∈ baseA) :
    fibA outerPlaneLoop outerPlaneLoop_notMem hw =
      basedLoop (fibA outerMeridianTail outerMeridianTail_notMem hw)
        (fibA enclosingCircle enclosingCircle_notMem hw).symm :=
  (fibA_basedLoop outerMeridianTail enclosingCircle.symm outerMeridianTail_notMem
    (fun s ↦ enclosingCircle_notMem (unitInterval.symm s)) hw).trans
      (congrArg (basedLoop _) (fibA_symm enclosingCircle enclosingCircle_notMem hw))

private theorem cOuterLocal_basing :
    PathGroup.conjPath cOuterWhisker (pathClass cOuterCircleInO) =
      pathClass ((fibA outerPlaneLoop outerPlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous) := by
  rw [PathGroup.conjPath_pathClass, outerPlaneLoop_fibA, basedLoop, Path.map_trans, Path.map_trans]
  rfl

private noncomputable def cOuterBaseTail :
    Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 1))) :=
  (basA fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion.continuous

private theorem cOuterGlobal_basing :
    PathGroup.conjPath cOuterBaseTail
      (pathClass ((fibA outerPlaneLoop outerPlaneLoop_notMem cornerBaseTop_mem).map
        bundleInclusion.continuous)) =
      (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ := by
  have h := (square_A outerPlaneLoop outerPlaneLoop_notMem fiberBase_notMem fiberBase_notMem
    cornerBaseTail cornerBaseTail_mem).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at h
  refine (conjPath_eq_of_homotopic h).trans ?_
  rw [outerPlaneLoop_fibA]
  have h₁ := pathClass_eq ((basedLoop_symm (fibA outerMeridianTail outerMeridianTail_notMem wUL_mem)
    (fibA enclosingCircle enclosingCircle_notMem wUL_mem)).map bundleInclusion)
  have h₂ := congrArg (PathGroup.map bundleInclusion bundleBase) pathClass_outerMeridian
  rw [map_inv, map_mul, map_mul, PathGroup.map_pathClass, PathGroup.map_pathClass,
    PathGroup.map_pathClass, PathGroup.map_pathClass] at h₂
  exact h₁.trans h₂

/-- The upper C reference at the global fiber basepoint (X l.734–736). -/
noncomputable def seamFiveStationaryReference : CStationaryProduct :=
  (upperDirection, (⟨fiberBase, fiberBase_notMem, fiberBase_seamFive⟩, cReference.2))

private theorem outerMeridianTail_stationary (t : I) : 2 < ‖outerMeridianTail t - 2‖ :=
  (show 2 < |(outerMeridianTail t - 2).im| by
    rw [Complex.sub_im, Complex.im_ofNat, sub_zero]
    change 2 < |(Path.segment fiberBase outerMeridianTop t).im|
    rw [segment_im]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_im]
    exact lt_of_lt_of_le (by linarith [t.property.1]) (le_abs_self _)).trans_le
      (Complex.abs_im_le_norm _)

private noncomputable def cOuterWhiskerLift : Path seamFiveStationaryReference cOuterStart where
  toFun t := (upperDirection,
    (⟨outerMeridianTail t, outerMeridianTail_notMem t, outerMeridianTail_stationary t⟩,
      cReference.2))
  continuous_toFun := continuous_const.prodMk
    ((outerMeridianTail.continuous.subtype_mk _).prodMk continuous_const)
  source' := Prod.ext rfl (Prod.ext (Subtype.ext outerMeridianTail.source) rfl)
  target' := Prod.ext cProductBasePhase.source.symm
    (Prod.ext (Subtype.ext (outerMeridianTail.target.trans
      ((outerFamily_zero 0).trans enclosingCircle.symm.source).symm))
      (Subtype.ext (by norm_num [cReference, cOuterStart, cOuterProductFamily, legRadius])))

private theorem cOuterWhisker_apply (t : I) :
    seamFiveStationaryMap (cOuterWhiskerLift t) = cOuterWhisker t :=
  (congrArg seamFiveChart.symm
    (show seamFiveStationaryCoord (cOuterWhiskerLift t) = (outerMeridianTail t, meridianTop 1) from
      Prod.ext rfl (by
        norm_num [seamFiveStationaryCoord, cOuterWhiskerLift, cReference, upperDirection,
          meridianTop, div_eq_mul_inv, mul_comm]))).trans
    (stationaryRegionOSpaceChart_symm_ptA
      ⟨outerMeridianTail_notMem t, cornerBaseTop_mem⟩
      ⟨outerMeridianTail_stationary t,
        show (0 < ‖meridianTop 1 - 1‖) ∧ (‖meridianTop 1 - 1‖ < 1 / 4) from
          by norm_num [meridianTop, Complex.norm_div]⟩)

private theorem cOuterEnd_fiber_apply (t : I) :
    seamFiveStationaryMap (circleFiberAt cOuterEnd t) =
      cCoreMap (circleFiberAt (legParamBase 2) t) :=
  congrArg seamFiveChart.symm (calc
    seamFiveStationaryCoord (circleFiberAt cOuterEnd t) =
        seamFiveCoord (circleFiberAt (legParamBase 2) t) :=
      Prod.ext ((outerFamily_one 0).trans
        (congrArg seamFiveFiberMap (PantsShear.legLoop 2).source)) (by
          change 1 + ((legRadius 2 1 0).val : ℂ) * (↑(Circle.expLoop t * cProductBasePhase 1) : ℂ) =
            1 + (baseSeamRadius (PantsShear.legBase 2) 0 : ℂ) * (↑(Circle.expLoop t * 1) : ℂ)
          rw [cProductBasePhase.target]
          norm_num [legRadius, legEndRadius])
    _ = seamFiveParam (circleFiberAt (legParamBase 2) t) := (seamFiveParam_apply _).symm)

private noncomputable def cOuterChartTail : Path (cCircleMap cReference)
    (cCoreMap (legParamBase 2)) :=
  (cOuterWhisker.trans cOuterMoveInO).cast cReference_eq rfl

private theorem cOuter_fiber_transport :
    PathGroup.conjPath cOuterChartTail
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (circleFiberAt (legParamBase 2)))) =
      PathGroup.map cCircleMap cReference (pathClass (circleFiberAt cReference)) := by
  have h := congrArg (PathGroup.map seamFiveStationaryMap seamFiveStationaryReference)
    (conjPath_circleFiberAt (cOuterWhiskerLift.trans cOuterMove))
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
    PathGroup.map_pathClass] at h
  let γ := (cOuterWhiskerLift.trans cOuterMove).map seamFiveStationaryMap.continuous
  let fiberInChart := (circleFiberAt cOuterEnd).map seamFiveStationaryMap.continuous
  let fiberInCollar := (circleFiberAt (legParamBase 2)).map cCoreMap.continuous
  have hγ : cOuterChartTail = γ.cast rfl cOuterEnd_eq.symm := by
    apply Path.ext
    funext t
    change (cOuterWhisker.trans cOuterMoveInO) t =
      seamFiveStationaryMap ((cOuterWhiskerLift.trans cOuterMove) t)
    simp only [Path.trans_apply]
    split
    · exact (cOuterWhisker_apply _).symm
    · rfl
  have hFiber : fiberInCollar = fiberInChart.cast cOuterEnd_eq.symm cOuterEnd_eq.symm :=
    Path.ext (funext fun t ↦ (cOuterEnd_fiber_apply t).symm)
  have hP : (cOuterChartTail.trans fiberInCollar).trans cOuterChartTail.symm =
      (γ.trans fiberInChart).trans γ.symm := by
    rw [hγ, hFiber]
    exact Path.ext (funext fun _ ↦ rfl)
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, PathGroup.map_pathClass]
  change pathClass ((cOuterChartTail.trans fiberInCollar).trans cOuterChartTail.symm) =
    pathClass ((circleFiberAt cReference).map cCircleMap.continuous)
  rw [hP]
  exact h.trans (congrArg pathClass (Path.ext (funext fun _ ↦ rfl)))

/-- The common approach to the external cuff of seam 5 (X l.800–811). -/
noncomputable def seamFiveExternalApproach :
    Path oBase (seamInCore barFortyFiveSeamPair 1 (legParamBase 2)) :=
  cReferenceTail.trans cOuterChartTail

/-- The regular fiber and the outer section based along the same external approach (X l.800–811). -/
theorem seamFiveExternalApproach_basing :
      PathGroup.conjPath seamFiveExternalApproach (PathGroup.map cCoreMap (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2)))) = pathClass oLoopX5 ∧
      PathGroup.conjPath seamFiveExternalApproach (PathGroup.map cCoreMap (legParamBase 2)
        (pathClass (legSectionLoop 2))) =
          (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ := by
  constructor
  · change PathGroup.conjPath (cReferenceTail.trans cOuterChartTail)
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (circleFiberAt (legParamBase 2)))) = _
    rw [PathGroup.conjPath_trans, cOuter_fiber_transport]
    exact cReference_basing
  · have heq : seamFiveExternalApproach =
        cOuterBaseTail.trans (cOuterWhisker.trans cOuterMoveInO) :=
      Path.ext (funext fun _ ↦ rfl)
    change PathGroup.conjPath seamFiveExternalApproach
      (PathGroup.map cCoreMap (legParamBase 2) (pathClass (legSectionLoop 2))) = _
    rw [heq, PathGroup.conjPath_trans, PathGroup.conjPath_trans, cOuterMove_transport,
      cOuterLocal_basing]
    exact cOuterGlobal_basing

/-- The same approach to the external C cuff of bar 45 gives both the positive
regular fiber `x₅` and the clockwise outer meridian (X l.589, 800–811). -/
theorem seamFive_externalBasing :
    ∃ η : Path oBase (seamInCore barFortyFiveSeamPair 1 (legParamBase 2)),
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2)))) = pathClass oLoopX5 ∧
      PathGroup.conjPath η (PathGroup.map (seamInCore barFortyFiveSeamPair 1) (legParamBase 2)
        (pathClass (legSectionLoop 2))) =
          (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ :=
  ⟨seamFiveExternalApproach, seamFiveExternalApproach_basing⟩

/-- Both basings persist in bar 45, supplying the external cuff comparisons in
`barFortyFive_globalTransport` (X l.800–811). -/
theorem barFortyFive_externalBasing (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    ∃ η : Path oBase (seamInCore S 1 (legParamBase 2)),
      PathGroup.conjPath (η.map f.continuous) (seamFiberClass S H a b 1 (legParamBase 2)) =
        PathGroup.map f oBase (pathClass oLoopX5) ∧
      PathGroup.conjPath (η.map f.continuous) (seamLegClass S H a b 1 2) =
        PathGroup.map f oBase ((pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹) := by
  obtain ⟨η, hf, hz⟩ := seamFive_externalBasing
  let i := PathGroup.map (coreMap barFortyFiveSeamPair H a b) oBase
  have hf' := congrArg i hf
  have hz' := congrArg i hz
  rw [PathGroup.map_conjPath, ← MonoidHom.comp_apply, ← PathGroup.map_comp,
    PathGroup.map_pathClass] at hf' hz'
  exact ⟨η, hf', hz'⟩

/-- The stationary product and actual tapered collar agree pointwise (X l.633–646). -/
theorem seamFiveStationaryMap_embedCollar (p : Domain) :
    seamFiveStationaryMap (embedCollar p) = seamInCore barFortyFiveSeamPair 1 p :=
  congrArg seamFiveChart.symm (seamFiveParam_apply p).symm

private noncomputable def cPunctureProductFamily (s t : I) : CStationaryProduct :=
  (cProductBasePhase s,
    (⟨SeamFivePuncture.motion s t, SeamFivePuncture.motion_notMem s t,
      SeamFivePuncture.motion_stationary s t⟩, legRadius 1 s t))

private theorem continuous_cPunctureProductFamily :
    Continuous (fun p : I × I ↦ cPunctureProductFamily p.1 p.2) :=
  (cProductBasePhase.continuous.comp continuous_fst).prodMk
    ((SeamFivePuncture.continuous_motion.subtype_mk (fun p ↦
      ⟨SeamFivePuncture.motion_notMem p.1 p.2, SeamFivePuncture.motion_stationary p.1 p.2⟩)).prodMk
      (continuous_legRadius 1))

private theorem cPunctureProductFamily_close (s : I) :
    cPunctureProductFamily s 1 = cPunctureProductFamily s 0 :=
  Prod.ext (rfl : cProductBasePhase s = cProductBasePhase s)
    (Prod.ext
      (Subtype.ext (SeamFivePuncture.motion_close s))
      (Subtype.ext (show (legRadius 1 s 1).val = (legRadius 1 s 0).val by
        norm_num [legRadius, legEndRadius])))

private theorem cPunctureProduct_zero (t : I) :
    seamFiveStationaryCoord (cPunctureProductFamily 0 t) =
      (meridianCircle (-1) t, meridianTop 1) := by
  apply Prod.ext (SeamFivePuncture.motion_zero t)
  change 1 + ((legRadius 1 0 t).val : ℂ) * (cProductBasePhase 0 : ℂ) = _
  norm_num [legRadius, cProductBasePhase.source, upperDirection, meridianTop,
    div_eq_mul_inv, mul_comm]

private theorem cPunctureProduct_one (t : I) :
    seamFiveStationaryCoord (cPunctureProductFamily 1 t) =
      seamFiveCoord (BarAttachment.legSectionLoop 1 t) := by
  apply Prod.ext (SeamFivePuncture.motion_one t)
  change 1 + ((legRadius 1 1 t).val : ℂ) * (cProductBasePhase 1 : ℂ) =
    1 + (legEndRadius 1 t : ℂ) * (1 : ℂ)
  norm_num [legRadius, cProductBasePhase.target]

private theorem cPunctureFamily_start (t : I) :
    seamFiveStationaryMap (cPunctureProductFamily 0 t) =
      bundleInclusion (ptA (meridianCircle (-1) t, meridianTop 1)) := by
  have h := seamFiveStationaryCoord_mem (cPunctureProductFamily 0 t)
  rw [cPunctureProduct_zero, seamFiveChart_target] at h
  exact (congrArg seamFiveChart.symm (cPunctureProduct_zero t)).trans
    (stationaryRegionOSpaceChart_symm_ptA ⟨h.1.1, cornerBaseTop_mem⟩ ⟨h.1.2, h.2⟩)

private theorem cPunctureFamily_end (t : I) :
    seamFiveStationaryMap (cPunctureProductFamily 1 t) =
      seamInCore barFortyFiveSeamPair 1 (BarAttachment.legSectionLoop 1 t) :=
  congrArg seamFiveChart.symm
    ((cPunctureProduct_one t).trans (seamFiveParam_apply (BarAttachment.legSectionLoop 1 t)).symm)

private noncomputable def cPunctureStart : CStationaryProduct := cPunctureProductFamily 0 0
private noncomputable def cPunctureEnd : CStationaryProduct := cPunctureProductFamily 1 0

private theorem cPunctureStart_eq :
    seamFiveStationaryMap cPunctureStart =
      bundleInclusion (ptA (meridianTop (-1), meridianTop 1)) :=
  (cPunctureFamily_start 0).trans
    (congrArg (fun f ↦ bundleInclusion (ptA (f, meridianTop 1))) (meridianCircle (-1)).source)

private theorem cPunctureEnd_eq :
    seamFiveStationaryMap cPunctureEnd = cCoreMap (legParamBase 1) :=
  (cPunctureFamily_end 0).trans (congrArg cCoreMap (legSectionLoop 1).source)

private noncomputable def cPunctureMove : Path cPunctureStart cPunctureEnd where
  toFun s := cPunctureProductFamily s 0
  continuous_toFun := continuous_cPunctureProductFamily.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

private noncomputable def cPunctureMoveInO :
    Path (bundleInclusion (ptA ((meridianTop (-1)), meridianTop 1)))
      (cCoreMap (legParamBase 1)) :=
  (cPunctureMove.map seamFiveStationaryMap.continuous).cast
    cPunctureStart_eq.symm cPunctureEnd_eq.symm

private noncomputable def cPunctureCircleInO :
    Path (bundleInclusion (ptA ((meridianTop (-1)), meridianTop 1)))
      (bundleInclusion (ptA ((meridianTop (-1)), meridianTop 1))) :=
  (fibA (meridianCircle (-1)) (meridianCircle_notMem (.inl rfl)) cornerBaseTop_mem).map
    bundleInclusion.continuous

private theorem cPunctureMove_transport :
    PathGroup.conjPath cPunctureMoveInO (PathGroup.map cCoreMap (legParamBase 1)
      (pathClass (legSectionLoop 1))) = pathClass cPunctureCircleInO := by
  rw [PathGroup.map_pathClass]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun p ↦ seamFiveStationaryMap (cPunctureProductFamily p.2 p.1),
      seamFiveStationaryMap.continuous.comp
        (continuous_cPunctureProductFamily.comp continuous_swap)⟩
  exact homotopic_of_square H _ _ _ _
    (fun t ↦ (cPunctureFamily_start t).symm)
    (fun s ↦ congrArg seamFiveStationaryMap (cPunctureProductFamily_close s).symm)
    (fun _ ↦ rfl) (fun t ↦ (cPunctureFamily_end t).symm)

private noncomputable def cPunctureWhisker :
    Path (bundleInclusion (ptA (fiberBase, meridianTop 1)))
      (bundleInclusion (ptA ((meridianTop (-1)), meridianTop 1))) :=
  (fibA (meridianTail (-1)) (meridianTail_notMem (-1)) cornerBaseTop_mem).map
    bundleInclusion.continuous

private theorem cPuncturePlaneLoop_fibA {w : ℂ} (hw : w ∈ baseA) :
    fibA (artinMeridian (-1)) (artinMeridian_notMem (.inl rfl)) hw =
      basedLoop (fibA (meridianTail (-1)) (meridianTail_notMem (-1)) hw)
        (fibA (meridianCircle (-1)) (meridianCircle_notMem (.inl rfl)) hw) :=
  fibA_basedLoop (meridianTail (-1)) (meridianCircle (-1)) (meridianTail_notMem (-1))
    (meridianCircle_notMem (.inl rfl)) hw

private theorem cPunctureLocal_basing :
    PathGroup.conjPath cPunctureWhisker (pathClass cPunctureCircleInO) =
      pathClass ((fibA (artinMeridian (-1)) (artinMeridian_notMem (.inl rfl)) cornerBaseTop_mem).map
        bundleInclusion.continuous) := by
  rw [PathGroup.conjPath_pathClass, cPuncturePlaneLoop_fibA, basedLoop,
    Path.map_trans, Path.map_trans]
  rfl

private theorem cPunctureGlobal_basing :
    PathGroup.conjPath cOuterBaseTail
      (pathClass ((fibA (artinMeridian (-1)) (artinMeridian_notMem (.inl rfl))
        cornerBaseTop_mem).map bundleInclusion.continuous)) = pathClass oLoopP := by
  have h := (square_A (artinMeridian (-1)) (artinMeridian_notMem (.inl rfl))
    fiberBase_notMem fiberBase_notMem cornerBaseTail cornerBaseTail_mem).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at h
  exact conjPath_eq_of_homotopic h

private theorem meridianTailP_stationary (t : I) : 2 < ‖meridianTail (-1) t - 2‖ := by
  by_cases ht : t = 0
  · simpa only [ht, (meridianTail (-1)).source] using fiberBase_seamFive
  have ht' : (0 : ℝ) < t.val := lt_of_le_of_ne t.property.1
    (fun h ↦ ht (Subtype.ext h.symm))
  refine (show 2 < (2 - meridianTail (-1) t).re from ?_).trans_le
    ((Complex.re_le_norm _).trans_eq (norm_sub_rev _ _))
  simp only [Complex.sub_re, Complex.re_ofNat, meridianTail, segment_re]
  norm_num [fiberBase, meridianTop]
  exact ht'

private noncomputable def cPunctureWhiskerLift :
    Path seamFiveStationaryReference cPunctureStart where
  toFun t := (upperDirection,
    (⟨meridianTail (-1) t, meridianTail_notMem (-1) t, meridianTailP_stationary t⟩, cReference.2))
  continuous_toFun := continuous_const.prodMk
    (((meridianTail (-1)).continuous.subtype_mk _).prodMk continuous_const)
  source' := Prod.ext rfl (Prod.ext (Subtype.ext (meridianTail (-1)).source) rfl)
  target' := Prod.ext cProductBasePhase.source.symm
    (Prod.ext (Subtype.ext ((meridianTail (-1)).target.trans
      ((SeamFivePuncture.motion_zero 0).trans (meridianCircle (-1)).source).symm))
      (Subtype.ext (by norm_num [cReference, cPunctureStart, cPunctureProductFamily, legRadius])))

private theorem cPunctureWhisker_apply (t : I) :
    seamFiveStationaryMap (cPunctureWhiskerLift t) = cPunctureWhisker t :=
  (congrArg seamFiveChart.symm
    (show seamFiveStationaryCoord (cPunctureWhiskerLift t) =
        (meridianTail (-1) t, meridianTop 1) from
      Prod.ext rfl (by
        norm_num [seamFiveStationaryCoord, cPunctureWhiskerLift, cReference, upperDirection,
          meridianTop, div_eq_mul_inv, mul_comm]))).trans
    (stationaryRegionOSpaceChart_symm_ptA
      ⟨meridianTail_notMem (-1) t, cornerBaseTop_mem⟩
      ⟨meridianTailP_stationary t,
        show (0 < ‖meridianTop 1 - 1‖) ∧ (‖meridianTop 1 - 1‖ < 1 / 4) from
          by norm_num [meridianTop, Complex.norm_div]⟩)

private theorem cOuterEnd_eq_embed : cOuterEnd = embedCollar (legParamBase 2) :=
  Prod.ext cProductBasePhase.target
    (Prod.ext (Subtype.ext ((outerFamily_one 0).trans
      (congrArg seamFiveFiberMap (PantsShear.legLoop 2).source)))
      (Subtype.ext (by norm_num [cOuterEnd, cOuterProductFamily, legRadius, legEndRadius,
        embedCollar, collarRadius, legParamBase, legBase])))

private theorem cPunctureEnd_eq_embed : cPunctureEnd = embedCollar (legParamBase 1) :=
  Prod.ext cProductBasePhase.target
    (Prod.ext (Subtype.ext ((SeamFivePuncture.motion_one 0).trans
      (congrArg seamFiveFiberMap (PantsShear.legLoop 1).source)))
      (Subtype.ext (by norm_num [cPunctureEnd, cPunctureProductFamily, legRadius, legEndRadius,
        embedCollar, collarRadius, legParamBase, legBase])))

private noncomputable def cPunctureChartTail :
    Path (cCircleMap cReference) (cCoreMap (legParamBase 1)) :=
  (cPunctureWhisker.trans cPunctureMoveInO).cast cReference_eq rfl

private theorem cPunctureChart_basing :
    PathGroup.conjPath (cReferenceTail.trans cPunctureChartTail)
      (PathGroup.map cCoreMap (legParamBase 1) (pathClass (legSectionLoop 1))) =
        pathClass oLoopP := by
  have h : cReferenceTail.trans cPunctureChartTail =
      cOuterBaseTail.trans (cPunctureWhisker.trans cPunctureMoveInO) :=
    Path.ext (funext fun _ ↦ rfl)
  rw [h, PathGroup.conjPath_trans, PathGroup.conjPath_trans, cPunctureMove_transport,
    cPunctureLocal_basing]
  exact cPunctureGlobal_basing

private theorem cOuterChartTail_apply (t : I) :
    seamFiveStationaryMap ((cOuterWhiskerLift.trans cOuterMove) t) = cOuterChartTail t := by
  change seamFiveStationaryMap ((cOuterWhiskerLift.trans cOuterMove) t) =
    (cOuterWhisker.trans cOuterMoveInO) t
  simp only [Path.trans_apply]
  split
  · exact cOuterWhisker_apply _
  · rfl

private theorem cPunctureChartTail_apply (t : I) :
    seamFiveStationaryMap ((cPunctureWhiskerLift.trans cPunctureMove) t) =
      cPunctureChartTail t := by
  change seamFiveStationaryMap ((cPunctureWhiskerLift.trans cPunctureMove) t) =
    (cPunctureWhisker.trans cPunctureMoveInO) t
  simp only [Path.trans_apply]
  split
  · exact cPunctureWhisker_apply _
  · rfl

/-- The upper approach into the stationary C product at the Artin basepoint
(X l.734–736). -/
noncomputable def seamFiveStationaryApproach :
    Path oBase (seamFiveStationaryMap seamFiveStationaryReference) :=
  cReferenceTail

/-- At the upper reference, the stationary chart agrees with the original bundle chart
(X l.734–736). -/
theorem seamFiveStationaryReference_eq :
    seamFiveStationaryMap seamFiveStationaryReference =
      bundleInclusion (ptA (fiberBase, meridianTop 1)) :=
  cReference_eq

private noncomputable def cOuterStationaryTail :
    Path (seamFiveStationaryMap seamFiveStationaryReference) (cCoreMap (legParamBase 2)) :=
  cOuterChartTail

/-- Include a path in the stationary chart from its upper reference point to a collar mark
(X l.505–512, 800–811). -/
noncomputable def seamFiveStationaryLegPath (r : Fin 3)
    (v : Path seamFiveStationaryReference (embedCollar (legParamBase r))) :
    Path (seamFiveStationaryMap seamFiveStationaryReference) (cCoreMap (legParamBase r)) :=
  (v.map seamFiveStationaryMap.continuous).cast rfl
    (seamFiveStationaryMap_embedCollar (legParamBase r)).symm

private theorem stationary_approach_inside_collar (r : Fin 3)
    (v : Path seamFiveStationaryReference (embedCollar (legParamBase r))) :
    ∃ δ : Path (legParamBase 2) (legParamBase r),
      (δ.map cCoreMap.continuous).Homotopic
        (cOuterStationaryTail.symm.trans (seamFiveStationaryLegPath r v)) := by
  let γ := ((cOuterWhiskerLift.trans cOuterMove).symm.trans v).cast
    cOuterEnd_eq_embed.symm rfl
  obtain ⟨δ, hδ⟩ := path_from_collar rfl rfl γ
  refine ⟨δ, ?_⟩
  have h := (hδ.symm.map seamFiveStationaryMap).pathCast
    (seamFiveStationaryMap_embedCollar (legParamBase 2)).symm
    (seamFiveStationaryMap_embedCollar (legParamBase r)).symm
  have hLeft : ((δ.map embedCollar.continuous).map seamFiveStationaryMap.continuous).cast
      (seamFiveStationaryMap_embedCollar (legParamBase 2)).symm
      (seamFiveStationaryMap_embedCollar (legParamBase r)).symm =
        δ.map cCoreMap.continuous :=
    Path.ext (funext fun t ↦ seamFiveStationaryMap_embedCollar (δ t))
  have hRight : (γ.map seamFiveStationaryMap.continuous).cast
      (seamFiveStationaryMap_embedCollar (legParamBase 2)).symm
      (seamFiveStationaryMap_embedCollar (legParamBase r)).symm = cOuterStationaryTail.symm.trans
        (seamFiveStationaryLegPath r v) := by
    apply Path.ext
    funext t
    change seamFiveStationaryMap (((cOuterWhiskerLift.trans cOuterMove).symm.trans v) t) =
        (cOuterStationaryTail.symm.trans (seamFiveStationaryLegPath r v)) t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact cOuterChartTail_apply _
    · rfl
  rw [hLeft, hRight] at h
  exact h

private theorem conjPath_eq_of_homotopic_path {X : Type*} [TopologicalSpace X]
    {x y : X} {α β : Path x y} (h : α.Homotopic β) (g : PathGroup X y) :
    PathGroup.conjPath α g = PathGroup.conjPath β g := by
  obtain ⟨q, rfl⟩ := pathClass_surjective y g
  rw [PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
  exact pathClass_eq ((h.hcomp (.refl q)).hcomp h.symm₂)

/-- A basing through the stationary C chart gives the same class as an approach through
its actual tapered collar from the external cuff (X l.746–760, 800–811). -/
theorem seamFive_basing_via_stationaryPath (r : Fin 3)
    (v : Path seamFiveStationaryReference (embedCollar (legParamBase r)))
    (g : PathGroup OSpace (cCoreMap (legParamBase r))) :
    ∃ δ : Path (legParamBase 2) (legParamBase r),
      PathGroup.conjPath (seamFiveExternalApproach.trans (δ.map cCoreMap.continuous)) g =
        PathGroup.conjPath
          (seamFiveStationaryApproach.trans (seamFiveStationaryLegPath r v)) g := by
  obtain ⟨δ, hδ⟩ := stationary_approach_inside_collar r v
  refine ⟨δ, ?_⟩
  have hη : seamFiveExternalApproach =
      seamFiveStationaryApproach.trans cOuterStationaryTail := rfl
  rw [hη, PathGroup.conjPath_trans, conjPath_eq_of_homotopic_path hδ,
    PathGroup.conjPath_trans, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
    MulEquiv.apply_symm_apply, ← PathGroup.conjPath_trans]

/-- The marked puncture leg based through the collar from its named external approach
(X l.589, 800–811). -/
theorem seamFive_punctureBasing :
    ∃ δ : Path (legParamBase 2) (legParamBase 1),
      PathGroup.conjPath (seamFiveExternalApproach.trans (δ.map cCoreMap.continuous))
        (PathGroup.map cCoreMap (legParamBase 1) (pathClass (legSectionLoop 1))) =
          pathClass oLoopP := by
  let v := (cPunctureWhiskerLift.trans cPunctureMove).cast rfl cPunctureEnd_eq_embed.symm
  obtain ⟨δ, hδ⟩ := seamFive_basing_via_stationaryPath 1 v
    (PathGroup.map cCoreMap (legParamBase 1) (pathClass (legSectionLoop 1)))
  refine ⟨δ, hδ.trans ?_⟩
  have h : seamFiveStationaryLegPath 1 v = cPunctureChartTail :=
    Path.ext (funext cPunctureChartTail_apply)
  rw [h]
  exact cPunctureChart_basing

/-- The based regular fiber and outer section on the external C cuff read `x₅`
and `(p q y)⁻¹`. A path entirely within the tapered collar from that cuff to
the puncture leg then reads the marked meridian `p` (X l.589, 800–811). -/
theorem seamFive_externalPunctureBasing :
    let C := seamInCore barFortyFiveSeamPair 1
    ∃ (η : Path oBase (seamInCore barFortyFiveSeamPair 1 (legParamBase 2)))
      (δ : Path (legParamBase 2) (legParamBase 1)),
      PathGroup.conjPath η (PathGroup.map C (legParamBase 2)
        (pathClass (circleFiberAt (legParamBase 2)))) = pathClass oLoopX5 ∧
      PathGroup.conjPath η (PathGroup.map C (legParamBase 2)
        (pathClass (legSectionLoop 2))) =
          (pathClass oLoopP * pathClass oLoopQ * pathClass oLoopY)⁻¹ ∧
      PathGroup.conjPath (η.trans (δ.map C.continuous))
        (PathGroup.map C (legParamBase 1) (pathClass (legSectionLoop 1))) =
          pathClass oLoopP := by
  obtain ⟨δ, hδ⟩ := seamFive_punctureBasing
  exact ⟨seamFiveExternalApproach, δ, seamFiveExternalApproach_basing.1,
    seamFiveExternalApproach_basing.2, hδ⟩

end ExoticS4.KnotBar
