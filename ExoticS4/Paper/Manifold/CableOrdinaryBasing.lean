module

public import ExoticS4.Paper.Manifold.AEndExteriorMarking
public import ExoticS4.Paper.Manifold.CableCornerBasing
public import ExoticS4.Paper.Manifold.CableSectionGroup
public import Mathlib.Topology.Subpath
public import ExoticS4.Paper.Manifold.SeamBasing

/-!
# Based loops from the rotating C disk

Read the normalized C section along the positive imaginary base radius in
the first slit. The radial motion keeps the punctured fiber coordinate fixed
and takes the existing corner marking to the normalized section (X l.786–787).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Metric Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The rotating C disk before the exceptional filling, with the original punctures. -/
abbrev CInnerFiber := {f : ℂ // f ∉ punctures ∧ ‖f - 2‖ < 3 / 2}

private def cOrbit (f : CInnerFiber) : ℂ := f.val - 1

private theorem cOrbit_ne_zero (f : CInnerFiber) : cOrbit f ≠ 0 := by
  intro hz
  apply f.property.1
  have h := sub_eq_zero.mp hz
  simp [h, punctures]

private theorem cOrbit_ne_two (f : CInnerFiber) : cOrbit f ≠ 2 := by
  intro hz
  apply f.property.1
  have h : f.val = 3 := by change f.val - 1 = 2 at hz; linear_combination hz
  simp [h, punctures]

private def cOrbitPhase (f : CInnerFiber) : Circle :=
  PantsShear.circlePhase (cOrbit f) (cOrbit_ne_zero f)

private def cTransverse (f : CInnerFiber) : ℂ :=
  (Real.sqrt ‖cOrbit f‖ : ℂ) * Complex.I

private theorem cTransverse_nonzero (f : CInnerFiber) : cTransverse f ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (cOrbit_ne_zero f))).ne') Complex.I_ne_zero

private theorem cSection_orbit_raw (f : CInnerFiber) :
    sectionOrbit (cTransverse f, -cOrbitPhase f) = cOrbit f := by
  have hn : (‖cOrbit f‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cOrbit_ne_zero f))
  change ((Real.sqrt ‖cOrbit f‖ : ℂ) * Complex.I) ^ 2 *
    -(cOrbit f / (‖cOrbit f‖ : ℂ)) = _
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  field_simp

/-- Lift the original rotating C disk to the normalized cable section at fixed
positive imaginary transverse phase (X l.786–787). -/
def cFiberSection : C(CInnerFiber, Section) := by
  let p (f : CInnerFiber) : ℂ × Circle := (cTransverse f, -cOrbitPhase f)
  have hs (f : CInnerFiber) : p f ∈ Section := by
    change ‖sectionOrbit (p f) - 1‖ < 3 / 2 ∧ sectionOrbit (p f) ≠ 2
    change ‖sectionOrbit (cTransverse f, -cOrbitPhase f) - 1‖ < 3 / 2 ∧ _
    rw [cSection_orbit_raw]
    exact ⟨by simpa only [cOrbit, sub_sub, one_add_one_eq_two] using f.property.2, cOrbit_ne_two f⟩
  have ho : Continuous (cOrbit : CInnerFiber → ℂ) := continuous_subtypeVal.sub continuous_const
  have hp : Continuous cOrbitPhase :=
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous ho
      (fun z ↦ cOrbit_ne_zero z)).subtype_mk _
  have ha : Continuous cTransverse :=
    (Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp ho.norm)).mul continuous_const
  exact ⟨fun f ↦ ⟨p f, hs f⟩, (ha.prodMk hp.neg).subtype_mk hs⟩

/-- In the regular C slice, the orbit is the original fiber point shifted to
put the filled puncture at zero (X l.514–523, 786–787). -/
theorem cFiberSection_orbit (f : CInnerFiber) :
    sectionOrbit (cFiberSection f).val = f.val - 1 := cSection_orbit_raw f

private def cRadius (f : CInnerFiber) : ℝ :=
  Real.sqrt ‖cOrbit f‖ / Real.sqrt (1 + 400 * Complex.normSq (cOrbit f))

private theorem cRadius_pos (f : CInnerFiber) : 0 < cRadius f := by
  apply div_pos
  · exact Real.sqrt_pos.mpr (norm_pos_iff.mpr (cOrbit_ne_zero f))
  · apply Real.sqrt_pos.mpr
    linarith [Complex.normSq_nonneg (cOrbit f)]

private theorem cRadius_lt (f : CInnerFiber) : cRadius f < 1 / 4 := by
  let a := ‖cOrbit f‖
  have h₁ : 0 < 1 + 400 * a ^ 2 := by positivity
  have h₂ : a < (1 + 400 * a ^ 2) / 16 := by nlinarith [sq_nonneg (20 * a - 1)]
  apply (sq_lt_sq₀ (cRadius_pos f).le (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
  change (Real.sqrt a / Real.sqrt (1 + 400 * Complex.normSq (cOrbit f))) ^ 2 <
    (1 / 4 : ℝ) ^ 2
  rw [Complex.normSq_eq_norm_sq, div_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt h₁.le]
  exact (div_lt_iff₀ h₁).mpr (by linarith)

private theorem continuous_cRadius : Continuous cRadius := by
  have ho : Continuous (cOrbit : CInnerFiber → ℂ) := continuous_subtypeVal.sub continuous_const
  unfold cRadius
  simp_rw [Complex.normSq_eq_norm_sq]
  apply (Real.continuous_sqrt.comp ho.norm).div
  · exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (ho.norm.pow 2)))
  · intro f
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

private def cSlideRadius (p : I × CInnerFiber) : ℝ :=
  AffineMap.lineMap (1 / 8) (cRadius p.2) p.1.val

private theorem cSlideRadius_mem (p : I × CInnerFiber) : cSlideRadius p ∈ Ioo (0 : ℝ) (1 / 4) :=
  (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).lineMap_mem (by norm_num)
    ⟨cRadius_pos p.2, cRadius_lt p.2⟩ p.1.property

private def cSlideCoord (p : I × CInnerFiber) : ℂ × ℂ :=
  (p.2.val, 1 + (cSlideRadius p : ℂ) * Complex.I)

private theorem cSlideCoord_baseA (p : I × CInnerFiber) : (cSlideCoord p).2 ∈ baseA := by
  refine .inl ?_
  simpa [cSlideCoord] using (cSlideRadius_mem p).1.ne'

private theorem cSlideCoord_region (p : I × CInnerFiber) : cSlideCoord p ∈ seamSevenRegion := by
  refine ⟨p.2.property.2, ?_⟩
  change 0 < ‖1 + (cSlideRadius p : ℂ) * Complex.I - 1‖ ∧
    ‖1 + (cSlideRadius p : ℂ) * Complex.I - 1‖ < 1 / 4
  have h := cSlideRadius_mem p
  simpa [norm_mul, Real.norm_of_nonneg h.1.le] using h

private def cSlide : C(I × CInnerFiber, OSpace) := by
  have hr : Continuous cSlideRadius := by
    unfold cSlideRadius
    simp only [AffineMap.lineMap_apply_ring]
    exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_cRadius.comp continuous_snd))
  have hc : Continuous cSlideCoord :=
    (continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_const.add ((Complex.ofRealCLM.continuous.comp hr).mul continuous_const))
  exact ⟨fun p ↦ seamSevenProductChart.symm (cSlideCoord p),
    seamSevenProductChart.continuousOn_symm.comp_continuous hc (fun p ↦ by
      rw [seamSevenProductChart_target]
      exact ⟨⟨p.2.property.1, (cSlideCoord_region p).1⟩, (cSlideCoord_region p).2⟩)⟩

private theorem cSlide_zero (f : CInnerFiber) :
    cSlide (0, f) = bundleInclusion (ptA (f.val, meridianTop 1)) := by
  change seamSevenProductChart.symm (cSlideCoord (0, f)) = _
  have h := stationaryRegionOSpaceChart_symm_ptA (hfix := seamSevenRegion_fixed)
    ⟨f.property.1, cSlideCoord_baseA (0, f)⟩ (cSlideCoord_region (0, f))
  refine h.trans (congrArg (fun p ↦ bundleInclusion (ptA p)) ?_)
  apply Prod.ext
  · rfl
  change 1 + ((AffineMap.lineMap (1 / 8 : ℝ) (cRadius f) (0 : ℝ) : ℝ) : ℂ) * Complex.I = _
  rw [AffineMap.lineMap_apply_zero]
  norm_num [meridianTop, div_eq_mul_inv, mul_comm]

private theorem cSlide_one (f : CInnerFiber) :
    cSlide (1, f) = cornerSlice (cFiberSection f) := by
  let q := (seamSevenProduct.symm (cFiberSection f, cornerRadius))
  have hOrbit : sectionOrbit (seamSevenProduct q).1.val = cOrbit f := by
    dsimp only [q]
    rw [seamSevenProduct.apply_symm_apply]
    exact cSection_orbit_raw f
  have hz : seamSevenOrbitValue q.val = cOrbit f := (seamSevenProduct_orbit q).symm.trans hOrbit
  have hq : q.val.1 ≠ 0 := by
    change cTransverse f / (Real.sqrt (1 : ℝ) : ℂ) ≠ 0
    simpa using cTransverse_nonzero f
  change seamSevenProductChart.symm (cSlideCoord (1, f)) = seamSevenCableChart.symm q.val
  rw [seamSevenCableChart_symm_regular q.property hq, hz]
  apply congrArg seamSevenProductChart.symm
  apply Prod.ext
  · change f.val = 1 + (f.val - 1)
    ring
  · change 1 + ((AffineMap.lineMap (1 / 8 : ℝ) (cRadius f) (1 : ℝ) : ℝ) : ℂ) *
      Complex.I = 1 + q.val.1 / _
    rw [AffineMap.lineMap_apply_one]
    change 1 + ((cRadius f : ℝ) : ℂ) * Complex.I =
      1 + (cTransverse f / (Real.sqrt (1 : ℝ) : ℂ)) / _
    rw [cTransverse, cRadius, Real.sqrt_one, Complex.ofReal_one, div_one, Complex.ofReal_div]
    ring

/-- Move from the original rotating fiber to the normalized cable slice without
changing the fiber point or the polar angle of the bundle base (X l.786–787). -/
def cFiberSlide (f : CInnerFiber) :
    Path (bundleInclusion (ptA (f.val, meridianTop 1))) (cornerSlice (cFiberSection f)) :=
  ((Path.id.prod (Path.refl f)).map cSlide.continuous).cast
    (cSlide_zero f).symm (cSlide_one f).symm

private theorem cSlide_conj {f : CInnerFiber} (γ : Path f f) :
    PathGroup.conjPath (cFiberSlide f)
      (PathGroup.map cornerSlice _ (pathClass (γ.map cFiberSection.continuous))) =
    pathClass ((fibA (γ.map continuous_subtypeVal) (fun t ↦ (γ t).property.1)
      cornerBaseTop_mem).map bundleInclusion.continuous) := by
  rw [PathGroup.map_pathClass, Path.map_map]
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun st ↦ cSlide (st.2, γ st.1),
      cSlide.continuous.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))⟩
  exact homotopic_of_square H _ _ _ _ (fun t ↦ (cSlide_zero (γ t)).symm)
    (fun t ↦ congrArg (fun v ↦ cSlide (t, v)) γ.target.symm)
    (fun t ↦ congrArg (fun v ↦ cSlide (t, v)) γ.source.symm)
    (fun t ↦ (cSlide_one (γ t)).symm)

private theorem cornerToY_bound (t : I) : ‖cornerToY t - 2‖ < 3 / 2 := by
  have h₁ : cornerFiberPoint ∈ ball (2 : ℂ) (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have h₀ : ‖cornerFiberPoint - 2‖ ≤ 1 + 1 / 64 := by
      rw [show cornerFiberPoint - 2 = -1 + Complex.I / 64 by unfold cornerFiberPoint; ring]
      exact (norm_add_le _ _).trans_eq (by norm_num [norm_div])
    linarith
  have h₂ : meridianTop 3 ∈ ball (2 : ℂ) (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have h := meridianCircle_norm_le 3 2 0
    rw [(meridianCircle 3).source] at h
    norm_num at h
    linarith
  have ht : cornerToY t ∈ ball (2 : ℂ) (3 / 2) :=
    (convex_ball (2 : ℂ) (3 / 2)).lineMap_mem h₁ h₂ t.property
  simpa only [mem_ball, dist_eq_norm] using ht

private abbrev cCornerFiber : CInnerFiber :=
  ⟨cornerFiberPoint, cornerFiberPoint_notMem, by
    have h := cornerToY_bound 0
    rwa [cornerToY.source] at h⟩

private abbrev cCornerYPlane := basedLoop cornerToY (meridianCircle 3)

private theorem cCornerYPlane_mem (t : I) :
    cCornerYPlane t ∉ punctures ∧ ‖cCornerYPlane t - 2‖ < 3 / 2 :=
  basedLoop_mem (S := {f | f ∉ punctures ∧ ‖f - 2‖ < 3 / 2}) _ _
    (fun t ↦ ⟨cornerToY_notMem t, cornerToY_bound t⟩)
    (fun t ↦ ⟨meridianCircle_notMem (.inr (.inr rfl)) t, by
      have h := meridianCircle_norm_le 3 2 t
      norm_num at h
      linarith⟩) t

private theorem cCornerQPlane_bound (t : I) : ‖cornerQCircle t - 2‖ < 3 / 2 := by
  have h : ‖cornerQCircle t - 2‖ ≤ 1 + 1 / 64 := by
    change ‖1 + (Complex.I / 64) *
      Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) - 2‖ ≤ _
    rw [show ∀ z : ℂ, 1 + z - 2 = -1 + z from fun z ↦ by ring]
    exact (norm_add_le _ _).trans_eq (by norm_num [norm_mul, norm_div, Complex.norm_exp])
  linarith

private def cLiftLoop (γ : Path cornerFiberPoint cornerFiberPoint)
    (hγ : ∀ t, γ t ∉ punctures ∧ ‖γ t - 2‖ < 3 / 2) : Path cCornerFiber cCornerFiber :=
  ⟨⟨fun t ↦ ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩

/-- The common normalized marking for both C puncture loops (X l.786–787). -/
abbrev cCornerMark : Section := cFiberSection cCornerFiber

/-- Follow the original corner tail and then normalize on the same C radial
line for both generators (X l.734–743, 786–787). -/
def cCommonApproach : Path oBase (cornerSlice cCornerMark) :=
  (cornerApproach.map bundleInclusion.continuous).trans (cFiberSlide cCornerFiber)

/-- The small positive q loop at the common C seam marking. -/
def cCornerQLoop : Path cCornerMark cCornerMark :=
  (cLiftLoop cornerQCircle (fun t ↦ ⟨cornerQCircle_notMem t, cCornerQPlane_bound t⟩)).map
    cFiberSection.continuous

/-- The positive y circle with its inner connector, at the common C seam marking. -/
def cCornerYLoop : Path cCornerMark cCornerMark :=
  (cLiftLoop cCornerYPlane cCornerYPlane_mem).map cFiberSection.continuous

private theorem cBasing_via_corner (γ : Path cornerFiberPoint cornerFiberPoint)
    (hγ : ∀ t, γ t ∉ punctures ∧ ‖γ t - 2‖ < 3 / 2) :
    PathGroup.conjPath cCommonApproach
      (PathGroup.map cornerSlice cCornerMark
        (pathClass ((cLiftLoop γ hγ).map cFiberSection.continuous))) =
      pathClass ((basedLoop (fibA cornerFiberTail cornerFiberTail_notMem wUL_mem)
        (fibA γ (fun t ↦ (hγ t).1) wUL_mem)).map bundleInclusion.continuous) := by
  have hpath : (cLiftLoop γ hγ).map continuous_subtypeVal = γ :=
    Path.ext (funext fun _ ↦ rfl)
  have hlift := cSlide_conj (cLiftLoop γ hγ)
  simp only [hpath] at hlift
  rw [cCommonApproach, PathGroup.conjPath_trans, hlift]
  change PathGroup.conjPath (((fibA cornerFiberTail cornerFiberTail_notMem wUL_mem).trans
      (basA cornerFiberPoint_notMem cornerBaseTail cornerBaseTail_mem)).map
        bundleInclusion.continuous) _ = _
  rw [Path.map_trans, PathGroup.conjPath_trans]
  have hs := (square_A γ (fun t ↦ (hγ t).1) cornerFiberPoint_notMem cornerFiberPoint_notMem
    cornerBaseTail cornerBaseTail_mem).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at hs
  rw [conjPath_eq_of_homotopic hs, PathGroup.conjPath_pathClass, basedLoop,
    Path.map_trans, Path.map_trans, Path.map_symm]

/-- At the common C approach the small positive loop represents q
(X l.734–743, 786–787). -/
theorem cCornerQLoop_basing :
    PathGroup.conjPath cCommonApproach
      (PathGroup.map cornerSlice cCornerMark (pathClass cCornerQLoop)) = pathClass oLoopQ :=
  (cBasing_via_corner _ _).trans (pathClass_eq (bundleQ_homotopic_cornerQ.map bundleInclusion)).symm

/-- At the same C approach the ordinary puncture loop represents y
(X l.734–743, 786–787). -/
theorem cCornerYLoop_basing :
    PathGroup.conjPath cCommonApproach
      (PathGroup.map cornerSlice cCornerMark (pathClass cCornerYLoop)) = pathClass oLoopY := by
  refine (cBasing_via_corner _ _).trans ?_
  apply pathClass_eq
  apply Path.Homotopic.map
  let α := fibA cornerFiberTail cornerFiberTail_notMem wUL_mem
  let β := fibA cornerToY cornerToY_notMem wUL_mem
  let γ := fibA (meridianCircle 3) (meridianCircle_notMem (.inr (.inr rfl))) wUL_mem
  change (basedLoop α (fibA (basedLoop cornerToY (meridianCircle 3))
    (fun t ↦ (cCornerYPlane_mem t).1) wUL_mem)).Homotopic bundleY
  rw [fibA_basedLoop _ _ cornerToY_notMem (meridianCircle_notMem (.inr (.inr rfl))) wUL_mem,
    bundleY, bundleMeridian_eq_basedLoop]
  have h := cornerNode_tail_homotopic
  change (basedLoop α (basedLoop β γ)).Homotopic
    (basedLoop (fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem) γ)
  have hnest : (basedLoop α (basedLoop β γ)).Homotopic (basedLoop (α.trans β) γ) := by
    rw [← Path.Homotopic.Quotient.eq]
    simp [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  exact hnest.trans ((h.symm.hcomp (.refl γ)).hcomp h.symm.symm₂)

private def cYFiber : CInnerFiber :=
  ⟨meridianTop 3, meridianTopY_notMem, by
    have h := cornerToY_bound 1
    rwa [cornerToY.target] at h⟩

private def cYCircle : Path cYFiber cYFiber :=
  ⟨⟨fun t ↦ ⟨meridianCircle 3 t, meridianCircle_notMem (.inr (.inr rfl)) t, by
      have h := meridianCircle_norm_le 3 2 t
      norm_num at h
      linarith⟩, (meridianCircle 3).continuous.subtype_mk _⟩,
    Subtype.ext (meridianCircle 3).source, Subtype.ext (meridianCircle 3).target⟩

private def cConnector : Path cCornerFiber cYFiber :=
  ⟨⟨fun t ↦ ⟨cornerToY t, cornerToY_notMem t, cornerToY_bound t⟩,
      cornerToY.continuous.subtype_mk _⟩,
    Subtype.ext cornerToY.source, Subtype.ext cornerToY.target⟩

private theorem cConnector_orbit_re (t : I) : (cOrbit (cConnector t)).re = 2 * t.val := by
  change (cornerToY t - 1).re = _
  rw [Complex.sub_re, cornerToY, segment_re]
  norm_num [cornerFiberPoint, meridianTop]
  ring

private abbrev middleTime : I := ⟨3 / 4, by norm_num⟩
private abbrev middleFiber := cConnector middleTime

private def towardMiddle : Path cCornerFiber middleFiber :=
  (cConnector.subpath 0 middleTime).cast cConnector.source.symm rfl

private def towardY : Path middleFiber cYFiber :=
  (cConnector.subpath middleTime 1).cast rfl cConnector.target.symm

private theorem cConnector_cut : (towardMiddle.trans towardY).Homotopic cConnector := by
  have h := (Path.Homotopic.subpath_trans_subpath cConnector 0 middleTime 1).pathCast
    cConnector.source.symm cConnector.target.symm
  rw [Path.cast_trans _ _ _ rfl, Path.subpath_zero_one] at h
  exact h

private theorem towardMiddle_orbit (t : I) : (cOrbit (towardMiddle t)).re < 2 := by
  change (cOrbit (cConnector (Set.Icc.convexComb (0 : I) middleTime t))).re < 2
  rw [cConnector_orbit_re]
  change 2 * ((1 - t.val) * 0 + t.val * (3 / 4)) < 2
  linarith [t.property.2]

private theorem towardY_orbit (t : I) : 1 < (cOrbit (towardY t)).re := by
  change 1 < (cOrbit (cConnector (Set.Icc.convexComb middleTime (1 : I) t))).re
  rw [cConnector_orbit_re]
  change 1 < 2 * ((1 - t.val) * (3 / 4) + t.val * 1)
  linarith [t.property.1]

private theorem cYCircle_orbit (t : I) : 1 < (cOrbit (cYCircle t)).re := by
  have hr := Complex.abs_re_le_norm (meridianCircle 3 t - 3)
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, meridianCircle_radius] at hr
  change 1 < (meridianCircle 3 t - 1).re
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hr ⊢
  linarith [(abs_le.mp hr).1]

private theorem orbit_in_holeBase (f : CInnerFiber) (hf : 1 < (cOrbit f).re) :
    cOrbit f ∈ holeBase :=
  mem_holeBase_of_bounds (by simpa only [cOrbit, sub_sub, one_add_one_eq_two] using
    f.property.2) hf (cOrbit_ne_two f)

private theorem middleOrbit_gt : 1 < (cOrbit middleFiber).re := by
  rw [cConnector_orbit_re]
  norm_num

private theorem yOrbit_gt : 1 < (cOrbit cYFiber).re := by
  simp only [cYFiber, cOrbit]
  norm_num [meridianTop]

private def middleOrbit : holeBase :=
  ⟨cOrbit middleFiber, orbit_in_holeBase middleFiber middleOrbit_gt⟩

private def yOrbit : holeBase :=
  ⟨cOrbit cYFiber, orbit_in_holeBase cYFiber yOrbit_gt⟩

private def liftHole {f g : CInnerFiber} {hf : 1 < (cOrbit f).re} {hg : 1 < (cOrbit g).re}
    (γ : Path f g) (h : ∀ t, 1 < (cOrbit (γ t)).re) :
    Path (⟨cOrbit f, orbit_in_holeBase f hf⟩ : holeBase) ⟨cOrbit g, orbit_in_holeBase g hg⟩ :=
  ⟨⟨fun t ↦ ⟨cOrbit (γ t), orbit_in_holeBase _ (h t)⟩,
      (continuous_subtypeVal.sub continuous_const |>.comp γ.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg cOrbit γ.source), Subtype.ext (congrArg cOrbit γ.target)⟩

private def orbitTowardY : Path middleOrbit yOrbit :=
  liftHole (hf := middleOrbit_gt) (hg := yOrbit_gt) towardY towardY_orbit
private def orbitYCircle : Path yOrbit yOrbit :=
  liftHole (hf := yOrbit_gt) (hg := yOrbit_gt) cYCircle cYCircle_orbit

private theorem degree_orbitYCircle :
    Circle.degree (orbitYCircle.map holeDirection.continuous) = 1 := by
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  rw [← Circle.degree_expLoop]
  have hd : Circle.degree ((Path.refl i).mul Circle.expLoop) = Circle.degree Circle.expLoop := by
    simp
  refine (Circle.degree_congr _ _ (fun t ↦ ?_)).trans hd
  apply Circle.ext
  rw [Path.map_coe, Function.comp_apply, holeDirection_coe]
  change PantsShear.phase (meridianCircle 3 t - 1 - 2) =
    ((i * Circle.expLoop t : Circle) : ℂ)
  rw [← PantsShear.phase_pos_mul (by norm_num : (0 : ℝ) < 1 / 8) (i * Circle.expLoop t),
    Circle.coe_mul]
  apply congrArg PantsShear.phase
  change meridianCircle 3 t - 1 - 2 = ↑(1 / 8 : ℝ) * (Complex.I * (Circle.expLoop t : ℂ))
  rw [Circle.expLoop_apply, Circle.coe_exp]
  simp only [meridianCircle, Path.coe_mk_mk, Complex.ofReal_ofNat, Complex.ofReal_div,
    Complex.ofReal_one]
  ring

private abbrev middlePhase : Circle := ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩

private theorem cFiberSection_hole (f : CInnerFiber) (hf : 1 < (cOrbit f).re) :
    cFiberSection f = holeInclusion (⟨cOrbit f, orbit_in_holeBase f hf⟩, middlePhase) := by
  let q := holeInclusion (⟨cOrbit f, orbit_in_holeBase f hf⟩, middlePhase)
  have hα : (cFiberSection f).val.1 = q.val.1 := by
    rw [holeInclusion_transverse]
    change (Real.sqrt ‖cOrbit f‖ : ℂ) * Complex.I =
      (Real.sqrt ‖cOrbit f‖ : ℂ) / (-Complex.I)
    field_simp [Complex.I_ne_zero, Complex.I_sq]
    simp [Complex.I_sq]
  have hz : sectionOrbit (cFiberSection f).val = sectionOrbit q.val :=
    (cSection_orbit_raw f).trans
      (holeInclusion_orbit (⟨cOrbit f, orbit_in_holeBase f hf⟩, middlePhase)).symm
  apply Subtype.ext
  apply Prod.ext hα
  apply Circle.ext
  change (cFiberSection f).val.1 ^ 2 * ((cFiberSection f).val.2 : ℂ) =
    q.val.1 ^ 2 * (q.val.2 : ℂ) at hz
  rw [← hα] at hz
  exact mul_left_cancel₀ (pow_ne_zero _ (cTransverse_nonzero f)) hz

private theorem intoCone (f : CInnerFiber) (hf : (cOrbit f).re < 2) :
    cFiberSection f ∈ coneSide := by
  exact mem_coneSide_of_bounds (by simpa only [cFiberSection_orbit, sub_sub,
    one_add_one_eq_two] using f.property.2) (by simpa only [cFiberSection_orbit, cOrbit] using hf)

private def cCornerCone : coneSide :=
  ⟨cCornerMark, intoCone cCornerFiber (by norm_num [cOrbit, cCornerFiber, cornerFiberPoint])⟩

private theorem middleOrbit_left : middleOrbit.val.re < 2 := by
  change (cOrbit (cConnector middleTime)).re < 2
  rw [cConnector_orbit_re]
  norm_num

/-- A common point in the overlap of the cone and ordinary charts. -/
abbrev midSection := holeInclusion (middleOrbit, middlePhase)
private abbrev midCone : coneSide := ⟨midSection,
  holeInclusion_mem_coneSide middleOrbit middleOrbit_left middlePhase⟩

private def coneTowardMiddle : Path cCornerCone midCone :=
  ⟨⟨fun t ↦ ⟨cFiberSection (towardMiddle t), intoCone _ (towardMiddle_orbit t)⟩,
      (cFiberSection.continuous.comp towardMiddle.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg cFiberSection towardMiddle.source),
    Subtype.ext ((congrArg cFiberSection towardMiddle.target).trans
      (cFiberSection_hole middleFiber middleOrbit_gt))⟩

private theorem cornerQ_orbit_re (t : I) : (cOrbit ⟨cornerQCircle t, cornerQCircle_notMem t,
    cCornerQPlane_bound t⟩).re < 2 := by
  have h := Complex.abs_re_le_norm (cornerQCircle t - 1)
  have hb : ‖cornerQCircle t - 1‖ = 1 / 64 := by
    change ‖1 + (Complex.I / 64) * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) - 1‖ = _
    rw [add_sub_cancel_left]
    norm_num [norm_mul, norm_div, Complex.norm_exp]
  rw [hb] at h
  exact (abs_le.mp h).2.trans_lt (by norm_num)

private def coneQLoop : Path cCornerCone cCornerCone :=
  ⟨⟨fun t ↦ ⟨cCornerQLoop t, intoCone _ (cornerQ_orbit_re t)⟩,
      cCornerQLoop.continuous.subtype_mk _⟩,
    Subtype.ext cCornerQLoop.source, Subtype.ext cCornerQLoop.target⟩

private theorem degree_coneQ : Circle.degree (coneQLoop.map conePhase.continuous) = 1 := by
  have hd : Circle.degree ((Path.refl middlePhase).mul Circle.expLoop) = 1 := by simp
  refine (Circle.degree_congr _ _ (fun t ↦ ?_)).trans hd
  apply Circle.ext
  change -PantsShear.phase (cornerQCircle t - 1) = ((middlePhase * Circle.expLoop t : Circle) : ℂ)
  rw [Circle.coe_mul]
  change -PantsShear.phase (cornerQCircle t - 1) = -Complex.I * (Circle.expLoop t : ℂ)
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hh := PantsShear.phase_pos_mul (by norm_num : (0 : ℝ) < 1 / 64) (i * Circle.expLoop t)
  rw [Circle.coe_mul] at hh
  change PantsShear.phase (↑(1 / 64 : ℝ) * (Complex.I * (Circle.expLoop t : ℂ))) = _ at hh
  change PantsShear.phase (↑(1 / 64 : ℝ) * (Complex.I * (Circle.expLoop t : ℂ))) =
    Complex.I * (Circle.expLoop t : ℂ) at hh
  rw [neg_mul, ← hh]
  congr 2
  rw [Circle.expLoop_apply, Circle.coe_exp]
  simp only [cornerQCircle, Path.coe_mk_mk, add_sub_cancel_left,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

/-- The marked connector to the common point of the cone and ordinary charts. -/
def sectionTowardMiddle : Path cCornerMark midSection :=
  coneTowardMiddle.map continuous_subtypeVal

private abbrev midConeLoop :=
  coneTowardMiddle.symm.trans (coneQLoop.trans coneTowardMiddle)

private abbrev midHoleLoop := basedLoop orbitTowardY orbitYCircle

private def midSectionY : Path midSection midSection :=
  midHoleLoop.map (holeInclusion.continuous.comp (continuous_id.prodMk continuous_const))

private theorem sectionTowardMiddle_eq :
    sectionTowardMiddle = (towardMiddle.map cFiberSection.continuous).cast rfl
      (cFiberSection_hole middleFiber middleOrbit_gt).symm :=
  Path.ext (funext fun _ ↦ rfl)

private theorem midSectionY_eq :
    midSectionY.cast (cFiberSection_hole middleFiber middleOrbit_gt)
      (cFiberSection_hole middleFiber middleOrbit_gt) =
        (basedLoop towardY cYCircle).map cFiberSection.continuous := by
  apply Path.ext
  funext t
  change holeInclusion (midHoleLoop t, middlePhase) =
    cFiberSection (basedLoop towardY cYCircle t)
  simp only [midHoleLoop, basedLoop, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact (cFiberSection_hole _ (towardY_orbit _)).symm
  · exact (cFiberSection_hole _ (cYCircle_orbit _)).symm
  · exact (cFiberSection_hole _ (towardY_orbit _)).symm

private theorem basedLoop_cast_end {X : Type*} [TopologicalSpace X] {a b b' : X}
    (e : b = b') (η : Path a b) (γ : Path b' b') :
    basedLoop (η.cast rfl e.symm) γ = basedLoop η (γ.cast e e) := by
  subst b'
  rfl

private theorem cornerY_lift :
    cLiftLoop cCornerYPlane cCornerYPlane_mem = basedLoop cConnector cYCircle := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change cCornerYPlane t = (basedLoop cConnector cYCircle t).val
  simp only [cCornerYPlane, basedLoop, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

private theorem midSectionY_basing :
    PathGroup.conjPath sectionTowardMiddle (pathClass midSectionY) =
      pathClass cCornerYLoop := by
  refine (PathGroup.conjPath_pathClass sectionTowardMiddle midSectionY).trans ?_
  rw [sectionTowardMiddle_eq]
  let e : cFiberSection middleFiber = midSection := cFiberSection_hole middleFiber middleOrbit_gt
  change pathClass (basedLoop ((towardMiddle.map cFiberSection.continuous).cast rfl e.symm)
    midSectionY) = _
  refine (congrArg pathClass (basedLoop_cast_end e (towardMiddle.map cFiberSection.continuous)
    midSectionY)).trans ?_
  rw [midSectionY_eq]
  have h := basedLoop_nested_exterior towardMiddle towardY cYCircle
  rw [← path_map_basedLoop towardMiddle _ cFiberSection]
  apply pathClass_eq
  refine (h.trans ?_).map cFiberSection
  rw [cornerY_lift]
  exact (cConnector_cut.hcomp (.refl cYCircle)).hcomp cConnector_cut.symm₂

/-- Both ordinary and exceptional generators use the original common corner
approach. Their normalized representatives generate the entire C section
(X l.786–787). -/
theorem cCornerSection_generate :
    Subgroup.closure {pathClass cCornerQLoop, pathClass cCornerYLoop} = ⊤ := by
  have hq : Circle.degree (midConeLoop.map conePhase.continuous) = 1 := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Circle.degree_symm_trans_trans]
    exact degree_coneQ
  have hy : Circle.degree (midHoleLoop.map holeDirection.continuous) = 1 :=
    (degree_basedLoop_map orbitTowardY orbitYCircle holeDirection).trans degree_orbitYCircle
  have h := cableSection_generate_at middleOrbit middleOrbit_left middlePhase midConeLoop
    midHoleLoop hq hy
  let e := (PathGroup.conjPath sectionTowardMiddle)
  have hq' :
      e (pathClass (midConeLoop.map
        (ContinuousMap.subtypeVal (coneSide : Set Section)).continuous)) =
          pathClass cCornerQLoop := by
    let q : Path midSection midSection := midConeLoop.map continuous_subtypeVal
    have hmap : q = sectionTowardMiddle.symm.trans (cCornerQLoop.trans sectionTowardMiddle) := by
      dsimp only [q, midConeLoop, sectionTowardMiddle]
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      rfl
    have hclass : pathClass q = e.symm (pathClass cCornerQLoop) := by
      rw [hmap]
      exact (pathClass_eq (Path.Homotopic.trans_assoc _ _ _).symm).trans
        (PathGroup.conjPath_symm_pathClass sectionTowardMiddle cCornerQLoop).symm
    exact (congrArg e hclass).trans (e.apply_symm_apply _)
  let loopQ : Path midSection midSection := midConeLoop.map continuous_subtypeVal
  change Subgroup.closure {pathClass loopQ, pathClass midSectionY} = ⊤ at h
  have he := congrArg (Subgroup.map e.toMonoidHom) h
  rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
    Set.image_insert_eq, Set.image_singleton] at he
  change Subgroup.closure {e (pathClass loopQ), e (pathClass midSectionY)} = ⊤ at he
  have hQ : e (pathClass loopQ) = pathClass cCornerQLoop := hq'
  have hY : e (pathClass midSectionY) = pathClass cCornerYLoop := midSectionY_basing
  rw [hQ, hY] at he
  exact he

/-- At the common corner approach the actual C slice has precisely the subgroup
generated by the globally based q and y meridians (X l.786–787). -/
theorem cCommonApproach_range :
    ((PathGroup.conjPath cCommonApproach).toMonoidHom.comp
      (PathGroup.map cornerSlice cCornerMark)).range =
      Pi1.seamJ (pathClass oLoopQ) (pathClass oLoopY) := by
  let m := (PathGroup.conjPath cCommonApproach).toMonoidHom.comp
    (PathGroup.map cornerSlice cCornerMark)
  have h := congrArg (Subgroup.map m) cCornerSection_generate
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map] at h
  simpa only [Set.image_insert_eq, Set.image_singleton, m, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, cCornerQLoop_basing, cCornerYLoop_basing, Pi1.seamJ] using h.symm

private def midRegular := inverseRegularTurn middleOrbit middlePhase

private def midConeRegular : Path midCone midCone :=
  ⟨⟨fun t ↦ ⟨midRegular t, mem_coneSide_of_bounds (midRegular t).property.1 (by
        change (sectionOrbit (holeInclusion (middleOrbit, _)).val).re < 2
        rw [holeInclusion_orbit]
        exact middleOrbit_left)⟩, midRegular.continuous.subtype_mk _⟩,
    Subtype.ext midRegular.source, Subtype.ext midRegular.target⟩

private theorem midRegular_basing :
    PathGroup.conjPath sectionTowardMiddle (pathClass midRegular) =
      pathClass cCornerQLoop ^ 2 := by
  have hq : Circle.degree (midConeLoop.map conePhase.continuous) = 1 := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Circle.degree_symm_trans_trans]
    exact degree_coneQ
  have hr : Circle.degree (midConeRegular.map conePhase.continuous) = 2 :=
    degree_inverseRegularTurn middleOrbit middleOrbit_left middlePhase midConeRegular (fun _ ↦ rfl)
  have h : pathClass midConeRegular = pathClass (midConeLoop.trans midConeLoop) := by
    apply coneSide_class_eq_of_degree
    rw [hr, Path.map_trans, Circle.degree_trans, hq]
    norm_num
  let f : C(coneSide, Section) := ContinuousMap.subtypeVal _
  let m := (PathGroup.conjPath sectionTowardMiddle).toMonoidHom.comp (PathGroup.map f midCone)
  have he := congrArg m h
  change PathGroup.conjPath sectionTowardMiddle (PathGroup.map f midCone
    (pathClass midConeRegular)) = PathGroup.conjPath sectionTowardMiddle
      (PathGroup.map f midCone (pathClass (midConeLoop.trans midConeLoop))) at he
  rw [PathGroup.map_pathClass, PathGroup.map_pathClass, Path.map_trans] at he
  have hloop : midConeLoop.map f.continuous =
    sectionTowardMiddle.symm.trans (cCornerQLoop.trans sectionTowardMiddle) := by
    dsimp only [midConeLoop, sectionTowardMiddle]
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  have hclass : pathClass (midConeLoop.map f.continuous) =
      (PathGroup.conjPath sectionTowardMiddle).symm (pathClass cCornerQLoop) := by
    rw [hloop]
    exact (pathClass_eq (Path.Homotopic.trans_assoc _ _ _).symm).trans
      (PathGroup.conjPath_symm_pathClass sectionTowardMiddle cCornerQLoop).symm
  change PathGroup.conjPath sectionTowardMiddle (pathClass midRegular) = _
  rw [pathClass_trans, hclass] at he
  let e := PathGroup.conjPath sectionTowardMiddle
  have hrhs : e (e.symm (pathClass cCornerQLoop) * e.symm (pathClass cCornerQLoop)) =
      pathClass cCornerQLoop ^ 2 := by
    rw [map_mul, MulEquiv.apply_symm_apply, pow_two]
  exact he.trans hrhs

/-- The shared C marking also lies in the ordinary-end chart. -/
theorem midSection_in_holeSide : midSection ∈ holeSide :=
  holeInclusion_mem_holeSide middleOrbit middlePhase

/-- Positive turns in both ordinary coordinates give y times the inverse
regular fiber at the original common C approach (X l.790–792). -/
theorem cOrdinarySlope (γ : Path midSection midSection) (hγ : ∀ t, γ t ∈ holeSide)
    (h₁ : Circle.degree ((ordinaryLiftLoop midSection_in_holeSide γ hγ).map
      ordinaryDirection.continuous) = 1)
    (h₂ : Circle.degree ((ordinaryLiftLoop midSection_in_holeSide γ hγ).map
      ordinaryPhase.continuous) = 1) :
    PathGroup.conjPath sectionTowardMiddle (pathClass γ) =
      pathClass cCornerYLoop * pathClass cCornerQLoop ^ 2 := by
  have hy : Circle.degree (midHoleLoop.map holeDirection.continuous) = 1 :=
    (degree_basedLoop_map orbitTowardY orbitYCircle holeDirection).trans degree_orbitYCircle
  have h := holeSide_signed_slope middleOrbit middlePhase midHoleLoop hy
    (ordinaryLiftLoop midSection_in_holeSide γ hγ) h₁ h₂
  change pathClass γ = pathClass midSectionY * pathClass midRegular at h
  let e := PathGroup.conjPath sectionTowardMiddle
  calc e (pathClass γ) = e (pathClass midSectionY) * e (pathClass midRegular) :=
          (congrArg e h).trans (map_mul e _ _)
       _ = _ := congrArg₂ (· * ·) midSectionY_basing midRegular_basing

end

end ExoticS4.KnotBar.CableBar
