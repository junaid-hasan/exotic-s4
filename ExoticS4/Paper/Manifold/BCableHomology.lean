module

public import ExoticS4.Paper.Manifold.AEndExteriorMarking
public import ExoticS4.Paper.Manifold.SeamSixSections

/-!
# The marking at the center of the B cable

The half-twisted tail of the center of the rotating disk differs from the
original tail by the positive meridian of `p`. This identifies the marked
once-around B loop on the exceptional core (X l.514–543, 590, 594).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace ExoticS4.KnotBar

private theorem zero_notMem_punctures : (0 : ℂ) ∉ punctures := by norm_num [punctures]

private theorem halfTwist_zero (s : ℝ) : halfTwist s 0 = 0 := by simp [halfTwist, twist]

private def bCableTail : Path fiberBase 0 := Path.segment fiberBase 0

private def bCableAcrossP : Path (0 : ℂ) (meridianTop (-1)) := Path.segment 0 _

private def bCableAcrossQ : Path (0 : ℂ) (meridianBottom 1) := Path.segment 0 _

private theorem bCableTail_slit (t : I) : bCableTail t ∈ fiberDoubleSlit (-1) 1 := by
  right
  rw [bCableTail, segment_re]
  norm_num [fiberBase]

private theorem bCableAcrossP_slit (t : I) : bCableAcrossP t ∈ fiberDoubleSlit (-1) 1 := by
  by_cases ht : (t : ℝ) = 0
  · have h : t = 0 := Subtype.ext ht
    rw [h, Path.source]
    exact .inr (by norm_num)
  · left
    rw [bCableAcrossP, segment_im]
    have hpos := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    simp [meridianTop, hpos.ne']

private theorem bCableAcrossQ_slit (t : I) : bCableAcrossQ t ∈ fiberDoubleSlit (-1) 1 := by
  by_cases ht : (t : ℝ) = 0
  · have h : t = 0 := Subtype.ext ht
    rw [h, Path.source]
    exact .inr (by norm_num)
  · left
    rw [bCableAcrossQ, segment_im]
    have hpos := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    simp [meridianBottom, hpos.ne']

private theorem halfTwist_bCableAcrossP (t : I) : halfTwist 1 (bCableAcrossP t) = bCableAcrossQ t := by
  have ht : bCableAcrossP t ∈ closedBall (0 : ℂ) (3 / 2) := by
    have hP : meridianTop (-1) ∈ closedBall (0 : ℂ) (3 / 2) := by
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        ← Complex.normSq_eq_norm_sq]
      norm_num [meridianTop, Complex.normSq_apply]
    exact (convex_closedBall (0 : ℂ) (3 / 2)).lineMap_mem (by norm_num [mem_closedBall]) hP t.property
  have hsq : Complex.normSq (bCableAcrossP t - 0) ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [mem_closedBall, dist_zero_right] at ht
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr ht
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt hsq, one_mul, Complex.exp_pi_mul_I]
  simp only [sub_zero, zero_add, mul_neg, mul_one]
  apply Complex.ext
  · rw [Complex.neg_re, bCableAcrossP, bCableAcrossQ, segment_re, segment_re]
    norm_num [meridianTop, meridianBottom]
  · rw [Complex.neg_im, bCableAcrossP, bCableAcrossQ, segment_im, segment_im]
    norm_num [meridianTop, meridianBottom]

private def bCableTwistedTail : Path fiberBase 0 :=
  mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_zero 1) bCableTail

private def fiberAtMark {a b : ℂ} (γ : Path a b) (h : ∀ t, γ t ∉ punctures) := fibA γ h wUL_mem

private def cableTail := fiberAtMark bCableTail (fun t ↦
  fiberDoubleSlit_neg_one_one_notMem _ (bCableTail_slit t))

private def cableTwistedTail := fiberAtMark bCableTwistedTail (fun t ↦
  halfTwist_notMem (.inl rfl) (fiberDoubleSlit_neg_one_one_notMem _ (bCableTail_slit t)))

private def cableAcrossQ := fiberAtMark bCableAcrossQ (fun t ↦
  fiberDoubleSlit_neg_one_one_notMem _ (bCableAcrossQ_slit t))

private theorem twistedCableTail_across : (cableTwistedTail.trans cableAcrossQ).Homotopic
    (fiberAtMark halfTwistedTailP halfTwistedTailP_notMem) := by
  let U := fiberDoubleSlit (-1) 1
  let j : ℂ → BundleSpace := fun f ↦ ptA (halfTwist 1 f, wUL)
  have hc : ContinuousOn j U := continuousOn_ptA.comp
    ((continuous_halfTwist 1).prodMk continuous_const).continuousOn (fun z hz ↦
      ⟨halfTwist_notMem (.inl rfl) (fiberDoubleSlit_neg_one_one_notMem _ hz), wUL_mem⟩)
  have hu : ∀ s, (bCableTail.trans bCableAcrossP) s ∈ U :=
    path_trans_mem _ _ bCableTail_slit bCableAcrossP_slit
  have hv : ∀ s, meridianTail (-1) s ∈ U := fun s ↦ .inl (meridianTail_im_pos (-1) s).ne'
  obtain ⟨H⟩ := pathOn_homotopic_of_starConvex
    (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num)) hc _ _ hu hv
  have hs : ptA (fiberBase, wUL) = j fiberBase := by simp [j, halfTwist_fiberBase]
  have ht : ptA (meridianBottom 1, wUL) = j (meridianTop (-1)) := by simp [j, halfTwist_meridianTopP]
  refine ⟨(H.pathCast hs ht).cast ?_ ?_⟩
  · apply Path.ext
    funext t
    exact trans_pointwise j id (α := bCableTail) (β := bCableAcrossP)
      (α' := cableTwistedTail) (β' := cableAcrossQ) (fun _ ↦ rfl)
      (fun s ↦ congrArg (fun f ↦ ptA (f, wUL)) (halfTwist_bCableAcrossP s)) t
  · rfl

private def cablePt := fiberAtMark (meridianTail (-1)) (meridianTail_notMem (-1))
private def cablePLeft := fiberAtMark (meridianLeft (-1)) (meridianLeft_notMem (.inl rfl))
private def cablePRight := fiberAtMark (meridianRight (-1)) (meridianRight_notMem (.inl rfl))
private def cableBridge := fiberAtMark bottomBridgePQ bottomBridgePQ_notMem

private theorem cableBridge_cancel : (cableBridge.trans (cableAcrossQ.symm.trans cableTail.symm)).Homotopic
    (cablePRight.trans cablePt.symm) := by
  unfold cableBridge cableAcrossQ cableTail cablePRight cablePt fiberAtMark
  erw [← fibA_symm, ← fibA_symm, ← fibA_symm, ← fibA_trans, ← fibA_trans, ← fibA_trans]
  refine fibA_homotopic_in (starConvex_fiberDoubleSlit (a := -1) (b := 1) (by norm_num))
    fiberDoubleSlit_neg_one_one_notMem _ _ _ _ ?_ ?_ wUL_mem
  · exact path_trans_mem _ _ (fun s ↦ .inl (bottomBridgePQ_im_neg s).ne)
      (path_trans_mem _ _ (fun s ↦ bCableAcrossQ_slit (unitInterval.symm s))
        (fun s ↦ bCableTail_slit (unitInterval.symm s)))
  · exact path_trans_mem _ _ meridianRightP_mem_doubleSlit
      (fun s ↦ .inl (meridianTail_im_pos (-1) (unitInterval.symm s)).ne')

/-- At the exceptional center, the half-twisted basing tail followed by the
return along the original tail gives the positive meridian of `p`. -/
private theorem bCableTwistedTail_return : (cableTwistedTail.trans cableTail.symm).Homotopic bundleP := by
  let β := cableAcrossQ.symm.trans cableTail.symm
  have h₁ : (cableTwistedTail.trans cableTail.symm).Homotopic
      ((cableTwistedTail.trans cableAcrossQ).trans β) := by
    rw [← Path.Homotopic.Quotient.eq]
    simp [β, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk cableAcrossQ)]
  have h₂ : (cableTwistedTail.trans cableAcrossQ).Homotopic ((cablePt.trans cablePLeft).trans cableBridge) :=
    twistedCableTail_across.trans halfTwistedTailP_homotopic_bridge
  have h₃ : (((cablePt.trans cablePLeft).trans cableBridge).trans β).Homotopic
      ((cablePt.trans cablePLeft).trans (cablePRight.trans cablePt.symm)) :=
    (Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp cableBridge_cancel)
  have h₄ : ((cablePt.trans cablePLeft).trans (cablePRight.trans cablePt.symm)).Homotopic bundleP := by
    change Path.Homotopic _ (bundleMeridian (-1) (.inl rfl))
    rw [bundleMeridian_eq_semicircles (-1) (.inl rfl)]
    change ((cablePt.trans cablePLeft).trans (cablePRight.trans cablePt.symm)).Homotopic
      ((cablePt.trans (cablePLeft.trans cablePRight)).trans cablePt.symm)
    exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
      ((Path.Homotopic.trans_assoc _ _ _).hcomp (Path.Homotopic.refl _))
  exact h₁.trans ((h₂.hcomp (Path.Homotopic.refl β)).trans (h₃.trans h₄))

private def bCableCenterAtWUL : Path (ptA (0, wUL)) (ptA (0, wUL)) :=
  loopBAt zero_notMem_punctures (halfTwist_zero 1)

/-- Going once counterclockwise around B at the exceptional center gives
`b` followed by the positive meridian of `p` (X l.514–543, 594). -/
private theorem bCableCenter_bundle : (basedLoop cableTail bCableCenterAtWUL).Homotopic
    (loopB.trans bundleP) := by
  have h := loopBAt_conj bCableTail (fun t ↦ fiberDoubleSlit_neg_one_one_notMem _ (bCableTail_slit t))
    fiberBase_notMem zero_notMem_punctures (halfTwist_fiberBase 1) (halfTwist_zero 1)
  exact ((h.hcomp (Path.Homotopic.refl cableTail.symm)).trans
    (Path.Homotopic.trans_assoc _ _ _)).trans ((Path.Homotopic.refl _).hcomp bCableTwistedTail_return)

private theorem pw_zero (w : ℂ) : pw (-1) w 0 = 0 := by
  simp [pw, halfTwist_zero, fullTwist_eq_self_of_norm (f := 0) 1 (by norm_num)]

private def zeroSection (w : ℂ) : BundleSpace := by
  classical
  exact if w ∈ baseA then ptA (0,w) else ptB (0,w)

private theorem zeroSection_A {w : ℂ} (h : w ∈ baseA) : zeroSection w = ptA (0,w) := by
  simp [zeroSection, h]

private theorem zeroSection_B {w : ℂ} (h : w ∈ baseB) : zeroSection w = ptB (0,w) := by
  by_cases ha : w ∈ baseA
  · exact (zeroSection_A ha).trans (ptA_eq_ptB_of_fixed zero_notMem_punctures
      (mem_baseA_and_baseB.mp ⟨ha,h⟩) (pw_zero w))
  · simp [zeroSection, ha]

private def bCenterSection : C(BundleBasePants, BundleSpace) := by
  have h : ContinuousOn zeroSection {w | w ≠ 0 ∧ w ≠ 1} := by
    rw [← baseA_union_baseB, continuousOn_union_iff_of_isOpen isOpen_baseA isOpen_baseB]
    have hc : Continuous (fun w : ℂ ↦ ((0 : ℂ),w)) := continuous_const.prodMk continuous_id
    exact ⟨(continuousOn_ptA.comp (hc.continuousOn (s := baseA))
        (fun w hw ↦ ⟨zero_notMem_punctures,hw⟩)).congr (fun _ hw ↦ zeroSection_A hw),
      (continuousOn_ptB.comp (hc.continuousOn (s := baseB))
        (fun w hw ↦ ⟨zero_notMem_punctures,hw⟩)).congr (fun _ hw ↦ zeroSection_B hw)⟩
  exact ⟨fun w ↦ zeroSection w, h.comp_continuous continuous_subtypeVal Subtype.property⟩

private theorem bCenterSection_mark : bCenterSection projectedBasepoint = ptA (0,wUL) := by
  change zeroSection projectedBasepoint.val = _
  rw [projectedBasepoint_val, zeroSection_A wUL_mem]

private theorem bCenterSection_loopB :
    (projectedLoopB.map bCenterSection.continuous).cast bCenterSection_mark.symm bCenterSection_mark.symm =
      bCableCenterAtWUL := by
  apply Path.ext
  funext t
  change (zeroSection ∘ BundleSpace.proj) (loopB t) = id (bCableCenterAtWUL t)
  unfold loopB bCableCenterAtWUL loopBAt
  have hA {w : ℂ} (hw : w ∈ baseA) : zeroSection (ptA (fiberBase,w)).proj = ptA (0,w) := by
    rw [ptA_of_mem ⟨fiberBase_notMem,hw⟩]
    exact zeroSection_A hw
  have hB {w : ℂ} (hw : w ∈ baseB) : zeroSection (ptB (fiberBase,w)).proj = ptB (0,w) := by
    rw [ptB_of_mem ⟨fiberBase_notMem,hw⟩]
    exact zeroSection_B hw
  refine trans_pointwise (zeroSection ∘ BundleSpace.proj) id (fun s ↦ ?_) (fun s ↦ ?_) t
  · refine trans_pointwise (zeroSection ∘ BundleSpace.proj) id (fun u ↦ ?_) (fun u ↦ ?_) s
    · exact hB (segB₁_mem u)
    · exact hA (segB₂_mem u)
  · exact hA (segB₃_mem s)

private theorem bCenterSection_chart (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0) :
    seamSixChart.symm ((0 : ℂ),w.val) = bundleInclusion (bCenterSection w) := by
  change bundleInclusion (seamSixBundleChart.symm ((0 : ℂ),w.val)) = _
  apply congrArg bundleInclusion
  have h : w.val ∈ baseA ∪ baseB := baseA_union_baseB.symm ▸ w.property
  have hregion : ((0 : ℂ),w.val) ∈ seamSixRegion := ⟨by norm_num,hw⟩
  rcases h with ha | hb
  · let x : blockA := ⟨(0,w.val),zero_notMem_punctures,ha⟩
    have hx : x ∈ seamSixBlockAChart.source := (seamSixBlockAChart_source x).mpr hregion
    have hval : seamSixBlockAChart x = (0,w.val) := by simp [seamSixBlockAChart_apply,x]
    have ht : (0,w.val) ∈ seamSixBlockAChart.target := hval ▸ seamSixBlockAChart.map_source hx
    have he := OpenGlue.partialHomeomorph_symm_left seamSixBlockAChart seamSixBlockBChart
      seamSix_agree seamSix_inj ht
    change seamSixBundleChart.symm ((0 : ℂ),w.val) = zeroSection w.val
    refine he.trans ?_
    rw [zeroSection_A ha, ptA_of_mem ⟨zero_notMem_punctures,ha⟩]
    have hinv : seamSixBlockAChart.symm (0,w.val) = x := hval ▸ seamSixBlockAChart.left_inv hx
    exact congrArg (OpenGlue.inl bundleGlue) hinv
  · let x : blockB := ⟨(0,w.val),zero_notMem_punctures,hb⟩
    have hx : x ∈ seamSixBlockBChart.source := (seamSixBlockBChart_source x).mpr hregion
    have hval : seamSixBlockBChart x = (0,w.val) := by simp [seamSixBlockBChart_apply,x]
    have ht : (0,w.val) ∈ seamSixBlockBChart.target := hval ▸ seamSixBlockBChart.map_source hx
    have he := OpenGlue.partialHomeomorph_symm_right seamSixBlockAChart seamSixBlockBChart
      seamSix_agree seamSix_inj ht
    change seamSixBundleChart.symm ((0 : ℂ),w.val) = zeroSection w.val
    refine he.trans ?_
    rw [zeroSection_B hb, ptB_of_mem ⟨zero_notMem_punctures,hb⟩]
    have hinv : seamSixBlockBChart.symm (0,w.val) = x := hval ▸ seamSixBlockBChart.left_inv hx
    exact congrArg (OpenGlue.inr bundleGlue) hinv

/-- The core neighborhood contracts the normal disc by scalar multiplication. -/
private def bCableRadialPoint (q : seamSixCoreBlock) (s : I) : seamSixCoreBlock := by
  let α := 1 - (s : ℝ)
  have h0 : 0 ≤ α := sub_nonneg.mpr s.property.2
  have h1 : α ≤ 1 := sub_le_self _ s.property.1
  refine ⟨((α : ℂ) * q.val.1, q.val.2), q.property.1, ?_⟩
  change ‖(α : ℂ) * q.val.1‖ ^ 2 < (1 / 4 : ℝ) * ‖q.val.2‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact (pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) h1) 2).trans_lt q.property.2

private def bCableRadialTail (q : seamSixCoreBlock) : Path q (seamSixCorePoint q.val.2 q.property.1) where
  toFun := bCableRadialPoint q
  continuous_toFun := by
    change Continuous (fun s : I ↦ (⟨((↑(1 - (s : ℝ)) : ℂ) * q.val.1, q.val.2), _⟩ : seamSixCoreBlock))
    exact (by fun_prop : Continuous (fun s : I ↦ ((↑(1 - (s : ℝ)) : ℂ) * q.val.1, q.val.2))).subtype_mk _
  source' := Subtype.ext (by change ((↑(1 - (0 : ℝ)) : ℂ) * q.val.1, q.val.2) = q.val; simp)
  target' := Subtype.ext (by change ((↑(1 - (1 : ℝ)) : ℂ) * q.val.1, q.val.2) = (0,q.val.2); simp)

private theorem bCableRadialSlope (a b : ℤ) (q : seamSixCoreBlock) :
    ((seamSixSlopeLoop a b q).trans (bCableRadialTail q)).Homotopic
      ((bCableRadialTail q).trans (seamSixSlopeLoop a b (seamSixCorePoint q.val.2 q.property.1))) := by
  let H : C(I × I, seamSixCoreBlock) := by
    refine ⟨fun st ↦ seamSixSlopePoint a b (Circle.expLoop st.2) (bCableRadialPoint q st.1), ?_⟩
    change Continuous (fun st : I × I ↦ (⟨(((Circle.expLoop st.2 : ℂ) ^ a) *
      ((↑(1 - (st.1 : ℝ)) : ℂ) * q.val.1), ((Circle.expLoop st.2 : ℂ) ^ b) * q.val.2), _⟩ : seamSixCoreBlock))
    have h (n : ℤ) : Continuous (fun st : I × I ↦ (Circle.expLoop st.2 ^ n : Circle)) :=
      (continuous_zpow n).comp (Circle.expLoop.continuous.comp continuous_snd)
    have h' (n : ℤ) : Continuous (fun st : I × I ↦ ((Circle.expLoop st.2 : ℂ) ^ n)) := by
      have hc : Continuous (fun st : I × I ↦ ((Circle.expLoop st.2 ^ n : Circle) : ℂ)) :=
        continuous_subtypeVal.comp (h n)
      simpa only [Circle.coe_zpow] using hc
    exact (Continuous.prodMk ((h' a).mul (by fun_prop)) ((h' b).mul continuous_const)).subtype_mk _
  refine (homotopic_of_square H (bCableRadialTail q)
    (seamSixSlopeLoop a b (seamSixCorePoint q.val.2 q.property.1))
    (seamSixSlopeLoop a b q) (bCableRadialTail q) ?_ ?_ ?_ ?_).symm
  · intro t
    change bCableRadialTail q t = seamSixSlopePoint a b (Circle.expLoop 0) (bCableRadialTail q t)
    rw [Circle.expLoop.source]
    exact Subtype.ext (by simp [seamSixSlopePoint,seamSixSlope])
  · intro t
    change seamSixSlopePoint a b (Circle.expLoop t) (seamSixCorePoint q.val.2 q.property.1) =
      seamSixSlopePoint a b (Circle.expLoop t) (bCableRadialTail q 1)
    rw [Path.target]
  · intro t
    change seamSixSlopePoint a b (Circle.expLoop t) q =
      seamSixSlopePoint a b (Circle.expLoop t) (bCableRadialTail q 0)
    rw [Path.source]
  · intro t
    change bCableRadialTail q t = seamSixSlopePoint a b (Circle.expLoop 1) (bCableRadialTail q t)
    rw [Circle.expLoop.target]
    exact Subtype.ext (by simp [seamSixSlopePoint,seamSixSlope])

private def bCenterInCore : C(BundleBasePants, OSpace) := bundleInclusion.comp bCenterSection

private def bCenterTail : Path oBase (bCenterInCore projectedBasepoint) :=
  (cableTail.map bundleInclusion.continuous).cast rfl (congrArg bundleInclusion bCenterSection_mark)

private theorem bCenterMarked_class :
    oLoopClass (basedLoop bCenterTail (projectedLoopB.map bCenterInCore.continuous)) =
      oLoopClass oLoopB + oLoopClass oLoopP := by
  have he : basedLoop bCenterTail (projectedLoopB.map bCenterInCore.continuous) =
      (basedLoop cableTail bCableCenterAtWUL).map bundleInclusion.continuous := by
    apply Path.ext
    funext t
    let γ := projectedLoopB.map bCenterInCore.continuous
    refine trans_pointwise (id : OSpace → OSpace) bundleInclusion
      (α := bCenterTail.trans γ) (β := bCenterTail.symm)
      (α' := cableTail.trans bCableCenterAtWUL) (β' := cableTail.symm)
      (fun s ↦ ?_) (fun _ ↦ rfl) t
    exact trans_pointwise (id : OSpace → OSpace) bundleInclusion
      (α := bCenterTail) (β := γ) (α' := cableTail) (β' := bCableCenterAtWUL)
      (fun _ ↦ rfl) (fun u ↦ congrArg (fun δ : Path (ptA (0,wUL)) (ptA (0,wUL)) ↦
        bundleInclusion (δ u)) bCenterSection_loopB) s
  rw [he]
  exact (congrArg (fun g ↦ (ospaceHurewicz g).toAdd)
    (pathClass_eq (bCableCenter_bundle.map bundleInclusion))).trans
      ((congrArg oLoopClass (Path.map_trans (show Path bundleBase bundleBase from loopB)
        bundleP bundleInclusion.continuous)).trans (oLoopClass_trans oLoopB oLoopP))

private def bBaseLoop (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0) (b : ℤ) : Path w w where
  toFun t := ⟨(Circle.expLoop t : ℂ) ^ b * w.val, baseEndAnnulus_zero_avoids (by
    have h : 0 < ‖w.val - 0‖ ∧ ‖w.val - 0‖ < 1 / 4 := hw
    change 0 < ‖(Circle.expLoop t : ℂ) ^ b * w.val - 0‖ ∧
      ‖(Circle.expLoop t : ℂ) ^ b * w.val - 0‖ < 1 / 4
    simpa only [sub_zero, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul] using h)⟩
  continuous_toFun := by
    have hz : Continuous (fun t : I ↦ (Circle.expLoop t ^ b : Circle)) :=
      (continuous_zpow b).comp Circle.expLoop.continuous
    have hz' : Continuous (fun t : I ↦ ((Circle.expLoop t ^ b : Circle) : ℂ)) :=
      continuous_subtypeVal.comp hz
    have hc : Continuous (fun t : I ↦ (Circle.expLoop t : ℂ) ^ b) := by
      simpa only [Circle.coe_zpow] using hz'
    exact (hc.mul continuous_const).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem bBaseLoop_norm (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0) (b : ℤ) (t : I) :
    ‖(bBaseLoop w hw b t).val‖ = ‖w.val‖ := by
  change ‖(Circle.expLoop t : ℂ) ^ b * w.val‖ = _
  simp only [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]

private theorem bBaseLoop_degree_B (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0) (b : ℤ) :
    Circle.degree ((bBaseLoop w hw b).map (basePuncturePhase 0 (.inl rfl)).continuous) = b := by
  let η := (Circle.expLoop.map (continuous_zpow b)).mul (Path.refl (PantsShear.circlePhase w.val w.property.1))
  refine (Circle.degree_congr _ η (fun t ↦ ?_)).trans ?_
  · apply Circle.ext
    change PantsShear.phase ((bBaseLoop w hw b t).val - 0) = (η t : ℂ)
    have he (t : I) : η t = Circle.expLoop t ^ b * PantsShear.circlePhase w.val w.property.1 := rfl
    rw [sub_zero, he, Circle.coe_mul, Circle.coe_zpow]
    unfold PantsShear.phase
    rw [bBaseLoop_norm]
    change (Circle.expLoop t : ℂ) ^ b * w.val / (‖w.val‖ : ℂ) =
      (Circle.expLoop t : ℂ) ^ b * (w.val / (‖w.val‖ : ℂ))
    ring
  simp [η, Circle.degree_mul, Circle.degree_map_zpow, Circle.degree_expLoop]

private theorem bBaseLoop_degree_C (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0) (b : ℤ) :
    Circle.degree ((bBaseLoop w hw b).map (basePuncturePhase 1 (.inr rfl)).continuous) = 0 := by
  have hc : ‖w.val‖ < 1 / 4 := by simpa only [sub_zero] using hw.2
  refine (Circle.degree_eq_of_norm_sub_lt _ (Path.refl (-1 : Circle))
    (z := fun t ↦ (bBaseLoop w hw b t).val - 1) (w := fun _ ↦ -1) (fun _ ↦ rfl)
    (fun _ ↦ by simp) (fun t ↦ ?_)).trans (Circle.degree_refl _)
  rw [sub_neg_eq_add, sub_add_cancel, bBaseLoop_norm, norm_neg, norm_one]
  linarith

private theorem bCableBase_class (w : BundleBasePants) (hw : w.val ∈ baseEndAnnulus 0)
    (b : ℤ) (β : Path oBase (bCenterInCore w)) :
    oLoopClass (basedLoop β ((bBaseLoop w hw b).map bCenterInCore.continuous)) =
      b • (oLoopClass oLoopB + oLoopClass oLoopP) := by
  let : PathConnectedSpace BundleBasePants := BarAttachment.pantsPathConnected
  let τ := PathConnectedSpace.somePath projectedBasepoint w
  let γ := bBaseLoop w hw b
  let θ := basedLoop τ γ
  let φ := (basedHurewicz bCenterTail).comp (FundamentalGroup.map bCenterInCore projectedBasepoint)
  have hϕ := baseLoop_abelian_reading φ θ
  have hb : Circle.degree (θ.map (basePuncturePhase 0 (.inl rfl)).continuous) = b :=
    (degree_basedLoop_map τ γ _).trans (bBaseLoop_degree_B w hw b)
  have hc : Circle.degree (θ.map (basePuncturePhase 1 (.inr rfl)).continuous) = 0 :=
    (degree_basedLoop_map τ γ _).trans (bBaseLoop_degree_C w hw b)
  rw [hb,hc,zpow_zero,mul_one] at hϕ
  have h := congrArg Multiplicative.toAdd hϕ
  change ((basedHurewicz bCenterTail) (FundamentalGroup.map bCenterInCore _
    (FundamentalGroup.fromPath (.mk θ)))).toAdd =
    b • ((basedHurewicz bCenterTail) (FundamentalGroup.map bCenterInCore _
      (FundamentalGroup.fromPath (.mk projectedLoopB)))).toAdd at h
  rw [TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath,
    basedHurewicz_apply, basedHurewicz_apply, bCenterMarked_class] at h
  dsimp only [θ] at h
  rw [path_map_basedLoop τ γ bCenterInCore] at h
  have hm := congrArg (fun g ↦ (ospaceHurewicz g).toAdd)
    (pathClass_eq (basedLoop_nested_exterior bCenterTail (τ.map bCenterInCore.continuous)
      (γ.map bCenterInCore.continuous)))
  rw [show oLoopClass (basedLoop bCenterTail (basedLoop (τ.map bCenterInCore.continuous)
    (γ.map bCenterInCore.continuous))) = oLoopClass (basedLoop
      (bCenterTail.trans (τ.map bCenterInCore.continuous)) (γ.map bCenterInCore.continuous)) from hm] at h
  exact (oLoopClass_based_independent β (bCenterTail.trans (τ.map bCenterInCore.continuous)) _).trans h

/-- Include the actual B cable solid-torus neighborhood into the core. -/
def bCableCoreMap : C(seamSixCoreBlock, OSpace) :=
  ⟨seamSixCoreInO, contMDiff_seamSixCoreInO.continuous⟩

private theorem bCableSlope_class (a b : ℤ) (q : seamSixCoreBlock)
    (β : Path oBase (seamSixCoreInO q)) :
    oLoopClass (basedLoop β ((seamSixSlopeLoop a b q).map bCableCoreMap.continuous)) =
      b • (oLoopClass oLoopB + oLoopClass oLoopP) := by
  let c := seamSixCorePoint q.val.2 q.property.1
  let w : BundleBasePants := ⟨q.val.2, baseEndAnnulus_zero_avoids q.property.1⟩
  have he : bCableCoreMap c = bCenterInCore w := bCenterSection_chart w q.property.1
  let γ := (seamSixSlopeLoop a b q).map bCableCoreMap.continuous
  let δ := (seamSixSlopeLoop a b c).map bCableCoreMap.continuous
  let τ := (bCableRadialTail q).map bCableCoreMap.continuous
  let β' := (β.trans τ).cast rfl he.symm
  have hh : (γ.trans τ).Homotopic (τ.trans δ) := by
    rw [← Path.map_trans, ← Path.map_trans]
    exact (bCableRadialSlope a b q).map bCableCoreMap
  have hh' : γ.Homotopic (basedLoop τ δ) := by
    have hc : ((γ.trans τ).trans τ.symm).Homotopic γ := by
      apply Path.Homotopic.Quotient.eq.mp
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    exact hc.symm.trans (hh.hcomp (Path.Homotopic.refl τ.symm))
  have hmove := (basedLoop_homotopic β hh').trans (basedLoop_nested_exterior β τ δ)
  have h₁ : oLoopClass (basedLoop β γ) = oLoopClass (basedLoop (β.trans τ) δ) :=
    congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hmove)
  have hδ (t : I) : δ t = ((bBaseLoop w q.property.1 b).map bCenterInCore.continuous) t := by
    let w' := bBaseLoop w q.property.1 b t
    have hw' : w'.val ∈ baseEndAnnulus 0 := by
      change 0 < ‖w'.val - 0‖ ∧ ‖w'.val - 0‖ < 1 / 4
      rw [sub_zero, bBaseLoop_norm]
      exact (by simpa only [sub_zero] using (show 0 < ‖q.val.2 - 0‖ ∧ ‖q.val.2 - 0‖ < 1 / 4 from q.property.1))
    change seamSixChart.symm (((Circle.expLoop t : ℂ) ^ a) * 0, w'.val) = bCenterInCore w'
    rw [mul_zero]
    exact bCenterSection_chart w' hw'
  have h₂ : basedLoop (β.trans τ) δ =
      basedLoop β' ((bBaseLoop w q.property.1 b).map bCenterInCore.continuous) := by
    apply Path.ext
    funext t
    let tail := β.trans τ
    let d := (bBaseLoop w q.property.1 b).map bCenterInCore.continuous
    refine trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := tail.trans δ) (β := tail.symm) (α' := β'.trans d) (β' := β'.symm)
      (fun s ↦ ?_) (fun _ ↦ rfl) t
    exact trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := tail) (β := δ) (α' := β') (β' := d) (fun _ ↦ rfl) hδ s
  exact h₁.trans ((congrArg oLoopClass h₂).trans (bCableBase_class w q.property.1 b β'))

/-- The regular B cable fiber has the class in row 6 of Table 1
(X l.514–543, 590). -/
theorem seamSix_regular_tableOne (q : seamSixCoreBlock) (β : Path oBase (seamSixCoreInO q)) :
    oLoopClass (basedLoop β ((seamSixSlopeLoop 1 2 q).map bCableCoreMap.continuous)) =
      tableOneImage 6 := by
  rw [bCableSlope_class]
  norm_num [tableOneImage, tableOneCoreClass, slopeImage]
  abel

/-- The exceptional section on the B cable has the class in row 10 of
Table 1 (X l.540–543, 594). -/
theorem seamSix_sectionTen_tableOne (q : seamSixCoreBlock) (β : Path oBase (seamSixCoreInO q)) :
    oLoopClass (basedLoop β ((seamSixSlopeLoop 1 1 q).map bCableCoreMap.continuous)) =
      tableOneImage 10 := by
  rw [bCableSlope_class]
  norm_num [tableOneImage, tableOneCoreClass, slopeImage]
  abel

end ExoticS4.KnotBar
