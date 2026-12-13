import ExoticS4.Paper.Manifold.SatelliteRadialAngle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.PolarCoord
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Smooth interior coordinates of the satellite half annuli

The smoothed radial profile gives the original inner and outer boundary
parametrizations of each end-pants half. In the interior, the angular and
radial coordinates are smooth jointly, with a smooth local inverse
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Manifold Topology
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli

open SmoothRadialModel RadialCollar

private theorem profile_at_mem (b : Bool) (w : Circle) {t : ℝ} (ht : t ∈ Icc 0 1) :
    RadialCollar.profile cutoff b w t ∈ Icc (1 / 4) (outerRadius b w) :=
  profile_mem_Icc (fun t _ ↦ cutoff_nonneg t) (monotone_cutoff.monotoneOn _)
    cutoff_zero cutoff_one b w ht

private theorem profile_at_strictMono (b : Bool) (w : Circle) :
    StrictMonoOn (RadialCollar.profile cutoff b w) (Icc 0 1) :=
  profile_strictMonoOn (fun t _ ↦ cutoff_nonneg t) (monotone_cutoff.monotoneOn _) b w

private theorem profile_at_interior (b : Bool) (w : Circle) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    RadialCollar.profile cutoff b w t ∈ Ioo (1 / 4) (outerRadius b w) := by
  have hm := profile_at_strictMono b w
  have h₀ := hm (by norm_num : (0 : ℝ) ∈ Icc 0 1) (Ioo_subset_Icc_self ht) ht.1
  have h₁ := hm (Ioo_subset_Icc_self ht) (by norm_num : (1 : ℝ) ∈ Icc 0 1) ht.2
  exact ⟨by rwa [profile_zero cutoff_zero] at h₀, by rwa [profile_one cutoff_one] at h₁⟩

private theorem outerRadius_sub_pos (b : Bool) (w : Circle) :
    0 < outerRadius b w - 1 / 4 := by
  have h := profile_at_interior b w (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  exact sub_pos.mpr (h.1.trans h.2)

private theorem continuous_profile (b : Bool) :
    Continuous (fun q : Circle × ℝ ↦ RadialCollar.profile cutoff b q.1 q.2) := by
  let A (q : Circle × ℝ) := 1 / rimRadius b q.1
  let B (q : Circle × ℝ) := chord b q.1
  have hR : Continuous (rimRadius b) := by
    cases b <;> unfold rimRadius <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact continuous_const
    · fun_prop
  have hA : Continuous A :=
    continuous_const.div (hR.comp continuous_fst) fun q ↦
      ne_of_gt ((zero_lt_one : (0 : ℝ) < 1).trans_le (one_le_rimRadius b q.1))
  have hB : Continuous B := by
    cases b <;> unfold B chord <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop
  have hS : Continuous (fun q : Circle × ℝ ↦ softmax (1 - q.2) (A q) (B q)) := by
    unfold softmax
    fun_prop
  have hInv : Continuous (fun q : Circle × ℝ ↦ 1 / softmax (1 - q.2) (A q) (B q)) :=
    continuous_const.div hS fun q ↦ (softmax_pos (rimInv_pos b q.1) _).ne'
  have hχ : Continuous (fun q : Circle × ℝ ↦ cutoff q.2) :=
    (contDiff_cutoff (n := 1)).continuous.comp continuous_snd
  exact (continuous_const.add (continuous_snd.div_const _)).add
    (hχ.mul (hInv.sub continuous_const))

private theorem continuous_outerRadius (b : Bool) : Continuous (outerRadius b) := by
  have h := (continuous_profile b).comp
    (continuous_id.prodMk continuous_const : Continuous (fun w : Circle ↦ (w, (1 : ℝ))))
  exact h.congr (profile_one cutoff_one b)

private def intervalReparam (b : Bool) (q : Circle × I) : Circle × I :=
  let hr := profile_at_mem b q.1 q.2.property
  let hd := outerRadius_sub_pos b q.1
  (q.1, ⟨(RadialCollar.profile cutoff b q.1 q.2.val - 1 / 4) / (outerRadius b q.1 - 1 / 4),
    div_nonneg (sub_nonneg.mpr hr.1) hd.le, (div_le_one hd).mpr (sub_le_sub_right hr.2 _)⟩)

private theorem intervalReparam_radius (b : Bool) (q : Circle × I) :
    1 / 4 + (intervalReparam b q).2.val * (outerRadius b q.1 - 1 / 4) =
      RadialCollar.profile cutoff b q.1 q.2.val := by
  change 1 / 4 + ((RadialCollar.profile cutoff b q.1 q.2.val - 1 / 4) / _) * _ = _
  rw [div_mul_cancel₀ _ (outerRadius_sub_pos b q.1).ne', add_sub_cancel]

private theorem continuous_intervalReparam (b : Bool) : Continuous (intervalReparam b) := by
  have hp := (continuous_profile b).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd) :
      Continuous (fun q : Circle × I ↦ (q.1, q.2.val)))
  have ho := (continuous_outerRadius b).comp
    (continuous_fst : Continuous (Prod.fst : Circle × I → Circle))
  exact continuous_fst.prodMk
    (((hp.sub continuous_const).div (ho.sub continuous_const) fun q ↦
      (outerRadius_sub_pos b q.1).ne').subtype_mk _)

private theorem intervalReparam_bijective (b : Bool) : Function.Bijective (intervalReparam b) := by
  constructor
  · rintro ⟨w, s⟩ ⟨v, t⟩ h
    have hw : w = v := congrArg Prod.fst h
    subst v
    refine Prod.ext rfl (Subtype.ext ((profile_at_strictMono b w).injOn s.property t.property ?_))
    rw [← intervalReparam_radius b (w, s), ← intervalReparam_radius b (w, t), h]
  · rintro ⟨w, u⟩
    let d := outerRadius b w - 1 / 4
    let r := 1 / 4 + u.val * d
    have hd : 0 < d := outerRadius_sub_pos b w
    have hr : r ∈ Icc (1 / 4) (outerRadius b w) := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg u.property.1 hd.le), ?_⟩
      calc
        r ≤ 1 / 4 + 1 * d := add_le_add_right (mul_le_mul_of_nonneg_right u.property.2 hd.le) _
        _ = outerRadius b w := by dsimp [d]; ring
    have hs : SurjOn (RadialCollar.profile cutoff b w) (Icc (0 : ℝ) 1)
        (Icc (1 / 4) (outerRadius b w)) := by
      rw [outerRadius_eq]
      exact radial_surjOn (contDiff_cutoff (n := 1)).continuous (rimInv_pos b w)
        cutoff_zero cutoff_one
    obtain ⟨t, ht, htr⟩ := hs hr
    refine ⟨(w, ⟨t, ht⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    change (RadialCollar.profile cutoff b w t - 1 / 4) / d = u.val
    rw [htr]
    dsimp [r]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne']

/-- The smoothed polar parametrization of the actual closed end-pants half,
with the original inner and outer boundary circles (X, lines 652–656 and 864–883). -/
def smoothHalfAnnulus (b : Bool) : Circle × I ≃ₜ halfPants b :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (intervalReparam b)
    (intervalReparam_bijective b)) (continuous_intervalReparam b)).trans (halfAnnulus b)

/-- In the original planar pants coordinates the new radius is precisely the
smoothed radial profile (X, lines 652–656 and 864–883). -/
theorem smoothHalfAnnulus_apply_coe (b : Bool) (q : Circle × I) :
    (smoothHalfAnnulus b q).val.val = ray b q.1 (RadialCollar.profile cutoff b q.1 q.2.val) := by
  change ray b q.1 (1 / 4 + (intervalReparam b q).2.val * (outerRadius b q.1 - 1 / 4)) = _
  rw [intervalReparam_radius]

/-- At the inner circle the two parametrizations agree pointwise
(X, lines 652–656 and 864–883). -/
theorem smoothHalfAnnulus_inner (b : Bool) (w : Circle) :
    smoothHalfAnnulus b (w, 0) = halfAnnulus b (w, 0) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [smoothHalfAnnulus_apply_coe, halfAnnulus_inner]
  change ray b w (RadialCollar.profile cutoff b w 0) = _
  rw [profile_zero cutoff_zero]
  simp [ray]
  ring

/-- At the chord and rim boundary the two parametrizations agree pointwise
(X, lines 652–656 and 864–883). -/
theorem smoothHalfAnnulus_outer (b : Bool) (w : Circle) :
    smoothHalfAnnulus b (w, 1) = halfAnnulus b (w, 1) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [smoothHalfAnnulus_apply_coe, halfAnnulus_outer]
  change ray b w (RadialCollar.profile cutoff b w 1) = _
  rw [profile_one cutoff_one]

private def angleToPolar (b : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (RadialCollar.profile cutoff b (Circle.exp q.1) q.2, q.1)

private def polarToAngle (b : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2, RadialAngle.radiusInv b q.2 q.1)

private theorem angleToPolar_local (b : Bool) (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (angleToPolar b) q := by
  have hF (v : ℝ × ℝ) (hv : v.2 < 1) :
      ContDiffAt ℝ ∞ (angleToPolar b) v :=
    (RadialAngle.contDiffAt_profile_exp b (θ := v.1) hv).prodMk contDiffAt_fst
  have hswap : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ ↦ (v.2, v.1)) (angleToPolar b q) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hI : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ ↦ RadialAngle.radiusInv b v.1 v.2)
      ((angleToPolar b q).2, (angleToPolar b q).1) :=
    RadialAngle.contDiffAt_radiusInv_exp b (profile_at_interior b (Circle.exp q.1) hq)
  have hinv := hI.comp (angleToPolar b q) hswap
  have hG : ContDiffAt ℝ ∞ (polarToAngle b) (angleToPolar b q) :=
    contDiffAt_snd.prodMk (show ContDiffAt ℝ ∞
      (fun v : ℝ × ℝ ↦ RadialAngle.radiusInv b v.2 v.1) (angleToPolar b q) from hinv)
  have he : polarToAngle b ∘ angleToPolar b =ᶠ[𝓝 q] id := by
    have hmem : ∀ᶠ v : ℝ × ℝ in 𝓝 q, v.2 ∈ Ioo (0 : ℝ) 1 :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hq)
    filter_upwards [hmem] with v hv
    exact Prod.ext rfl (RadialAngle.radiusInv_profile_exp b v.1 (Ioo_subset_Icc_self hv))
  have hf := (hF q hq.2).differentiableAt (by simp)
  have hg := hG.differentiableAt (by simp)
  have hc := (hg.hasFDerivAt.comp q hf.hasFDerivAt).unique
    ((hasFDerivAt_id q).congr_of_eventuallyEq he)
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (s := Prod.snd ⁻¹' Iio (1 : ℝ)) (fun v hv ↦ (hF v hv).contMDiffAt.contMDiffWithinAt)
    (isOpen_Iio.preimage continuous_snd) hq.2 BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_eq_fderiv]
  intro v w hvw
  have hw := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L v = L w) hc
  exact hw.mp (congrArg (fderiv ℝ (polarToAngle b) (angleToPolar b q)) hvw)

private def translatePlane (c : ℂ) : ℂ ≃ₘ[ℝ] ℂ where
  toFun z := c + z
  invFun z := z - c
  left_inv z := by ring
  right_inv z := by ring
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- The planar form of the smoothed half-annulus is a smooth local
diffeomorphism at every interior annulus parameter
(X, lines 652–656 and 864–883). -/
theorem smoothHalfAnnulus_local (b : Bool) (q : Circle × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Circle × ℝ ↦ ray b p.1 (RadialCollar.profile cutoff b p.1 p.2)) q := by
  let θ := Complex.arg (q.1 : ℂ)
  have hθ : Circle.exp θ = q.1 := Circle.exp_arg q.1
  let x : ℝ × ℝ := (θ, q.2)
  let E (v : ℝ × ℝ) := (Circle.exp v.1, v.2)
  have hx : E x = q := Prod.ext hθ rfl
  have hE : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ E x := by
    rw [show 𝓘(ℝ, ℝ × ℝ) = 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_circleExp θ).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
  have hp : (angleToPolar b x).1 ≠ 0 :=
    (show 0 < (angleToPolar b x).1 from
      (by norm_num : (0 : ℝ) < 1 / 4).trans (profile_at_interior b _ hq).1).ne'
  have hP := (angleToPolar_local b x hq).comp
    (hg := isLocalDiffeomorphAt_complexPolarCoord_symm (angleToPolar b x) hp (by simp))
  have hT := hP.comp (hg := (translatePlane (center b)).isLocalDiffeomorph
    (Complex.polarCoord.symm (angleToPolar b x)))
  have hEq : (fun p : Circle × ℝ ↦ ray b p.1 (RadialCollar.profile cutoff b p.1 p.2)) ∘ E =
      (translatePlane (center b)) ∘ Complex.polarCoord.symm ∘ angleToPolar b := by
    funext y
    change ray b (Circle.exp y.1) (RadialCollar.profile cutoff b (Circle.exp y.1) y.2) =
      center b + Complex.polarCoord.symm (angleToPolar b y)
    simp [ray, angleToPolar, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [← hx]
  exact IsLocalDiffeomorphAt.of_comp_right (hEq.symm ▸ hT) hE

end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli
