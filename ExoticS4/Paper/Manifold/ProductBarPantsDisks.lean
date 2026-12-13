module

import all Mathlib.Geometry.Manifold.Diffeomorph
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-
Smooth parameter disks with an exact marked radius.
-/
public import ExoticS4.Paper.Manifold.ProductBarPantsAdjustment
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Centered disks with a prescribed circle

The open-ball parametrization is rescaled so that the unit circle has a
specified radius in its image. These disks are used to apply the relative
disc theorem to the marked pants ends in X l.649–656.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ExoticS4.KnotBar.StandardMarking

noncomputable section

private def scaleComplex {s : ℝ} (hs : s ≠ 0) :
    ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  Diffeomorph.smulAdd ∞ s 0 hs

private theorem scaleComplex_apply {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    scaleComplex hs z = s • z := by
  simp [scaleComplex, Diffeomorph.smulAdd_apply]

private def diskStretch (r R : ℝ) : ℝ := r / Real.sqrt (R ^ 2 - r ^ 2)

private theorem diskStretch_pos {r R : ℝ} (hr : 0 < r) (h : r < R) :
    0 < diskStretch r R :=
  div_pos hr (Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_sq₀ hr.le (hr.trans h).le).mpr h)))

/-- A smooth embedding with image in the centered disk of radius `R` that
sends the unit circle to the circle of radius `r` with its usual parameter. -/
def radialDiskEmbedding {r R : ℝ} (hr : 0 < r) (h : r < R) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ :=
  let e : TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (TauCeti.unitBallOpens ℂ) ℂ :=
    TauCeti.SmoothEmbedding.ofOpens (TauCeti.unitBallOpens ℂ)
  let f := e.compDiffeomorph (TauCeti.unitBallDiffeomorph ℂ).symm
  (f.compDiffeomorph (scaleComplex (diskStretch_pos hr h).ne')).transDiffeomorph
    (scaleComplex (hr.trans h).ne')

private theorem radialDiskEmbedding_apply {r R : ℝ} (hr : 0 < r) (h : r < R) (z : ℂ) :
    radialDiskEmbedding hr h z =
      R • OpenPartialHomeomorph.univUnitBall (diskStretch r R • z : ℂ) := by
  simp [radialDiskEmbedding, TauCeti.coe_unitBallDiffeomorph_symm_apply, scaleComplex_apply]

/-- The image remains within the specified open radius. -/
theorem radialDiskEmbedding_norm_lt {r R : ℝ} (hr : 0 < r) (h : r < R) (z : ℂ) :
    ‖radialDiskEmbedding hr h z‖ < R := by
  rw [radialDiskEmbedding_apply, norm_smul, Real.norm_of_nonneg (hr.trans h).le]
  have hb := OpenPartialHomeomorph.univUnitBall.map_source
    (x := (diskStretch r R • z : ℂ)) (by trivial)
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at hb
  exact mul_lt_of_lt_one_right (hr.trans h) hb

/-- The center of the disk stays at the origin. -/
@[simp] theorem radialDiskEmbedding_zero {r R : ℝ} (hr : 0 < r) (h : r < R) :
    radialDiskEmbedding hr h 0 = 0 := by
  simp [radialDiskEmbedding_apply]

/-- The exact circle-level formula. -/
theorem radialDiskEmbedding_circle {r R : ℝ} (hr : 0 < r) (h : r < R) (u : Circle) :
    radialDiskEmbedding hr h (u : ℂ) = r • (u : ℂ) := by
  let c := diskStretch r R
  have hc : 0 < c := diskStretch_pos hr h
  have hR := hr.trans h
  have hs := (sq_lt_sq₀ hr.le hR.le).mpr h
  have hp : 0 < Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr hs)
  have hroot : Real.sqrt (1 + c ^ 2) = R / Real.sqrt (R ^ 2 - r ^ 2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hR.le hp.le)).mp
    rw [Real.sq_sqrt (by positivity), show c = diskStretch r R from rfl, diskStretch]
    field_simp
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs.le)]
  rw [radialDiskEmbedding_apply, OpenPartialHomeomorph.univUnitBall_apply]
  change R • (Real.sqrt (1 + ‖c • (u : ℂ)‖ ^ 2))⁻¹ • (c • (u : ℂ)) = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le, hroot, smul_smul, smul_smul]
  congr 1
  change R * (R / Real.sqrt (R ^ 2 - r ^ 2))⁻¹ * (r / Real.sqrt (R ^ 2 - r ^ 2)) = r
  field_simp

private theorem unitBall_hasFDerivAt_zero :
    HasFDerivAt (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  let c (z : ℂ) := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹
  have hc : DifferentiableAt ℝ c 0 := by
    have hd : ContDiffAt ℝ 1 (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) 0 :=
      (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt)
    exact ((hd.sqrt (by norm_num)).inv (by norm_num)).differentiableAt one_ne_zero
  have hb := hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  convert hb using 1
  · exact funext (fun z ↦ OpenPartialHomeomorph.univUnitBall_apply z)
  · ext z
    simp [c]

private theorem scaledUnitBall_hasFDerivAt_zero (R c : ℝ) :
    HasFDerivAt (fun z : ℂ ↦ R • OpenPartialHomeomorph.univUnitBall (c • z))
      ((R * c) • ContinuousLinearMap.id ℝ ℂ) 0 := by
  let d := c • ContinuousLinearMap.id ℝ ℂ
  have hd : d 0 = 0 := map_zero _
  have hv : HasFDerivAt (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ)
      (ContinuousLinearMap.id ℝ ℂ) (d 0) := by
    rw [hd]
    exact unitBall_hasFDerivAt_zero
  have he : (R * c) • ContinuousLinearMap.id ℝ ℂ =
      R • (ContinuousLinearMap.id ℝ ℂ).comp d := by
    change (R * c) • ContinuousLinearMap.id ℝ ℂ =
      R • (ContinuousLinearMap.id ℝ ℂ).comp (c • ContinuousLinearMap.id ℝ ℂ)
    rw [ContinuousLinearMap.id_comp, mul_smul]
  rw [he]
  exact (hv.comp 0 d.hasFDerivAt).const_smul R

/-- The derivative at the disk center is a positive dilation. -/
theorem radialDiskEmbedding_hasFDerivAt_zero {r R : ℝ} (hr : 0 < r) (h : r < R) :
    HasFDerivAt (radialDiskEmbedding hr h)
      ((R * diskStretch r R) • ContinuousLinearMap.id ℝ ℂ) 0 :=
  (funext (radialDiskEmbedding_apply hr h)).symm ▸ scaledUnitBall_hasFDerivAt_zero R (diskStretch r R)

/-- The real determinant of the disk parametrization at its center is positive. -/
theorem radialDiskEmbedding_det_pos {r R : ℝ} (hr : 0 < r) (h : r < R) :
    0 < (fderiv ℝ (radialDiskEmbedding hr h) 0).det := by
  rw [(radialDiskEmbedding_hasFDerivAt_zero hr h).fderiv]
  change 0 < LinearMap.det ((R * diskStretch r R) • LinearMap.id (R := ℝ) (M := ℂ))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos (mul_pos (hr.trans h) (diskStretch_pos hr h)) _


private instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

private def planeMinus (a : ℂ) : Opens ℂ := ⟨{a}ᶜ, isOpen_compl_singleton⟩

private theorem one_add_ne (z : planeMinus (-1)) : 1 + z.val ≠ 0 :=
  fun h ↦ z.property (eq_neg_of_add_eq_zero_right h)

private theorem one_sub_ne (z : planeMinus 1) : 1 - z.val ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm z.property)

private def legFractionDiffeomorph :
    planeMinus (-1) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planeMinus 1 where
  toFun z := ⟨z.val / (1 + z.val), fun h ↦ by
    have he := (div_eq_iff (one_add_ne z)).mp h
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination -he)⟩
  invFun z := ⟨z.val / (1 - z.val), fun h ↦ by
    have he := (div_eq_iff (one_sub_ne z)).mp h
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination he)⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val / (1 + z.val)) / (1 - z.val / (1 + z.val)) = z.val
    field_simp [one_add_ne z]
    ring
  right_inv z := by
    apply Subtype.ext
    change (z.val / (1 - z.val)) / (1 + z.val / (1 - z.val)) = z.val
    field_simp [one_sub_ne z]
    ring
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (planeMinus 1) _).mp
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : planeMinus (-1) ↦ z.val / (1 + z.val))
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : planeMinus (-1) → ℂ) :=
      contMDiff_subtypeVal
    exact h.div₀ (contMDiff_const.add h) one_add_ne
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (planeMinus (-1)) _).mp
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : planeMinus 1 ↦ z.val / (1 - z.val))
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : planeMinus 1 → ℂ) :=
      contMDiff_subtypeVal
    exact h.div₀ (contMDiff_const.sub h) one_sub_ne

private theorem radialDiskEmbedding_ne_neg_one {r : ℝ} (hr : 0 < r) (h : r < 1 / 8) (x : ℂ) :
    radialDiskEmbedding hr (show r < 2 * r by linarith) x ≠ -1 := by
  intro he
  have hb := radialDiskEmbedding_norm_lt hr (show r < 2 * r by linarith) x
  rw [he, norm_neg, norm_one] at hb
  linarith

/-- The centered disk for a self leg, with its sign in the planar end coordinate. -/
def fractionalLegDisk {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8) (hsign : |sign| = 1) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ :=
  let f := radialDiskEmbedding hr (show r < 2 * r by linarith)
  let f' := f.codRestrict (planeMinus (-1)) (radialDiskEmbedding_ne_neg_one hr h)
  let g := f'.transDiffeomorph legFractionDiffeomorph
  let g' := g.transLocalDiffeomorph Subtype.val
    (fun x (_hx : x ∈ univ) ↦ TauCeti.isLocalDiffeomorph_subtype_val x)
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (subset_univ _)
  g'.transDiffeomorph (scaleComplex (abs_pos.mp (hsign.symm ▸ zero_lt_one)))

private theorem fractionalLegDisk_apply {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) (x : ℂ) :
    let z := radialDiskEmbedding hr (show r < 2 * r by linarith) x
    fractionalLegDisk hr h hsign x = sign • (z / (1 + z)) := by
  simp only [fractionalLegDisk, TauCeti.SmoothEmbedding.transDiffeomorph_apply,
    scaleComplex_apply]
  rfl

/-- These two centered disks lie in the standard end disk before its puncture is removed. -/
theorem fractionalLegDisk_norm_lt {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) (x : ℂ) : ‖fractionalLegDisk hr h hsign x‖ < 1 / 3 := by
  rw [fractionalLegDisk_apply]
  let z := radialDiskEmbedding hr (show r < 2 * r by linarith) x
  have hb : ‖z‖ < 1 / 4 := (radialDiskEmbedding_norm_lt _ _ _).trans (by linarith)
  have hn : 1 - ‖z‖ ≤ ‖1 + z‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (-z)
  change ‖sign • (z / (1 + z))‖ < 1 / 3
  rw [norm_smul, Real.norm_eq_abs, hsign, one_mul, norm_div, div_lt_iff₀ (by linarith)]
  linarith

@[simp] theorem fractionalLegDisk_zero {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) : fractionalLegDisk hr h hsign 0 = 0 := by
  simp [fractionalLegDisk_apply]

/-- The disk agrees with the corresponding normalized complex function on the unit circle. -/
theorem fractionalLegDisk_circle {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) (u : Circle) :
    fractionalLegDisk hr h hsign (u : ℂ) = sign • (((r : ℂ) * u) / (1 + (r : ℂ) * u)) := by
  simp [fractionalLegDisk_apply, radialDiskEmbedding_circle]

private theorem legFraction_hasFDerivAt_zero :
    HasFDerivAt (fun z : ℂ ↦ z / (1 + z)) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hbase : DifferentiableAt ℝ (fun z : ℂ ↦ (1 + z)⁻¹) 0 :=
    (((contDiffAt_const.add contDiffAt_id).inv
      (by norm_num : (1 : ℂ) + 0 ≠ 0)) : ContDiffAt ℝ 1 _ _).differentiableAt one_ne_zero
  convert (hasFDerivAt_id (0 : ℂ)).mul hbase.hasFDerivAt using 1
  · exact funext (fun z ↦ div_eq_mul_inv _ _)
  · ext z
    simp

/-- Both signs preserve the real orientation at the center of a self-leg disk. -/
theorem fractionalLegDisk_det_pos {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) : 0 < (fderiv ℝ (fractionalLegDisk hr h hsign) 0).det := by
  let f := radialDiskEmbedding hr (show r < 2 * r by linarith)
  have hf : HasFDerivAt f ((2 * r * diskStretch r (2 * r)) • ContinuousLinearMap.id ℝ ℂ) 0 :=
    radialDiskEmbedding_hasFDerivAt_zero hr _
  have hF : HasFDerivAt (fun z : ℂ ↦ z / (1 + z)) (ContinuousLinearMap.id ℝ ℂ) (f 0) :=
    by simpa only [f, radialDiskEmbedding_zero] using legFraction_hasFDerivAt_zero
  have hρ : fderiv ℝ (fun z ↦ sign • (f z / (1 + f z))) 0 =
      sign • (ContinuousLinearMap.id ℝ ℂ).comp
        ((2 * r * diskStretch r (2 * r)) • ContinuousLinearMap.id ℝ ℂ) :=
    ((hF.comp 0 hf).const_smul sign).fderiv
  rw [show (fractionalLegDisk hr h hsign : ℂ → ℂ) = fun z ↦ sign • (f z / (1 + f z)) from
    funext (fractionalLegDisk_apply hr h hsign), hρ, ContinuousLinearMap.id_comp]
  change 0 < LinearMap.det (sign • ((2 * r * diskStretch r (2 * r)) •
    LinearMap.id (R := ℝ) (M := ℂ)))
  rw [LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, mul_one, Complex.finrank_real_complex]
  exact mul_pos (sq_pos_of_ne_zero (abs_pos.mp (hsign.symm ▸ zero_lt_one)))
    (sq_pos_of_pos (mul_pos (by positivity) (diskStretch_pos hr (by linarith))))


/-- Straighten one fractional self-leg parametrization to the standard radius (1/4),
fixing the two other ends pointwise (X l.630–632, l.649–656). -/
theorem exists_fractionalLegAdjustment (k : Fin 3) {r sign : ℝ} (hr : 0 < r) (h : r < 1 / 8)
    (hsign : |sign| = 1) :
    ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
      (∀ (u : Circle) (z : planarPants),
        endCoord k z = sign • (((r : ℂ) * u) / (1 + (r : ℂ) * u)) →
        endCoord k (e z) = (1 / 4 : ℝ) • (u : ℂ)) ∧
      ∀ z : planarPants, endCoord k z ∉ endDisk → e z = z := by
  let f := fractionalLegDisk hr h hsign
  let g := radialDiskEmbedding (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
  have hf : range f ⊆ Metric.ball 0 (1 / 3) := by
    rintro _ ⟨x, rfl⟩
    exact mem_ball_zero_iff.mpr (fractionalLegDisk_norm_lt hr h hsign x)
  have hg : range g ⊆ Metric.ball 0 (1 / 3) := by
    rintro _ ⟨x, rfl⟩
    exact mem_ball_zero_iff.mpr (radialDiskEmbedding_norm_lt _ _ x)
  obtain ⟨e, he, hefix⟩ := exists_pantsEndAdjustment_matching k f g hf hg
    (fractionalLegDisk_zero hr h hsign) (radialDiskEmbedding_zero _ _)
    (mul_pos (fractionalLegDisk_det_pos hr h hsign) (radialDiskEmbedding_det_pos _ _))
    (isCompact_sphere (0 : ℂ) 1)
  refine ⟨e, fun u z hz ↦ ?_, hefix⟩
  have hz' : endCoord k z = f (u : ℂ) := hz.trans (fractionalLegDisk_circle hr h hsign u).symm
  have hmem : z ∈ planarPantsEnd k :=
    ⟨norm_pos_iff.mpr (endCoord_ne_zero k z.property),
      mem_ball_zero_iff.mp (hz' ▸ hf (mem_range_self (u : ℂ)))⟩
  have hu : (u : ℂ) ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u)
  exact (he (u : ℂ) hu ⟨z, hmem⟩ hz').trans (radialDiskEmbedding_circle _ _ u)


end

end ExoticS4.KnotBar.StandardMarking
