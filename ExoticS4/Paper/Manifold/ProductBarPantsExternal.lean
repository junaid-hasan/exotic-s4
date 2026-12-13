module

import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

import all Mathlib.Geometry.Manifold.Diffeomorph
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import all TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import all ExoticS4.Paper.Manifold.ProductBarCore

/-
The two marked external legs of the rounded product bar.
-/
public import ExoticS4.Paper.Manifold.ProductBarPantsLegs
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# External legs of the rounded pants

The full polar chart of the slit cylinder lets the raw external end coordinate
extend across its puncture. The filled disk is positively oriented. The actual
external collar has a common positive radius on both sheets after opening the
cut. Its angular parameter is reversed in the negative sheet. The two exterior
leg adjustments then agree with the standard planar circles while leaving the
self legs fixed (X l.624–632, l.649–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private abbrev torusModel := (𝓡 1).prod (𝓡 1)

private theorem punctureDisk_avoids_axes (q : punctureDisk) : q.val.1 ≠ 1 ∧ q.val.2 ≠ 1 := by
  have hq := q.property
  have hlo (u : Circle) : -1 ≤ (u : ℂ).re :=
    (abs_le.mp (by simpa using Complex.abs_re_le_norm (u : ℂ))).1
  change 2 + (q.val.1 : ℂ).re + (q.val.2 : ℂ).re < 2 at hq
  constructor
  · intro he
    simp only [he, Circle.coe_one, Complex.one_re] at hq
    linarith [hlo q.val.2]
  · intro he
    simp only [he, Circle.coe_one, Complex.one_re] at hq
    linarith [hlo q.val.1]

private theorem ordered_torusRadiusSq (horizontal : Bool) (q : Circle × Circle) :
    torusRadiusSq (selfAxes horizontal q) = torusRadiusSq q := by
  cases horizontal <;> simp [selfAxes, torusRadiusSq]
  ring

/-- The region of the full cylinder corresponding to the half-angle disk. -/
def cylinderPunctureDisk : Opens (Circle × slitCircle) :=
  punctureDisk.comap ⟨fun q ↦ (q.1, q.2.val), continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd)⟩

/-- The filling disk of the cylinder, with its torus and cylinder coordinates. -/
def punctureDiskCylinder (horizontal : Bool) :
    punctureDisk ≃ₘ⟮torusModel, torusModel⟯ cylinderPunctureDisk where
  toFun q :=
    let a := selfAxes horizontal q.val
    have ha : a ∈ punctureDisk := by
      change torusRadiusSq a < 2
      rw [ordered_torusRadiusSq]
      exact q.property
    ⟨(a.1, ⟨a.2, (punctureDisk_avoids_axes ⟨a, ha⟩).2⟩), ha⟩
  invFun z :=
    ⟨(selfAxes horizontal).symm (z.val.1, z.val.2.val), by
      change torusRadiusSq ((selfAxes horizontal).symm (z.val.1, z.val.2.val)) < 2
      rw [← ordered_torusRadiusSq horizontal, Diffeomorph.apply_symm_apply]
      exact z.property⟩
  left_inv q := Subtype.ext ((selfAxes horizontal).symm_apply_apply q.val)
  right_inv z := by
    have h := (selfAxes horizontal).apply_symm_apply (z.val.1, z.val.2.val)
    exact Subtype.ext (Prod.ext (congrArg (fun q : Circle × Circle ↦ q.1) h)
      (Subtype.ext (congrArg (fun q : Circle × Circle ↦ q.2) h)))
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff cylinderPunctureDisk _).mp
    (let h := (selfAxes horizontal).contMDiff.comp contMDiff_subtypeVal
     (contMDiff_fst.comp h).prodMk
       ((TauCeti.ContMDiff.subtypeVal_comp_iff slitCircle _).mp (contMDiff_snd.comp h)))
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff punctureDisk _).mp
    ((selfAxes horizontal).symm.contMDiff.comp
      ((contMDiff_fst.comp contMDiff_subtypeVal).prodMk
        (contMDiff_subtypeVal.comp (contMDiff_snd.comp contMDiff_subtypeVal))))

private def externalEndAffine : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  Diffeomorph.smulAdd ∞ (-1 / 2 : ℝ) (1 / 2) (by norm_num)

private def punctureImage : Opens (TauCeti.puncturedSpace ℂ) :=
  cylinderPunctureDisk.comap ⟨wholeCylinderPlane.symm, wholeCylinderPlane.symm.continuous⟩

private def punctureImageInPlane : Opens ℂ :=
  ⟨Subtype.val '' (punctureImage : Set (TauCeti.puncturedSpace ℂ)),
    (TauCeti.puncturedSpace ℂ).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ punctureImage.isOpen⟩

private theorem punctureImageInPlane_le : punctureImageInPlane ≤ TauCeti.puncturedSpace ℂ := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property

private theorem punctureImage_comap :
    punctureImageInPlane.comap ⟨Subtype.val, continuous_subtypeVal⟩ = punctureImage := by
  ext p
  change p.val ∈ Subtype.val '' (punctureImage : Set (TauCeti.puncturedSpace ℂ)) ↔ _
  exact ⟨fun ⟨q, hq, he⟩ ↦ (Subtype.ext he : q = p) ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

private def punctureImageDiffeomorph :
    punctureImage ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ punctureImageInPlane where
  toFun p := ⟨p.val.val, ⟨p.val, p.property, rfl⟩⟩
  invFun z :=
    let p : TauCeti.puncturedSpace ℂ := ⟨z.val, punctureImageInPlane_le z.property⟩
    have hp : p ∈ punctureImageInPlane.comap ⟨Subtype.val, continuous_subtypeVal⟩ := z.property
    ⟨p, punctureImage_comap ▸ hp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff punctureImageInPlane _).mp
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : punctureImage ↦ p.val.val)
    exact contMDiff_subtypeVal.comp contMDiff_subtypeVal
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff punctureImage _).mp
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (TauCeti.puncturedSpace ℂ) _).mp
    exact contMDiff_subtypeVal

private def diskCylinderPlane :
    cylinderPunctureDisk ≃ₘ⟮torusModel, 𝓘(ℝ, ℂ)⟯ punctureImageInPlane :=
  (wholeCylinderPlane.subtype (U := cylinderPunctureDisk) (V := punctureImage)
    (fun z ↦ by
      change z ∈ cylinderPunctureDisk ↔
        wholeCylinderPlane.symm (wholeCylinderPlane z) ∈ cylinderPunctureDisk
      rw [Diffeomorph.symm_apply_apply])).trans punctureImageDiffeomorph

/-- The complex end coordinate obtained by filling the puncture in the raw pants.
Its domain includes the center of the half-angle disk. -/
def rawExternalEndDisk (horizontal : Bool) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ roundDiskOpen ℂ :=
  let e : TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ punctureImageInPlane ℂ :=
    TauCeti.SmoothEmbedding.ofOpens punctureImageInPlane
  let f := e.compDiffeomorph
    ((punctureDiskDiffeomorph.symm.trans (punctureDiskCylinder horizontal)).trans diskCylinderPlane)
  f.transDiffeomorph externalEndAffine

private theorem rawExternalEndDisk_val (horizontal : Bool) (w : roundDiskOpen) :
    let z := (punctureDiskCylinder horizontal (punctureDiskDiffeomorph.symm w)).val
    rawExternalEndDisk horizontal w = (1 - (wholeCylinderPlane z).val) / 2 := by
  let z := (punctureDiskCylinder horizontal (punctureDiskDiffeomorph.symm w)).val
  change (-1 / 2 : ℝ) • (wholeCylinderPlane z).val + 1 / 2 = (1 - (wholeCylinderPlane z).val) / 2
  rw [Complex.real_smul]
  push_cast
  ring

private def halfAngleOrdinate (s : ℝ) : ℝ :=
  s * Real.sqrt (2 - s ^ 2)

private def endCircleCoord (s : ℝ) : ℂ :=
  ↑(1 - s ^ 2 : ℝ) + (halfAngleOrdinate s : ℂ) * Complex.I

private def endRadialCoord (s : ℝ) : ℂ :=
  Real.exp (-halfAngleOrdinate s / (2 - s ^ 2))

/-- The explicit exterior end coordinate in the ordered half-angle disk. -/
def exteriorEndFormula (z : ℂ) : ℂ :=
  (1 / 2 : ℝ) • (1 - endRadialCoord z.im * endCircleCoord z.re)

@[simp] theorem exteriorEndFormula_zero : exteriorEndFormula 0 = 0 := by
  norm_num [exteriorEndFormula, endRadialCoord, endCircleCoord, halfAngleOrdinate]

private theorem hasDerivAt_square_zero : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
  change HasDerivAt ((id : ℝ → ℝ) ^ 2) 0 0
  simpa using (hasDerivAt_id (0 : ℝ)).pow 2

private theorem hasDerivAt_halfAngleOrdinate :
    HasDerivAt halfAngleOrdinate (Real.sqrt 2) 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub hasDerivAt_square_zero
  have hs := hd.sqrt (by norm_num : (2 : ℝ) - 0 ^ 2 ≠ 0)
  change HasDerivAt ((id : ℝ → ℝ) * (fun y ↦ Real.sqrt (2 - y ^ 2))) (Real.sqrt 2) 0
  simpa using (hasDerivAt_id (0 : ℝ)).mul hs

private theorem hasDerivAt_endRadialCoord :
    HasDerivAt endRadialCoord (-(Real.sqrt 2 : ℂ) / 2) 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub hasDerivAt_square_zero
  have ht := hasDerivAt_halfAngleOrdinate.neg.div hd (by norm_num : (2 : ℝ) - 0 ^ 2 ≠ 0)
  have he := (Real.hasDerivAt_exp _).comp 0 ht
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 he using 1
  · ext z
    rfl
  · norm_num [halfAngleOrdinate, Function.comp_apply, Pi.div_apply, Pi.neg_apply, Pi.sub_apply]
    ring

private theorem hasDerivAt_endCircleCoord :
    HasDerivAt endCircleCoord ((Real.sqrt 2 : ℂ) * Complex.I) 0 := by
  have hr := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hasDerivAt_square_zero
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_halfAngleOrdinate
  convert hc.add (hs.mul_const Complex.I) using 1
  · ext z
    simp [endCircleCoord]
  · norm_num

private def exteriorJacobian : ℂ →L[ℝ] ℂ :=
  (-(1 / 2) : ℝ) •
    (Complex.imCLM.smulRight (-(Real.sqrt 2 : ℂ) / 2) +
      Complex.reCLM.smulRight ((Real.sqrt 2 : ℂ) * Complex.I))

private theorem exteriorEndFormula_hasFDerivAt :
    HasFDerivAt exteriorEndFormula exteriorJacobian 0 := by
  have hr : HasDerivAt endRadialCoord (-(Real.sqrt 2 : ℂ) / 2) ((0 : ℂ).im) :=
    hasDerivAt_endRadialCoord
  have hc : HasDerivAt endCircleCoord ((Real.sqrt 2 : ℂ) * Complex.I) ((0 : ℂ).re) :=
    hasDerivAt_endCircleCoord
  have hRe := hc.hasFDerivAt.comp (0 : ℂ) Complex.reCLM.hasFDerivAt
  have hIm := hr.hasFDerivAt.comp (0 : ℂ) Complex.imCLM.hasFDerivAt
  have h := ((hIm.mul hRe).const_sub 1).const_smul (1 / 2 : ℝ)
  change HasFDerivAt exteriorEndFormula
    ((1 / 2 : ℝ) •
      -((endRadialCoord (Complex.im 0)) •
          (ContinuousLinearMap.toSpanSingleton ℝ ((Real.sqrt 2 : ℂ) * Complex.I)).comp
            Complex.reCLM +
        (endCircleCoord (Complex.re 0)) •
          (ContinuousLinearMap.toSpanSingleton ℝ (-(Real.sqrt 2 : ℂ) / 2)).comp
            Complex.imCLM)) 0 at h
  have hj : exteriorJacobian = (1 / 2 : ℝ) •
      -((endRadialCoord (Complex.im 0)) •
          (ContinuousLinearMap.toSpanSingleton ℝ ((Real.sqrt 2 : ℂ) * Complex.I)).comp
            Complex.reCLM +
        (endCircleCoord (Complex.re 0)) •
          (ContinuousLinearMap.toSpanSingleton ℝ (-(Real.sqrt 2 : ℂ) / 2)).comp
            Complex.imCLM) := by
    ext z
    simp [exteriorJacobian, endRadialCoord, endCircleCoord, halfAngleOrdinate]
  exact hj.symm ▸ h

/-- The exterior end coordinate is positively oriented at its center. -/
theorem exteriorEndFormula_det_pos : 0 < (fderiv ℝ exteriorEndFormula 0).det := by
  rw [exteriorEndFormula_hasFDerivAt.fderiv]
  change 0 < LinearMap.det exteriorJacobian.toLinearMap
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [exteriorJacobian, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


private theorem exteriorEndFormula_plane_readout (u : Circle) (v : slitCircle) (x y : ℝ)
    (hu : (u : ℂ) = ⟨x ^ 2 - 1, halfAngleOrdinate x⟩)
    (hv : (v.val : ℂ) = ⟨y ^ 2 - 1, halfAngleOrdinate y⟩) :
    (1 - (wholeCylinderPlane (u, v)).val) / 2 = exteriorEndFormula ⟨x, y⟩ := by
  have hc : (((-1 : Circle) * u⁻¹ : Circle) : ℂ) = endCircleCoord x := by
    rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one, Circle.coe_inv_eq_conj, hu]
    apply Complex.ext <;> simp [endCircleCoord, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]
  have ht : orientedSlitAxis v = -halfAngleOrdinate y / (2 - y ^ 2) := by
    rw [orientedSlitAxis_apply, hv]
    congr 1
    ring
  rw [wholeCylinderPlane_val, ht, hc, Complex.real_smul]
  simp only [exteriorEndFormula, endRadialCoord, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The actual raw exterior end coordinate is the explicit analytic formula.
Swapping the torus coordinates interchanges the real and imaginary half-angle parameters. -/
theorem rawExternalEndDisk_formula (horizontal : Bool) (w : roundDiskOpen) :
    rawExternalEndDisk horizontal w =
      exteriorEndFormula (if horizontal then w.val else ⟨w.val.im, w.val.re⟩) := by
  rw [rawExternalEndDisk_val]
  have hc := punctureDiskDiffeomorph_symm_complex w
  cases horizontal
  · exact exteriorEndFormula_plane_readout _ _ _ _
      (congrArg (fun p : ℂ × ℂ ↦ p.2) hc) (congrArg (fun p : ℂ × ℂ ↦ p.1) hc)
  · exact exteriorEndFormula_plane_readout _ _ _ _
      (congrArg (fun p : ℂ × ℂ ↦ p.1) hc) (congrArg (fun p : ℂ × ℂ ↦ p.2) hc)


/-- The opened radius of an external parallel as a function of its collar level. -/
def openedExternalRadius (s : ℝ) : ℝ :=
  collapseRadius (Real.sqrt (1 / 2)) 1
    (Real.sqrt (1 / 2 + (externalHeightDiffeomorph s).val ^ 2))

theorem openedExternalRadius_continuous : Continuous openedExternalRadius :=
  (collapseRadius_contDiff _ _).continuous.comp
    ((continuous_const.add ((continuous_subtypeVal.comp externalHeightDiffeomorph.continuous).pow 2)).sqrt)

@[simp] theorem openedExternalRadius_zero : openedExternalRadius 0 = 0 := by
  have h : Real.sqrt (1 / 2 : ℝ) < 1 :=
    (Real.sqrt_lt' zero_lt_one).2 (by norm_num)
  rw [openedExternalRadius, externalHeightDiffeomorph_zero_val, zero_pow (by decide), add_zero]
  exact collapseRadius_at_inner h

theorem openedExternalRadius_pos {s : ℝ} (hs : 0 < s) : 0 < openedExternalRadius s := by
  have ha : Real.sqrt (1 / 2 : ℝ) < 1 :=
    (Real.sqrt_lt' zero_lt_one).2 (by norm_num)
  have hh : 0 < (externalHeightDiffeomorph s).val := by
    rw [externalHeightDiffeomorph_val]
    exact div_pos (Real.arctan_pos.mpr hs) (by positivity)
  have hr : Real.sqrt (1 / 2 : ℝ) <
      Real.sqrt (1 / 2 + (externalHeightDiffeomorph s).val ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (lt_add_of_pos_right _ (sq_pos_of_pos hh))
  exact (collapseRadius_at_inner ha) ▸
    (collapseRadius_strictMono (Real.sqrt_nonneg _) ha hr)

private def actualExternalAngle (horizontal : Bool) (u : Circle) : Circle :=
  if horizontal then u else u⁻¹

private def actualExternalLevel (horizontal : Bool) (s : ℝ) : ℝ :=
  if horizontal then s else -s

private theorem actualExternalLevel_sq (horizontal : Bool) (s : ℝ) :
    (externalHeightDiffeomorph (actualExternalLevel horizontal s)).val ^ 2 =
      (externalHeightDiffeomorph s).val ^ 2 := by
  cases horizontal <;> simp [actualExternalLevel, externalHeightDiffeomorph_val, Real.arctan_neg, neg_div]

private theorem actualExternalPoint_mem (horizontal : Bool) (u : Circle) {s : ℝ} (hs : 0 < s) :
    externalCuffCollar (actualExternalAngle horizontal u, actualExternalLevel horizontal s) ∈
      (roundedPantsChart horizontal).source := by
  apply mem_externalCuffCollar_pants
  have hp : 0 < Real.arctan s / (Real.pi / 2) :=
    div_pos (Real.arctan_pos.mpr hs) (by positivity)
  cases horizontal <;> simpa [sheetSign, actualExternalLevel, Real.arctan_neg, neg_div] using hp

/-- The external parallel on either pants at a positive distance into its signed sheet.
The angle is reversed on the negative sheet (X l.649–656). -/
def actualExternalPoint (horizontal : Bool) (u : Circle) {s : ℝ} (hs : 0 < s) :
    roundedPants horizontal :=
  let p := externalCuffCollar (actualExternalAngle horizontal u, actualExternalLevel horizontal s)
  let hp := (roundedPantsChart_mem_source horizontal p).mp (actualExternalPoint_mem horizontal u hs)
  ⟨⟨p, hp.1⟩, (mem_roundedPants horizontal _).mpr hp.2⟩

open StandardMarking in
/-- The external end parameter of the unadjusted pants along its actual annulus. -/
theorem actualExternalPoint_endCoord (horizontal : Bool) (u : Circle) {s : ℝ} (hs : 0 < s) :
    let p := actualExternalPoint horizontal u hs
    endCoord 2 (roundedPantsDiffeomorph horizontal p) =
      exteriorEndFormula ((if horizontal then 1 else Complex.I) • (openedExternalRadius s • (u : ℂ))) := by
  dsimp only
  let p := actualExternalPoint horizontal u hs
  let v := actualExternalAngle horizontal u
  let t := actualExternalLevel horizontal s
  let q := signedSheetDiffeomorph _ (sheetSign_sq horizontal) p.val
  let T := Real.sqrt (1 / 2 + (externalHeightDiffeomorph s).val ^ 2)
  have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
  obtain ⟨z, hz, hzq⟩ := externalCuffCollar_disk v t
  have hz' : z.val = T • (v : ℂ) := by
    rw [hz, actualExternalLevel_sq]
  have hzn : ‖z.val‖ = T := by
    rw [hz', norm_smul, Real.norm_of_nonneg hT.le, Circle.norm_coe, mul_one]
  let a := punctureDiskDiffeomorph.symm z
  have haq : a.val = q.val := hzq.symm
  obtain ⟨w, hw, hq⟩ := cutTorusDiffeomorph_symm_in_disk q a haq
  have hw' : w.val = openedExternalRadius s • (v : ℂ) := by
    rw [Diffeomorph.apply_symm_apply, hzn, hz', smul_smul, div_mul_cancel₀ _ hT.ne'] at hw
    exact hw
  have hcyl := roundedPantsCylinder_coords horizontal p
  change (_, _) = selfAxes horizontal (cutTorusDiffeomorph.symm q).val at hcyl
  rw [hq] at hcyl
  have hmatch : (roundedPantsCylinder horizontal p).val =
      (punctureDiskCylinder horizontal (punctureDiskDiffeomorph.symm w)).val :=
    Prod.ext (congrArg (fun p : Circle × Circle ↦ p.1) hcyl)
      (Subtype.ext (congrArg (fun p : Circle × Circle ↦ p.2) hcyl))
  have hre : endCoord 2 (roundedPantsDiffeomorph horizontal p) = rawExternalEndDisk horizontal w := by
    change (2 * (puncturedCylinderDiffeomorph (roundedPantsCylinder horizontal p)).val)⁻¹ = _
    rw [puncturedCylinderDiffeomorph_val]
    rw [← wholeCylinderPlane_val, hmatch, rawExternalEndDisk_val]
    simp [div_eq_mul_inv, mul_comm]
  rw [hre, rawExternalEndDisk_formula, hw']
  cases horizontal
  · congr 1
    apply Complex.ext <;>
      simp [v, actualExternalAngle, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  · simp [v, actualExternalAngle]


private def externalDiskEmbedding {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hR : R < Real.sqrt 2) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ℂ ℂ :=
  let d := StandardMarking.radialDiskEmbedding hr h
  let e := d.codRestrict roundDiskOpen
    (fun z ↦ mem_ball_zero_iff.mpr ((StandardMarking.radialDiskEmbedding_norm_lt hr h z).trans hR))
  (rawExternalEndDisk true).compLocalDiffeomorph e
    (e.isLocalDiffeomorph rfl (by simp)) e.isSmoothEmbedding.isEmbedding

private theorem externalDiskEmbedding_val {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hR : R < Real.sqrt 2) (z : ℂ) :
    externalDiskEmbedding hr h hR z = exteriorEndFormula (StandardMarking.radialDiskEmbedding hr h z) := by
  rw [externalDiskEmbedding, TauCeti.SmoothEmbedding.compLocalDiffeomorph_apply,
    rawExternalEndDisk_formula]
  rfl

private theorem externalDiskEmbedding_det_pos {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hR : R < Real.sqrt 2) : 0 < (fderiv ℝ (externalDiskEmbedding hr h hR) 0).det := by
  let d := StandardMarking.radialDiskEmbedding hr h
  have hd : DifferentiableAt ℝ d 0 :=
    (StandardMarking.radialDiskEmbedding_hasFDerivAt_zero hr h).differentiableAt
  have hd₀ : d 0 = 0 := StandardMarking.radialDiskEmbedding_zero hr h
  have he : DifferentiableAt ℝ exteriorEndFormula (d 0) := by
    rw [hd₀]
    exact exteriorEndFormula_hasFDerivAt.differentiableAt
  have hv : (externalDiskEmbedding hr h hR : ℂ → ℂ) = exteriorEndFormula ∘ d :=
    funext (externalDiskEmbedding_val hr h hR)
  rw [hv, fderiv_comp _ he hd, hd₀]
  change 0 < LinearMap.det ((fderiv ℝ exteriorEndFormula 0).toLinearMap.comp
    (fderiv ℝ d 0).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos exteriorEndFormula_det_pos (StandardMarking.radialDiskEmbedding_det_pos hr h)

private def externalInputUnit (horizontal : Bool) : Circle :=
  if horizontal then 1 else ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private def externalDiskRotation (horizontal : Bool) :
    ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  (rotation (externalInputUnit horizontal)).toContinuousLinearEquiv.toDiffeomorph

private theorem externalDiskRotation_val (horizontal : Bool) (z : ℂ) :
    externalDiskRotation horizontal z = (externalInputUnit horizontal : ℂ) * z := by
  rfl

private theorem externalDiskRotation_det (horizontal : Bool) :
    (fderiv ℝ (externalDiskRotation horizontal) 0).det = 1 := by
  let R := (rotation (externalInputUnit horizontal)).toContinuousLinearEquiv
  have h : HasFDerivAt (externalDiskRotation horizontal) R.toContinuousLinearMap 0 :=
    R.toContinuousLinearMap.hasFDerivAt
  rw [h.fderiv]
  exact det_rotation _

private theorem exists_smallExternalRadius :
    ∃ (R s : ℝ), 0 < R ∧ R < Real.sqrt 2 ∧ 0 < s ∧ openedExternalRadius s < R ∧
      ∀ z : ℂ, ‖z‖ < R → ‖exteriorEndFormula z‖ < 1 / 3 := by
  obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.mp
    exteriorEndFormula_hasFDerivAt.continuousAt (1 / 3) (by norm_num)
  let R := min δ 1
  have hR : 0 < R := lt_min hδ zero_lt_one
  have hR' : R < Real.sqrt 2 := (min_le_right _ _).trans_lt
    ((Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num))
  obtain ⟨ε, hε, hr⟩ := Metric.continuousAt_iff.mp openedExternalRadius_continuous.continuousAt R hR
  let s := ε / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : openedExternalRadius s < R := by
    have hh := hr (x := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]
      dsimp [s]
      linarith)
    simpa only [openedExternalRadius_zero, Real.dist_eq, sub_zero,
      abs_of_pos (openedExternalRadius_pos hs)] using hh
  refine ⟨R, s, hR, hR', hs, hsr, fun z hz ↦ ?_⟩
  simpa only [exteriorEndFormula_zero, dist_zero_right] using
    hF (x := z) (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))


open StandardMarking in
/-- The external radius can be chosen simultaneously for both sheets. The six specified
parallels then have their exact oriented planar markings (X l.624–632, l.649–656). -/
theorem exists_normalizedRoundedPants :
    ∃ (s : ℝ) (hs : 0 < s), ∀ horizontal : Bool,
      ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
        (∀ (r : Fin 2) (u : Circle),
          endCoord r.castSucc (e (roundedPantsDiffeomorph horizontal
            (roundedPantsSelfLeg horizontal r u))) = (1 / 4 : ℝ) • (u : ℂ)) ∧
        ∀ u : Circle,
          endCoord 2 (e (roundedPantsDiffeomorph horizontal
            (actualExternalPoint horizontal u hs))) = (1 / 4 : ℝ) • (u : ℂ) := by
  obtain ⟨R, s, hR, hR', hs, hsR, hF⟩ := exists_smallExternalRadius
  let r := openedExternalRadius s
  have hr : 0 < r := openedExternalRadius_pos hs
  let f₀ := externalDiskEmbedding hr hsR hR'
  let g := radialDiskEmbedding (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨s, hs, fun horizontal ↦ ?_⟩
  let ρ := externalDiskRotation horizontal
  let f := f₀.compDiffeomorph ρ
  have hρ₀ : ρ 0 = 0 := by simp [ρ, externalDiskRotation_val]
  have hf : range f ⊆ Metric.ball 0 (1 / 3) := by
    rintro _ ⟨w, rfl⟩
    rw [TauCeti.SmoothEmbedding.compDiffeomorph_apply, externalDiskEmbedding_val]
    exact mem_ball_zero_iff.mpr (hF _ (radialDiskEmbedding_norm_lt hr hsR _))
  have hg : range g ⊆ Metric.ball 0 (1 / 3) := by
    rintro _ ⟨w, rfl⟩
    exact mem_ball_zero_iff.mpr (radialDiskEmbedding_norm_lt _ _ _)
  have hf₀ : f 0 = 0 := by
    rw [TauCeti.SmoothEmbedding.compDiffeomorph_apply, hρ₀, externalDiskEmbedding_val,
      radialDiskEmbedding_zero, exteriorEndFormula_zero]
  have hfdet : 0 < (fderiv ℝ f 0).det := by
    have hd : DifferentiableAt ℝ f₀ (ρ 0) :=
      (f₀.contMDiff.contDiff.differentiable (by simp)).differentiableAt
    have he : DifferentiableAt ℝ ρ 0 :=
      (ρ.contMDiff.contDiff.differentiable (by simp)).differentiableAt
    rw [TauCeti.SmoothEmbedding.coe_compDiffeomorph, fderiv_comp _ hd he, hρ₀]
    change 0 < LinearMap.det ((fderiv ℝ f₀ 0).toLinearMap.comp (fderiv ℝ ρ 0).toLinearMap)
    rw [LinearMap.det_comp]
    change 0 < (fderiv ℝ f₀ 0).det * (fderiv ℝ (externalDiskRotation horizontal) 0).det
    rw [externalDiskRotation_det, mul_one]
    exact externalDiskEmbedding_det_pos hr hsR hR'
  obtain ⟨eExt, heExt, heExtFix⟩ := exists_pantsEndAdjustment_matching 2 f g hf hg hf₀
    (radialDiskEmbedding_zero _ _)
    (mul_pos hfdet (radialDiskEmbedding_det_pos _ _)) (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨eSelf, heSelf, heSelfFix⟩ := exists_selfNormalizedPants horizontal
  refine ⟨eSelf.trans eExt, fun k u ↦ ?_, fun u ↦ ?_⟩
  · let z := roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal k u)
    change endCoord k.castSucc (eExt (eSelf z)) = _
    have hinner : endCoord k.castSucc (eSelf z) ∈ endDisk := by
      rw [heSelf k u]
      change 0 < ‖(1 / 4 : ℝ) • (u : ℂ)‖ ∧ ‖(1 / 4 : ℝ) • (u : ℂ)‖ < 1 / 3
      norm_num [norm_smul]
    rw [heExtFix _ (fun h₂ ↦ endCoords_disjoint (eSelf z).property
      (Fin.ne_of_lt (Fin.castSucc_lt_last k)) ⟨hinner, h₂⟩)]
    exact heSelf k u
  · let z := roundedPantsDiffeomorph horizontal (actualExternalPoint horizontal u hs)
    have hz : endCoord 2 z = f (u : ℂ) := by
      rw [actualExternalPoint_endCoord, TauCeti.SmoothEmbedding.compDiffeomorph_apply,
        externalDiskRotation_val, externalDiskEmbedding_val, ← Circle.coe_mul,
        radialDiskEmbedding_circle]
      cases horizontal
      · simp only [Bool.false_eq_true, ite_false, externalInputUnit, Complex.real_smul, Circle.coe_mul]
        congr 1
        change Complex.I * ((r : ℂ) * u) = (r : ℂ) * (Complex.I * u)
        exact mul_left_comm _ _ _
      · simp [externalInputUnit, r]
    have hzDisk : endCoord 2 z ∈ endDisk := ⟨norm_pos_iff.mpr (endCoord_ne_zero _ z.property),
      mem_ball_zero_iff.mp (by rw [hz]; exact hf (mem_range_self _))⟩
    have hu : (u : ℂ) ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u)
    change endCoord 2 (eExt (eSelf z)) = _
    rw [heSelfFix _ hzDisk]
    exact (heExt (u : ℂ) hu ⟨z, hzDisk⟩ hz).trans (radialDiskEmbedding_circle _ _ u)


end

end ExoticS4.KnotBar.ProductBar
