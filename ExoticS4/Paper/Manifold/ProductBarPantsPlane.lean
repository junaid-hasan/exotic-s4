module

import all Mathlib.Geometry.Manifold.Diffeomorph

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
/-
Smooth planar coordinates on a twice-punctured cylinder.
-/
public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.Instances.Cylinder
public import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Planar coordinates on a slit torus with a puncture

Cutting along one coordinate circle gives a cylinder. Exponential polar
coordinates send its two ends to zero and infinity. The remaining puncture
maps to one. A fractional linear map then labels the two cylinder ends by
the finite punctures of the planar pants (X l.624–632 and l.652–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-- The circle slit at the positive real point. -/
def slitCircle : Opens Circle := ⟨{(1 : Circle)}ᶜ, isOpen_compl_singleton⟩

/-- The point opposite the cut, on the slit circle. -/
def slitCenter : slitCircle :=
  ⟨-1, fun h ↦ by
    have he := congrArg (fun u : Circle ↦ (u : ℂ).re) h
    norm_num at he⟩

@[simp] theorem slitCenter_val : slitCenter.val = (-1 : Circle) := by rfl

private theorem slitDenom_pos (u : slitCircle) : 0 < 1 - (u.val : ℂ).re := by
  have hu := Complex.re_le_norm (u.val : ℂ)
  rw [Circle.norm_coe] at hu
  refine sub_pos.mpr (lt_of_le_of_ne hu fun he ↦ u.property (Circle.ext ?_))
  have hi : (u.val : ℂ).im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re (u.val : ℂ)
    rw [Circle.norm_coe, he, sub_self] at hs
    exact pow_eq_zero_iff (n := 2) (by decide) |>.1 hs.symm
  exact Complex.ext (by simpa using he) (by simpa using hi)

private def orientedAxis (u : slitCircle) : ℝ :=
  -(u.val : ℂ).im / (1 - (u.val : ℂ).re)

private def fromOrientedAxis (t : ℝ) : ℂ :=
  ⟨(t ^ 2 - 1) / (t ^ 2 + 1), -(2 * t) / (t ^ 2 + 1)⟩

private theorem fromOrientedAxis_norm (t : ℝ) : ‖fromOrientedAxis t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change ((t ^ 2 - 1) / (t ^ 2 + 1)) * ((t ^ 2 - 1) / (t ^ 2 + 1)) +
    (-(2 * t) / (t ^ 2 + 1)) * (-(2 * t) / (t ^ 2 + 1)) = 1 ^ 2
  field_simp
  ring

private def fromOrientedAxisCircle (t : ℝ) : slitCircle :=
  ⟨⟨fromOrientedAxis t, mem_sphere_zero_iff_norm.mpr (fromOrientedAxis_norm t)⟩,
    fun h ↦ by
      have he := congrArg (fun u : Circle ↦ (u : ℂ).re) h
      change (t ^ 2 - 1) / (t ^ 2 + 1) = 1 at he
      linarith [(div_eq_iff (show (t ^ 2 + 1 : ℝ) ≠ 0 by positivity)).mp he]⟩

private theorem orientedAxis_contMDiff : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ orientedAxis := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : slitCircle ↦ (u.val : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_subtypeVal
  exact (Complex.imCLM.contDiff.contMDiff.comp h).neg.div₀
    (contMDiff_const.sub (Complex.reCLM.contDiff.contMDiff.comp h))
    (fun q ↦ (slitDenom_pos q).ne')

private theorem fromOrientedAxis_contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fromOrientedAxis := by
  have hpos (t : ℝ) : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 + 1) :=
    (contDiff_id.pow 2).add contDiff_const
  have hcis : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t ^ 2 - 1) / (t ^ 2 + 1),
      -(2 * t) / (t ^ 2 + 1))) :=
    (((contDiff_id.pow 2).sub contDiff_const).div h hpos).prodMk
      (((contDiff_const.mul contDiff_id).neg).div h hpos)
  exact (Complex.equivRealProdCLM.symm.contDiff.comp hcis).contMDiff

/-- The axial coordinate on the cylinder decreases across the slit, with the positive
normal side corresponding to the end at zero in exponential polar coordinates. -/
def orientedSlitAxis : slitCircle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ ℝ where
  toFun := orientedAxis
  invFun := fromOrientedAxisCircle
  left_inv u := by
    apply Subtype.ext
    apply Circle.ext
    have hs := Complex.sq_norm_sub_sq_re (u.val : ℂ)
    rw [Circle.norm_coe] at hs
    have hd := (slitDenom_pos u).ne'
    have ha : orientedAxis u ^ 2 + 1 = 2 / (1 - (u.val : ℂ).re) := by
      unfold orientedAxis
      field_simp [hd]
      nlinarith
    apply Complex.ext
    · change (orientedAxis u ^ 2 - 1) / (orientedAxis u ^ 2 + 1) = _
      rw [show orientedAxis u ^ 2 - 1 = 2 / (1 - (u.val : ℂ).re) - 2 by linarith, ha]
      field_simp [hd]
      ring
    · change -(2 * orientedAxis u) / (orientedAxis u ^ 2 + 1) = _
      rw [ha, orientedAxis]
      field_simp [hd]
  right_inv t := by
    change -(-(2 * t) / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = t
    field_simp
    ring
  contMDiff_toFun := orientedAxis_contMDiff
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff slitCircle _).mp
    (fromOrientedAxis_contMDiff.codRestrict_sphere
      (fun t ↦ mem_sphere_zero_iff_norm.mpr (fromOrientedAxis_norm t)))

theorem orientedSlitAxis_apply (u : slitCircle) :
    orientedSlitAxis u = -(u.val : ℂ).im / (1 - (u.val : ℂ).re) := by rfl

@[simp] theorem orientedSlitAxis_center : orientedSlitAxis slitCenter = 0 := by
  simp [orientedSlitAxis_apply]

private def cylinderAngle : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun u := (-1 : Circle) * u⁻¹
  invFun u := (-1 : Circle) * u⁻¹
  left_inv u := by simp [mul_comm]
  right_inv u := by simp [mul_comm]
  contMDiff_toFun := contMDiff_const.mul contMDiff_id.inv
  contMDiff_invFun := contMDiff_const.mul contMDiff_id.inv

private def circlePolar :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  TauCeti.sphereProdRealDiffeomorph (V := ℂ) (n := 1)

private def cylinderPlane :
    (Circle × slitCircle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  let axis : (Circle × slitCircle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod 𝓘(ℝ)⟯
      (Circle × ℝ) :=
    { toEquiv := cylinderAngle.toEquiv.prodCongr orientedSlitAxis.toEquiv
      contMDiff_toFun := (cylinderAngle.contMDiff.comp contMDiff_fst).prodMk
        (orientedSlitAxis.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (cylinderAngle.symm.contMDiff.comp contMDiff_fst).prodMk
        (orientedSlitAxis.symm.contMDiff.comp contMDiff_snd) }
  axis.trans circlePolar

/-- The same polar chart with the cylinder center included. -/
abbrev wholeCylinderPlane :
    (Circle × slitCircle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ TauCeti.puncturedSpace ℂ :=
  cylinderPlane

/-- The exponential polar chart before removing the cylinder center. -/
theorem wholeCylinderPlane_val (q : Circle × slitCircle) :
    (wholeCylinderPlane q).val =
      Real.exp (orientedSlitAxis q.2) • ((-1 : Circle) * q.1⁻¹ : Circle).val := by
  exact TauCeti.coe_sphereProdRealDiffeomorph_apply
    (((-1 : Circle) * q.1⁻¹), orientedSlitAxis q.2)

/-- The punctured cylinder obtained after slitting the torus. -/
def puncturedCylinder : Opens (Circle × slitCircle) :=
  ⟨{((-1 : Circle), slitCenter)}ᶜ, isOpen_compl_singleton⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderPlane_center : (cylinderPlane (-1, slitCenter)).val = 1 := by
  rw [wholeCylinderPlane_val]
  rw [orientedSlitAxis_center, Real.exp_zero, one_smul]
  change ((-1 : Circle) * (-1 : Circle)⁻¹ : Circle).val = 1
  simp

private theorem mem_cylinderPlane_iff (q : Circle × slitCircle) :
    q ∈ puncturedCylinder ↔ (cylinderPlane q).val ≠ 1 := by
  change q ≠ (-1, slitCenter) ↔ _
  rw [← cylinderPlane_center]
  exact not_congr ⟨congrArg (fun x ↦ (cylinderPlane x).val),
    fun h ↦ cylinderPlane.injective (Subtype.ext h)⟩

private theorem planeInterior_le : StandardMarking.planarPants ≤ puncturedSpace ℂ :=
  fun _ hz ↦ mem_puncturedSpace.mpr hz.1

private instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

/-- The parameter change (z \mapsto 1/(1-z)) sends the two self ends to the
two finite punctures and the central puncture to the end at infinity. -/
def pantsMobius : StandardMarking.planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
    StandardMarking.planarPants where
  toFun z := ⟨(1 - z.val)⁻¹, inv_ne_zero (sub_ne_zero.mpr z.property.2.symm), fun h ↦
    z.property.1 (by simpa using sub_eq_self.mp (inv_eq_one.mp h))⟩
  invFun z := ⟨1 - z.val⁻¹, fun h ↦ z.property.2 (inv_eq_one.mp (sub_eq_zero.mp h).symm),
    fun h ↦ (inv_ne_zero z.property.1) (by simpa using sub_eq_self.mp h)⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff StandardMarking.planarPants _).1
    ((contMDiff_const.sub contMDiff_subtypeVal).inv₀ fun z ↦ sub_ne_zero.mpr z.property.2.symm)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff StandardMarking.planarPants _).1
    (contMDiff_const.sub (contMDiff_subtypeVal.inv₀ fun z ↦ z.property.1))

/-- The slit cylinder minus its center has smooth planar pants coordinates
(X l.624–632, l.652–656). -/
def puncturedCylinderDiffeomorph : puncturedCylinder ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯
    StandardMarking.planarPants :=
  (cylinderPlane.subtype (V := StandardMarking.planarPants.comap
    ⟨Subtype.val, continuous_subtypeVal⟩) (fun q ↦
      (mem_cylinderPlane_iff q).trans (and_iff_right (mem_puncturedSpace.mp
        (cylinderPlane q).property)).symm)).trans
    ((Diffeomorph.nestedOpen planeInterior_le).trans pantsMobius)

/-- The slit-cylinder parametrization in the ordered circle and axial coordinates. -/
theorem puncturedCylinderDiffeomorph_val (q : puncturedCylinder) :
    (puncturedCylinderDiffeomorph q).val =
      (1 - Real.exp (orientedSlitAxis q.val.2) • ((-1 : Circle) * q.val.1⁻¹ : Circle).val)⁻¹ := by
  simp only [puncturedCylinderDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.nestedOpen_apply, pantsMobius, Diffeomorph.subtype_apply_coe,
    wholeCylinderPlane_val]
  rfl


end

end ExoticS4.KnotBar.ProductBar
