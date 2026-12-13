module

public import ExoticS4.Paper.Manifold.CableSeamSixProduct
public import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Lifting the cable orbit comparison

A base map of the form `a ↦ a μ(a)` with a continuous nonvanishing multiplier
lifts across the exceptional core. The phase of the multiplier goes into the
annular coordinate, so the lift uses only a positive real square root
(X l.619–623, 646–647).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The B orbit disk with its ordinary puncture and its cone point retained. -/
def LeftOrbit : TopologicalSpace.Opens ℂ :=
  ⟨{a | ‖a‖ < (3 / 2 : ℝ) ^ 2 ∧ a ≠ 1},
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)⟩

/-- The C orbit disk with its ordinary puncture and its cone point retained. -/
def RightOrbit : TopologicalSpace.Opens ℂ :=
  ⟨{a | ‖a - 1‖ < (3 / 2 : ℝ) ∧ a ≠ 2},
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)⟩

/-- Orbit projection on the full normalized B section. -/
def leftOrbitMap : C(LeftSection, LeftOrbit) :=
  ⟨fun p ↦ ⟨sectionOrbit p.val, p.property⟩,
    (continuous_sectionOrbit.comp continuous_subtypeVal).subtype_mk _⟩

/-- Orbit projection on the full normalized C section. -/
def rightOrbitMap : C(Section, RightOrbit) :=
  ⟨fun p ↦ ⟨sectionOrbit p.val, p.property⟩,
    (continuous_sectionOrbit.comp continuous_subtypeVal).subtype_mk _⟩

/-- A base comparison whose ratio to the orbit coordinate extends over the cone point. -/
structure OrbitMatch where
  /-- The chosen comparison of the B and C orbit disks. -/
  base : LeftOrbit ≃ₜ RightOrbit
  /-- The ratio of the matched orbit coordinate to the B coordinate. -/
  factor : C(LeftOrbit, ℂ)
  /-- The lift uses a positive square-root of the modulus of this factor. -/
  factor_ne_zero : ∀ a, factor a ≠ 0
  /-- The factor agrees with the base comparison across both ordinary ends. -/
  base_eq : ∀ a, (base a).val = a.val * factor a

namespace OrbitMatch

variable (M : OrbitMatch)

private def scale : C(LeftOrbit, ℂ) :=
  ⟨fun a ↦ (Real.sqrt ‖M.factor a‖ : ℂ),
    Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp M.factor.continuous.norm)⟩

private def angle : C(LeftOrbit, Circle) :=
  ⟨fun a ↦ PantsShear.circlePhase (M.factor a) (M.factor_ne_zero a),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous M.factor.continuous
      M.factor_ne_zero).subtype_mk _⟩

private theorem scale_ne_zero (a : LeftOrbit) : M.scale a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (M.factor_ne_zero a))).ne'

private theorem scale_angle (a : LeftOrbit) :
    M.scale a ^ 2 * (M.angle a : ℂ) = M.factor a := by
  change (Real.sqrt ‖M.factor a‖ : ℂ) ^ 2 * (M.factor a / (‖M.factor a‖ : ℂ)) =
    M.factor a
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (M.factor_ne_zero a)).ne']

private def liftPoint (p : LeftSection) : ℂ × Circle :=
  let a := leftOrbitMap p
  (p.val.1 * M.scale a, p.val.2 * M.angle a)

private def lowerPoint (p : Section) : ℂ × Circle :=
  let a := M.base.symm (rightOrbitMap p)
  (p.val.1 / M.scale a, p.val.2 / M.angle a)

private theorem liftPoint_orbit (p : LeftSection) :
    sectionOrbit (M.liftPoint p) = (M.base (leftOrbitMap p)).val := by
  let a := leftOrbitMap p
  simp only [M.base_eq, liftPoint, sectionOrbit, Circle.coe_mul]
  change (p.val.1 * M.scale a) ^ 2 * ((p.val.2 : ℂ) * (M.angle a : ℂ)) =
    a.val * M.factor a
  rw [← M.scale_angle]
  change (p.val.1 * M.scale a) ^ 2 * ((p.val.2 : ℂ) * (M.angle a : ℂ)) =
    (p.val.1 ^ 2 * (p.val.2 : ℂ)) * (M.scale a ^ 2 * (M.angle a : ℂ))
  ring

private theorem lowerPoint_orbit (p : Section) :
    sectionOrbit (M.lowerPoint p) = (M.base.symm (rightOrbitMap p)).val := by
  let a := M.base.symm (rightOrbitMap p)
  have h := M.base_eq a
  have hbase : M.base a = rightOrbitMap p := M.base.apply_symm_apply _
  rw [hbase, ← M.scale_angle] at h
  change p.val.1 ^ 2 * (p.val.2 : ℂ) = a.val * (M.scale a ^ 2 * (M.angle a : ℂ)) at h
  change (p.val.1 / M.scale a) ^ 2 * ((p.val.2 / M.angle a : Circle) : ℂ) = a.val
  rw [Circle.coe_div]
  have hd := (div_eq_iff (mul_ne_zero (pow_ne_zero _ (M.scale_ne_zero a))
    (M.angle a).coe_ne_zero)).mpr h
  simpa only [div_pow, div_mul_div_comm] using hd

/-- Lift the chosen base comparison through the two weighted cable sections,
including the two exceptional circles. -/
def sectionHomeomorph : LeftSection ≃ₜ Section where
  toFun p := ⟨M.liftPoint p, by
    change sectionOrbit (M.liftPoint p) ∈ RightOrbit
    rw [M.liftPoint_orbit]
    exact (M.base (leftOrbitMap p)).property⟩
  invFun p := ⟨M.lowerPoint p, by
    change sectionOrbit (M.lowerPoint p) ∈ LeftOrbit
    rw [M.lowerPoint_orbit]
    exact (M.base.symm (rightOrbitMap p)).property⟩
  left_inv p := by
    let q : Section := ⟨M.liftPoint p, by
      change sectionOrbit (M.liftPoint p) ∈ RightOrbit
      rw [M.liftPoint_orbit]
      exact (M.base (leftOrbitMap p)).property⟩
    have hq : rightOrbitMap q = M.base (leftOrbitMap p) := Subtype.ext (M.liftPoint_orbit p)
    apply Subtype.ext
    change (q.val.1 / M.scale (M.base.symm (rightOrbitMap q)),
      q.val.2 / M.angle (M.base.symm (rightOrbitMap q))) = p.val
    rw [hq, Homeomorph.symm_apply_apply]
    simp [q, liftPoint, M.scale_ne_zero]
  right_inv q := by
    let p : LeftSection := ⟨M.lowerPoint q, by
      change sectionOrbit (M.lowerPoint q) ∈ LeftOrbit
      rw [M.lowerPoint_orbit]
      exact (M.base.symm (rightOrbitMap q)).property⟩
    have hp : leftOrbitMap p = M.base.symm (rightOrbitMap q) := Subtype.ext (M.lowerPoint_orbit q)
    apply Subtype.ext
    change (p.val.1 * M.scale (leftOrbitMap p), p.val.2 * M.angle (leftOrbitMap p)) = q.val
    rw [hp]
    simp [p, lowerPoint, M.scale_ne_zero]
  continuous_toFun := by
    have hf : Continuous (fun p : LeftSection ↦ p.val) := continuous_subtypeVal
    have hb := leftOrbitMap.continuous
    exact (((continuous_fst.comp hf).mul (M.scale.continuous.comp hb)).prodMk
      ((continuous_snd.comp hf).mul (M.angle.continuous.comp hb))).subtype_mk _
  continuous_invFun := by
    have hf : Continuous (fun p : Section ↦ p.val) := continuous_subtypeVal
    have hb := M.base.symm.continuous.comp rightOrbitMap.continuous
    exact (((continuous_fst.comp hf).div (M.scale.continuous.comp hb)
      (fun p ↦ M.scale_ne_zero _)).prodMk
      ((continuous_snd.comp hf).mul ((M.angle.continuous.comp hb).inv))).subtype_mk _

/-- The lifted map reads the prescribed orbit change at every point of the section. -/
theorem sectionHomeomorph_orbit (p : LeftSection) :
    rightOrbitMap (M.sectionHomeomorph p) = M.base (leftOrbitMap p) :=
  Subtype.ext (M.liftPoint_orbit p)

/-- The lift preserves the phase of the transverse coordinate. On the regular
part this is the circle parameter for both ordinary matches (X l.605, 619–623). -/
theorem sectionHomeomorph_phase (p : LeftSection) :
    PantsShear.phase ((M.sectionHomeomorph p).val.1) = PantsShear.phase p.val.1 := by
  let s := Real.sqrt ‖M.factor (leftOrbitMap p)‖
  have hs : 0 < s :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (M.factor_ne_zero (leftOrbitMap p)))
  change PantsShear.phase (p.val.1 * (s : ℂ)) = PantsShear.phase p.val.1
  rw [PantsShear.phase, PantsShear.phase, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Complex.ofReal_mul]
  exact mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hs.ne')

theorem sectionHomeomorph_second_phase (p : LeftSection) :
    ((M.sectionHomeomorph p).val.2 : ℂ) =
      (p.val.2 : ℂ) * PantsShear.phase (M.factor (leftOrbitMap p)) :=
  Circle.coe_mul _ _

/-- The weighted fiber action in the normalized C convention (X l.620). -/
def weightedRotate (u : Circle) (p : ℂ × Circle) : ℂ × Circle :=
  ((u : ℂ) * p.1, (u ^ 2)⁻¹ * p.2)

theorem weightedRotate_orbit (u : Circle) (p : ℂ × Circle) :
    sectionOrbit (weightedRotate u p) = sectionOrbit p := by
  simp only [weightedRotate, sectionOrbit, mul_pow, Circle.coe_mul, Circle.coe_inv, Circle.coe_pow]
  have hu : (u : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ u.coe_ne_zero
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hu, one_mul]

/-- The orbit lift respects the weighted fiber action. In the B collar this
action is the reverse of the actual B regular rotation (X l.620–622). -/
theorem sectionHomeomorph_weightedRotate (u : Circle) (p : LeftSection) :
    let q : LeftSection := ⟨weightedRotate u p.val, by
      change sectionOrbit (weightedRotate u p.val) ∈ LeftOrbit
      rw [weightedRotate_orbit]
      exact p.property⟩
    (M.sectionHomeomorph q).val = weightedRotate u (M.sectionHomeomorph p).val := by
  intro q
  have hq : leftOrbitMap q = leftOrbitMap p := Subtype.ext (weightedRotate_orbit u p.val)
  change M.liftPoint q = weightedRotate u (M.liftPoint p)
  simp only [liftPoint, hq, weightedRotate]
  change (((u : ℂ) * p.val.1) * M.scale (leftOrbitMap p),
    ((u ^ 2)⁻¹ * p.val.2) * M.angle (leftOrbitMap p)) =
      ((u : ℂ) * (p.val.1 * M.scale (leftOrbitMap p)),
        (u ^ 2)⁻¹ * (p.val.2 * M.angle (leftOrbitMap p)))
  exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)

private abbrev diskModel := 𝓘(ℝ, ℂ)
private abbrev sectionModel := (𝓘(ℝ, ℂ)).prod (𝓡 1)

attribute [local instance] finrank_real_complex_fact'

private instance : ContMDiffMul diskModel ∞ ℂ where
  contMDiff_mul := by
    change ContMDiff ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℂ × ℂ ↦ p.1 * p.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff

private instance : ContMDiffInv₀ diskModel ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

theorem sectionOrbit_contMDiff (U : TopologicalSpace.Opens (ℂ × Circle)) :
    ContMDiff sectionModel diskModel ∞ (fun p : U ↦ sectionOrbit p.val) :=
  ((contMDiff_fst.comp contMDiff_subtypeVal).pow 2).mul
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      (contMDiff_snd.comp contMDiff_subtypeVal))

private theorem scale_contMDiff (hf : ContMDiff diskModel diskModel ∞ M.factor) :
    ContMDiff diskModel diskModel ∞ M.scale := by
  have hn : ContMDiff diskModel 𝓘(ℝ) ∞ (fun a ↦ ‖M.factor a‖) := by
    rw [← contMDiffOn_univ]
    exact ((contDiffOn_id : ContDiffOn ℝ ∞ (id : ℂ → ℂ) {z | z ≠ 0}).norm ℂ
      (fun _ hz ↦ hz)).contMDiffOn.comp hf.contMDiffOn (fun a _ ↦ M.factor_ne_zero a)
  exact Complex.ofRealCLM.contDiff.contMDiff.comp
    (hn.sqrt fun a ↦ norm_ne_zero_iff.mpr (M.factor_ne_zero a))

private theorem coe_angle_contMDiff (hf : ContMDiff diskModel diskModel ∞ M.factor) :
    ContMDiff diskModel diskModel ∞ (fun a ↦ (M.angle a : ℂ)) := by
  rw [← contMDiffOn_univ]
  exact PantsShear.contDiffOn_phase.contMDiffOn.comp hf.contMDiffOn
    (fun a _ ↦ M.factor_ne_zero a)

private theorem liftPoint_contMDiff (hf : ContMDiff diskModel diskModel ∞ M.factor) :
    ContMDiff sectionModel sectionModel ∞ M.liftPoint := by
  have hq : ContMDiff sectionModel diskModel ∞ leftOrbitMap :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff LeftOrbit _).mp (sectionOrbit_contMDiff LeftSection)
  have hval : ContMDiff sectionModel sectionModel ∞ (Subtype.val : LeftSection → ℂ × Circle) :=
    contMDiff_subtypeVal
  have hfirst : ContMDiff sectionModel diskModel ∞ (fun p ↦ (M.liftPoint p).1) :=
    (contMDiff_fst.comp hval).mul ((M.scale_contMDiff hf).comp hq)
  have hsnd : ContMDiff sectionModel diskModel ∞ (fun p ↦ ((M.liftPoint p).2 : ℂ)) :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      (contMDiff_snd.comp hval)).mul ((M.coe_angle_contMDiff hf).comp hq)
  exact hfirst.prodMk (hsnd.codRestrict_sphere (fun p ↦ (M.liftPoint p).2.property))

private theorem lowerPoint_contMDiff (hf : ContMDiff diskModel diskModel ∞ M.factor)
    (hInv : ContMDiff diskModel diskModel ∞ M.base.symm) :
    ContMDiff sectionModel sectionModel ∞ M.lowerPoint := by
  have hq : ContMDiff sectionModel diskModel ∞ rightOrbitMap :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff RightOrbit _).mp (sectionOrbit_contMDiff Section)
  have hbase := hInv.comp hq
  have hval : ContMDiff sectionModel sectionModel ∞ (Subtype.val : Section → ℂ × Circle) :=
    contMDiff_subtypeVal
  have hfirst : ContMDiff sectionModel diskModel ∞ (fun p ↦ (M.lowerPoint p).1) :=
    (contMDiff_fst.comp hval).div₀
      ((M.scale_contMDiff hf).comp hbase) (fun p ↦ M.scale_ne_zero _)
  have hsnd : ContMDiff sectionModel diskModel ∞ (fun p ↦ ((M.lowerPoint p).2 : ℂ)) := by
    change ContMDiff sectionModel diskModel ∞
      (fun p : Section ↦ ((p.val.2 / M.angle (M.base.symm (rightOrbitMap p)) : Circle) : ℂ))
    simp only [Circle.coe_div]
    exact ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      (contMDiff_snd.comp hval)).div₀ ((M.coe_angle_contMDiff hf).comp hbase)
      (fun _ ↦ (M.angle _).coe_ne_zero)
  exact hfirst.prodMk (hsnd.codRestrict_sphere (fun p ↦ (M.lowerPoint p).2.property))

/-- Smoothness of the base multiplier and inverse gives a smooth full section
match, including the exceptional core (X l.619–623, 646–647). -/
def sectionDiffeomorph (hf : ContMDiff diskModel diskModel ∞ M.factor)
    (hInv : ContMDiff diskModel diskModel ∞ M.base.symm) :
    LeftSection ≃ₘ⟮sectionModel, sectionModel⟯ Section where
  toEquiv := M.sectionHomeomorph.toEquiv
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff Section _).mp (M.liftPoint_contMDiff hf)
  contMDiff_invFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff LeftSection _).mp (M.lowerPoint_contMDiff hf hInv)

end OrbitMatch

end

end ExoticS4.KnotBar.CableBar
