/-
Smooth radial rescaling diffeomorphism and `TorusCap` embeddings for polygon cap collars.
-/
module

public import ExoticS4.Paper.Construction
public import ExoticS4.Paper.Manifold.PolygonAttachedExterior
public import ExoticS4.Paper.Manifold.CapExteriorMeridians

/-!
# Smooth radial rescaling and `TorusCap` construction

Rescales `E2` onto the open unit disk `PolygonCap.disk` by `x ↦ x / √(3 + ‖x‖²)`, sending
`{‖x‖ ≤ 1}` onto `{‖z‖ ≤ 1 / 2}`, and constructs `capOfCollar` and its exterior homeomorphism
for any four-cap closure `closedAttachedFour`.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonCap

/-- Linear isometry identifying `E2 = EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def e2ToComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, pow_two]

private theorem e2ToComplex_apply (x : E2) : e2ToComplex x = ⟨x 0, x 1⟩ := rfl

/-- Normal radius `r > 1` in `E2` corresponding to disk radius `ρ ∈ (1/2, 1)`
under the radial rescaling `x ↦ x / √(3 + ‖x‖²)`. -/
def rescaleRadius (ρ : ℝ) : ℝ :=
  Real.sqrt 3 * ρ / Real.sqrt (1 - ρ ^ 2)

/-- Any annular radius `ρ ∈ (1/2, 1)` maps to a radius strictly greater than `1` in `E2`. -/
theorem one_lt_rescaleRadius {ρ : ℝ} (hlo : 1 / 2 < ρ) (hhi : ρ < 1) :
    1 < rescaleRadius ρ := by
  have hρpos : 0 < ρ := by linarith
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hden
  rw [rescaleRadius, one_lt_div hsqrt]
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 < (Real.sqrt 3 * ρ) ^ 2 := by
    rw [Real.sq_sqrt hden.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  have hnonneg : 0 ≤ Real.sqrt 3 * ρ := mul_nonneg (Real.sqrt_nonneg _) hρpos.le
  nlinarith [sq_nonneg (Real.sqrt (1 - ρ ^ 2) - Real.sqrt 3 * ρ)]

private def radialForward (x : E2) : ℂ :=
  ((Real.sqrt (3 + ‖x‖ ^ 2))⁻¹ : ℝ) • e2ToComplex x

private def radialInverse (z : ℂ) : E2 :=
  (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) • e2ToComplex.symm z

private theorem radialForward_norm (x : E2) :
    ‖radialForward x‖ = ‖x‖ / Real.sqrt (3 + ‖x‖ ^ 2) := by
  rw [radialForward, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    e2ToComplex.norm_map, div_eq_inv_mul]

private theorem radialForward_mem_disk (x : E2) : radialForward x ∈ (disk : Set ℂ) := by
  change radialForward x ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, radialForward_norm]
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  rw [div_lt_one (Real.sqrt_pos.mpr hpos)]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private theorem radialInverse_radialForward (x : E2) :
    radialInverse (radialForward x) = x := by
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm : 1 - ‖radialForward x‖ ^ 2 = 3 / (3 + ‖x‖ ^ 2) := by
    rw [radialForward_norm, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  have hscale : Real.sqrt 3 * (Real.sqrt (1 - ‖radialForward x‖ ^ 2))⁻¹ =
      Real.sqrt (3 + ‖x‖ ^ 2) := by
    rw [hnorm, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), inv_div]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  rw [radialInverse, hscale, radialForward, map_smul, e2ToComplex.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ hsqrt.ne', one_smul]

private theorem radialForward_radialInverse {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    radialForward (radialInverse z) = z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsqrt : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hden
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : ‖radialInverse z‖ ^ 2 = 3 * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [radialInverse, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h3.le (inv_nonneg.mpr hsqrt.le)),
      e2ToComplex.symm.norm_map, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      inv_pow, Real.sq_sqrt hden.le]
    ring
  have hsum : 3 + ‖radialInverse z‖ ^ 2 = 3 / (1 - ‖z‖ ^ 2) := by
    rw [hnorm]
    field_simp [hden.ne']
    ring
  have hscale : (Real.sqrt (3 + ‖radialInverse z‖ ^ 2))⁻¹ *
      (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) = 1 := by
    rw [hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [h3.ne', hsqrt.ne']
  have h2 : e2ToComplex (radialInverse z) =
      (Real.sqrt 3 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) • z := by
    rw [radialInverse, map_smul, e2ToComplex.apply_symm_apply]
  rw [radialForward, h2, smul_smul, hscale, one_smul]

private theorem contDiff_radialForward : ContDiff ℝ ∞ radialForward := by
  have hsq : ContDiff ℝ ∞ (fun x : E2 ↦ 3 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hne : ∀ x : E2, 3 + ‖x‖ ^ 2 ≠ 0 := fun x ↦ by positivity
  have hsqrt : ContDiff ℝ ∞ (fun x : E2 ↦ Real.sqrt (3 + ‖x‖ ^ 2)) :=
    hsq.sqrt hne
  have hinv : ContDiff ℝ ∞ (fun x : E2 ↦ (Real.sqrt (3 + ‖x‖ ^ 2))⁻¹) :=
    hsqrt.inv fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact hinv.smul e2ToComplex.toContinuousLinearEquiv.contDiff

private theorem contDiffAt_radialInverse {z : ℂ} (hz : z ∈ (disk : Set ℂ)) :
    ContDiffAt ℝ ∞ radialInverse z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) z :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.sqrt (1 - ‖w‖ ^ 2)) z :=
    hsq.sqrt hden.ne'
  have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) z :=
    hsqrt.inv (Real.sqrt_pos.mpr hden).ne'
  exact (contDiffAt_const.mul hinv).smul
    e2ToComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt

/-- Smooth radial rescaling diffeomorphism from `E2` onto the open unit disk `PolygonCap.disk`,
given by `x ↦ x / √(3 + ‖x‖²)`. It maps the closed unit disk `{‖x‖ ≤ 1}` onto `{‖z‖ ≤ 1 / 2}`. -/
def radialDiskRescale : E2 ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ disk where
  toFun x := ⟨radialForward x, radialForward_mem_disk x⟩
  invFun z := radialInverse z.val
  left_inv x := radialInverse_radialForward x
  right_inv z := Subtype.ext (radialForward_radialInverse z.property)
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff disk _).mp contDiff_radialForward.contMDiff
  contMDiff_invFun := fun z ↦
    (contDiffAt_radialInverse z.property).contMDiffAt.comp z
      (contMDiff_subtypeVal (U := disk) z)

theorem radialDiskRescale_apply_val (x : E2) :
    (radialDiskRescale x : ℂ) = ((Real.sqrt (3 + ‖x‖ ^ 2))⁻¹ : ℝ) • e2ToComplex x := by rfl

theorem radialDiskRescale_norm_le_half_iff (x : E2) :
    ‖(radialDiskRescale x : ℂ)‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 := by
  change ‖radialForward x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1
  rw [radialForward_norm]
  have hpos : 0 < 3 + ‖x‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (3 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [div_le_iff₀ hsqrt]
  constructor
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ (1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) h 2
    rw [mul_pow, Real.sq_sqrt hpos.le] at hsq
    nlinarith [norm_nonneg x]
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ (1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      nlinarith [norm_nonneg x]
    have hnonneg : 0 ≤ 1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2) := by positivity
    nlinarith [sq_nonneg (‖x‖ - 1 / 2 * Real.sqrt (3 + ‖x‖ ^ 2))]

/-- On the circle of radius `rescaleRadius ρ` in `E2`, `radialDiskRescale` reproduces
the positive complex circle of radius `ρ`. -/
theorem radialDiskRescale_circle {ρ : ℝ} (hlo : 1 / 2 < ρ) (hhi : ρ < 1) (t : I) :
    (radialDiskRescale (WithLp.toLp 2 ![rescaleRadius ρ * (Circle.expLoop t : ℂ).re,
        rescaleRadius ρ * (Circle.expLoop t : ℂ).im]) : ℂ) =
      (Circle.expLoop t : ℂ) * (ρ : ℂ) := by
  have hρpos : 0 < ρ := by linarith
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hden
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let r := rescaleRadius ρ
  have hrpos : 0 < r := div_pos (mul_pos h3 hρpos) hsqrt
  let v : E2 := WithLp.toLp 2 ![r * (Circle.expLoop t : ℂ).re, r * (Circle.expLoop t : ℂ).im]
  have hv : e2ToComplex v = (r : ℂ) * (Circle.expLoop t : ℂ) := by
    apply Complex.ext <;> simp [e2ToComplex_apply, v]
  have hvnorm : ‖v‖ = r := by
    rw [← e2ToComplex.norm_map, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Circle.norm_coe, mul_one]
  have hsum : 3 + ‖v‖ ^ 2 = 3 / (1 - ρ ^ 2) := by
    rw [hvnorm]
    dsimp only [r, rescaleRadius]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hden.le]
    field_simp [hden.ne']
    ring
  rw [radialDiskRescale_apply_val, hv, Complex.real_smul]
  have hcoeff : (Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ * r = ρ := by
    rw [hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [r, rescaleRadius]
    field_simp [h3.ne', hsqrt.ne']
  calc (((Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ : ℝ) : ℂ) * ((r : ℂ) * (Circle.expLoop t : ℂ))
      = ((((Real.sqrt (3 + ‖v‖ ^ 2))⁻¹ * r : ℝ) : ℂ)) * (Circle.expLoop t : ℂ) := by
          push_cast; ring
    _ = (ρ : ℂ) * (Circle.expLoop t : ℂ) := by rw [hcoeff]
    _ = (Circle.expLoop t : ℂ) * (ρ : ℂ) := mul_comm _ _

/-- Product diffeomorphism `((Circle × Circle) × E2) ≃ₘ⟮𝓣, nativeModel⟯ Cap`
combining the identity on the torus with `radialDiskRescale` on the normal plane. -/
private def capRescaleNative :
    ((Circle × Circle) × E2) ≃ₘ⟮𝓣, nativeModel⟯ Cap where
  toEquiv := (Equiv.refl (Circle × Circle)).prodCongr radialDiskRescale.toEquiv
  contMDiff_toFun :=
    (contMDiff_id : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (id : Circle × Circle → Circle × Circle)).prodMap radialDiskRescale.contMDiff
  contMDiff_invFun :=
    (contMDiff_id : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (id : Circle × Circle → Circle × Circle)).prodMap radialDiskRescale.symm.contMDiff

/-- Smooth diffeomorphism `((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ PolygonCap.Cap`
transported to the common four-dimensional cap atlas `capChartedSpace`. -/
def capRescaleDiffeomorph :
    letI := capChartedSpace
    ((Circle × Circle) × E2) ≃ₘ⟮𝓣, 𝓡 4⟯ Cap :=
  letI := capChartedSpace
  capRescaleNative.trans capBridge.symm

theorem capRescaleDiffeomorph_apply (p : (Circle × Circle) × E2) :
    letI := capChartedSpace
    capRescaleDiffeomorph p = (p.1, radialDiskRescale p.2) :=
  capBridge_symm_apply (p.1, radialDiskRescale p.2)

/-- The closed unit normal disk `{‖p.2‖ ≤ 1}` maps onto `PolygonCap.capTruncation (1 / 2)`. -/
theorem capRescaleDiffeomorph_closedUnit_image :
    letI := capChartedSpace
    capRescaleDiffeomorph '' {p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1} =
      capTruncation (1 / 2) := by
  let _ := capChartedSpace
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [capRescaleDiffeomorph_apply]
    exact (radialDiskRescale_norm_le_half_iff p.2).mpr hp
  · intro hq
    refine ⟨capRescaleDiffeomorph.symm q, ?_, capRescaleDiffeomorph.apply_symm_apply q⟩
    have h := (radialDiskRescale_norm_le_half_iff (capRescaleDiffeomorph.symm q).2).mp
    have heq : capRescaleDiffeomorph (capRescaleDiffeomorph.symm q) = q :=
      capRescaleDiffeomorph.apply_symm_apply q
    rw [capRescaleDiffeomorph_apply] at heq
    have h2 : radialDiskRescale (capRescaleDiffeomorph.symm q).2 = q.2 :=
      congrArg Prod.snd heq
    exact h (h2.symm ▸ hq)

private theorem attached_isLocalDiffeomorph_inl {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] (C : Collar W) (h : C.IsSmooth) :
    letI := attachedChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inl C.chart) :=
  letI := capChartedSpace
  letI := capIsManifold
  OpenGlue.isLocalDiffeomorph_inl h.1 h.2

private theorem attached_isLocalDiffeomorph_inr {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] (C : Collar W) (h : C.IsSmooth) :
    letI := capChartedSpace
    letI := attachedChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (OpenGlue.inr C.chart) :=
  letI := capChartedSpace
  letI := capIsManifold
  OpenGlue.isLocalDiffeomorph_inr h.1 h.2

/-- Each cap inclusion into the four-cap attachment is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_includeCap {W : Type} [TopologicalSpace W] [Nonempty W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (hsmooth : ∀ j, (C j).IsSmooth) (j : Fin 4) :
    letI := capChartedSpace
    letI := attachedFourChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeCap C j) := by
  let _ := capChartedSpace
  let _ := capIsManifold
  let _ := attachedChartedSpace (C 0)
  let _ := attached_isManifold (C 0) (hsmooth 0).1 (hsmooth 0).2
  have h₁ (k : Fin 4) := liftCollar_isSmooth (C 0) (C k) (hsmooth 0) (hsmooth k)
  let _ := attachedChartedSpace (secondCollar C)
  let _ := attached_isManifold (secondCollar C) (h₁ 1).1 (h₁ 1).2
  have h₂ (k : Fin 4) := liftCollar_isSmooth (secondCollar C) (liftCollar (C 0) (C k))
    (h₁ 1) (h₁ k)
  let _ := attachedChartedSpace (thirdCollar C)
  let _ := attached_isManifold (thirdCollar C) (h₂ 2).1 (h₂ 2).2
  have h₃ := liftCollar_isSmooth (thirdCollar C)
    (liftCollar (secondCollar C) (liftCollar (C 0) (C 3))) (h₂ 2) (h₂ 3)
  let _ := attachedChartedSpace (fourthCollar C)
  have hl₁ := attached_isLocalDiffeomorph_inl (secondCollar C) (h₁ 1)
  have hl₂ := attached_isLocalDiffeomorph_inl (thirdCollar C) (h₂ 2)
  have hl₃ := attached_isLocalDiffeomorph_inl (fourthCollar C) h₃
  have hr₀ := attached_isLocalDiffeomorph_inr (C 0) (hsmooth 0)
  have hr₁ := attached_isLocalDiffeomorph_inr (secondCollar C) (h₁ 1)
  have hr₂ := attached_isLocalDiffeomorph_inr (thirdCollar C) (h₂ 2)
  have hr₃ := attached_isLocalDiffeomorph_inr (fourthCollar C) h₃
  fin_cases j
  · intro x
    exact ((hr₀ x).comp (hg := hl₁ _)).comp (hg := (hl₂ _).comp (hg := hl₃ _))
  · intro x
    exact (hr₁ x).comp (hg := (hl₂ _).comp (hg := hl₃ _))
  · intro x
    exact (hr₂ x).comp (hg := hl₃ _)
  · exact hr₃

/-- The exterior inclusion into the four-cap attachment is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_includeExterior {W : Type} [TopologicalSpace W] [Nonempty W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (hsmooth : ∀ j, (C j).IsSmooth) :
    letI := attachedFourChartedSpace C
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (includeExterior C) := by
  let _ := capChartedSpace
  let _ := capIsManifold
  let _ := attachedChartedSpace (C 0)
  let _ := attached_isManifold (C 0) (hsmooth 0).1 (hsmooth 0).2
  have h₁ (k : Fin 4) := liftCollar_isSmooth (C 0) (C k) (hsmooth 0) (hsmooth k)
  let _ := attachedChartedSpace (secondCollar C)
  let _ := attached_isManifold (secondCollar C) (h₁ 1).1 (h₁ 1).2
  have h₂ (k : Fin 4) := liftCollar_isSmooth (secondCollar C) (liftCollar (C 0) (C k))
    (h₁ 1) (h₁ k)
  let _ := attachedChartedSpace (thirdCollar C)
  let _ := attached_isManifold (thirdCollar C) (h₂ 2).1 (h₂ 2).2
  have h₃ := liftCollar_isSmooth (thirdCollar C)
    (liftCollar (secondCollar C) (liftCollar (C 0) (C 3))) (h₂ 2) (h₂ 3)
  let _ := attachedChartedSpace (fourthCollar C)
  have hl₀ := attached_isLocalDiffeomorph_inl (C 0) (hsmooth 0)
  have hl₁ := attached_isLocalDiffeomorph_inl (secondCollar C) (h₁ 1)
  have hl₂ := attached_isLocalDiffeomorph_inl (thirdCollar C) (h₂ 2)
  have hl₃ := attached_isLocalDiffeomorph_inl (fourthCollar C) h₃
  intro x
  exact ((hl₀ x).comp (hg := hl₁ _)).comp (hg := (hl₂ _).comp (hg := hl₃ _))

/-- When the four attaching collar sources are pairwise disjoint, the full open cap
images `range (includeCap C i)` and `range (includeCap C j)` are pairwise disjoint. -/
theorem disjoint_range_includeCap {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (includeCap C i)) (range (includeCap C j)) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2
  · by_cases hq' : ‖(q.2 : ℂ)‖ ≤ 1 / 2
    · exact Set.disjoint_left.1 (disjoint_innerCaps C i j hij) ⟨p, hp, rfl⟩ ⟨q, hq', hq⟩
    · have hqa : q ∈ annulus := lt_of_not_ge hq'
      have hmem : includeCap C i p ∈ range (includeExterior C) :=
        ⟨(C j).chart.symm q, (includeCap_eq_exterior C j hqa).symm.trans hq⟩
      rw [range_includeExterior_eq_compl] at hmem
      exact hmem (mem_iUnion.mpr ⟨i, p, hp, rfl⟩)
  · have hpa : p ∈ annulus := lt_of_not_ge hp
    by_cases hq' : ‖(q.2 : ℂ)‖ ≤ 1 / 2
    · have hmem : includeCap C j q ∈ range (includeExterior C) :=
        ⟨(C i).chart.symm p, (includeCap_eq_exterior C i hpa).symm.trans hq.symm⟩
      rw [range_includeExterior_eq_compl] at hmem
      exact hmem (mem_iUnion.mpr ⟨j, q, hq', rfl⟩)
    · have hqa : q ∈ annulus := lt_of_not_ge hq'
      have hext : includeExterior C ((C i).chart.symm p) =
          includeExterior C ((C j).chart.symm q) :=
        (includeCap_eq_exterior C i hpa).symm.trans
          (hq.symm.trans (includeCap_eq_exterior C j hqa))
      have hpre := (isOpenEmbedding_includeExterior C).injective hext
      have hsi : (C i).chart.symm p ∈ (C i).chart.source :=
        (C i).chart.map_target ((C i).chart_target.symm ▸ hpa)
      have hsj : (C j).chart.symm q ∈ (C j).chart.source :=
        (C j).chart.map_target ((C j).chart_target.symm ▸ hqa)
      exact Set.disjoint_left.1 (hdis hij) hsi (hpre ▸ hsj)

/-- The four framed `TorusCap` embeddings into the closed four-manifold `closedAttachedFour`,
obtained by composing `includeCap C j` with the smooth radial rescaling `capRescaleDiffeomorph`. -/
@[expose] def capOfCollar {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    TorusCap (closedAttachedFour C K r hr hr' hdis hgraphs hsmooth hK hcover) where
  ι := letI := capChartedSpace; includeCap C j ∘ capRescaleDiffeomorph
  injective :=
    letI := capChartedSpace
    (isOpenEmbedding_includeCap C j).injective.comp capRescaleDiffeomorph.injective
  isLocalDiffeomorph := by
    let _ := capChartedSpace
    let _ := attachedFourChartedSpace C
    have hcap := isLocalDiffeomorph_includeCap C hsmooth j
    have hres := capRescaleDiffeomorph.isLocalDiffeomorph
    intro p
    exact (hres p).comp (hg := hcap _)

theorem capOfCollar_range {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).ι =
      range (includeCap C j) := by
  let _ := capChartedSpace
  change range (includeCap C j ∘ capRescaleDiffeomorph) = range (includeCap C j)
  have hsurj : Function.Surjective (capRescaleDiffeomorph : (Circle × Circle) × E2 → Cap) :=
    capRescaleDiffeomorph.surjective
  rw [range_comp, hsurj.range_eq, image_univ]

/-- The four `capOfCollar` embeddings have pairwise disjoint full ranges. -/
theorem capOfCollar_disjoint {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover i).ι)
      (range (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).ι) := by
  rw [capOfCollar_range, capOfCollar_range]
  exact disjoint_range_includeCap C hdis i j hij

/-- The closed radius-one disk of `capOfCollar j` equals
`includeCap C j '' capTruncation (1 / 2)`. -/
theorem capOfCollar_closedDisk {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (j : Fin 4) :
    (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk =
      includeCap C j '' capTruncation (1 / 2) := by
  let _ := capChartedSpace
  change (includeCap C j ∘ capRescaleDiffeomorph) ''
      {p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1} = _
  rw [image_comp, capRescaleDiffeomorph_closedUnit_image]

/-- The exterior of the four `capOfCollar` closed disks is equal to the complement
of the four half-radius cap truncations. -/
theorem capOfCollar_exterior_eq {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    (⋃ j, (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk)ᶜ =
      (⋃ j, includeCap C j '' capTruncation (1 / 2))ᶜ := by
  congr 1
  exact iUnion_congr (capOfCollar_closedDisk C K r hr hr' hdis hgraphs hsmooth hK hcover)

/-- Homeomorphism identifying the exterior `W` with the complement of the four
closed radius-one caps of `capOfCollar`. -/
@[expose] def capOfCollarExteriorHomeomorph {W : Type} [TopologicalSpace W] [T2Space W]
    [ConnectedSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    W ≃ₜ ↥(⋃ j, (capOfCollar C K r hr hr' hdis hgraphs hsmooth hK hcover j).closedDisk)ᶜ :=
  (attachedExteriorHomeomorph C).trans
    (Homeomorph.setCongr
      (capOfCollar_exterior_eq C K r hr hr' hdis hgraphs hsmooth hK hcover).symm)

theorem capOfCollarExteriorHomeomorph_apply_val {W : Type} [TopologicalSpace W] [T2Space W]
    [ConnectedSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (x : W) :
    (capOfCollarExteriorHomeomorph C K r hr hr' hdis hgraphs hsmooth hK hcover x).val =
      includeExterior C x := by rfl


end ExoticS4.KnotBar.PolygonCap
