module

/-
Concrete smooth disjoint `SeamPair OSpace` collars for handle bars 12 and 45.
-/
public import ExoticS4.Paper.Manifold.StationaryTaper

/-!
# Concrete seam collars for handle bars 12 and 45

This file lifts the tapered coordinate maps of `StationaryTaper` to smooth open partial
homeomorphisms `seamOneCollar`, `seamTwoCollar`, `seamFourCollar`, `seamFiveCollar` from
`BarPantsCollar.Domain` into `OSpace`, proves their forward and inverse `C^∞` smoothness,
and assembles the mutually disjoint `SeamPair OSpace` structures `barTwelveSeamPair` and
`barFortyFiveSeamPair` (X l.610–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] Classical.propDecidable

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ ↦ contDiff_mul.contDiffOn⟩

/-! ### Smooth partial homeomorphisms on `ℂ × ℂ` -/

theorem two_mem_pants : (2 : ℂ) ∈ PantsShear.pants := by
  norm_num [PantsShear.pants]

/-- Open punctured plane `ℂ ∖ {0}` as a smooth manifold. -/
def nzPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z | z ≠ 0}, isOpen_ne_fun continuous_id continuous_const⟩

/-- Smooth circle-valued phase map on `ℂ ∖ {0}`. -/
noncomputable def nzCirclePhase (z : nzPlane) : Circle :=
  PantsShear.circlePhase (z : ℂ) z.property

theorem contMDiff_nzCirclePhase : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ nzCirclePhase := by
  apply ContMDiff.codRestrict_sphere
  exact PantsShear.contDiffOn_phase.contMDiffOn.comp_contMDiff contMDiff_subtypeVal
    fun z ↦ z.property

/-- Clean inverse coordinate map on `{q | q.1 ≠ 3 ∧ q.2 ∈ PantsShear.pants}`. -/
noncomputable def seamOneInvOn (q : ℂ × ℂ) (hq1 : q.1 ≠ 3) (hq2 : q.2 ∈ PantsShear.pants) :
    Domain :=
  (PantsShear.circlePhase (q.1 - 3) (sub_ne_zero.mpr hq1),
    (⟨q.2, hq2⟩, unitLogit (16 * ‖q.1 - 3‖ / pantsTaper q.2)))

/-- Total inverse function for `seamOneParam`. -/
noncomputable def seamOneInvFun (q : ℂ × ℂ) : Domain :=
  if h : q ∈ seamOneImage then
    seamOneInvOn q (sub_ne_zero.mp (norm_pos_iff.mp h.2.1)) h.1
  else (1, (⟨2, two_mem_pants⟩, 0))

theorem seamOneInvFun_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamOneInvFun seamOneImage := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hq1 : q.1 - 3 ≠ 0 := norm_pos_iff.mp hq.2.1
  have htp0 := pantsTaper_pos hq.1
  have ht_mem : 16 * ‖q.1 - 3‖ / pantsTaper q.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hq.2.1]) htp0, (div_lt_one htp0).mpr (by linarith [hq.2.2])⟩
  let g_nz : ℂ × ℂ → nzPlane := fun x ↦
    if h : x.1 - 3 = 0 then ⟨1, one_ne_zero⟩ else ⟨x.1 - 3, h⟩
  have hm_nz : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ g_nz q := by
    refine (ContMDiffAt.subtypeVal_comp_iff nzPlane g_nz q).mp ?_
    exact (contDiff_fst.sub
      (contDiff_const (c := (3 : ℂ)))).contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        ((isOpen_ne_fun
          (continuous_fst.sub (continuous_const : Continuous fun _ : ℂ × ℂ ↦ (3 : ℂ)))
          continuous_const).mem_nhds hq1)
        fun x hx ↦ by
          have hx' : x.1 - 3 ≠ 0 := hx
          simp [g_nz, hx'])
  have hm_u : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 1) ∞ (nzCirclePhase ∘ g_nz) q :=
    contMDiff_nzCirclePhase.contMDiffAt.comp q hm_nz
  let f_z : ℂ × ℂ → BarPantsCollar.pants := fun x ↦
    if h : x.2 ∈ PantsShear.pants then ⟨x.2, h⟩ else ⟨2, two_mem_pants⟩
  have hm_z : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ f_z q := by
    refine (ContMDiffAt.subtypeVal_comp_iff BarPantsCollar.pants f_z q).mp ?_
    exact contDiff_snd.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        ((PantsShear.isOpen_pants.preimage continuous_snd).mem_nhds hq.1)
        fun x hx ↦ by
          have hx' : x.2 ∈ PantsShear.pants := hx
          simp [f_z, hx'])
  have hm_s : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞
      (fun x : ℂ × ℂ ↦ unitLogit (16 * ‖x.1 - 3‖ / pantsTaper x.2)) q := by
    have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ ‖x.1 - 3‖) q :=
      (contDiff_fst.sub contDiff_const).contDiffAt.norm ℝ hq1
    have hrat : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ ↦ 16 * ‖x.1 - 3‖ / pantsTaper x.2) q :=
      (contDiffAt_const.mul hn).div
        (contDiff_pantsTaper.contDiffAt.comp q contDiff_snd.contDiffAt) htp0.ne'
    exact ((contDiffOn_unitLogit.contDiffAt (isOpen_Ioo.mem_nhds ht_mem)).comp q hrat).contMDiffAt
  refine (hm_u.prodMk (hm_z.prodMk hm_s)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_seamOneImage.mem_nhds hq] with x hx
  have hx1 : x.1 - 3 ≠ 0 := norm_pos_iff.mp hx.2.1
  have hx2 : x.2 ∈ PantsShear.pants := hx.1
  simp only [seamOneInvFun, hx, ↓reduceDIte, seamOneInvOn]
  exact Prod.ext (Circle.ext (by simp [nzCirclePhase, g_nz, hx1, PantsShear.circlePhase]))
    (Prod.ext (Subtype.ext (by simp [f_z, hx2])) rfl)

/-- `OpenPartialHomeomorph` from `Domain` into `ℂ × ℂ` onto `seamOneImage`. -/
noncomputable def seamOneParam : OpenPartialHomeomorph Domain (ℂ × ℂ) where
  toFun := seamOneCoord
  invFun := seamOneInvFun
  source := univ
  target := seamOneImage
  map_source' p _ := seamOneCoord_mem p
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    have hm := seamOneCoord_mem p
    dsimp only [seamOneInvFun]
    simp only [hm, ↓reduceDIte]
    have hr0 := fiberSeamRadius_pos p.2.1.property p.2.2
    have htp0 := pantsTaper_pos p.2.1.property
    have hnorm : ‖(seamOneCoord p).1 - 3‖ = fiberSeamRadius p.2.1 p.2.2 := by
      simp [seamOneCoord, Real.norm_of_nonneg hr0.le]
    refine Prod.ext ?_ (Prod.ext (Subtype.ext rfl) ?_)
    · apply Circle.ext
      dsimp only [seamOneInvOn, PantsShear.circlePhase, seamOneCoord]
      rw [add_sub_cancel_left]
      exact PantsShear.phase_pos_mul hr0 p.1
    · change unitLogit (16 * ‖(seamOneCoord p).1 - 3‖ / pantsTaper p.2.1) = p.2.2
      rw [hnorm]
      have hrat : 16 * fiberSeamRadius p.2.1 p.2.2 / pantsTaper p.2.1 = unitSigmoid p.2.2 := by
        dsimp only [fiberSeamRadius]
        field_simp [htp0.ne']
      rw [hrat, unitLogit_unitSigmoid]
  right_inv' q hq := by
    dsimp only [seamOneInvFun]
    simp only [hq, ↓reduceDIte]
    have hq1 : q.1 - 3 ≠ 0 := norm_pos_iff.mp hq.2.1
    have htp0 := pantsTaper_pos hq.1
    have ht0 : 0 < 16 * ‖q.1 - 3‖ / pantsTaper q.2 := div_pos (by linarith [hq.2.1]) htp0
    have ht1 : 16 * ‖q.1 - 3‖ / pantsTaper q.2 < 1 := by
      rw [div_lt_one htp0]; linarith [hq.2.2]
    have hrad : fiberSeamRadius q.2 (unitLogit (16 * ‖q.1 - 3‖ / pantsTaper q.2)) = ‖q.1 - 3‖ := by
      dsimp only [fiberSeamRadius]
      rw [unitSigmoid_unitLogit ht0 ht1]
      field_simp [htp0.ne']
    ext
    · change 3 + (fiberSeamRadius q.2 (unitLogit (16 * ‖q.1 - 3‖ / pantsTaper q.2)) : ℂ) *
          PantsShear.phase (q.1 - 3) = q.1
      rw [hrad, PantsShear.phase, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq.2.1.ne')]
      ring
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_seamOneImage
  continuousOn_toFun := by
    have hc_u : Continuous (fun p : Domain ↦ (p.1 : ℂ)) := continuous_subtypeVal.comp continuous_fst
    have hc_z : Continuous (fun p : Domain ↦ (p.2.1 : ℂ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
    have hc_s : Continuous (fun p : Domain ↦ p.2.2) := continuous_snd.comp continuous_snd
    have hc_r : Continuous (fun p : Domain ↦ (fiberSeamRadius p.2.1 p.2.2 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul (contDiff_unitSigmoid.continuous.comp hc_s)).mul
          (contDiff_pantsTaper.continuous.comp hc_z))
    exact ((continuous_const.add (hc_r.mul hc_u)).prodMk hc_z).continuousOn
  continuousOn_invFun := seamOneInvFun_smooth.continuousOn

theorem seamOneParam_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamOneParam := by
  have hc_u : ContMDiff model 𝓘(ℝ, ℂ) ∞ (fun p : Domain ↦ (p.1 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hc_z : ContMDiff model 𝓘(ℝ, ℂ) ∞ (fun p : Domain ↦ (p.2.1 : ℂ)) :=
    contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_snd)
  have hc_s : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun p : Domain ↦ p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hc_r : ContMDiff model 𝓘(ℝ, ℂ) ∞ (fun p : Domain ↦ (fiberSeamRadius p.2.1 p.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contMDiff_const.mul (contDiff_unitSigmoid.contMDiff.comp hc_s)).mul
        (contDiff_pantsTaper.contMDiff.comp hc_z))
  exact (contMDiff_const.add (hc_r.mul hc_u)).prodMk_space hc_z

theorem seamOneParam_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamOneParam.symm seamOneImage :=
  seamOneInvFun_smooth

theorem contDiffOn_complexInv : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0} := by
  intro z hz
  have hsq : sqNorm z ≠ 0 := by
    rw [sqNorm_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((1 / sqNorm w : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const (c := (1 : ℝ))).div contDiff_sqNorm.contDiffAt hsq)
  exact ((Complex.conjCLE.contDiff.contDiffAt.mul h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.inv_def, sqNorm_eq, ← Complex.normSq_eq_norm_sq,
        Complex.conjCLE_apply, one_div])).contDiffWithinAt

/-- Diffeomorphism `(f, w) ↦ (3 + 1/f, w)` identifying `seamTwoImage` with `seamOneImage`. -/
noncomputable def seamTwoToOne (q : ℂ × ℂ) : ℂ × ℂ := (3 + q.1⁻¹, q.2)

/-- Inverse `(f, w) ↦ (1 / (f - 3), w)` carrying `seamOneImage` onto `seamTwoImage`. -/
noncomputable def seamOneToTwo (q : ℂ × ℂ) : ℂ × ℂ := ((q.1 - 3)⁻¹, q.2)

theorem seamTwoCoord_eq_comp (p : Domain) :
    seamTwoCoord p = seamOneToTwo (seamOneCoord p) := by
  ext
  · simp only [seamTwoCoord, seamOneToTwo, seamOneCoord, add_sub_cancel_left, mul_inv,
      Circle.coe_inv]
  · rfl

theorem contDiffOn_seamOneToTwo :
    ContDiffOn ℝ ∞ seamOneToTwo {q : ℂ × ℂ | q.1 ≠ 3} :=
  (contDiffOn_complexInv.comp (contDiff_fst.sub contDiff_const).contDiffOn
    fun _ hq ↦ sub_ne_zero.mpr hq).prodMk contDiff_snd.contDiffOn

theorem contDiffOn_seamTwoToOne :
    ContDiffOn ℝ ∞ seamTwoToOne {q : ℂ × ℂ | q.1 ≠ 0} :=
  (contDiff_const.contDiffOn.add (contDiffOn_complexInv.comp contDiff_fst.contDiffOn
    fun _ hq ↦ hq)).prodMk contDiff_snd.contDiffOn

/-- Ambient transition partial homeomorphism from seam 1 coordinates to seam 2 coordinates. -/
noncomputable def oneToTwoHomeo : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := seamOneToTwo
  invFun := seamTwoToOne
  source := {q | q.1 ≠ 3}
  target := {q | q.1 ≠ 0}
  map_source' _ hq := inv_ne_zero (sub_ne_zero.mpr hq)
  map_target' q hq := by
    intro h
    dsimp only [seamTwoToOne] at h
    exact inv_ne_zero hq (by linear_combination h)
  left_inv' q _ := Prod.ext (by dsimp [seamTwoToOne, seamOneToTwo]; rw [inv_inv]; ring) rfl
  right_inv' q _ := Prod.ext (by simp [seamTwoToOne, seamOneToTwo]) rfl
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := contDiffOn_seamOneToTwo.continuousOn
  continuousOn_invFun := contDiffOn_seamTwoToOne.continuousOn

/-- `OpenPartialHomeomorph` from `Domain` into `ℂ × ℂ` onto `seamTwoImage`. -/
noncomputable def seamTwoParam : OpenPartialHomeomorph Domain (ℂ × ℂ) :=
  seamOneParam.trans oneToTwoHomeo

@[simp] theorem seamTwoParam_apply (p : Domain) : seamTwoParam p = seamTwoCoord p :=
  (seamTwoCoord_eq_comp p).symm

@[simp] theorem seamTwoParam_source : seamTwoParam.source = univ :=
  eq_univ_of_forall fun p ↦ ⟨trivial, sub_ne_zero.mp (norm_pos_iff.mp (seamOneCoord_mem p).2.1)⟩

@[simp] theorem seamTwoParam_target : seamTwoParam.target = seamTwoImage := by
  change {q : ℂ × ℂ | q.1 ≠ 0} ∩ seamTwoToOne ⁻¹' seamOneImage = seamTwoImage
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, seamOneImage, seamTwoToOne,
    seamTwoImage, add_sub_cancel_left, norm_inv]
  constructor
  · rintro ⟨hq0, hq2, _, hlt⟩
    have hn0 : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
    rw [inv_lt_iff_one_lt_mul₀ hn0] at hlt
    exact ⟨hq2, by linarith⟩
  · rintro ⟨hq2, hgt⟩
    have hn16 : 16 < ‖q.1‖ := seamTwoImage_norm_gt ⟨hq2, hgt⟩
    have hn0 : 0 < ‖q.1‖ := lt_trans (by norm_num) hn16
    refine ⟨norm_pos_iff.mp hn0, hq2, inv_pos.mpr hn0, ?_⟩
    rw [inv_lt_iff_one_lt_mul₀ hn0]
    linarith

theorem seamTwoParam_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamTwoParam :=
  contDiffOn_seamOneToTwo.contMDiffOn.comp_contMDiff seamOneParam_smooth
    fun p ↦ sub_ne_zero.mp (norm_pos_iff.mp (seamOneCoord_mem p).2.1)

theorem seamTwoParam_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamTwoParam.symm seamTwoParam.target :=
  seamOneParam_symm_smooth.comp
    (contDiffOn_seamTwoToOne.contMDiffOn.mono inter_subset_left) fun _ hq ↦ hq.2

/-- Ambient map carrying `seamOneImage` onto `seamFourImage`. -/
noncomputable def seamOneToFour (q : ℂ × ℂ) : ℂ × ℂ :=
  (outerFiberMap q.2, ((1 / 4 : ℝ) : ℂ) * (q.1 - 3))

/-- Inverse carrying `seamFourImage` back onto `seamOneImage`. -/
noncomputable def seamFourToOne (q : ℂ × ℂ) : ℂ × ℂ :=
  (3 + (4 : ℂ) * q.2, outerFiberInv q.1)

theorem seamFourCoord_eq_comp (p : Domain) :
    seamFourCoord p = seamOneToFour (seamOneCoord p) := by
  ext
  · rfl
  · simp only [seamFourCoord, seamOneToFour, seamOneCoord, add_sub_cancel_left, ← mul_assoc]
    congr 1
    dsimp only [baseSeamRadius, fiberSeamRadius]
    push_cast
    ring

theorem contDiffOn_seamOneToFour :
    ContDiffOn ℝ ∞ seamOneToFour {q : ℂ × ℂ | q.2 ∈ PantsShear.pants} :=
  (contDiffOn_outerFiberMap.comp contDiff_snd.contDiffOn
    fun (x : ℂ × ℂ) (hq : x ∈ {q : ℂ × ℂ | q.2 ∈ PantsShear.pants}) ↦ hq.1).prodMk
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).contDiffOn

theorem contDiffOn_seamFourToOne :
    ContDiffOn ℝ ∞ seamFourToOne {q : ℂ × ℂ | q.1 ∉ punctures ∧ 2 < ‖q.1‖} :=
  (contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn.prodMk
    (contDiffOn_outerFiberInv.comp contDiff_fst.contDiffOn
      fun (x : ℂ × ℂ) (hq : x ∈ {q : ℂ × ℂ | q.1 ∉ punctures ∧ 2 < ‖q.1‖}) ↦ hq.2)

/-- Ambient transition partial homeomorphism from seam 1 coordinates to seam 4 coordinates. -/
noncomputable def oneToFourHomeo : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := seamOneToFour
  invFun := seamFourToOne
  source := {q | q.2 ∈ PantsShear.pants}
  target := {q | q.1 ∉ punctures ∧ 2 < ‖q.1‖}
  map_source' q hq := outerFiberMap_mem hq
  map_target' q hq := outerFiberInv_mem hq.1 hq.2
  left_inv' q hq := Prod.ext (by dsimp [seamFourToOne, seamOneToFour]; push_cast; ring)
    (outerFiberInv_map hq.1)
  right_inv' q hq := Prod.ext (outerFiberMap_inv hq.2)
    (by dsimp [seamFourToOne, seamOneToFour]; push_cast; ring)
  open_source := PantsShear.isOpen_pants.preimage continuous_snd
  open_target := (isOpen_compl_punctures_set.preimage continuous_fst).inter
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ × ℂ ↦ (2 : ℝ))
      (continuous_norm.comp continuous_fst))
  continuousOn_toFun := contDiffOn_seamOneToFour.continuousOn
  continuousOn_invFun := contDiffOn_seamFourToOne.continuousOn

/-- `OpenPartialHomeomorph` from `Domain` into `ℂ × ℂ` onto `seamFourImage`. -/
noncomputable def seamFourParam : OpenPartialHomeomorph Domain (ℂ × ℂ) :=
  seamOneParam.trans oneToFourHomeo

@[simp] theorem seamFourParam_apply (p : Domain) : seamFourParam p = seamFourCoord p :=
  (seamFourCoord_eq_comp p).symm

@[simp] theorem seamFourParam_source : seamFourParam.source = univ :=
  eq_univ_of_forall fun p ↦ ⟨trivial, (seamOneCoord_mem p).1⟩

@[simp] theorem seamFourParam_target : seamFourParam.target = seamFourImage := by
  change {q : ℂ × ℂ | q.1 ∉ punctures ∧ 2 < ‖q.1‖} ∩ seamFourToOne ⁻¹' seamOneImage =
    seamFourImage
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, seamOneImage, seamFourToOne,
    seamFourImage, add_sub_cancel_left]
  have hnorm : ‖(4 : ℂ) * q.2‖ = 4 * ‖q.2‖ := by simp
  rw [hnorm]
  constructor
  · rintro ⟨⟨hp, hgt⟩, _, h0, hlt⟩
    exact ⟨hp, hgt, by linarith, by linarith⟩
  · rintro ⟨hp, hgt, h0, hlt⟩
    exact ⟨⟨hp, hgt⟩, outerFiberInv_mem hp hgt, by linarith, by linarith⟩

theorem seamFourParam_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamFourParam :=
  contDiffOn_seamOneToFour.contMDiffOn.comp_contMDiff seamOneParam_smooth
    fun p ↦ (seamOneCoord_mem p).1

theorem seamFourParam_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamFourParam.symm seamFourParam.target :=
  seamOneParam_symm_smooth.comp
    (contDiffOn_seamFourToOne.contMDiffOn.mono inter_subset_left) fun _ hq ↦ hq.2

/-- Ambient affine reflection carrying `seamFourImage` onto `seamFiveImage`. -/
def seamFourToFive (q : ℂ × ℂ) : ℂ × ℂ := (2 - q.1, 1 + q.2)

/-- Inverse affine reflection carrying `seamFiveImage` onto `seamFourImage`. -/
def seamFiveToFour (q : ℂ × ℂ) : ℂ × ℂ := (2 - q.1, q.2 - 1)

theorem contDiff_seamFourToFive : ContDiff ℝ ∞ seamFourToFive :=
  (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.add contDiff_snd)

theorem contDiff_seamFiveToFour : ContDiff ℝ ∞ seamFiveToFour :=
  (contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)

/-- Global affine partial homeomorphism between seam 4 and seam 5 ambient coordinates. -/
noncomputable def fourToFiveHomeo : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := seamFourToFive
  invFun := seamFiveToFour
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' q _ := Prod.ext (by dsimp [seamFiveToFour, seamFourToFive]; ring)
    (by dsimp [seamFiveToFour, seamFourToFive]; ring)
  right_inv' q _ := Prod.ext (by dsimp [seamFiveToFour, seamFourToFive]; ring)
    (by dsimp [seamFiveToFour, seamFourToFive]; ring)
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := contDiff_seamFourToFive.continuous.continuousOn
  continuousOn_invFun := contDiff_seamFiveToFour.continuous.continuousOn

/-- `OpenPartialHomeomorph` from `Domain` into `ℂ × ℂ` onto `seamFiveImage`. -/
noncomputable def seamFiveParam : OpenPartialHomeomorph Domain (ℂ × ℂ) :=
  seamFourParam.trans fourToFiveHomeo

@[simp] theorem seamFiveParam_apply (p : Domain) : seamFiveParam p = seamFiveCoord p := by
  simp [seamFiveParam, fourToFiveHomeo, seamFourToFive, seamFiveCoord, seamFourCoord,
    seamFiveFiberMap]

@[simp] theorem seamFiveParam_source : seamFiveParam.source = univ :=
  eq_univ_of_forall fun p ↦ ⟨by simp, trivial⟩

@[simp] theorem seamFiveParam_target : seamFiveParam.target = seamFiveImage := by
  change (univ : Set (ℂ × ℂ)) ∩ seamFiveToFour ⁻¹' seamFourParam.target = seamFiveImage
  rw [seamFourParam_target]
  ext q
  simp only [univ_inter, mem_preimage, seamFourImage, seamFiveToFour, seamFiveImage,
    mem_ofPred_eq, seamFiveFiberInv]
  have hp_iff : (2 - q.1) ∉ punctures ↔ q.1 ∉ punctures := by
    simp only [punctures, mem_insert_iff, mem_singleton_iff]
    constructor <;> intro hp h
    · rcases h with h | h | h
      · exact hp (.inr (.inr (by linear_combination -h)))
      · exact hp (.inr (.inl (by linear_combination -h)))
      · exact hp (.inl (by linear_combination -h))
    · rcases h with h | h | h
      · exact hp (.inr (.inr (by linear_combination -h)))
      · exact hp (.inr (.inl (by linear_combination -h)))
      · exact hp (.inl (by linear_combination -h))
  rw [hp_iff, norm_sub_rev (2 : ℂ) q.1]

theorem seamFiveParam_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamFiveParam :=
  contDiff_seamFourToFive.contMDiff.comp seamFourParam_smooth

theorem seamFiveParam_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamFiveParam.symm seamFiveParam.target :=
  seamFourParam_symm_smooth.comp contDiff_seamFiveToFour.contMDiff.contMDiffOn fun _ hq ↦ hq.2

/-! ### The four `OSpace` seam collars and their smoothness -/

/-- Smooth open collar of seam `1` in `OSpace`. -/
noncomputable def seamOneCollar : OpenPartialHomeomorph Domain OSpace :=
  seamOneParam.trans seamOneChart.symm

/-- Smooth open collar of seam `2` in `OSpace`. -/
noncomputable def seamTwoCollar : OpenPartialHomeomorph Domain OSpace :=
  seamTwoParam.trans seamTwoChart.symm

/-- Smooth open collar of seam `4` in `OSpace`. -/
noncomputable def seamFourCollar : OpenPartialHomeomorph Domain OSpace :=
  seamFourParam.trans seamFourChart.symm

/-- Smooth open collar of seam `5` in `OSpace`. -/
noncomputable def seamFiveCollar : OpenPartialHomeomorph Domain OSpace :=
  seamFiveParam.trans seamFiveChart.symm

@[simp] theorem seamOneCollar_source : seamOneCollar.source = univ :=
  eq_univ_of_forall fun p ↦ ⟨trivial, seamOneImage_subset_target (seamOneCoord_mem p)⟩

@[simp] theorem seamTwoCollar_source : seamTwoCollar.source = univ := by
  rw [seamTwoCollar, OpenPartialHomeomorph.trans_source, seamTwoParam_source,
    OpenPartialHomeomorph.symm_source]
  refine eq_univ_of_forall fun p ↦ ⟨trivial, ?_⟩
  change seamTwoParam p ∈ seamTwoChart.target
  rw [seamTwoParam_apply]
  exact seamTwoImage_subset_target (seamTwoCoord_mem p)

@[simp] theorem seamFourCollar_source : seamFourCollar.source = univ := by
  rw [seamFourCollar, OpenPartialHomeomorph.trans_source, seamFourParam_source,
    OpenPartialHomeomorph.symm_source]
  refine eq_univ_of_forall fun p ↦ ⟨trivial, ?_⟩
  change seamFourParam p ∈ seamFourChart.target
  rw [seamFourParam_apply]
  exact seamFourImage_subset_target (seamFourCoord_mem p)

@[simp] theorem seamFiveCollar_source : seamFiveCollar.source = univ := by
  rw [seamFiveCollar, OpenPartialHomeomorph.trans_source, seamFiveParam_source,
    OpenPartialHomeomorph.symm_source]
  refine eq_univ_of_forall fun p ↦ ⟨trivial, ?_⟩
  change seamFiveParam p ∈ seamFiveChart.target
  rw [seamFiveParam_apply]
  exact seamFiveImage_subset_target (seamFiveCoord_mem p)

theorem isOpenEmbedding_seamOneCollar : IsOpenEmbedding seamOneCollar :=
  seamOneCollar.isOpenEmbedding seamOneCollar_source

theorem isOpenEmbedding_seamTwoCollar : IsOpenEmbedding seamTwoCollar :=
  seamTwoCollar.isOpenEmbedding seamTwoCollar_source

theorem isOpenEmbedding_seamFourCollar : IsOpenEmbedding seamFourCollar :=
  seamFourCollar.isOpenEmbedding seamFourCollar_source

theorem isOpenEmbedding_seamFiveCollar : IsOpenEmbedding seamFiveCollar :=
  seamFiveCollar.isOpenEmbedding seamFiveCollar_source

theorem seamOneCollar_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamOneCollar :=
  seamOneChart_smooth.2.comp_contMDiff seamOneParam_smooth
    fun p ↦ seamOneImage_subset_target (seamOneCoord_mem p)

theorem seamTwoCollar_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamTwoCollar := by
  rw [seamTwoCollar, OpenPartialHomeomorph.coe_trans]
  exact seamTwoChart_smooth.2.comp_contMDiff seamTwoParam_smooth fun p ↦ by
    rw [seamTwoParam_apply]
    exact seamTwoImage_subset_target (seamTwoCoord_mem p)

theorem seamFourCollar_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamFourCollar := by
  rw [seamFourCollar, OpenPartialHomeomorph.coe_trans]
  exact seamFourChart_smooth.2.comp_contMDiff seamFourParam_smooth fun p ↦ by
    rw [seamFourParam_apply]
    exact seamFourImage_subset_target (seamFourCoord_mem p)

theorem seamFiveCollar_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamFiveCollar := by
  rw [seamFiveCollar, OpenPartialHomeomorph.coe_trans]
  exact seamFiveChart_smooth.2.comp_contMDiff seamFiveParam_smooth fun p ↦ by
    rw [seamFiveParam_apply]
    exact seamFiveImage_subset_target (seamFiveCoord_mem p)

theorem seamOneCollar_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamOneCollar.symm seamOneCollar.target :=
  seamOneParam_symm_smooth.comp (seamOneChart_smooth.1.mono inter_subset_left) fun _ hx ↦ hx.2

theorem seamTwoCollar_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamTwoCollar.symm seamTwoCollar.target :=
  seamTwoParam_symm_smooth.comp (seamTwoChart_smooth.1.mono inter_subset_left) fun _ hx ↦ hx.2

theorem seamFourCollar_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamFourCollar.symm seamFourCollar.target :=
  seamFourParam_symm_smooth.comp (seamFourChart_smooth.1.mono inter_subset_left) fun _ hx ↦ hx.2

theorem seamFiveCollar_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamFiveCollar.symm seamFiveCollar.target :=
  seamFiveParam_symm_smooth.comp (seamFiveChart_smooth.1.mono inter_subset_left) fun _ hx ↦ hx.2

/-! ### Pairwise disjointness in `OSpace` and concrete `SeamPair`s -/

theorem seamOneChart_symm_eq_region (q : ℂ × ℂ) (hq : q ∈ seamOneImage) :
    seamOneChart.symm q =
      (stationaryRegionOSpaceChart (stationaryFiberRegion seamOneFiber)
        (fun w f h ↦ seamOneFiber_fixed w f h)).symm q := by
  have ht := seamOneImage_subset_target hq
  rw [seamOneChart_target] at ht
  exact (stationaryRegionOSpaceChart_symm_eq_fiber
    (stationaryFiberRegion seamOneFiber) (fun w f h ↦ seamOneFiber_fixed w f h)
    seamOneFiber seamOneFiber_fixed q
    (seamOneFiber_notMem_punctures q.1 ht.1) ht.2 ht.1 ht.1).symm

theorem seamTwoChart_symm_eq_region (q : ℂ × ℂ) (hq : q ∈ seamTwoImage) :
    seamTwoChart.symm q =
      (stationaryRegionOSpaceChart (stationaryFiberRegion seamTwoFiber)
        (fun w f h ↦ seamTwoFiber_fixed w f h)).symm q := by
  have ht := seamTwoImage_subset_target hq
  rw [seamTwoChart_target] at ht
  exact (stationaryRegionOSpaceChart_symm_eq_fiber
    (stationaryFiberRegion seamTwoFiber) (fun w f h ↦ seamTwoFiber_fixed w f h)
    seamTwoFiber seamTwoFiber_fixed q
    (seamTwoFiber_notMem_punctures q.1 ht.1) ht.2 ht.1 ht.1).symm

theorem mem_region_target_one {q : ℂ × ℂ} (hq : q ∈ seamOneImage) :
    q ∈ (stationaryRegionOSpaceChart (stationaryFiberRegion seamOneFiber)
      (fun w f h ↦ seamOneFiber_fixed w f h)).target := by
  have ht := seamOneImage_subset_target hq
  rw [seamOneChart_target] at ht
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact ⟨seamOneFiber_notMem_punctures q.1 ht.1, ht.1, ht.2⟩

theorem mem_region_target_two {q : ℂ × ℂ} (hq : q ∈ seamTwoImage) :
    q ∈ (stationaryRegionOSpaceChart (stationaryFiberRegion seamTwoFiber)
      (fun w f h ↦ seamTwoFiber_fixed w f h)).target := by
  have ht := seamTwoImage_subset_target hq
  rw [seamTwoChart_target] at ht
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact ⟨seamTwoFiber_notMem_punctures q.1 ht.1, ht.1, ht.2⟩

theorem disjoint_seamOneCollar_seamTwoCollar :
    Disjoint (range seamOneCollar) (range seamTwoCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₁, rfl⟩ ⟨p₂, heq⟩
  change seamTwoChart.symm (seamTwoParam p₂) = seamOneChart.symm (seamOneCoord p₁) at heq
  rw [seamTwoParam_apply] at heq
  have h1 := seamOneCoord_mem p₁
  have h2 := seamTwoCoord_mem p₂
  rw [seamOneChart_symm_eq_region _ h1, seamTwoChart_symm_eq_region _ h2] at heq
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (mem_region_target_two h2) (mem_region_target_one h1) heq
  exact Set.disjoint_left.mp disjoint_seamOneImage_seamTwoImage h1 (hqp ▸ h2)

theorem disjoint_seamFourCollar_seamFiveCollar :
    Disjoint (range seamFourCollar) (range seamFiveCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₄, rfl⟩ ⟨p₅, heq⟩
  change seamFiveChart.symm (seamFiveParam p₅) = seamFourChart.symm (seamFourParam p₄) at heq
  rw [seamFourParam_apply, seamFiveParam_apply] at heq
  have h4 := seamFourCoord_mem p₄
  have h5 := seamFiveCoord_mem p₅
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (seamFiveImage_subset_target h5) (seamFourImage_subset_target h4) heq
  exact Set.disjoint_left.mp disjoint_seamFourImage_seamFiveImage h4 (hqp ▸ h5)

theorem disjoint_seamOneCollar_seamFourCollar :
    Disjoint (range seamOneCollar) (range seamFourCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₁, rfl⟩ ⟨p₄, heq⟩
  change seamFourChart.symm (seamFourParam p₄) = seamOneChart.symm (seamOneCoord p₁) at heq
  rw [seamFourParam_apply] at heq
  have h1 := seamOneCoord_mem p₁
  have h4 := seamFourCoord_mem p₄
  rw [seamOneChart_symm_eq_region _ h1] at heq
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (seamFourImage_subset_target h4) (mem_region_target_one h1) heq
  exact Set.disjoint_left.mp disjoint_seamOneImage_seamFourImage h1 (hqp ▸ h4)

theorem disjoint_seamOneCollar_seamFiveCollar :
    Disjoint (range seamOneCollar) (range seamFiveCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₁, rfl⟩ ⟨p₅, heq⟩
  change seamFiveChart.symm (seamFiveParam p₅) = seamOneChart.symm (seamOneCoord p₁) at heq
  rw [seamFiveParam_apply] at heq
  have h1 := seamOneCoord_mem p₁
  have h5 := seamFiveCoord_mem p₅
  rw [seamOneChart_symm_eq_region _ h1] at heq
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (seamFiveImage_subset_target h5) (mem_region_target_one h1) heq
  exact Set.disjoint_left.mp disjoint_seamOneImage_seamFiveImage h1 (hqp ▸ h5)

theorem disjoint_seamTwoCollar_seamFourCollar :
    Disjoint (range seamTwoCollar) (range seamFourCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₂, rfl⟩ ⟨p₄, heq⟩
  change seamFourChart.symm (seamFourParam p₄) = seamTwoChart.symm (seamTwoParam p₂) at heq
  rw [seamTwoParam_apply, seamFourParam_apply] at heq
  have h2 := seamTwoCoord_mem p₂
  have h4 := seamFourCoord_mem p₄
  rw [seamTwoChart_symm_eq_region _ h2] at heq
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (seamFourImage_subset_target h4) (mem_region_target_two h2) heq
  exact Set.disjoint_left.mp disjoint_seamTwoImage_seamFourImage h2 (hqp ▸ h4)

theorem disjoint_seamTwoCollar_seamFiveCollar :
    Disjoint (range seamTwoCollar) (range seamFiveCollar) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p₂, rfl⟩ ⟨p₅, heq⟩
  change seamFiveChart.symm (seamFiveParam p₅) = seamTwoChart.symm (seamTwoParam p₂) at heq
  rw [seamTwoParam_apply, seamFiveParam_apply] at heq
  have h2 := seamTwoCoord_mem p₂
  have h5 := seamFiveCoord_mem p₅
  rw [seamTwoChart_symm_eq_region _ h2] at heq
  have hqp := stationaryRegionOSpaceChart_symm_inj _ _ _ _
    (seamFiveImage_subset_target h5) (mem_region_target_two h2) heq
  exact Set.disjoint_left.mp disjoint_seamTwoImage_seamFiveImage h2 (hqp ▸ h5)

/-- Smooth inverse helper for `SeamPair.ofEmbeddings` built from two `OpenPartialHomeomorph`s
with full source. -/
theorem ofEmbeddings_symm_smooth {M : Type} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Type*} [TopologicalSpace J] [ChartedSpace J M]
    (I : ModelWithCorners ℝ E J)
    (f g : OpenPartialHomeomorph Domain M)
    (hf_src : f.source = univ) (hg_src : g.source = univ)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfg : Disjoint (range f) (range g))
    (hfs : ContMDiffOn I model ∞ f.symm f.target)
    (hgs : ContMDiffOn I model ∞ g.symm g.target) :
    ContMDiffOn I model ∞ (SeamPair.ofEmbeddings f g hf hg hfg).chart.symm
      (SeamPair.ofEmbeddings f g hf hg hfg).chart.target := by
  let S := SeamPair.ofEmbeddings f g hf hg hfg
  have htarget_f : range f = f.target := by
    simpa only [hf_src, image_univ] using f.image_source_eq_target
  have htarget_g : range g = g.target := by
    simpa only [hg_src, image_univ] using g.image_source_eq_target
  intro x hx
  rcases hx with ⟨p | p, _, rfl⟩
  · have hfp : f p ∈ f.target := htarget_f ▸ ⟨p, rfl⟩
    refine (((ContMDiff.inl.comp_contMDiffOn hfs).contMDiffAt
      (f.open_target.mem_nhds hfp)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    refine Filter.Eventually.mono (f.open_target.mem_nhds hfp) fun y hyf ↦ ?_
    obtain ⟨q, rfl⟩ : y ∈ range f := htarget_f.symm ▸ hyf
    have hyS : f q ∈ S.chart.target := ⟨.inl q, mem_univ _, rfl⟩
    apply S.chart.injOn (S.chart.map_target hyS) (S.source.symm ▸ mem_univ _)
    exact (S.chart.right_inv hyS).trans (congrArg f (f.left_inv (hf_src.symm ▸ mem_univ q))).symm
  · have hgp : g p ∈ g.target := htarget_g ▸ ⟨p, rfl⟩
    refine (((ContMDiff.inr.comp_contMDiffOn hgs).contMDiffAt
      (g.open_target.mem_nhds hgp)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    refine Filter.Eventually.mono (g.open_target.mem_nhds hgp) fun y hyg ↦ ?_
    obtain ⟨q, rfl⟩ : y ∈ range g := htarget_g.symm ▸ hyg
    have hyS : g q ∈ S.chart.target := ⟨.inr q, mem_univ _, rfl⟩
    apply S.chart.injOn (S.chart.map_target hyS) (S.source.symm ▸ mem_univ _)
    exact (S.chart.right_inv hyS).trans (congrArg g (g.left_inv (hg_src.symm ▸ mem_univ q))).symm

/-- **Concrete seam pair for handle bar `12`** (seams `1` and `2`, X l.610–611). -/
noncomputable def barTwelveSeamPair : SeamPair OSpace :=
  SeamPair.ofEmbeddings seamOneCollar seamTwoCollar
    isOpenEmbedding_seamOneCollar isOpenEmbedding_seamTwoCollar
    disjoint_seamOneCollar_seamTwoCollar

/-- The B end of bar `45` reverses both the regular fiber and the oriented pants
loops relative to their seam coordinates. The normal coordinate is unchanged
(X l.615–617, 633–639). -/
noncomputable def barFortyFiveReverse (p : Domain) : Domain :=
  (p.1⁻¹, (⟨star (p.2.1 : ℂ), by
    exact ⟨fun h ↦ p.2.1.property.1 (by simpa using congrArg star h),
      fun h ↦ p.2.1.property.2 (by simpa using congrArg star h)⟩⟩, p.2.2))

theorem barFortyFiveReverse_involutive : Function.Involutive barFortyFiveReverse := by
  intro p
  simp [barFortyFiveReverse]

theorem barFortyFiveReverse_smooth : ContMDiff model model ∞ barFortyFiveReverse := by
  have hinv : ContMDiff (𝓡 1) (𝓡 1) ∞ (Inv.inv : Circle → Circle) := contMDiff_inv (𝓡 1) ∞
  refine (hinv.comp contMDiff_fst).prodMk (ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd))
  have hpants : ContMDiff model 𝓘(ℝ, ℂ) ∞ (fun p : Domain ↦ p.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hmem (p : Domain) : Complex.conjCLE (p.2.1 : ℂ) ∈ pantsInclusion.target := by
    rw [pantsInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (barFortyFiveReverse p).2.1.property
  refine (pantsInclusion_symm_smooth.comp_contMDiff
    (Complex.conjCLE.contDiff.contMDiff.comp (contMDiff_subtypeVal.comp hpants)) hmem).congr
    (fun p ↦ ?_)
  exact (pantsInclusion.left_inv (by simp [pantsInclusion] :
    (barFortyFiveReverse p).2.1 ∈ pantsInclusion.source)).symm

/-- The change of parameters at the B end of bar `45`. -/
noncomputable def barFortyFiveReverseDiffeomorph : Domain ≃ₘ⟮model, model⟯ Domain where
  toFun := barFortyFiveReverse
  invFun := barFortyFiveReverse
  left_inv := barFortyFiveReverse_involutive
  right_inv := barFortyFiveReverse_involutive
  contMDiff_toFun := barFortyFiveReverse_smooth
  contMDiff_invFun := barFortyFiveReverse_smooth

/-- The seam 4 collar with the bar 45 parameter directions. -/
noncomputable def barFortyFiveFirstCollar : OpenPartialHomeomorph Domain OSpace :=
  barFortyFiveReverseDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.trans seamFourCollar

@[simp] theorem barFortyFiveFirstCollar_apply (p : Domain) :
    barFortyFiveFirstCollar p = seamFourCollar (barFortyFiveReverse p) := rfl

@[simp] theorem barFortyFiveFirstCollar_source : barFortyFiveFirstCollar.source = univ := by
  simp [barFortyFiveFirstCollar]

theorem isOpenEmbedding_barFortyFiveFirstCollar : IsOpenEmbedding barFortyFiveFirstCollar :=
  barFortyFiveFirstCollar.isOpenEmbedding barFortyFiveFirstCollar_source

theorem barFortyFiveFirstCollar_range :
    range barFortyFiveFirstCollar = range seamFourCollar :=
  (barFortyFiveReverse_involutive.surjective.range_comp seamFourCollar)

theorem barFortyFiveFirstCollar_smooth : ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barFortyFiveFirstCollar :=
  seamFourCollar_smooth.comp barFortyFiveReverse_smooth

theorem barFortyFiveFirstCollar_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ barFortyFiveFirstCollar.symm
      barFortyFiveFirstCollar.target := by
  rw [barFortyFiveFirstCollar, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.trans_target]
  exact barFortyFiveReverseDiffeomorph.contMDiff_invFun.comp_contMDiffOn
    (seamFourCollar_symm_smooth.mono inter_subset_left)

theorem disjoint_barFortyFiveFirstCollar_seamFiveCollar :
    Disjoint (range barFortyFiveFirstCollar) (range seamFiveCollar) := by
  rw [barFortyFiveFirstCollar_range]
  exact disjoint_seamFourCollar_seamFiveCollar

/-- **Concrete seam pair for handle bar `45`** with opposite fiber and pants
directions at its two ends (X l.610–617). -/
noncomputable def barFortyFiveSeamPair : SeamPair OSpace :=
  SeamPair.ofEmbeddings barFortyFiveFirstCollar seamFiveCollar
    isOpenEmbedding_barFortyFiveFirstCollar isOpenEmbedding_seamFiveCollar
    disjoint_barFortyFiveFirstCollar_seamFiveCollar

theorem barTwelveSeamPair_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barTwelveSeamPair.chart :=
  seamOneCollar_smooth.sumElim seamTwoCollar_smooth

theorem barTwelveSeamPair_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ barTwelveSeamPair.chart.symm barTwelveSeamPair.chart.target :=
  ofEmbeddings_symm_smooth 𝓘(ℝ, ℂ × ℂ) seamOneCollar seamTwoCollar
    seamOneCollar_source seamTwoCollar_source
    isOpenEmbedding_seamOneCollar isOpenEmbedding_seamTwoCollar
    disjoint_seamOneCollar_seamTwoCollar
    seamOneCollar_symm_smooth seamTwoCollar_symm_smooth

theorem barFortyFiveSeamPair_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barFortyFiveSeamPair.chart :=
  barFortyFiveFirstCollar_smooth.sumElim seamFiveCollar_smooth

theorem barFortyFiveSeamPair_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ barFortyFiveSeamPair.chart.symm
      barFortyFiveSeamPair.chart.target :=
  ofEmbeddings_symm_smooth 𝓘(ℝ, ℂ × ℂ) barFortyFiveFirstCollar seamFiveCollar
    barFortyFiveFirstCollar_source seamFiveCollar_source
    isOpenEmbedding_barFortyFiveFirstCollar isOpenEmbedding_seamFiveCollar
    disjoint_barFortyFiveFirstCollar_seamFiveCollar
    barFortyFiveFirstCollar_symm_smooth seamFiveCollar_symm_smooth

/-- The attaching regions of handle bars `12` and `45` are completely disjoint in `OSpace`. -/
theorem disjoint_barTwelve_barFortyFive :
    Disjoint (range barTwelveSeamPair.chart) (range barFortyFiveSeamPair.chart) := by
  have h12 : range barTwelveSeamPair.chart = range seamOneCollar ∪ range seamTwoCollar :=
    Set.Sum.elim_range seamOneCollar seamTwoCollar
  have h45 : range barFortyFiveSeamPair.chart = range seamFourCollar ∪ range seamFiveCollar :=
    (Set.Sum.elim_range barFortyFiveFirstCollar seamFiveCollar).trans
      (congrArg (· ∪ range seamFiveCollar) barFortyFiveFirstCollar_range)
  rw [h12, h45]
  exact (disjoint_seamOneCollar_seamFourCollar.union_right
    disjoint_seamOneCollar_seamFiveCollar).union_left
    (disjoint_seamTwoCollar_seamFourCollar.union_right disjoint_seamTwoCollar_seamFiveCollar)

end ExoticS4.KnotBar
