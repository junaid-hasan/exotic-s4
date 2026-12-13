module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import ExoticS4.Paper.Manifold.CableBar
public import ExoticS4.Paper.Manifold.SeamSixSections
public import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The full weighted section of the B cable collar

The actual half-turn collar splits into the unit-radius weighted section
and the normal radius. The normalized coordinates use the C-side weight
convention, so the B regular-fiber action is reversed (X l.619–623, 786–792).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- The B cable section in the same orbit convention as the filled C section. -/
def LeftSection : TopologicalSpace.Opens (ℂ × Circle) :=
  ⟨{p | ‖sectionOrbit p‖ < (3 / 2 : ℝ) ^ 2 ∧ sectionOrbit p ≠ 1},
    (isOpen_lt continuous_sectionOrbit.norm continuous_const).inter
      (isOpen_ne_fun continuous_sectionOrbit continuous_const)⟩

/-- The actual normal radius of the half-turn collar in O. -/
abbrev LeftBand := Ioo (0 : ℝ) (1 / 4)

private theorem radius_pos_left (q : seamSixSet) : 0 < ‖q.val.2‖ := by
  simpa only [sub_zero] using q.property.1.1

private theorem radius_lt_left (q : seamSixSet) : ‖q.val.2‖ < 1 / 4 := by
  simpa only [sub_zero] using q.property.1.2

private theorem collar_beta_ne_zero (q : seamSixSet) : q.val.2 ≠ 0 :=
  norm_pos_iff.mp (radius_pos_left q)

private def leftCoordinate (q : seamSixSet) : ℂ × Circle :=
  ((Real.sqrt ‖q.val.2‖ : ℂ) * q.val.1 / q.val.2,
    PantsShear.circlePhase q.val.2 (collar_beta_ne_zero q))

private theorem leftCoordinate_orbit (q : seamSixSet) :
    sectionOrbit (leftCoordinate q) = seamSixOrbit q.val := by
  simp only [sectionOrbit, leftCoordinate, PantsShear.circlePhase, PantsShear.phase,
    seamSixOrbit, div_pow, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (radius_pos_left q).le]
  field_simp [collar_beta_ne_zero q, Complex.ofReal_ne_zero.mpr (radius_pos_left q).ne']

private def leftRaw (p : LeftSection × LeftBand) : ℂ × ℂ :=
  ((Real.sqrt p.2.val : ℂ) * p.1.val.1 * (p.1.val.2 : ℂ), (p.2.val : ℂ) * (p.1.val.2 : ℂ))

private theorem leftRaw_radius (p : LeftSection × LeftBand) : ‖(leftRaw p).2‖ = p.2.val := by
  simp [leftRaw, Real.norm_of_nonneg p.2.property.1.le]

private theorem leftRaw_orbit (p : LeftSection × LeftBand) :
    seamSixOrbit (leftRaw p) = sectionOrbit p.1 := by
  simp only [seamSixOrbit, leftRaw, sectionOrbit, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt p.2.property.1.le]
  field_simp [Complex.ofReal_ne_zero.mpr p.2.property.1.ne', Circle.coe_ne_zero]

private theorem leftRaw_mem (p : LeftSection × LeftBand) : leftRaw p ∈ seamSixSet := by
  have hr := leftRaw_radius p
  have hn : (leftRaw p).2 ≠ 0 := norm_pos_iff.mp (hr.symm ▸ p.2.property.1)
  have h : ‖seamSixOrbit (leftRaw p)‖ < (3 / 2 : ℝ) ^ 2 ∧
      seamSixOrbit (leftRaw p) ≠ 1 := by
    rw [leftRaw_orbit]
    exact p.1.property
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [sub_zero, hr] using p.2.property.1
  · simpa only [sub_zero, hr] using p.2.property.2
  · intro heq
    apply h.2
    rw [seamSixOrbit, heq, div_self hn]
  · have hbound := h.1
    rw [seamSixOrbit, norm_div, norm_pow, div_lt_iff₀ (norm_pos_iff.mpr hn)] at hbound
    exact hbound

/-- The complete B collar, with its order-two core and ordinary hole, is a product
over the weighted section (X l.619–623, 786–792). -/
def seamSixProduct : seamSixSet ≃ₜ LeftSection × LeftBand where
  toFun q := (⟨leftCoordinate q, by
    change ‖sectionOrbit (leftCoordinate q)‖ < (3 / 2 : ℝ) ^ 2 ∧
      sectionOrbit (leftCoordinate q) ≠ 1
    rw [leftCoordinate_orbit]
    exact ⟨seamSixOrbit_norm_lt q.property, seamSixOrbit_ne_one q.property⟩⟩,
    ⟨‖q.val.2‖, radius_pos_left q, radius_lt_left q⟩)
  invFun p := ⟨leftRaw p, leftRaw_mem p⟩
  left_inv q := by
    have hn := collar_beta_ne_zero q
    have hr := Complex.ofReal_ne_zero.mpr (radius_pos_left q).ne'
    apply Subtype.ext
    apply Prod.ext
    · change (Real.sqrt ‖q.val.2‖ : ℂ) *
        ((Real.sqrt ‖q.val.2‖ : ℂ) * q.val.1 / q.val.2) *
        (q.val.2 / (‖q.val.2‖ : ℂ)) = q.val.1
      calc
        _ = (Real.sqrt ‖q.val.2‖ : ℂ) ^ 2 * q.val.1 / (‖q.val.2‖ : ℂ) := by
          field_simp
        _ = q.val.1 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (radius_pos_left q).le]
          exact mul_div_cancel_left₀ _ hr
    · change (‖q.val.2‖ : ℂ) * (q.val.2 / (‖q.val.2‖ : ℂ)) = q.val.2
      field_simp
  right_inv p := by
    have hr := leftRaw_radius p
    have hn := Complex.ofReal_ne_zero.mpr p.2.property.1.ne'
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · change (Real.sqrt ‖(leftRaw p).2‖ : ℂ) * (leftRaw p).1 / (leftRaw p).2 = p.1.val.1
        rw [hr]
        change (Real.sqrt p.2.val : ℂ) *
          ((Real.sqrt p.2.val : ℂ) * p.1.val.1 * (p.1.val.2 : ℂ)) /
            ((p.2.val : ℂ) * (p.1.val.2 : ℂ)) = p.1.val.1
        rw [show (Real.sqrt p.2.val : ℂ) *
            ((Real.sqrt p.2.val : ℂ) * p.1.val.1 * (p.1.val.2 : ℂ)) =
            (Real.sqrt p.2.val : ℂ) ^ 2 * p.1.val.1 * (p.1.val.2 : ℂ) by ring,
          ← Complex.ofReal_pow, Real.sq_sqrt p.2.property.1.le]
        field_simp [Circle.coe_ne_zero]
      · apply Circle.ext
        change (leftRaw p).2 / (‖(leftRaw p).2‖ : ℂ) = _
        rw [hr]
        exact mul_div_cancel_left₀ _ hn
    · exact Subtype.ext hr
  continuous_toFun := by
    have hw : Continuous (fun q : seamSixSet ↦ q.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    have hs : Continuous (fun q : seamSixSet ↦ (Real.sqrt ‖q.val.2‖ : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hw.norm)
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (hs.mul (continuous_fst.comp continuous_subtypeVal)).div hw collar_beta_ne_zero
      · exact (PantsShear.contDiffOn_phase.continuousOn.comp_continuous hw
          collar_beta_ne_zero).subtype_mk _
    · exact hw.norm.subtype_mk _
  continuous_invFun := by
    have h : Continuous leftRaw := by
      have hf : Continuous (fun p : LeftSection × LeftBand ↦ p.1.val) :=
        continuous_subtypeVal.comp continuous_fst
      have hr : Continuous (fun p : LeftSection × LeftBand ↦ p.2.val) :=
        continuous_subtypeVal.comp continuous_snd
      have hφ : Continuous (fun p : LeftSection × LeftBand ↦ (p.1.val.2 : ℂ)) :=
        continuous_subtypeVal.comp (continuous_snd.comp hf)
      exact (((Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hr)).mul
        (continuous_fst.comp hf)).mul hφ).prodMk ((Complex.ofRealCLM.continuous.comp hr).mul hφ)
    exact h.subtype_mk _

private abbrev diskModel := 𝓘(ℝ, ℂ)
private abbrev weightedModel := 𝓘(ℝ, ℂ × ℂ)
private abbrev sectionModel := diskModel.prod (𝓡 1)
private abbrev collarModel := sectionModel.prod 𝓘(ℝ)

/-- The B radius interval with its open-subset smooth structure. -/
abbrev leftBandOpens : TopologicalSpace.Opens ℝ := ⟨LeftBand, isOpen_Ioo⟩

noncomputable instance : ChartedSpace ℝ LeftBand :=
  inferInstanceAs (ChartedSpace ℝ leftBandOpens)

private def seamSixOpens : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨seamSixSet, isOpen_seamSixSet⟩

noncomputable instance : ChartedSpace (ℂ × ℂ) seamSixSet :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) seamSixOpens)

instance : IsManifold weightedModel ∞ seamSixSet :=
  inferInstanceAs (IsManifold weightedModel ∞ seamSixOpens)

attribute [local instance] finrank_real_complex_fact'

private instance : ContMDiffMul diskModel ∞ ℂ where
  contMDiff_mul := by
    change ContMDiff (diskModel.prod diskModel) diskModel ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff

private instance : ContMDiffInv₀ diskModel ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

private theorem seamSixProduct_smooth :
    ContMDiff weightedModel collarModel ∞ seamSixProduct := by
  have hq : ContMDiff weightedModel weightedModel ∞ (Subtype.val : seamSixSet → ℂ × ℂ) :=
    contMDiff_subtypeVal (U := seamSixOpens)
  have hα : ContMDiff weightedModel diskModel ∞ (fun q : seamSixSet ↦ q.val.1) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ)).contMDiff.comp hq
  have hβ : ContMDiff weightedModel diskModel ∞ (fun q : seamSixSet ↦ q.val.2) :=
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ)).contMDiff.comp hq
  have hρ : ContMDiff weightedModel 𝓘(ℝ) ∞ (fun q : seamSixSet ↦ ‖q.val.2‖) := by
    rw [← contMDiffOn_univ]
    exact ((contDiffOn_id : ContDiffOn ℝ ∞ (id : ℂ → ℂ) {z | z ≠ 0}).norm ℂ
      (fun _ hz ↦ hz)).contMDiffOn.comp hβ.contMDiffOn (fun q _ ↦ collar_beta_ne_zero q)
  have hroot := Complex.ofRealCLM.contDiff.contMDiff.comp
    (hρ.sqrt fun q ↦ (radius_pos_left q).ne')
  have hϕ : ContMDiff weightedModel diskModel ∞
      (fun q : seamSixSet ↦ ((leftCoordinate q).2 : ℂ)) :=
    PantsShear.contDiffOn_phase.contMDiffOn.comp_contMDiff hβ collar_beta_ne_zero
  have hsect : ContMDiff weightedModel sectionModel ∞ (fun q ↦ (seamSixProduct q).1) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff LeftSection _).mp
      (((hroot.mul hα).div₀ hβ collar_beta_ne_zero).prodMk
        (hϕ.codRestrict_sphere (fun q ↦ (leftCoordinate q).2.property)))
  exact hsect.prodMk ((TauCeti.ContMDiff.subtypeVal_comp_iff leftBandOpens _).mp hρ)

private theorem seamSixProduct_symm_smooth :
    ContMDiff collarModel weightedModel ∞ seamSixProduct.symm := by
  have hr : ContMDiff collarModel 𝓘(ℝ) ∞ (fun p : LeftSection × LeftBand ↦ p.2.val) :=
    (contMDiff_subtypeVal (U := leftBandOpens)).comp contMDiff_snd
  have hp : ContMDiff collarModel sectionModel ∞ (fun p : LeftSection × LeftBand ↦ p.1.val) :=
    contMDiff_subtypeVal.comp contMDiff_fst
  have hs := Complex.ofRealCLM.contDiff.contMDiff.comp
    (hr.sqrt fun p ↦ p.2.property.1.ne')
  have hϕ := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_snd.comp hp)
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff seamSixOpens _).mp
  exact (((hs.mul (contMDiff_fst.comp hp)).mul hϕ).prodMk_space
    ((Complex.ofRealCLM.contDiff.contMDiff.comp hr).mul hϕ))

/-- The entire weighted B chart, including its cone axis, splits smoothly
in the normalized section and normal radius (X l.619–623). -/
def seamSixProductDiffeomorph : seamSixSet ≃ₘ⟮weightedModel, collarModel⟯
    (LeftSection × LeftBand) where
  toEquiv := seamSixProduct.toEquiv
  contMDiff_toFun := seamSixProduct_smooth
  contMDiff_invFun := seamSixProduct_symm_smooth

/-- Normalization preserves the actual B orbit coordinate, including the cone point. -/
theorem seamSixProduct_orbit (q : seamSixSet) :
    sectionOrbit (seamSixProduct q).1 = seamSixOrbit q.val :=
  leftCoordinate_orbit q

theorem seamSixProduct_first_phase (q : seamSixSet) :
    PantsShear.phase (seamSixProduct q).1.val.1 =
      PantsShear.phase q.val.1 / PantsShear.phase q.val.2 := by
  change PantsShear.phase ((Real.sqrt ‖q.val.2‖ : ℂ) * q.val.1 / q.val.2) = _
  have h : 0 < Real.sqrt ‖q.val.2‖ := Real.sqrt_pos.mpr (radius_pos_left q)
  rw [PantsShear.phase_div, PantsShear.phase_mul]
  have he : PantsShear.phase (Real.sqrt ‖q.val.2‖ : ℂ) = 1 := by
    simp [PantsShear.phase, abs_of_pos h, h.ne']
  rw [he, one_mul]

theorem seamSixProduct_second_phase (q : seamSixSet) :
    ((seamSixProduct q).1.val.2 : ℂ) = PantsShear.phase q.val.2 := rfl

/-- In the normalized section the actual B regular fiber has the reversed C
weights `(-1, 2)` (X l.620–622). -/
theorem seamSixProduct_regular_reverse (u : Circle) (q : seamSixSet) :
    let q' : seamSixSet := ⟨seamSixRotate u q.val, seamSixRotate_mem u q.property⟩
    let c := (seamSixProduct q).1.val
    let c' := (seamSixProduct q').1.val
    c'.1 = (u : ℂ)⁻¹ * c.1 ∧ (c'.2 : ℂ) = (u : ℂ) ^ 2 * (c.2 : ℂ) := by
  intro q' c c'
  have h₁ : q'.val.1 = (u : ℂ) * q.val.1 := by simp [q', seamSixRotate, seamSixSlope]
  have h₂ : q'.val.2 = (u : ℂ) ^ 2 * q.val.2 := by simp [q', seamSixRotate, seamSixSlope]
  have hn : ‖q'.val.2‖ = ‖q.val.2‖ := by
    rw [h₂, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  constructor
  · change (Real.sqrt ‖q'.val.2‖ : ℂ) * q'.val.1 / q'.val.2 =
      (u : ℂ)⁻¹ * ((Real.sqrt ‖q.val.2‖ : ℂ) * q.val.1 / q.val.2)
    rw [hn, h₁, h₂]
    field_simp [u.coe_ne_zero, collar_beta_ne_zero q]
  · change q'.val.2 / (‖q'.val.2‖ : ℂ) =
      (u : ℂ) ^ 2 * (q.val.2 / (‖q.val.2‖ : ℂ))
    rw [hn, h₂, mul_div_assoc]

/-- The full B collar is an open region of the constructed core with these normalized
coordinates (X l.619–623). -/
def leftProductCollar (p : LeftSection × LeftBand) : OSpace :=
  seamSixChart.symm (seamSixProduct.symm p).val

theorem isOpenEmbedding_leftProductCollar : IsOpenEmbedding leftProductCollar := by
  let e := (Homeomorph.setCongr seamSixChart_target_eq.symm).trans
    seamSixChart.symm.toHomeomorphSourceTarget
  have he : IsOpenEmbedding (fun q : seamSixSet ↦ seamSixChart.symm q.val) :=
    seamSixChart.symm.open_target.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  exact he.comp seamSixProduct.symm.isOpenEmbedding

end

end ExoticS4.KnotBar.CableBar
