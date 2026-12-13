module

public import ExoticS4.Paper.Manifold.ProductBarMarkedPants
import all ExoticS4.Paper.Manifold.ProductBarPantsExternal
import all ExoticS4.Paper.Manifold.ProductBarMarkedPants
import TauCeti.Geometry.Manifold.Diffeomorph.Germ

/-! # Planar coordinates near the external cuff of bar 45

The coordinate at infinity on each open pair of pants is a positively
oriented smooth germ at the centre of the puncture disk. Straighten this
germ on a whole neighborhood, retaining the original coordinates near the
two finite punctures (X l.624–632, 649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

open StandardMarking
open private endCircleCoord halfAngleOrdinate endRadialCoord externalDiskRotation
  externalDiskRotation_det externalDiskRotation_val externalInputUnit
  exteriorEndFormula_hasFDerivAt from ExoticS4.Paper.Manifold.ProductBarPantsExternal
open private adjustedPantsChart adjustedPantsChart_source adjustedPantsChart_target
  adjustedPantsChart_apply from ExoticS4.Paper.Manifold.ProductBarMarkedPants

@[local fun_prop] private theorem smooth_ofReal (t : ℝ) : ContDiffAt ℝ ∞ Complex.ofReal t :=
  Complex.ofRealCLM.contDiff.contDiffAt

@[local fun_prop] private theorem smooth_re (z : ℂ) : ContDiffAt ℝ ∞ Complex.re z :=
  Complex.reCLM.contDiff.contDiffAt

@[local fun_prop] private theorem smooth_im (z : ℂ) : ContDiffAt ℝ ∞ Complex.im z :=
  Complex.imCLM.contDiff.contDiffAt

private theorem smooth_external :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ exteriorEndFormula z := by
  have ho := (isOpen_ne_fun (f := fun z : ℂ => 2 - z.re ^ 2) (g := fun _ => 0)
    (by fun_prop) continuous_const).mem_nhds (x := 0) (by simp)
  have hi := (isOpen_ne_fun (f := fun z : ℂ => 2 - z.im ^ 2) (g := fun _ => 0)
    (by fun_prop) continuous_const).mem_nhds (x := 0) (by simp)
  filter_upwards [ho, hi] with z hz hw
  change 2 - z.re ^ 2 ≠ 0 at hz
  change 2 - z.im ^ 2 ≠ 0 at hw
  unfold exteriorEndFormula endCircleCoord endRadialCoord halfAngleOrdinate
  fun_prop (disch := assumption)

private theorem straighten (b : Bool) :
    ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
      (∀ z : planarPants, ‖z.val‖ ≤ 3 / 2 → e z = z) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : planarPants, endCoord 2 z =
        exteriorEndFormula (externalDiskRotation b w) → endCoord 2 (e z) = w := by
  let ρ := externalDiskRotation b
  let F := exteriorEndFormula ∘ ρ
  have hρ : ρ 0 = 0 := by simp [ρ, externalDiskRotation_val]
  have hF : F 0 = 0 := by simp [F, hρ]
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ F z := by
    have ht : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa only [hρ] using ρ.continuous.tendsto 0
    filter_upwards [ht.eventually smooth_external] with w hw
    exact hw.comp w (ρ.contMDiff.contDiff.contDiffAt)
  have hd : 0 < (fderiv ℝ F 0).det := by
    have he : DifferentiableAt ℝ exteriorEndFormula (ρ 0) := by
      rw [hρ]
      exact exteriorEndFormula_hasFDerivAt.differentiableAt
    unfold F
    rw [fderiv_comp 0 he
      (ρ.contMDiff.contDiff.differentiable (by simp)).differentiableAt, hρ]
    change 0 < LinearMap.det ((fderiv ℝ exteriorEndFormula 0).toLinearMap.comp
      (fderiv ℝ ρ 0).toLinearMap)
    rw [LinearMap.det_comp]
    change 0 < (fderiv ℝ exteriorEndFormula 0).det * (fderiv ℝ (externalDiskRotation b) 0).det
    rw [externalDiskRotation_det, mul_one]
    exact exteriorEndFormula_det_pos
  obtain ⟨ψ, K, hk, hkb, heq, hg⟩ :=
    TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos (n := ⊤) le_top hf hF hd
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 3))
  have hp : ψ 0 = 0 := hg.eq_of_nhds.trans hF
  have h0 : ψ.symm 0 = 0 := ψ.symm_apply_eq.mpr hp.symm
  obtain ⟨e, he, hfix⟩ := exists_pantsEndAdjustment 2 ψ.symm h0 hk.isClosed hkb
    (fun z hz => ψ.symm_apply_eq.mpr (heq hz).symm)
  refine ⟨e, fun z hz => hfix z ?_, ?_⟩
  · intro h
    have hlt := mem_ball_zero_iff.mp (hkb h)
    change ‖(2 * z.val)⁻¹‖ < _ at hlt
    rw [norm_outerCoord] at hlt
    have hpos := norm_pos_iff.mpr z.property.1
    rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)] at hlt
    linarith
  · have cont := hf.self_of_nhds.continuousAt
    have hball : ∀ᶠ w in 𝓝 0, ‖F w‖ < 1 / 3 :=
      cont.norm.eventually (gt_mem_nhds (by simp [hF]))
    filter_upwards [hg, hball] with w hw hbw
    intro z hz
    have hm : endCoord 2 z ∈ endDisk :=
      ⟨norm_pos_iff.mpr (endCoord_ne_zero _ z.property), hz.symm ▸ hbw⟩
    exact (he ⟨z, hm⟩).trans (ψ.symm_apply_eq.mpr (hz.trans hw.symm))

/-- A signed level of the external cuff on the indicated sheet, using the
angular direction of that sheet's end coordinate (X l.649–656). -/
@[expose] def waist (b : Bool) (u : Circle) (s : ℝ) : RoundedBoundary :=
  externalCuffCollar ((if b then u else u⁻¹), if b then s else -s)

theorem waist_mem (b : Bool) (u : Circle) {s : ℝ} (hs : 0 < s) :
    waist b u s ∈ (roundedPantsChart b).source :=
  (roundedPantsChart_mem_source _ _).mpr
    ⟨(actualExternalPoint b u hs).val.property,
      (mem_roundedPants b _).mp (actualExternalPoint b u hs).property⟩

/-- Given either sheet, construct a smooth planar parametrization retaining
the original finite ends and radial on a neighborhood of the external end
(X l.624–632, 649–656). -/
theorem exists_sheet_chart (b : Bool) :
    ∃ p : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞,
      p.source = (roundedPantsChart b).source ∧ p.target = PantsShear.pants ∧
      (∀ x ∈ (roundedPantsChart b).source, ‖roundedPantsChart b x‖ ≤ 3 / 2 →
        p x = roundedPantsChart b x) ∧
      ∃ ε > 0, ∀ (u : Circle) (s : ℝ), 0 < s → s < ε →
        p (waist b u s) = (2 * (openedExternalRadius s • (u : ℂ)))⁻¹ := by
  obtain ⟨e, hfix, h⟩ := straighten b
  refine ⟨adjustedPantsChart b e, adjustedPantsChart_source b e,
    adjustedPantsChart_target b e, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hne⟩ := (roundedPantsChart_mem_source b x).mp hx
    let y : roundedPants b := ⟨⟨x, hx⟩, (mem_roundedPants b _).mpr hne⟩
    change ‖roundedPantsChart b y.val.val‖ ≤ 3 / 2 → adjustedPantsChart b e y.val.val =
      roundedPantsChart b y.val.val
    rw [roundedPantsChart_apply, adjustedPantsChart_apply]
    intro hy
    rw [hfix _ hy]
  · obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨ε, hε, hρ⟩ :=
      Metric.continuousAt_iff.mp (openedExternalRadius_continuous.continuousAt (x := 0)) r hr
    refine ⟨ε, hε, fun u s hs hsε => ?_⟩
    let w := openedExternalRadius s • (u : ℂ)
    have hw : dist w 0 < r := by
      have hh := hρ (x := s) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])
      simpa [w, norm_smul, Real.dist_eq, abs_of_pos (openedExternalRadius_pos hs)] using hh
    let z := roundedPantsDiffeomorph b (actualExternalPoint b u hs)
    have hz : endCoord 2 z = exteriorEndFormula (externalDiskRotation b w) := by
      unfold z
      rw [actualExternalPoint_endCoord, externalDiskRotation_val]
      cases b <;> simp [w, externalInputUnit]
    have he := hrg hw z hz
    change (2 * (e z).val)⁻¹ = w at he
    have hne := (e z).property.1
    change adjustedPantsChart b e (actualExternalPoint b u hs).val.val = _
    rw [adjustedPantsChart_apply]
    change (e z).val = (2 * w)⁻¹
    rw [← he, mul_inv, inv_inv]
    field_simp

end ExoticS4.KnotBar.ProductBar.Plane
