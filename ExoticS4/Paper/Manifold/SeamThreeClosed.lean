module

public import ExoticS4.Paper.Manifold.CoreWinding
public import ExoticS4.Paper.Manifold.SeamThreeTaper

/-!
# Closed normal truncations of the seam-3 collar

The original bundle base coordinate extends over the filling. Deep in the A-end
its modulus separates the collar from the boundary of the chart, so a bound on
the normal parameter cuts out a closed subset of the entire core (X l.618–623).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

private theorem mem_aEndBundleChart_of_norm {x : BundleSpace} (hx : 1 < ‖BundleSpace.proj x‖) :
    x ∈ aEndBundleChart.source := by
  rw [aEndBundleChart, OpenGlue.partialHomeomorph_source]
  have h : x ∈ range (OpenGlue.inl bundleGlue) ∪ range (OpenGlue.inr bundleGlue) :=
    (OpenGlue.range_inl_union_range_inr (e := bundleGlue)).symm ▸ mem_univ x
  rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨p, (aEndBlockAChart_source _ _).mpr hx, rfl⟩
  · exact Or.inr ⟨p, (aEndBlockBChart_source _ _).mpr hx, rfl⟩

/-- On the A-end the second chart coordinate is the global filled base. -/
theorem aEndChart_snd_eq_filledBase {x : OSpace} (hx : x ∈ aEndChart.source) :
    (aEndChart x).2 = filledBase x := by
  change x ∈ bundleOpenInclusion.target ∧ bundleOpenInclusion.symm x ∈ aEndBundleChart.source at hx
  have he : bundleInclusion (bundleOpenInclusion.symm x) = x := bundleOpenInclusion.right_inv hx.1
  change (aEndBundleChart (bundleOpenInclusion.symm x)).2 = _
  rw [aEndBundleChart_snd hx.2, ← filledBase_bundle, he]

private theorem bundle_mem_aEndChart {x : BundleSpace} (hx : 1 < ‖BundleSpace.proj x‖) :
    bundleInclusion x ∈ aEndChart.source := by
  have hall : x ∈ bundleOpenInclusion.source := bundleInclusion_source ▸ mem_univ _
  change bundleOpenInclusion x ∈ bundleOpenInclusion.target ∧
    bundleOpenInclusion.symm (bundleOpenInclusion x) ∈ aEndBundleChart.source
  exact ⟨bundleOpenInclusion.map_source hall, (bundleOpenInclusion.left_inv hall).symm ▸ mem_aEndBundleChart_of_norm hx⟩

/-- The A-end occupies precisely the part of the filled core where the global
base coordinate has modulus greater than one. -/
theorem mem_aEndChart_source_iff (x : OSpace) :
    x ∈ aEndChart.source ↔ 1 < ‖filledBase x‖ := by
  constructor
  · intro hx
    have hm := aEndChart.map_source hx
    rw [aEndChart_target] at hm
    rw [← aEndChart_snd_eq_filledBase hx]
    exact hm.1
  · intro h
    have hx : x ∈ range (OpenGlue.inl fillGlue) ∪ range (OpenGlue.inr fillGlue) :=
      (OpenGlue.range_inl_union_range_inr (e := fillGlue)).symm ▸ mem_univ x
    rcases hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact bundle_mem_aEndChart h
    · have hα : q.val.1 ≠ 0 := by
        intro he
        change 1 < ‖1 + q.val.1‖ at h
        simp [he] at h
      have hq : q ∈ fillGlue.target := fillGlue_target_eq ▸ hα
      have he : bundleInclusion (fillGlue.symm q) = OpenGlue.inr fillGlue q :=
        OpenGlue.inl_eq_inr_iff.mpr ⟨fillGlue.map_target hq, fillGlue.right_inv hq⟩
      rw [← he] at h ⊢
      exact bundle_mem_aEndChart h

private def pantsCoord (x : OSpace) : ℂ := (aEndChart x).1 ^ 2 * (aEndChart x).2 / 4

private theorem pantsCoord_collar (p : BarPantsCollar.Domain) :
    pantsCoord (seamThreeBarCollar p) = p.2.1.val := by
  have he := congrArg Prod.snd (seamThreeBarCollar_coordinates p)
  change (aEndChart (seamThreeBarCollar p)).1 ^ 2 * (aEndChart (seamThreeBarCollar p)).2 =
    4 * (p.2.1.val : ℂ) at he
  unfold pantsCoord
  rw [he]
  ring

private theorem collar_source (p : BarPantsCollar.Domain) : seamThreeBarCollar p ∈ aEndChart.source :=
  ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ p))).1

private theorem collar_radius_base (p : BarPantsCollar.Domain) :
    (Real.sqrt ‖filledBase (seamThreeBarCollar p)‖)⁻¹ = fiberSeamRadius p.2.1 p.2.2 := by
  rw [← aEndChart_snd_eq_filledBase (collar_source p)]
  exact seamThreeBarCollar_radius p

/-- Each seam-3 collar point lies deep in the original A-end. -/
theorem seamThreeBarCollar_base_bound (p : BarPantsCollar.Domain) :
    256 < ‖filledBase (seamThreeBarCollar p)‖ := by
  set r := ‖filledBase (seamThreeBarCollar p)‖
  have hr : 0 < r := norm_pos_iff.mpr (filledBase_ne_zero _)
  have he := (collar_radius_base p).trans_lt (fiberSeamRadius_lt_bound p.2.1.property p.2.2)
  have h : (Real.sqrt r)⁻¹ < 1 / 16 := lt_trans he (by linarith [pantsTaper_lt_one p.2.1.val])
  rw [inv_eq_one_div, div_lt_div_iff₀ (Real.sqrt_pos.mpr hr) (by norm_num)] at h
  nlinarith [Real.sq_sqrt hr.le, sq_nonneg (Real.sqrt r - 16)]

/-- The normal parameter recovered by the inverse chart, expressed using the
global base coordinate and the A-end pants coordinate. -/
theorem seamThreeBarCollar_symm_height {x : OSpace} (hx : x ∈ seamThreeBarCollar.target) :
    (seamThreeBarCollar.symm x).2.2 =
      unitLogit (16 * (Real.sqrt ‖filledBase x‖)⁻¹ /
        pantsTaper ((aEndChart x).1 ^ 2 * (aEndChart x).2 / 4)) := by
  let p := seamThreeBarCollar.symm x
  have he : seamThreeBarCollar p = x := seamThreeBarCollar.right_inv hx
  change p.2.2 = unitLogit (16 * (Real.sqrt ‖filledBase x‖)⁻¹ / pantsTaper (pantsCoord x))
  rw [← he, collar_radius_base, pantsCoord_collar]
  have h : 16 * fiberSeamRadius p.2.1 p.2.2 / pantsTaper p.2.1 = unitSigmoid p.2.2 := by
    unfold fiberSeamRadius
    field_simp [(pantsTaper_pos p.2.1.property).ne']
  rw [h, unitLogit_unitSigmoid]

private theorem pantsCoord_mem {x : OSpace} (hx : x ∈ aEndChart.source) : pantsCoord x ∈ PantsShear.pants := by
  have hm := aEndChart.map_source hx
  rw [aEndChart_target] at hm
  let q := aEndDiscProductChart (aEndChart x)
  have hq : q ∈ aEndDiscProductChart.target := aEndDiscProductChart.map_source hm
  have hz : q.2 ≠ 0 ∧ q.2 ≠ 4 := by
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hq.2
  exact ⟨div_ne_zero hz.1 (by norm_num : (4 : ℂ) ≠ 0), fun h ↦ hz.2 (by change q.2 / 4 = 1 at h; linear_combination 4 * h)⟩

private theorem mem_trunc_iff (R : ℝ) (x : OSpace) :
    x ∈ seamThreeBarCollar '' {p : BarPantsCollar.Domain | p.2.2 ≤ R} ↔
      x ∈ aEndChart.source ∧ (Real.sqrt ‖filledBase x‖)⁻¹ ≤ fiberSeamRadius (pantsCoord x) R := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨collar_source p, ?_⟩
    rw [collar_radius_base, pantsCoord_collar]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (unitSigmoid_strictMono.monotone hp) (by norm_num))
      (pantsTaper_nonneg _)
  · rintro ⟨hs, h⟩
    have hupper := h.trans_lt (fiberSeamRadius_lt_bound (pantsCoord_mem hs) R)
    have ht : x ∈ seamThreeBarCollar.target := (mem_seamThreeBarCollar_target x).mpr
      ⟨hs, by
        change (Real.sqrt ‖(aEndChart x).2‖)⁻¹ < (1 / 16 : ℝ) * pantsTaper (pantsCoord x)
        rw [aEndChart_snd_eq_filledBase hs]
        exact hupper⟩
    let p := seamThreeBarCollar.symm x
    have he : seamThreeBarCollar p = x := seamThreeBarCollar.right_inv ht
    refine ⟨p, ?_, he⟩
    rw [← he, collar_radius_base, pantsCoord_collar] at h
    change p.2.2 ≤ R
    by_contra! hR
    exact h.not_gt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (unitSigmoid_strictMono hR) (by norm_num))
      (pantsTaper_pos p.2.1.property))

/-- Every bounded normal truncation of the seam-3 attaching collar is closed
in the entire corner-filled core (X l.618–623). -/
theorem seamThreeBarCollar_closed_trunc (R : ℝ) :
    IsClosed (seamThreeBarCollar '' {p : BarPantsCollar.Domain | p.2.2 ≤ R}) := by
  let K : Set OSpace := {x | 2 ≤ ‖filledBase x‖}
  have hK : IsClosed K := isClosed_le continuous_const filledBase.continuous.norm
  have hs (x : K) : x.val ∈ aEndChart.source :=
    (mem_aEndChart_source_iff x.val).mpr (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) x.property)
  let A : C(K, ℂ × ℂ) := ⟨fun x ↦ aEndChart x.val,
    aEndChart.continuousOn.comp_continuous continuous_subtypeVal hs⟩
  have hc : Continuous (fun x : K ↦ pantsCoord x.val) :=
    ((A.continuous.fst.pow 2).mul A.continuous.snd).div_const 4
  let T : Set K := {x | (Real.sqrt ‖filledBase x.val‖)⁻¹ ≤ fiberSeamRadius (pantsCoord x.val) R}
  have hT : IsClosed T := isClosed_le
    ((Real.continuous_sqrt.comp (filledBase.continuous.comp continuous_subtypeVal).norm).inv₀
      (fun x ↦ (Real.sqrt_pos.mpr (norm_pos_iff.mpr (filledBase_ne_zero x.val))).ne'))
    (continuous_const.mul (contDiff_pantsTaper.continuous.comp hc))
  have he : seamThreeBarCollar '' {p : BarPantsCollar.Domain | p.2.2 ≤ R} = Subtype.val '' T := by
    ext x
    constructor
    · intro hx
      have ht := ((mem_trunc_iff R _).mp hx).2
      obtain ⟨p, _, rfl⟩ := hx
      have hk : seamThreeBarCollar p ∈ K :=
        (by norm_num : (2 : ℝ) ≤ 256).trans (seamThreeBarCollar_base_bound p).le
      exact ⟨⟨_, hk⟩, ht, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (mem_trunc_iff R p.val).mpr ⟨hs p, hp⟩
  rw [he]
  exact hK.isClosedEmbedding_subtypeVal.isClosedMap T hT

end

end ExoticS4.KnotBar
