module

public import ExoticS4.Paper.Manifold.AEndRegularLoops
public import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# The tapered seam-3 attaching collar

The A-end invariant is four times the pants coordinate. In its punctured normal
disc the phase is the circle parameter and the inward radius uses the common
pants taper (X l.496–504, 610–617).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar

/-- Translate the normal disc to zero and move the two finite pants punctures
from 0 and 1 to 0 and 4 in the A-end invariant. -/
private def toAEndDisc : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (p.1 - 3, 4 * p.2)
  invFun q := (q.1 + 3, q.2 / 4)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv q := by apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem toAEndDisc_mem {q : ℂ × ℂ} (h : q ∈ seamOneImage) :
    toAEndDisc q ∈ aEndDiscProductChart.target := by
  change (q.1 - 3 ∈ Metric.ball (0 : ℂ) 1 \ {0}) ∧ 4 * q.2 ∈ ({0, 4} : Set ℂ)ᶜ
  refine ⟨⟨?_, norm_pos_iff.mp h.2.1⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    linarith [h.2.2, pantsTaper_lt_one q.2]
  · have h₀ := h.1.1
    have h₁ := h.1.2
    simpa [Set.mem_compl_iff, mul_eq_zero] using
      (show 4 * q.2 ≠ 0 ∧ 4 * q.2 ≠ 4 from
        ⟨mul_ne_zero (by norm_num) h₀, fun he ↦ h₁ (by linear_combination he / 4)⟩)

private def inModel : OpenPartialHomeomorph Domain (ℂ × ℂ) :=
  (seamOneParam.trans toAEndDisc.toOpenPartialHomeomorph).trans aEndDiscProductChart.symm

private theorem inModel_mem (p : Domain) : inModel p ∈ aEndModelRegion :=
  aEndDiscProductChart.map_target (toAEndDisc_mem (seamOneCoord_mem p))

/-- The tapered seam-3 collar installed in the original corner-filled core. -/
def seamThreeBarCollar : OpenPartialHomeomorph Domain OSpace :=
  inModel.trans aEndChart.symm

theorem seamThreeBarCollar_source : seamThreeBarCollar.source = univ := by
  apply Set.eq_univ_of_forall
  intro p
  refine ⟨⟨⟨mem_univ _, mem_univ _⟩, toAEndDisc_mem (seamOneCoord_mem p)⟩, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, aEndChart_target]
  exact inModel_mem p

theorem isOpenEmbedding_seamThreeBarCollar : IsOpenEmbedding seamThreeBarCollar :=
  seamThreeBarCollar.isOpenEmbedding seamThreeBarCollar_source

/-- The normal phase and radius are unchanged by installation. The orbit
invariant is four times the chosen pants coordinate. -/
theorem seamThreeBarCollar_coordinates (p : Domain) :
    aEndDiscProductChart (aEndChart (seamThreeBarCollar p)) =
      ((fiberSeamRadius p.2.1 p.2.2 : ℂ) * (p.1 : ℂ), 4 * (p.2.1 : ℂ)) := by
  have hm : inModel p ∈ aEndChart.target := aEndChart_target.symm ▸ inModel_mem p
  change aEndDiscProductChart (aEndChart (aEndChart.symm (inModel p))) = _
  rw [aEndChart.right_inv hm]
  change aEndDiscProductChart (aEndDiscProductChart.symm (toAEndDisc (seamOneCoord p))) = _
  rw [aEndDiscProductChart.right_inv (toAEndDisc_mem (seamOneCoord_mem p))]
  exact Prod.ext (add_sub_cancel_left _ _) rfl

/-- A point of the A-end chart is in the tapered collar precisely when its
inward radius lies below the pants-dependent upper bound. -/
theorem mem_seamThreeBarCollar_target (x : OSpace) :
    x ∈ seamThreeBarCollar.target ↔ x ∈ aEndChart.source ∧
      (Real.sqrt ‖(aEndChart x).2‖)⁻¹ <
        (1 / 16 : ℝ) * pantsTaper (((aEndChart x).1 ^ 2 * (aEndChart x).2) / 4) := by
  let q := aEndDiscProductChart (aEndChart x)
  change (x ∈ aEndChart.source ∧ aEndChart x ∈ aEndModelRegion ∧
    q ∈ (univ : Set (ℂ × ℂ)) ∧ (q.1 + 3, q.2 / 4) ∈ seamOneImage) ↔ _
  constructor
  · rintro ⟨hx, hm, _, hs⟩
    have hr := aEndDiscProductChart_radius (aEndChart x) hm
    change ‖q.1‖ = _ at hr
    refine ⟨hx, ?_⟩
    rw [← hr]
    exact (show ‖q.1‖ < (1 / 16 : ℝ) * pantsTaper (q.2 / 4) by
      simpa only [add_sub_cancel_right] using hs.2.2)
  · rintro ⟨hx, hb⟩
    have hm := aEndChart.map_source hx
    rw [aEndChart_target] at hm
    have hq : q ∈ aEndDiscProductChart.target := aEndDiscProductChart.map_source hm
    have hr := aEndDiscProductChart_radius (aEndChart x) hm
    change ‖q.1‖ = _ at hr
    have hz : q.2 ≠ 0 ∧ q.2 ≠ 4 := by simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hq.2
    refine ⟨hx, hm, mem_univ _, ?_⟩
    change q.2 / 4 ∈ PantsShear.pants ∧ 0 < ‖q.1 + 3 - 3‖ ∧
      ‖q.1 + 3 - 3‖ < (1 / 16 : ℝ) * pantsTaper (q.2 / 4)
    rw [add_sub_cancel_right]
    exact ⟨⟨div_ne_zero hz.1 (by norm_num), fun h ↦ hz.2 (by linear_combination 4 * h)⟩,
      norm_pos_iff.mpr hq.1.2, hr ▸ hb⟩

/-- Smoothness in both directions for the actual four-dimensional core atlas. -/
theorem seamThreeBarCollar_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamThreeBarCollar ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamThreeBarCollar.symm seamThreeBarCollar.target := by
  have hf : ContDiff ℝ ∞ toAEndDisc := by change ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ (p.1 - 3, 4 * p.2)); fun_prop
  have hi : ContDiff ℝ ∞ toAEndDisc.symm := by change ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ (p.1 + 3, p.2 / 4)); fun_prop
  refine ⟨?_, ((seamOneParam_symm_smooth.comp' hi.contMDiff.contMDiffOn).comp'
    aEndDiscProduct_smooth.1.contMDiffOn).comp' aEndChart_smooth.1⟩
  exact aEndChart_smooth.2.comp_contMDiff
    (aEndDiscProduct_smooth.2.contMDiffOn.comp_contMDiff
      (hf.contMDiff.comp seamOneParam_smooth) (fun p ↦ toAEndDisc_mem (seamOneCoord_mem p)))
    (fun p ↦ aEndChart_target.symm ▸ inModel_mem p)

/-- The installed collar has the chosen inward A-end radius. -/
theorem seamThreeBarCollar_radius (p : Domain) :
    (Real.sqrt ‖(aEndChart (seamThreeBarCollar p)).2‖)⁻¹ = fiberSeamRadius p.2.1 p.2.2 := by
  have hc := congrArg (fun q : ℂ × ℂ ↦ ‖q.1‖) (seamThreeBarCollar_coordinates p)
  have hx := seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ p)
  have hm := aEndChart.map_source ((mem_seamThreeBarCollar_target _).mp hx).1
  rw [aEndChart_target] at hm
  rw [← aEndDiscProductChart_radius _ hm]
  simpa [Real.norm_of_nonneg (fiberSeamRadius_pos p.2.1.property p.2.2).le] using hc

/-- The three estimates bound the inward radius uniformly in the collar parameter
as the pants point tends to zero, one, or infinity. -/
theorem seamThreeBarCollar_radius_bounds (p : Domain) :
    let τ := (Real.sqrt ‖(aEndChart (seamThreeBarCollar p)).2‖)⁻¹
    let s : ℂ := p.2.1
    τ < (1 / 16 : ℝ) * ‖s‖ ^ 2 ∧ τ < (1 / 16 : ℝ) * ‖s - 1‖ ^ 2 ∧ τ * ‖s‖ ^ 2 < 1 / 16 := by
  intro τ s
  rw [show τ = fiberSeamRadius s p.2.2 from seamThreeBarCollar_radius p]
  have h := fiberSeamRadius_lt_bound p.2.1.property p.2.2
  change fiberSeamRadius s p.2.2 < _ at h
  have hn : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr p.2.1.property.1)
  exact ⟨h.trans_le (mul_le_mul_of_nonneg_left (pantsTaper_le_norm_sq s) (by norm_num)),
    h.trans_le (mul_le_mul_of_nonneg_left (pantsTaper_le_sub_one_sq s) (by norm_num)),
    by nlinarith [mul_lt_mul_of_pos_right h hn, pantsTaper_mul_norm_sq_le_one s]⟩

end

end ExoticS4.KnotBar
