module

public import ExoticS4.Paper.Manifold.BarZeroThreeCorePair
public import ExoticS4.Paper.Manifold.BundleBaseLoops

/-!
# The pants labels on the core side of bar 03

The holomorphic involution exchanging one and infinity places the physical
outer leg of seam three at the second self cuff and fixes the middle leg
(X l.610–648). The normal and circle parameters are unchanged.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

private def swapPoint (z : pants) : pants :=
  ⟨z.val / (z.val - 1), div_ne_zero z.property.1 (sub_ne_zero.mpr z.property.2), by
    intro he
    have := (div_eq_iff (sub_ne_zero.mpr z.property.2)).mp he
    have h : (0 : ℂ) = 1 := by linear_combination -this
    exact zero_ne_one h⟩

private theorem swap_sub_one (z : pants) : (swapPoint z : ℂ) - 1 = (z.val - 1)⁻¹ := by
  change z.val / (z.val - 1) - 1 = _
  field_simp [sub_ne_zero.mpr z.property.2]
  ring

private theorem swap_swap (z : pants) : swapPoint (swapPoint z) = z := by
  apply Subtype.ext
  change (swapPoint z : ℂ) / ((swapPoint z : ℂ) - 1) = _
  rw [swap_sub_one, div_inv_eq_mul]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr z.property.2)

/-- The involution of the punctured plane fixing zero and exchanging one and infinity. -/
def barZeroThreePantsSwap : pants ≃ₜ pants where
  toFun := swapPoint
  invFun := swapPoint
  left_inv := swap_swap
  right_inv := swap_swap
  continuous_toFun := (continuous_subtypeVal.div (continuous_subtypeVal.sub continuous_const)
    (fun z : pants ↦ sub_ne_zero.mpr z.property.2)).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.div (continuous_subtypeVal.sub continuous_const)
    (fun z : pants ↦ sub_ne_zero.mpr z.property.2)).subtype_mk _

@[simp] theorem barZeroThreePantsSwap_apply (z : pants) :
    (barZeroThreePantsSwap z : ℂ) = z.val / (z.val - 1) := rfl

/-- The holomorphic cusp involution is smooth on the pants. -/
theorem barZeroThreePantsSwap_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ barZeroThreePantsSwap := by
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : pants ↦ (z : ℂ) / ((z : ℂ) - 1)) :=
    (show ContDiffOn ℝ ∞ (fun z : ℂ ↦ z / (z - 1)) PantsShear.pants from
      by
        simp only [div_eq_mul_inv]
        exact contDiffOn_id.mul ((contDiffOn_id.sub contDiffOn_const).inv
          (fun (z : ℂ) (hz : z ∈ PantsShear.pants) ↦ sub_ne_zero.mpr hz.2))).contMDiffOn.comp_contMDiff
        contMDiff_subtypeVal (fun z ↦ z.property)
  have hm (z : pants) : (barZeroThreePantsSwap z : ℂ) ∈ pantsInclusion.target := by
    rw [pantsInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (barZeroThreePantsSwap z).property
  refine (pantsInclusion_symm_smooth.comp_contMDiff hc hm).congr (fun z ↦ ?_)
  exact (pantsInclusion.left_inv (by simp [pantsInclusion] : barZeroThreePantsSwap z ∈ pantsInclusion.source)).symm

/-- The two puncture winding numbers transform as `(m,n) ↦ (m−n,−n)`.
In particular the positively oriented leg around one maps to the positive
exterior leg, while the leg around zero retains its orientation. -/
theorem barZeroThreePantsSwap_degrees {z : pants} (γ : Path z z) :
    let δ := γ.map barZeroThreePantsSwap.continuous
    let B := basePuncturePhase 0 (.inl rfl)
    let C := basePuncturePhase 1 (.inr rfl)
    Circle.degree (δ.map B.continuous) = Circle.degree (γ.map B.continuous) - Circle.degree (γ.map C.continuous) ∧
    Circle.degree (δ.map C.continuous) = -Circle.degree (γ.map C.continuous) := by
  intro δ B C
  have hb : Circle.degree (δ.map B.continuous) =
      Circle.degree ((γ.map B.continuous).mul (γ.map C.continuous).inv) := by
    apply Circle.degree_congr
    intro t
    apply Circle.ext
    change PantsShear.phase ((barZeroThreePantsSwap (γ t) : ℂ) - 0) =
      (PantsShear.phase ((γ t : ℂ) - 0)) * (PantsShear.phase ((γ t : ℂ) - 1))⁻¹
    rw [sub_zero, sub_zero, barZeroThreePantsSwap_apply, PantsShear.phase_div, div_eq_mul_inv]
  have hc : Circle.degree (δ.map C.continuous) = Circle.degree (γ.map C.continuous).inv := by
    apply Circle.degree_congr
    intro t
    apply Circle.ext
    change PantsShear.phase ((swapPoint (γ t) : ℂ) - 1) = (PantsShear.phase ((γ t : ℂ) - 1))⁻¹
    rw [swap_sub_one, ← one_div, PantsShear.phase_div]
    simp [PantsShear.phase]
  rw [hb, hc, Circle.degree_mul, Circle.degree_inv]
  exact ⟨(sub_eq_add_neg _ _).symm, rfl⟩

/-- Apply the permutation to the seam-three pants coordinate only. -/
def barZeroThreeDomainSwap : Domain ≃ₜ Domain :=
  (Homeomorph.refl Circle).prodCongr (barZeroThreePantsSwap.prodCongr (Homeomorph.refl ℝ))

private def swapParameters : Parameters ≃ₜ Parameters :=
  (Homeomorph.refl Domain).sumCongr barZeroThreeDomainSwap

private theorem swapDomain_smooth : ContMDiff model model ∞ barZeroThreeDomainSwap :=
  contMDiff_fst.prodMk ((barZeroThreePantsSwap_smooth.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))

private theorem swapParameters_smooth : ContMDiff model model ∞ swapParameters :=
  ContMDiff.inl.sumElim (ContMDiff.inr.comp swapDomain_smooth)

/-- The smooth disjoint core collars of bar 03, with its seam-three self cuffs
labeled by the physical middle and exterior legs in that order. -/
def barZeroThreeMarkedSeamPair : SeamPair OSpace where
  chart := swapParameters.toOpenPartialHomeomorph.trans barZeroThreeSeamPair.chart
  source := by
    rw [OpenPartialHomeomorph.trans_source, barZeroThreeSeamPair.source]
    simp

@[simp] theorem barZeroThreeMarkedSeamPair_inl (p : Domain) :
    barZeroThreeMarkedSeamPair.chart (.inl p) = seamZeroBarCollar p := rfl

@[simp] theorem barZeroThreeMarkedSeamPair_inr (p : Domain) :
    barZeroThreeMarkedSeamPair.chart (.inr p) = seamThreeBarCollar (collarBelow barZeroThreeHeight
      (p.1, barZeroThreePantsSwap p.2.1, p.2.2)) := rfl

theorem barZeroThreeMarkedSeamPair_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ barZeroThreeMarkedSeamPair.chart :=
  barZeroThreeSeamPair_smooth.comp swapParameters_smooth

theorem barZeroThreeMarkedSeamPair_symm_smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞
    barZeroThreeMarkedSeamPair.chart.symm barZeroThreeMarkedSeamPair.chart.target := by
  have ht : barZeroThreeMarkedSeamPair.chart.target ⊆ barZeroThreeSeamPair.chart.target := fun _ h ↦ h.1
  exact swapParameters_smooth.comp_contMDiffOn (barZeroThreeSeamPair_symm_smooth.mono ht)

/-- Relabeling the pants preserves both closed normal truncations. -/
theorem barZeroThreeMarkedSeamPair_hasClosedTruncations : barZeroThreeMarkedSeamPair.HasClosedTruncations := by
  refine ⟨barZeroThreeSeamPair_hasClosedTruncations.1, fun R ↦ ?_⟩
  have he : (fun p : Domain ↦ barZeroThreeMarkedSeamPair.chart (.inr p)) '' {p | p.2.2 ≤ R} =
      (fun p : Domain ↦ barZeroThreeSeamPair.chart (.inr p)) '' {p | p.2.2 ≤ R} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨barZeroThreeDomainSwap p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨barZeroThreeDomainSwap.symm p, hp, ?_⟩
      change barZeroThreeSeamPair.chart (.inr (barZeroThreeDomainSwap (barZeroThreeDomainSwap.symm p))) = _
      rw [barZeroThreeDomainSwap.apply_symm_apply]
  rw [he]
  exact barZeroThreeSeamPair_hasClosedTruncations.2 R

end ExoticS4.KnotBar
