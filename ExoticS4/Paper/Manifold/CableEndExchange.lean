module

import all ExoticS4.Paper.Manifold.SeamSevenCable

public import ExoticS4.Paper.Manifold.CableOrbitInversion
public import ExoticS4.Paper.Manifold.CableOrbitMatch

/-!
# The end exchange of the weighted cable sections

The two ordinary matches of bar 67 exchange the puncture end and the outside
end. The map fixes the cone point and lifts to the actual B and C sections,
with reversed regular fibers (X l.605, 619–623, 646–647).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

namespace ExoticS4.KnotBar.CableBar

noncomputable section

/-- Read the B orbit annulus as the disk punctured at 1. -/
def leftOrbitDisk : LeftOrbit ≃ₜ ↥(ball (0 : ℂ) (9 / 4) \ {1}) :=
  Homeomorph.setCongr (by
    ext z
    change (‖z‖ < (3 / 2 : ℝ) ^ 2 ∧ z ≠ 1) ↔ z ∈ ball (0 : ℂ) (9 / 4) \ {1}
    norm_num [mem_ball_zero_iff])

/-- Read the C orbit annulus as the disk punctured at 2. -/
def rightOrbitDisk : RightOrbit ≃ₜ ↥(ball (1 : ℂ) (3 / 2) \ {2}) :=
  Homeomorph.setCongr (by
    ext z
    change (‖z - 1‖ < 3 / 2 ∧ z ≠ 2) ↔ z ∈ ball (1 : ℂ) (3 / 2) \ {2}
    simp [mem_ball, dist_eq_norm])

/-- The concrete orbit match that exchanges the ordinary ends and fixes the cone
point in Table 2 (X l.605, 619–623). -/
def endExchange : OrbitMatch where
  base := leftOrbitDisk.trans (swappedOrbitDisks.trans rightOrbitDisk.symm)
  factor := swappedOrbitMultiplier.comp leftOrbitDisk.toContinuousMap
  factor_ne_zero z := swappedOrbitMultiplier_ne_zero (leftOrbitDisk z)
  base_eq z := swappedOrbitDisks_eq_mul (leftOrbitDisk z)

/-- This exchange lifts without removing the cone point from either section.
The B regular action has the opposite weight convention to the C action. -/
def sectionEndExchange : LeftSection ≃ₜ Section :=
  endExchange.sectionHomeomorph

set_option maxHeartbeats 500000 in
-- Elaborating the compositions through the open orbit subtype is expensive.
private theorem endExchange_factor_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ endExchange.factor := by
  have hf : ContDiffOn ℝ ∞ swapOrbitFactor (ball (0 : ℂ) (9 / 4) \ {1}) :=
    fun _ h ↦ (contDiffAt_swapOrbitFactor h).contDiffWithinAt
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : LeftOrbit → ℂ) :=
    contMDiff_subtypeVal
  have hm (z : LeftOrbit) : z.val ∈ ball (0 : ℂ) (9 / 4) \ {1} :=
    (leftOrbitDisk z).property
  have hc := hf.contMDiffOn.comp_contMDiff hv hm
  exact hc.congr fun z ↦ swappedOrbitMultiplier_eq (leftOrbitDisk z)

set_option maxHeartbeats 500000 in
-- The target subtype introduces the same chart coercions as the forward direction.
private theorem endExchange_inverse_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ endExchange.base.symm := by
  have hf : ContDiffOn ℝ ∞ swapOrbitsInv (ball (1 : ℂ) (3 / 2) \ {2}) :=
    fun _ h ↦ (contDiffAt_swapOrbitsInv h).contDiffWithinAt
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : RightOrbit → ℂ) :=
    contMDiff_subtypeVal
  have hm (z : RightOrbit) : z.val ∈ ball (1 : ℂ) (3 / 2) \ {2} :=
    (rightOrbitDisk z).property
  have hc := hf.contMDiffOn.comp_contMDiff hv hm
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff LeftOrbit _).mp
    (hc.congr fun z ↦ swappedOrbitDisks_symm_eq (rightOrbitDisk z))

attribute [local instance] finrank_real_complex_fact'

/-- The smooth weighted match of the entire cable section, including its exceptional
circle (X l.619–623, 646–647). -/
def sectionEndExchangeDiffeomorph :
    LeftSection ≃ₘ⟮(𝓘(ℝ, ℂ)).prod (𝓡 1), (𝓘(ℝ, ℂ)).prod (𝓡 1)⟯ Section :=
  endExchange.sectionDiffeomorph endExchange_factor_smooth endExchange_inverse_smooth

theorem endExchange_cone (z : LeftOrbit) (hz : z.val = 0) :
    (endExchange.base z).val = 0 :=
  swappedOrbitDisks_zero (leftOrbitDisk z) hz

theorem sectionEndExchange_orbit (p : LeftSection) :
    rightOrbitMap (sectionEndExchange p) = endExchange.base (leftOrbitMap p) :=
  endExchange.sectionHomeomorph_orbit p

/-- The exchanged image of the B-node orbit lies on the ordinary-puncture
side of the C cable (X l.786–792). -/
theorem sectionEndExchange_re_gt (p : LeftSection) (hp : ‖sectionOrbit p.val‖ = 121 / 64) :
    1 < (sectionOrbit (sectionEndExchange p).val).re := by
  let z : ↥(ball (0 : ℂ) (9 / 4) \ {1}) := leftOrbitDisk (leftOrbitMap p)
  have hz : z.val = sectionOrbit p.val := rfl
  have htarget : (endExchange.base (leftOrbitMap p)).val = (swappedOrbitDisks z).val := rfl
  have hnorm : ‖z.val‖ = 121 / 64 := (congrArg norm hz).trans hp
  have horbit : sectionOrbit (sectionEndExchange p).val = (swappedOrbitDisks z).val :=
    (congrArg Subtype.val (sectionEndExchange_orbit p)).trans htarget
  exact swappedOrbitDisks_re_gt_of_eq z horbit hnorm

/-- The end exchange reverses the signed winding before reading it about
the C puncture (X l.786–792). -/
theorem sectionEndExchange_ordinary_degree {p : LeftSection} {u v : Circle}
    (γ : Path p p) (μ : Path u u) (ν : Path v v)
    (hγ : ∀ t, sectionOrbit (γ t).val = (121 / 64 : ℂ) * (μ t : ℂ))
    (hν : ∀ t, (ν t : ℂ) =
      PantsShear.phase (sectionOrbit (sectionEndExchange (γ t)).val - 2)) :
    Circle.degree ν = -Circle.degree μ := by
  let f := leftOrbitDisk.toContinuousMap.comp leftOrbitMap
  refine degree_swappedOrbitDisks (γ.map f.continuous) μ ν hγ fun t ↦ ?_
  have h := congrArg Subtype.val (sectionEndExchange_orbit (γ t))
  change sectionOrbit (sectionEndExchange (γ t)).val = (swappedOrbitDisks (f (γ t))).val at h
  rw [hν, h]
  rfl

theorem sectionEndExchange_weightedRotate (u : Circle) (p : LeftSection) :
    let q : LeftSection := ⟨OrbitMatch.weightedRotate u p.val, by
      change sectionOrbit (OrbitMatch.weightedRotate u p.val) ∈ LeftOrbit
      rw [OrbitMatch.weightedRotate_orbit]
      exact p.property⟩
    (sectionEndExchange q).val = OrbitMatch.weightedRotate u (sectionEndExchange p).val :=
  endExchange.sectionHomeomorph_weightedRotate u p

/-- The normalized B collar lies outside the entire weighted C chart
(X l.505–523, 619–623). -/
theorem leftProductCollar_disjoint_weightedC :
    Disjoint (range leftProductCollar) seamSevenWeightedChart.source := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hC
  let q₆ := seamSixProduct.symm p
  let x := seamSixBundleChart.symm q₆.val
  have hB : BundleSpace.proj x ∈ baseEndAnnulus 0 := by
    rw [show BundleSpace.proj x = q₆.val.2 from seamSixBundleChart_symm_proj q₆.property]
    exact q₆.property.left
  have hC' := seamSevenWeightedChart_inl_base hC
  exact (not_lt_of_ge (baseEndAnnulus_one_re hC').le) (baseEndAnnulus_zero_re hB)

/-- The normalized attaching collars have disjoint images in the filled core. -/
theorem disjoint_cableProductCollars :
    Disjoint (range leftProductCollar) (range rightCollar) := by
  refine leftProductCollar_disjoint_weightedC.mono_right ?_
  rintro _ ⟨q, rfl⟩
  have hq : (seamSevenProduct.symm q).val ∈ seamSevenCableChart.target := by
    rw [seamSevenCableChart_target]
    exact (seamSevenProduct.symm q).property
  have hC := seamSevenCableChart.map_target hq
  rw [seamSevenCableChart, OpenPartialHomeomorph.trans_source] at hC
  exact hC.1

private def matchRadii : Band ≃ₜ LeftBand :=
  (affineHomeomorph (1 / 6 : ℝ) (-1 / 12) (by norm_num)).subtype (by
    intro r
    change (1 / 2 < r ∧ r < 2) ↔
      0 < (1 / 6 : ℝ) * r + (-1 / 12) ∧ (1 / 6 : ℝ) * r + (-1 / 12) < 1 / 4
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- Convert common cable parameters to the normalized B section and normal radius. -/
def reparametrizeB : Section × Band ≃ₜ LeftSection × LeftBand :=
  sectionEndExchange.symm.prodCongr matchRadii

/-- Express the B collar coordinates in the common parameters of the bar. -/
abbrev matchedLeftParameters : LeftSection × LeftBand ≃ₜ Section × Band :=
  reparametrizeB.symm

private def matchRadiiDiffeomorph : Band ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ LeftBand where
  toEquiv := matchRadii.toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff leftBandOpens _).mp
    have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : Band → ℝ) :=
      contMDiff_subtypeVal (U := bandOpens)
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : Band ↦ (1 / 6 : ℝ) * r.val + -1 / 12)
    exact (contMDiff_const.mul h).add contMDiff_const
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff bandOpens _).mp
    have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : LeftBand → ℝ) :=
      contMDiff_subtypeVal (U := leftBandOpens)
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : LeftBand ↦ (r.val - (-1 / 12)) / (1 / 6))
    exact (h.sub contMDiff_const).div_const _

/-- The B collar parameters in the common smooth interval product. -/
def matchedLeftDiffeomorph :
    (LeftSection × LeftBand) ≃ₘ⟮((𝓘(ℝ, ℂ)).prod (𝓡 1)).prod 𝓘(ℝ),
      ((𝓘(ℝ, ℂ)).prod (𝓡 1)).prod 𝓘(ℝ)⟯ (Section × Band) :=
  sectionEndExchangeDiffeomorph.prodCongr matchRadiiDiffeomorph.symm

/-- The concrete B and C collars in the common interval-product parameters.
This gives the topological open gluing of the full cable sections. -/
def matchedEndCollars : EndCollars where
  left := leftProductCollar ∘ reparametrizeB
  right := rightCollar
  left_open := isOpenEmbedding_leftProductCollar.comp reparametrizeB.isOpenEmbedding
  right_open := isOpenEmbedding_rightCollar
  disjoint := disjoint_cableProductCollars.mono_left (range_comp_subset_range _ _)

/-- The reparametrized left collar stays in the original B collar. -/
theorem matchedEndCollars_left_subset :
    range matchedEndCollars.left ⊆ range leftProductCollar :=
  range_comp_subset_range reparametrizeB leftProductCollar

/-- The common parameters recover the given B collar point (X l.619–623). -/
theorem matchedEndCollars_left (p : LeftSection × LeftBand) :
    matchedEndCollars.left (matchedLeftParameters p) = leftProductCollar p :=
  congrArg leftProductCollar (reparametrizeB.apply_symm_apply p)

/-- The B normal radius stays affine in the common collar parameter. -/
theorem matchedEndCollars_left_radius (p : Section × Band) :
    (reparametrizeB p).2.val = p.2.val / 6 - 1 / 12 := by
  change (1 / 6 : ℝ) * p.2.val + -1 / 12 = _
  ring

/-- The full cable product attached to the filled core using the end exchange. -/
abbrev MatchedSpace := Space matchedEndCollars

end

end ExoticS4.KnotBar.CableBar
