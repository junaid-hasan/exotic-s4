module

public import ExoticS4.Paper.Manifold.BarZeroThreeMarking
public import ExoticS4.Paper.Manifold.CableTaper

/-!
# The B cable collar meets seam zero

The chosen weighted B end covers the full inner half-turn disk over the
punctured B annulus. On both slit sheets the seam-zero native fiber has
modulus below `3/2`. Thus the collars of bars 03 and 67 meet in the original
filled core (X l.500–523, 610–623).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar CableBar

/-- The matched B parameters fill the entire source of the half-turn chart. -/
theorem taperedLeft_range : range taperedEndCollars.left = seamSixChart.source := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    let q := seamSixProduct.symm (reparametrizeB p)
    exact seamSixChart.map_target (seamSixChart_target_eq.symm ▸ q.property)
  · intro hx
    let q : seamSixSet := ⟨seamSixChart x, seamSixChart_target_eq ▸ seamSixChart.map_source hx⟩
    use matchedLeftParameters (seamSixProduct q)
    rw [show taperedEndCollars.left = matchedEndCollars.left from rfl, matchedEndCollars_left]
    change seamSixChart.symm (seamSixProduct.symm (seamSixProduct q)).val = x
    rw [seamSixProduct.symm_apply_apply]
    exact seamSixChart.left_inv hx

/-- At each pants parameter whose square lies over B, the entire angular and normal seam-zero
slice belongs to the actual tapered cable's B collar. -/
theorem seamZeroBarCollar_mem_taperedLeft (p : Domain) (hw : (p.2.1 : ℂ) ^ 2 ∈ baseEndAnnulus 0) :
    seamZeroBarCollar p ∈ range taperedEndCollars.left := by
  let w := (p.2.1 : ℂ) ^ 2
  have hn : w ≠ 1 := by
    intro he
    have := baseEndAnnulus_zero_re hw
    change w.re < 1 / 2 at this
    norm_num [he] at this
  obtain ⟨f, hf, hb, hp⟩ := seamZeroBarCollar_inner_sheet p hn
  rw [taperedLeft_range, seamSixChart, OpenPartialHomeomorph.trans_source]
  have hin (x : BundleSpace) (hs : x ∈ seamSixBundleChart.source) :
      bundleInclusion x ∈ bundleOpenInclusion.symm.source ∩
        bundleOpenInclusion.symm ⁻¹' seamSixBundleChart.source := by
    refine ⟨bundleOpenInclusion.map_source (mem_univ x), ?_⟩
    change bundleOpenInclusion.symm (bundleOpenInclusion x) ∈ seamSixBundleChart.source
    rwa [bundleOpenInclusion.left_inv (mem_univ x)]
  rcases hp with ⟨ha, he⟩ | ⟨ha, he⟩
  · rw [he, ptA_of_mem ⟨hf, ha⟩]
    apply hin
    rw [seamSixBundleChart, OpenGlue.partialHomeomorph_source]
    let v : blockA := ⟨(f,w), hf, ha⟩
    exact Or.inl ⟨v, (seamSixBlockAChart_source v).mpr ⟨hb, hw⟩, rfl⟩
  · rw [he, ptB_of_mem ⟨hf, ha⟩]
    apply hin
    rw [seamSixBundleChart, OpenGlue.partialHomeomorph_source]
    let v : blockB := ⟨(f,w), hf, ha⟩
    exact Or.inr ⟨v, (seamSixBlockBChart_source v).mpr ⟨hb, hw⟩, rfl⟩

/-- The two actual attaching regions in the original core intersect. This holds at every
normal height on the explicit pants slice `z = -1/4`. -/
theorem taperedCable_inter_markedZeroThree_nonempty :
    ((attachment taperedEndCollars).source ∩ barZeroThreeMarkedSeamPair.chart.target).Nonempty := by
  let z : PantsShear.pants := ⟨-(1 / 4 : ℂ), by constructor <;> norm_num⟩
  let p : Domain := (1, z, 0)
  have hw : (p.2.1 : ℂ) ^ 2 ∈ baseEndAnnulus 0 := by
    change 0 < ‖(-(1 / 4 : ℂ)) ^ 2 - 0‖ ∧ ‖(-(1 / 4 : ℂ)) ^ 2 - 0‖ < 1 / 4
    norm_num [norm_pow, norm_div]
  obtain ⟨u, hu⟩ := seamZeroBarCollar_mem_taperedLeft p hw
  refine ⟨seamZeroBarCollar p, ?_, ?_⟩
  · rw [← hu]
    exact (show (taperedEndCollars.left u, leftEnd u) ∈ OpenGlue.graph (attachment taperedEndCollars) by
      rw [attachment_graph]; exact Or.inl ⟨u, rfl⟩).1
  · rw [BarAttachment.SeamPair.target_eq_range]
    exact ⟨.inl p, barZeroThreeMarkedSeamPair_inl p⟩

/-- Over the A end, the entire seam-three collar misses both tapered cable feet. -/
theorem disjoint_seamThreeBarCollar_taperedCable :
    Disjoint (range seamThreeBarCollar) (attachment taperedEndCollars).source := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ hx
  let x := seamThreeBarCollar p
  let e := attachment taperedEndCollars
  have high : 256 < ‖filledBase x‖ := seamThreeBarCollar_base_bound p
  have hg : (x, e x) ∈ OpenGlue.graph e := ⟨hx, rfl⟩
  rw [attachment_graph] at hg
  rcases hg with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hL : taperedEndCollars.left u = x := congrArg Prod.fst hu
    obtain ⟨v, hv⟩ := matchedEndCollars_left_subset ⟨u, hL⟩
    let q := seamSixProduct.symm v
    have h : ‖q.val.2‖ < 1 / 4 := by simpa only [sub_zero] using q.property.1.2
    rw [← hv] at high
    change 256 < ‖filledBase (bundleInclusion (seamSixBundleChart.symm q.val))‖ at high
    rw [filledBase_bundle, seamSixBundleChart_symm_proj q.property] at high
    linarith
  · have hR : taperedEndCollars.right u = x := congrArg Prod.fst hu
    have hs : x ∈ seamSevenWeightedChart.source := hR ▸
      seamSevenWeightedChart.map_target (taperedBlock_subset (taperedProduct u))
    obtain ⟨v | v, he⟩ := OpenGlue.mk_surjective (e := fillGlue) x
    · rw [← he] at hs high
      have h := (seamSevenWeightedChart_inl_base hs).2
      have hb := norm_add_le (v.proj - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at hb
      change 256 < ‖v.proj‖ at high
      linarith
    · rw [← he] at high
      change 256 < ‖1 + (v : ℂ × ℂ).1‖ at high
      have h := norm_add_le (1 : ℂ) (v : ℂ × ℂ).1
      rw [norm_one] at h
      linarith [show ‖(v : ℂ × ℂ).1‖ < 1 / 4 from v.property.1]

end

end ExoticS4.KnotBar
