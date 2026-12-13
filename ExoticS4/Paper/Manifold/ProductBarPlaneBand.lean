module

public import ExoticS4.Paper.Manifold.ProductBarPlaneRadius
public import ExoticS4.Paper.Manifold.ProductBarSelfCut

/-! # A closed annulus in the cut product bar

On each sheet, the part outside the annulus has bounded planar radius.
Conversely all points of the twice-punctured plane below this bound occur
outside the annulus (X l.649–656, 1619–1624).
-/

public noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar.Plane

local notation "R" => openedExternalRadius
local notation "C" => externalCuffCollar

/-- The original sheets after cutting along both self circles and the
external circle (X l.649–656). -/
abbrev sheet (b : Bool) := (roundedPantsChart b).source

/-- The surface cut just along the two self circles (X l.1619–1624). -/
abbrev cut := (range (selfCuff true) ∪ range (selfCuff false))ᶜ

theorem sheets_disjoint : Disjoint (sheet true) (sheet false) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp signedSheets_disjoint
    ((roundedPantsChart_mem_source _ _).mp hx).1 ((roundedPantsChart_mem_source _ _).mp hy).1

theorem sheet_subset_cut (b : Bool) : sheet b ⊆ cut := by
  rw [cut, ThetaBand.selfCut_eq]
  cases b
  · exact subset_union_right
  · exact subset_union_right.trans subset_union_left

theorem external_subset_cut : externalCuffCollar.target ⊆ cut := by
  rw [cut, ThetaBand.selfCut_eq]
  exact subset_union_left.trans subset_union_left

/-- A common radius and smooth axial coordinate for the two planar
parametrizations (X l.649–656). -/
structure Coordinates where
  /-- Planar coordinates on the two open sheets (X l.649–656). -/
  p : Bool → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞
  source : ∀ b, (p b).source = sheet b
  target : ∀ b, (p b).target = PantsShear.pants
  finite : ∀ b, ∀ x ∈ sheet b, ‖roundedPantsChart b x‖ ≤ 3 / 2 →
    p b x = roundedPantsChart b x
  /-- The common width on which both waist formulas hold (X l.649–656). -/
  ε : ℝ
  radial : ∀ b (u : Circle) (s : ℝ), 0 < s → s < ε →
    p b (waist b u s) = (2 * (R s • (u : ℂ)))⁻¹
  /-- The positive level used to join each sheet to the middle band (X l.649–656). -/
  a : ℝ
  ha : 0 < a
  small : a < ε
  /-- The scale relating the sheet radius to the exponential coordinate (X l.649–656). -/
  k : ℝ
  hk : 0 < k
  /-- The odd change of the axial coordinate on the middle band (X l.649–656). -/
  φ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ
  mono : StrictMono φ
  odd : ∀ t, φ (-t) = -φ t
  fixed : φ a = a
  bound : 2 * R a < 1
  match_radius : ∀ᶠ t in 𝓝 a, 2 * R t = k * Real.exp (φ t)

theorem exists_coordinates : Nonempty Coordinates := by
  choose p hs ht hf h using exists_sheet_chart
  choose ε he hr using h
  obtain ⟨a, ha, k, hk, φ, hm, ho, heq, hb, hm'⟩ :=
    exists_radius (lt_min (he true) (he false))
  exact ⟨⟨p, hs, ht, hf, _, fun b u s h1 h2 => hr b u s h1
    (by
      cases b
      · exact h2.trans_le (min_le_right _ _)
      · exact h2.trans_le (min_le_left _ _)),
    a, ha.1, ha.2, k, hk, φ, hm, ho, heq, hb, hm'⟩⟩

namespace Coordinates

variable (d : Coordinates)

theorem at_a : 2 * R d.a = d.k * Real.exp d.a := by
  simpa only [d.fixed] using d.match_radius.self_of_nhds

theorem k_small : d.k < Real.exp (-d.a) := by
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _), ← d.at_a]
  exact d.bound

theorem k_lt_one : d.k < 1 := d.k_small.trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos d.ha))

/-- The closed subannulus with the two regular cut levels as boundary
(X l.649–656). -/
def band := C '' (univ ×ˢ Icc (-d.a) d.a)

theorem band_closed : IsClosed d.band :=
  ((isCompact_univ.prod isCompact_Icc).image
    (externalCuffCollar.toOpenPartialHomeomorph.isOpenEmbedding
      externalCuffCollar_source).continuous).isClosed

theorem mem_band (u : Circle) (s : ℝ) :
    C (u, s) ∈ d.band ↔ |s| ≤ d.a := by
  refine ⟨?_, fun h => ⟨(u, s), ⟨trivial, abs_le.mp h⟩, rfl⟩⟩
  rintro ⟨p, hp, he⟩
  obtain rfl :=
    (externalCuffCollar.toOpenPartialHomeomorph.isOpenEmbedding
      externalCuffCollar_source).injective he
  exact abs_le.mpr hp.2

theorem cases_cut {x} (hx : x ∈ cut) :
    x ∈ d.band ∨ x ∈ sheet true ∨ x ∈ sheet false := by
  rw [cut, ThetaBand.selfCut_eq, union_assoc] at hx
  rcases hx with hx | hx
  · obtain ⟨⟨u, t⟩, _, rfl⟩ :=
      externalCuffCollar.toOpenPartialHomeomorph.image_source_eq_target.symm ▸ hx
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · exact .inr (.inl (waist_mem true u ht))
    · exact .inl ((d.mem_band u _).mpr (by simpa using d.ha.le))
    · right; right
      simpa [waist] using waist_mem false u⁻¹ (neg_pos.mpr ht)
  · exact .inr hx

private theorem waist_of_mem {b x} (hx : x ∈ sheet b) (hb : x ∈ d.band) :
    ∃ u s, 0 < s ∧ s ≤ d.a ∧ waist b u s = x := by
  obtain ⟨⟨u, s⟩, ⟨_, hl, hr⟩, rfl⟩ := hb
  have hh := ((roundedPantsChart_mem_source b _).mp hx).1
  change 0 < sheetSign b * (C (u, s)).val.val.2 at hh
  rw [externalCuffCollar_height] at hh
  change -d.a ≤ s at hl
  cases b
  · refine ⟨u⁻¹, -s, ?_, neg_le.mp hl, by simp [waist]⟩
    have hs : Real.arctan s < 0 := by
      rw [← zero_mul (Real.pi / 2), ← div_lt_iff₀ Real.pi_div_two_pos]
      simpa [sheetSign] using hh
    exact neg_pos.mpr (Real.arctan_strictMono.lt_iff_lt.mp (by simpa using hs))
  · refine ⟨u, s, ?_, hr, rfl⟩
    apply Real.arctan_pos.mp
    apply (div_pos_iff_of_pos_right Real.pi_div_two_pos).mp
    simpa [sheetSign] using hh

theorem map_sheet (b : Bool) {x} (hx : x ∈ sheet b) :
    d.p b x ∈ PantsShear.pants := by
  rw [← d.target b]
  exact (d.p b).map_source ((d.source b).symm ▸ hx)

open NormedSpace in
private theorem realize {b : Bool} {z : ℂ} (hz : z ≠ 0) (hs : ‖z⁻¹‖ ≤ 2 * R d.a) :
    ∃ x ∈ sheet b, x ∈ d.band ∧ d.p b x = z := by
  have hpos := norm_pos_iff.mpr (inv_ne_zero hz)
  obtain ⟨s, hsa, he⟩ := intermediate_value_Icc d.ha.le
    openedExternalRadius_continuous.continuousOn
    (show ‖z⁻¹‖ / 2 ∈ Icc (R 0) (R d.a) from
      ⟨by rw [openedExternalRadius_zero]; positivity, by linarith⟩)
  have hp : 0 < s := hsa.1.lt_of_ne fun e => by
    rw [← e, openedExternalRadius_zero] at he
    linarith
  let u : Circle := ⟨NormedSpace.normalize z⁻¹, mem_sphere_zero_iff_norm.mpr
    (norm_normalize (inv_ne_zero hz))⟩
  refine ⟨waist b u s, waist_mem _ _ hp, ?_, ?_⟩
  · rw [waist, d.mem_band]
    split <;> simpa [abs_of_pos hp] using hsa.2
  · rw [d.radial b u s hp (hsa.2.trans_lt d.small), he]
    have h : 2 * ((‖z⁻¹‖ / 2) • (u : ℂ)) = z⁻¹ := by
      rw [two_mul, ← two_smul ℝ, smul_smul, mul_div_cancel₀ _ two_ne_zero]
      exact norm_smul_normalize _
    rw [h, inv_inv]

theorem in_band_iff {b : Bool} {x} (hx : x ∈ sheet b) :
    x ∈ d.band ↔ ‖(d.p b x)⁻¹‖ ≤ 2 * R d.a := by
  constructor
  · intro hb
    obtain ⟨u, s, hp, hs, rfl⟩ := d.waist_of_mem hx hb
    rw [d.radial b u s hp (hs.trans_lt d.small), inv_inv, norm_mul, norm_smul,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg (openedExternalRadius_pos hp).le,
      Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (radius_strictMono.monotoneOn hp.le d.ha.le hs)
      (by norm_num)
  · intro h
    obtain ⟨y, hy, hb, he⟩ := d.realize (b := b) (d.map_sheet b hx).1 h
    have heq := (d.p b).toOpenPartialHomeomorph.injOn
      ((d.source b).symm ▸ hy) ((d.source b).symm ▸ hx) he
    exact heq ▸ hb

theorem outside_iff {b : Bool} {x} (hx : x ∈ sheet b) :
    x ∉ d.band ↔ ‖(d.k : ℂ) * d.p b x‖ < Real.exp (-d.a) := by
  rw [d.in_band_iff hx, d.at_a, norm_inv, not_le, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg d.hk.le, Real.exp_neg]
  have hn := norm_pos_iff.mpr (d.map_sheet b hx).1
  have hk := d.hk
  rw [lt_inv_comm₀ (by positivity) (by positivity), mul_inv, mul_comm d.k⁻¹,
    ← div_eq_mul_inv, lt_div_iff₀ hk, mul_comm _ d.k]

end Coordinates
end ExoticS4.KnotBar.ProductBar.Plane
