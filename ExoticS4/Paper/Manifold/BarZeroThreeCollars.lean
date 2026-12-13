module

public import ExoticS4.Paper.Manifold.SeamZeroFilling
public import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# A radial taper for the first end of bar 03

The filled leg of seam 0 retains a normal annulus in the actual corner model. The
unfilled legs extend inward to the missing fiber puncture. A common normal parameter
therefore has different inward limits on and off the filled leg. This is the seam-0
geometry used in the attachment of bar 03 (X l.514–523, 610–617).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- Here (a=|s-1|^2) vanishes at the filled leg and (t>0) is the normal parameter.
The limiting radius is 2 at the filled leg and 0 away from it (X l.514–523). -/
noncomputable def seamZeroTaperRadius (a t : ℝ) : ℝ :=
  t + 2 * t / (a + t)

/-- The taper agrees with translation by the inner radius of the fill block. -/
theorem seamZeroTaperRadius_at_fill {t : ℝ} (ht : 0 < t) :
    seamZeroTaperRadius 0 t = 2 + t := by
  simp [seamZeroTaperRadius, mul_div_cancel_right₀ _ ht.ne', add_comm]

/-- The taper increases strictly in the normal parameter on every leg. -/
theorem seamZeroTaperRadius_strictMonoOn {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (seamZeroTaperRadius a) (Ioi 0) := by
  intro t ht u hu htu
  have hfrac : 2 * t / (a + t) ≤ 2 * u / (a + u) := by
    rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos ha ht) (add_pos_of_nonneg_of_pos ha hu)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr htu.le)]
  exact add_lt_add_of_lt_of_le htu hfrac

/-- A positive input thickness less than one stays inside the normal disk. -/
theorem seamZeroTaperRadius_bounds {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (h₁ : t < 1) :
    0 < seamZeroTaperRadius a t ∧ seamZeroTaperRadius a t < 3 := by
  have hd := add_pos_of_nonneg_of_pos ha ht
  have hfrac : 2 * t / (a + t) ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
  exact ⟨add_pos_of_pos_of_nonneg ht (by positivity), by unfold seamZeroTaperRadius; linarith⟩

/-- The inverse is the positive root of the equation relating the two radii. -/
noncomputable def seamZeroUntaperRadius (a r : ℝ) : ℝ :=
  (r - a - 2 + Real.sqrt ((r - a - 2) ^ 2 + 4 * r * a)) / 2

/-- The discriminant is positive on the filled chart, including its added leg. -/
theorem seamZeroUntaper_discriminant_pos {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hfill : a = 0 → 2 < r) :
    0 < (r - a - 2) ^ 2 + 4 * r * a := by
  rcases ha.eq_or_lt with he | hp
  · have hf := hfill he.symm
    rw [← he]
    nlinarith [sq_pos_of_pos (show 0 < r - 0 - 2 by linarith)]
  · positivity

/-- Recover the input thickness from the tapered radius. -/
theorem seamZeroUntaperRadius_taper {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    seamZeroUntaperRadius a (seamZeroTaperRadius a t) = t := by
  let r := seamZeroTaperRadius a t
  have hr : 0 < r := add_pos_of_pos_of_nonneg ht (by positivity)
  have he : (a + t) * (r - t) = 2 * t := by
    dsimp [r, seamZeroTaperRadius]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos ha ht).ne']
  have hsum : r - a - 2 = t - r * a / t := by
    field_simp [ht.ne']
    nlinarith only [he]
  have hroot : Real.sqrt ((r - a - 2) ^ 2 + 4 * r * a) = t + r * a / t := by
    rw [hsum]
    have hmul : (r * a / t) * t = r * a := div_mul_cancel₀ _ ht.ne'
    rw [show (t - r * a / t) ^ 2 + 4 * r * a = (t + r * a / t) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by positivity)
  change (r - a - 2 + Real.sqrt ((r - a - 2) ^ 2 + 4 * r * a)) / 2 = t
  rw [hroot, hsum]
  ring

/-- The tapered radius parametrizes the full allowed inward interval. -/
theorem seamZeroTaperRadius_untaper {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hfill : a = 0 → 2 < r) :
    0 < seamZeroUntaperRadius a r ∧ seamZeroTaperRadius a (seamZeroUntaperRadius a r) = r := by
  let b := r - a - 2
  let d := Real.sqrt (b ^ 2 + 4 * r * a)
  have hD : 0 < b ^ 2 + 4 * r * a := seamZeroUntaper_discriminant_pos ha hr hfill
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hdsq : d ^ 2 = b ^ 2 + 4 * r * a := Real.sq_sqrt hD.le
  have ht : 0 < (b + d) / 2 := by
    rcases ha.eq_or_lt with hea | hpa
    · have hb : 0 < b := by dsimp [b]; linarith [hfill hea.symm]
      positivity
    · by_contra! h
      have hb : 0 ≤ -b := by linarith
      have hdle : d ≤ -b := by linarith
      nlinarith [mul_pos hr hpa, mul_nonneg (sub_nonneg.mpr hdle) (add_nonneg hb hd.le)]
  refine ⟨ht, ?_⟩
  change (b + d) / 2 + 2 * ((b + d) / 2) / (a + (b + d) / 2) = r
  rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (add_pos_of_nonneg_of_pos ha ht).ne']
  dsimp only [b] at hdsq ⊢
  nlinarith only [hdsq]

/-- The normal taper is smooth whenever its denominator is positive. -/
theorem contDiffOn_seamZeroTaperRadius :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ seamZeroTaperRadius p.1 p.2) {p | 0 < p.1 + p.2} :=
  contDiff_snd.contDiffOn.add ((contDiff_const.mul contDiff_snd).contDiffOn.div
    (contDiff_fst.add contDiff_snd).contDiffOn (fun _ hp ↦ hp.ne'))

/-- The inverse taper is smooth throughout the allowed chart. -/
theorem contDiffOn_seamZeroUntaperRadius :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ seamZeroUntaperRadius p.1 p.2)
      {p | 0 < (p.2 - p.1 - 2) ^ 2 + 4 * p.2 * p.1} := by
  have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - p.1 - 2) :=
    (contDiff_snd.sub contDiff_fst).sub contDiff_const
  have hD : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 - p.1 - 2) ^ 2 + 4 * p.2 * p.1) :=
    (hb.pow 2).add ((contDiff_const.mul contDiff_snd).mul contDiff_fst)
  have hroot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt ((p.2 - p.1 - 2) ^ 2 + 4 * p.2 * p.1))
      {p | 0 < (p.2 - p.1 - 2) ^ 2 + 4 * p.2 * p.1} :=
    hD.contDiffOn.sqrt fun _ hp ↦ ne_of_gt hp
  exact (hb.contDiffOn.add hroot).div_const 2


open BarPantsCollar

private noncomputable def zeroChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  seamZeroFilledChartIn seamZeroNormalDisk le_rfl

private theorem zeroChart_target :
    zeroChart.target = {q | q.1 ∈ seamZeroNormalDisk ∧ q.2 ≠ 0 ∧ q.2 ≠ -1 ∧
      (q.2 = 1 → 2 < ‖q.1‖)} :=
  seamZeroFilledChartIn_target le_rfl

private noncomputable def zeroBaseDist (s : ℂ) : ℝ :=
  ‖s - 1‖ ^ 2

private theorem zeroBaseDist_nonneg (s : ℂ) : 0 ≤ zeroBaseDist s :=
  sq_nonneg _

private theorem zeroBaseDist_eq_zero {s : ℂ} : zeroBaseDist s = 0 ↔ s = 1 := by
  simp [zeroBaseDist, norm_eq_zero, sub_eq_zero]

private theorem contDiff_zeroBaseDist : ContDiff ℝ ∞ zeroBaseDist :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

private noncomputable def zeroCollarThickness (q : ℂ × ℂ) : ℝ :=
  seamZeroUntaperRadius (zeroBaseDist q.2) ‖q.1‖

private theorem zeroChart_radial {q : ℂ × ℂ} (hq : q ∈ zeroChart.target) :
    0 < zeroCollarThickness q ∧
      seamZeroTaperRadius (zeroBaseDist q.2) (zeroCollarThickness q) = ‖q.1‖ := by
  rw [zeroChart_target] at hq
  exact seamZeroTaperRadius_untaper (zeroBaseDist_nonneg _) hq.1.1
    (fun h ↦ hq.2.2.2 (zeroBaseDist_eq_zero.mp h))

private theorem zeroChart_pos (q : ℂ × ℂ) (hq : q ∈ zeroChart.target) : 0 < ‖q.1‖ :=
  ((Set.ext_iff.mp zeroChart_target q).mp hq).1.1

private theorem zeroCollarThickness_smooth_on (S : Set (ℂ × ℂ))
    (hpos : ∀ q ∈ S, 0 < ‖q.1‖) (hfill : ∀ q ∈ S, q.2 = 1 → 2 < ‖q.1‖) :
    ContDiffOn ℝ ∞ zeroCollarThickness S := by
  have hnorm : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ ‖q.1‖) S :=
    contDiff_fst.contDiffOn.norm ℂ fun q hq ↦ norm_pos_iff.mp (hpos q hq)
  let f : ℂ × ℂ → ℝ × ℝ := fun q ↦ (zeroBaseDist q.2, ‖q.1‖)
  have hf : ContDiffOn ℝ ∞ f S :=
    (contDiff_zeroBaseDist.comp contDiff_snd).contDiffOn.prodMk hnorm
  have hm : MapsTo f S {p | 0 < (p.2 - p.1 - 2) ^ 2 + 4 * p.2 * p.1} := by
    intro q hq
    exact seamZeroUntaper_discriminant_pos (zeroBaseDist_nonneg _) (hpos q hq)
      (fun he ↦ hfill q hq (zeroBaseDist_eq_zero.mp he))
  have hcomp := contDiffOn_seamZeroUntaperRadius.comp (f := f) hf hm
  exact hcomp

private theorem contDiffOn_zeroCollarThickness :
    ContDiffOn ℝ ∞ zeroCollarThickness zeroChart.target :=
  zeroCollarThickness_smooth_on _ zeroChart_pos
    (fun q hq ↦ ((Set.ext_iff.mp zeroChart_target q).mp hq).2.2.2)

private def zeroTaperTarget : Set (ℂ × ℂ) :=
  {q | q ∈ zeroChart.target ∧ zeroCollarThickness q < (1 / 16 : ℝ) * pantsTaper (-q.2)}

private theorem isOpen_zeroTaperTarget : IsOpen zeroTaperTarget := by
  let g : ℂ × ℂ → ℝ := fun q ↦ (1 / 16 : ℝ) * pantsTaper (-q.2)
  have hn : Continuous (fun q : ℂ × ℂ ↦ -q.2) := continuous_snd.neg
  have hg : Continuous g :=
    (continuous_const (y := (1 / 16 : ℝ))).mul (contDiff_pantsTaper.continuous.comp hn)
  have hcont : ContinuousOn (fun q ↦ zeroCollarThickness q - g q) zeroChart.target :=
    contDiffOn_zeroCollarThickness.continuousOn.sub hg.continuousOn
  have heq : zeroTaperTarget =
      zeroChart.target ∩ (fun q ↦ zeroCollarThickness q - g q) ⁻¹' Iio 0 := by
    ext q
    simp [zeroTaperTarget, g, sub_neg]
  rw [heq]
  exact hcont.isOpen_inter_preimage zeroChart.open_target isOpen_Iio

private noncomputable def zeroTaper (q : ℂ × ℂ) : ℂ × ℂ :=
  let t := ‖q.1 - 3‖
  let r := seamZeroTaperRadius (zeroBaseDist (-q.2)) t
  ((↑(r / t) : ℂ) * (q.1 - 3), -q.2)

private noncomputable def zeroUntaper (q : ℂ × ℂ) : ℂ × ℂ :=
  (3 + (↑(zeroCollarThickness q / ‖q.1‖) : ℂ) * q.1, -q.2)

private theorem norm_rescale_normal {z : ℂ} {r : ℝ} (hz : 0 < ‖z‖) (hr : 0 ≤ r) :
    ‖(↑(r / ‖z‖) : ℂ) * z‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr hz.le),
    div_mul_cancel₀ _ hz.ne']

private theorem rescale_normal_cancel (z : ℂ) {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    (↑(t / r) : ℂ) * ((↑(r / t) : ℂ) * z) = z := by
  push_cast
  field_simp

private theorem zeroTaper_norm {q : ℂ × ℂ} (hq : q ∈ seamOneImage) :
    ‖(zeroTaper q).1‖ = seamZeroTaperRadius (zeroBaseDist (-q.2)) ‖q.1 - 3‖ := by
  have ht : ‖q.1 - 3‖ < 1 := by linarith [hq.2.2, pantsTaper_lt_one q.2]
  exact norm_rescale_normal hq.2.1
    (seamZeroTaperRadius_bounds (zeroBaseDist_nonneg _) hq.2.1 ht).1.le

private theorem zeroTaper_mem {q : ℂ × ℂ} (hq : q ∈ seamOneImage) :
    zeroTaper q ∈ zeroTaperTarget := by
  have ht : ‖q.1 - 3‖ < 1 := by linarith [hq.2.2, pantsTaper_lt_one q.2]
  have hb := seamZeroTaperRadius_bounds (zeroBaseDist_nonneg (-q.2)) hq.2.1 ht
  refine ⟨?_, ?_⟩
  · rw [zeroChart_target]
    change (zeroTaper q).1 ∈ seamZeroNormalDisk ∧ -q.2 ≠ 0 ∧ -q.2 ≠ -1 ∧
      (-q.2 = 1 → 2 < ‖(zeroTaper q).1‖)
    rw [show (zeroTaper q).1 ∈ seamZeroNormalDisk ↔
        0 < ‖(zeroTaper q).1‖ ∧ ‖(zeroTaper q).1‖ < 5 from Iff.rfl, zeroTaper_norm hq]
    refine ⟨⟨hb.1, by linarith [hb.2]⟩, neg_ne_zero.mpr hq.1.1,
      fun h ↦ hq.1.2 (neg_injective h), ?_⟩
    intro he
    rw [zeroBaseDist_eq_zero.mpr he, seamZeroTaperRadius_at_fill hq.2.1]
    linarith [hq.2.1]
  · unfold zeroCollarThickness
    rw [zeroTaper_norm hq]
    change seamZeroUntaperRadius (zeroBaseDist (-q.2))
        (seamZeroTaperRadius (zeroBaseDist (-q.2)) ‖q.1 - 3‖) <
      (1 / 16 : ℝ) * pantsTaper (-(-q.2))
    rw [seamZeroUntaperRadius_taper (zeroBaseDist_nonneg _) hq.2.1, neg_neg]
    exact hq.2.2

private theorem zeroUntaper_norm {q : ℂ × ℂ} (hq : q ∈ zeroTaperTarget) :
    ‖(zeroUntaper q).1 - 3‖ = zeroCollarThickness q := by
  have hr := ((Set.ext_iff.mp zeroChart_target q).mp hq.1).1.1
  change ‖3 + (↑(zeroCollarThickness q / ‖q.1‖) : ℂ) * q.1 - 3‖ = zeroCollarThickness q
  rw [add_sub_cancel_left]
  exact norm_rescale_normal hr (zeroChart_radial hq.1).1.le

private theorem zeroUntaper_mem {q : ℂ × ℂ} (hq : q ∈ zeroTaperTarget) :
    zeroUntaper q ∈ seamOneImage := by
  have hchart := (Set.ext_iff.mp zeroChart_target q).mp hq.1
  refine ⟨⟨neg_ne_zero.mpr hchart.2.1, ?_⟩, ?_, ?_⟩
  · intro h
    change -q.2 = 1 at h
    exact hchart.2.2.1 (neg_eq_iff_eq_neg.mp h)
  · rw [zeroUntaper_norm hq]
    exact (zeroChart_radial hq.1).1
  · rw [zeroUntaper_norm hq]
    exact hq.2

private theorem zeroUntaper_taper {q : ℂ × ℂ} (hq : q ∈ seamOneImage) :
    zeroUntaper (zeroTaper q) = q := by
  have ht := hq.2.1
  have hr := ((Set.ext_iff.mp zeroChart_target _).mp (zeroTaper_mem hq).1).1.1
  have hth : zeroCollarThickness (zeroTaper q) = ‖q.1 - 3‖ := by
    unfold zeroCollarThickness
    rw [zeroTaper_norm hq]
    exact seamZeroUntaperRadius_taper (zeroBaseDist_nonneg _) ht
  apply Prod.ext
  · unfold zeroUntaper
    simp only [hth, zeroTaper_norm hq]
    rw [show (zeroTaper q).1 =
      (↑(seamZeroTaperRadius (zeroBaseDist (-q.2)) ‖q.1 - 3‖ / ‖q.1 - 3‖) : ℂ) *
        (q.1 - 3) from rfl]
    rw [rescale_normal_cancel _ ((zeroTaper_norm hq) ▸ hr.ne') ht.ne', add_sub_cancel]
  · exact neg_neg q.2

private theorem zeroTaper_untaper {q : ℂ × ℂ} (hq : q ∈ zeroTaperTarget) :
    zeroTaper (zeroUntaper q) = q := by
  have hr := ((Set.ext_iff.mp zeroChart_target q).mp hq.1).1.1
  have ht := zeroChart_radial hq.1
  apply Prod.ext
  · unfold zeroTaper
    simp only [zeroUntaper_norm hq, show (zeroUntaper q).2 = -q.2 from rfl, neg_neg, ht.2]
    rw [show (zeroUntaper q).1 - 3 =
      (↑(zeroCollarThickness q / ‖q.1‖) : ℂ) * q.1 from add_sub_cancel_left _ _]
    exact rescale_normal_cancel _ ht.1.ne' hr.ne'
  · exact neg_neg q.2

private theorem contDiffOn_zeroTaper : ContDiffOn ℝ ∞ zeroTaper seamOneImage := by
  have ht : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ ‖q.1 - 3‖) seamOneImage :=
    (contDiff_fst.sub contDiff_const).contDiffOn.norm ℂ fun _ hq ↦ norm_pos_iff.mp hq.2.1
  have hr : ContDiffOn ℝ ∞
      (fun q : ℂ × ℂ ↦ seamZeroTaperRadius (zeroBaseDist (-q.2)) ‖q.1 - 3‖) seamOneImage :=
    contDiffOn_seamZeroTaperRadius.comp
      ((contDiff_zeroBaseDist.comp contDiff_snd.neg).contDiffOn.prodMk ht)
      (fun q hq ↦ add_pos_of_nonneg_of_pos (zeroBaseDist_nonneg _) hq.2.1)
  have hscale : ContDiffOn ℝ ∞
      (fun q : ℂ × ℂ ↦
        (↑(seamZeroTaperRadius (zeroBaseDist (-q.2)) ‖q.1 - 3‖ / ‖q.1 - 3‖) : ℂ))
      seamOneImage :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hr.div ht (fun _ hq ↦ hq.2.1.ne'))
  exact (hscale.mul (contDiff_fst.sub contDiff_const).contDiffOn).prodMk
    contDiff_snd.neg.contDiffOn

private theorem contDiffOn_zeroUntaper : ContDiffOn ℝ ∞ zeroUntaper zeroTaperTarget := by
  have hpos (q : ℂ × ℂ) (hq : q ∈ zeroTaperTarget) : 0 < ‖q.1‖ :=
    ((Set.ext_iff.mp zeroChart_target q).mp hq.1).1.1
  have hr : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ ‖q.1‖) zeroTaperTarget :=
    contDiff_fst.contDiffOn.norm ℂ (fun q hq ↦ norm_pos_iff.mp (hpos q hq))
  have ht : ContDiffOn ℝ ∞ zeroCollarThickness zeroTaperTarget :=
    contDiffOn_zeroCollarThickness.mono (fun _ hq ↦ hq.1)
  have hscale : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦
      (↑(zeroCollarThickness q / ‖q.1‖) : ℂ)) zeroTaperTarget :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ht.div hr (fun q hq ↦ (hpos q hq).ne'))
  exact (contDiff_const.contDiffOn.add (hscale.mul contDiff_fst.contDiffOn)).prodMk
    contDiff_snd.neg.contDiffOn

private noncomputable def zeroTaperChange : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := zeroTaper
  invFun := zeroUntaper
  source := seamOneImage
  target := zeroTaperTarget
  map_source' _ := zeroTaper_mem
  map_target' _ := zeroUntaper_mem
  left_inv' _ := zeroUntaper_taper
  right_inv' _ := zeroTaper_untaper
  open_source := isOpen_seamOneImage
  open_target := isOpen_zeroTaperTarget
  continuousOn_toFun := contDiffOn_zeroTaper.continuousOn
  continuousOn_invFun := contDiffOn_zeroUntaper.continuousOn

/-- The first attaching collar of bar 03 in the actual filled core (X l.610–617). -/
noncomputable def seamZeroBarCollar : OpenPartialHomeomorph Domain OSpace :=
  (seamOneParam.trans zeroTaperChange).trans zeroChart.symm

/-- All circle, pants, and normal parameters are available for the first attaching collar. -/
theorem seamZeroBarCollar_source : seamZeroBarCollar.source = univ := by
  rw [seamZeroBarCollar, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  exact Set.eq_univ_of_forall (fun p ↦
    ⟨⟨mem_univ _, seamOneCoord_mem p⟩, (zeroTaper_mem (seamOneCoord_mem p)).1⟩)

/-- The tapered attaching collar is an open embedding in the actual core. -/
theorem isOpenEmbedding_seamZeroBarCollar : IsOpenEmbedding seamZeroBarCollar :=
  seamZeroBarCollar.isOpenEmbedding seamZeroBarCollar_source

/-- The taper preserves the angular coordinate on the old fiber and uses `s = -z`
on the lifted pants, including its filled point `s = 1` (X l.514–523). -/
theorem seamZeroBarCollar_coordinates (p : Domain) :
    seamZeroFilledChartIn seamZeroNormalDisk le_rfl (seamZeroBarCollar p) =
      (↑(seamZeroTaperRadius (‖(-(p.2.1 : ℂ)) - 1‖ ^ 2)
        (fiberSeamRadius p.2.1 p.2.2)) * (p.1 : ℂ), -(p.2.1 : ℂ)) := by
  have hp := fiberSeamRadius_pos p.2.1.property p.2.2
  have hcoord : (seamOneCoord p).1 - 3 =
      (↑(fiberSeamRadius p.2.1 p.2.2) : ℂ) * (p.1 : ℂ) :=
    add_sub_cancel_left _ _
  have hnorm : ‖(seamOneCoord p).1 - 3‖ = fiberSeamRadius p.2.1 p.2.2 := by
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, Circle.norm_coe, mul_one]
  change zeroChart (zeroChart.symm (zeroTaper (seamOneCoord p))) = _
  rw [zeroChart.right_inv (zeroTaper_mem (seamOneCoord_mem p)).1]
  apply Prod.ext
  · unfold zeroTaper
    rw [hnorm, hcoord]
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    rfl
  · rfl

/-- The first bar-03 collar and its inverse respect the smooth core atlas. -/
theorem seamZeroBarCollar_smooth :
    ContMDiff model 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroBarCollar ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) model ∞ seamZeroBarCollar.symm seamZeroBarCollar.target := by
  have hz : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroChart zeroChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroChart.symm zeroChart.target :=
    seamZeroFilledChartIn_smooth le_rfl
  refine ⟨?_, (seamOneParam_symm_smooth.comp' contDiffOn_zeroUntaper.contMDiffOn).comp' hz.1⟩
  exact hz.2.comp_contMDiff
    (contDiffOn_zeroTaper.contMDiffOn.comp_contMDiff seamOneParam_smooth seamOneCoord_mem)
    (fun p ↦ (zeroTaper_mem (seamOneCoord_mem p)).1)

end ExoticS4.KnotBar
