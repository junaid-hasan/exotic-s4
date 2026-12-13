module

public import ExoticS4.Lib.Movie.Completeness.Planar.BoundaryValues

/-! # Extension of boundary data with radial growth (F l.587–601). -/

@[expose] public noncomputable section

/-! ## The boundary coordinate along the arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {f : ℂ → ℂ} {R t a : ℝ} {C U : Set ℂ} {h : ℂ → ℂ} {j : ℝ → ℝ}

/-- A real coordinate with a continuous, potentially singular, center
and regular away from that center (F l.587–601). -/
structure Axis (j : ℝ → ℝ) : Prop where
  zero : j 0 = 0
  continuous : ContinuousAt j 0
  inj : ∃ A ∈ 𝓝 0, InjOn j A
  regular : ∀ᶠ t in 𝓝 0, t ≠ 0 → ContDiffAt ℝ ∞ j t ∧ deriv j t ≠ 0

theorem Coordinate.axis (P : Coordinate U C (g 0)) (l : Line g R)
    (he : ∀ᶠ t in 𝓝 0, g t ∈ C) (hs : C ⊆ U) :
    Axis (fun t => (P.coord (g t)).re) := by
  have h₀ : ∀ᶠ t in 𝓝 0, t ∈ Ioo (-R) R := isOpen_Ioo.eventually_mem l.zero_mem
  have hg := l.continuous.continuousAt (mem_of_superset h₀ Ioo_subset_Icc_self)
  have hm : ∀ᶠ t in 𝓝 0, g t ∈ U := he.mono fun _ h => hs h
  have hr : ∀ᶠ t in 𝓝 0, ((P.coord (g t)).re : ℂ) = P.coord (g t) := by
    filter_upwards [hg.eventually P.real, he] with t ht h
    exact Complex.ext rfl (ht h).symm
  refine ⟨by simp [P.zero], Complex.continuous_re.continuousAt.comp
    (f := P.coord ∘ g) (P.continuous.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg, hm⟩)), ?_, ?_⟩
  · obtain ⟨W, hw, hi⟩ := P.inj
    refine ⟨_, h₀.and (hm.and (hr.and (hg.eventually hw))), ?_⟩
    intro s hs t ht e
    exact l.inj (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self ht.1)
      (hi ⟨hs.2.1, hs.2.2.2⟩ ⟨ht.2.1, ht.2.2.2⟩
        (hs.2.2.1.symm.trans ((congrArg Complex.ofReal e).trans ht.2.2.1)))
  filter_upwards [h₀, hg.eventually P.regular, eventually_eventually_nhds.mpr hm, hm,
    eventually_eventually_nhds.mpr hr] with t ht h h' h₁ h₂ hn
  obtain ⟨H, hH, he'⟩ := h h₁ (l.inj.ne (Ioo_subset_Icc_self ht)
    (Ioo_subset_Icc_self l.zero_mem) hn)
  have h₃ := (l.analytic _ ht hn).contDiffAt (n := ∞)
  have hj : P.coord ∘ g =ᶠ[𝓝 t] H ∘ g :=
    (tendsto_nhdsWithin_iff.mpr ⟨h₃.continuousAt.tendsto, h'⟩).eventually he'
  have h₄ : ContDiffAt ℝ ∞ (P.coord ∘ g) t :=
    (hH.smooth.comp t h₃).congr_of_eventuallyEq hj
  have h₅ := Complex.reCLM.contDiff.contDiffAt.comp t h₄
  refine ⟨h₅, ?_⟩
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (h₅.differentiableAt (by simp)).hasDerivAt
  have hc : HasDerivAt (H ∘ g) _ t := hd.congr_of_eventuallyEq
    (EventuallyEq.symm ((show Complex.ofRealCLM ∘ Complex.reCLM ∘ P.coord ∘ g
      =ᶠ[𝓝 t] P.coord ∘ g from h₂).trans hj))
  have e := hc.unique ((hH.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (h₃.differentiableAt (by simp)).hasDerivAt)
  intro h
  change deriv (Complex.reCLM ∘ P.coord ∘ g) t = 0 at h
  rw [h, map_zero] at e
  exact l.regular t ht hn (hH.rank.1 (e.symm.trans (map_zero _).symm))

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Inverse of the real boundary coordinate -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {t a b : ℝ} {z : ℂ} {U : Set ℂ} {h : ℂ → ℂ} {j k d : ℝ → ℝ}

namespace Axis

theorem inverse (h : Axis j) :
    ∃ k, Axis k ∧ (∀ᶠ t in 𝓝 0, k (j t) = t) ∧ ∀ᶠ s in 𝓝 0, j (k s) = s := by
  obtain ⟨A, ha, hi⟩ := h.inj
  obtain ⟨a, b, hz, h₀, he⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem ha h.regular)
  have ht := Icc_mem_nhds_iff.mp h₀
  have hl := left_mem_Icc.mpr (hz.1.trans hz.2)
  have hr := right_mem_Icc.mpr (hz.1.trans hz.2)
  have hc : ContinuousOn j (Icc a b) := by
    intro t h'
    rcases eq_or_ne t 0 with rfl | hn
    · exact h.continuous.continuousWithinAt
    exact ((he h').2 hn).1.continuousAt.continuousWithinAt
  have hin : InjOn j (Icc a b) := hi.mono fun _ h => (he h).1
  let U := j '' Icc a b
  have hm : U ∈ 𝓝 (0 : ℝ) := by
    rw [← h.zero]
    rcases hc.strictMonoOn_of_injOn_Icc' (hz.1.trans hz.2) hin with hm | hm
    · exact mem_of_superset (Icc_mem_nhds (hm hl hz ht.1) (hm hz hr ht.2)) (hc.surjOn_Icc hl hr)
    exact mem_of_superset (Icc_mem_nhds (hm hz hr ht.2) (hm hl hz ht.1)) (hc.surjOn_Icc hr hl)
  let k := invFunOn j (Icc a b)
  have e₁ : ∀ᶠ t in 𝓝 0, k (j t) = t :=
    (eventually_mem_set.mpr h₀).mono fun _ hy => hin.leftInvOn_invFunOn hy
  have eh : LeftInvOn j k U :=
    (show SurjOn j (Icc a b) U from Subset.rfl).rightInvOn_invFunOn
  have e₂ : ∀ᶠ s in 𝓝 0, j (k s) = s := (eventually_mem_set.mpr hm).mono fun _ hy => eh hy
  have hk : k 0 = 0 := by simpa only [h.zero] using e₁.self_of_nhds
  have hv : ContinuousAt k 0 := by
    rw [ContinuousAt, hk]
    apply tendsto_def.mpr
    intro W hw
    obtain ⟨B, hb, ho, hh⟩ := _root_.mem_nhds_iff.mp hw
    have H := ((isCompact_Icc (a := a) (b := b)).diff ho).image_of_continuousOn
      (hc.mono sdiff_subset)
    have hn : 0 ∉ j '' (Icc a b \ B) := by
      rintro ⟨t, ht, h'⟩
      exact ht.2 (hin hz ht.1 (h.zero.trans h'.symm) ▸ hh)
    filter_upwards [H.isClosed.isOpen_compl.mem_nhds hn, hm] with y hy hy'
    obtain ⟨t, ht, rfl⟩ := hy'
    rw [mem_preimage, show k (j t) = t from hin.leftInvOn_invFunOn ht]
    exact hb (by_contra fun hn => hy ⟨t, ⟨ht, hn⟩, rfl⟩)
  refine ⟨k, ⟨hk, hv, ⟨U, hm, eh.injOn⟩, ?_⟩, e₁, e₂⟩
  have hv' : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [hk] using hv.tendsto
  filter_upwards [hv'.eventually h.regular, hv'.eventually
    (isOpen_Ioo.eventually_mem ht), e₂] with y hy hy' h' hn
  obtain ⟨hs, hd⟩ := hy (fun e => hn (h'.symm.trans ((congrArg j e).trans h.zero)))
  have H : Injective (fderiv ℝ j (k y)) := by
    rw [(hs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
    exact fun _ _ he => smul_left_injective ℝ hd he
  obtain ⟨d⟩ := Inverse.exists_of_injective h' hs H
  have eq : k =ᶠ[𝓝 y] d.back := by
    filter_upwards [d.right, d.tends_back.eventually (isOpen_Ioo.eventually_mem hy')] with s es hs
    exact (congrArg k es.symm).trans (hin.leftInvOn_invFunOn (Ioo_subset_Icc_self hs))
  have hd' := d.regular.congr_of_eventuallyEq eq
  have h'' := HasDerivAt.of_local_left_inverse hd'.continuousAt
    (hs.differentiableAt (by simp)).hasDerivAt hd (by
      filter_upwards [eq, d.right] with z hz hz'
      rwa [hz])
  exact ⟨hd', h''.deriv.symm ▸ inv_ne_zero hd⟩

end Axis

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Positive rate of growth along the boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {t a b : ℝ} {x : ℂ} {U : Set ℂ} {h : ℂ → ℂ} {j d : ℝ → ℝ}

/-- A nonnegative boundary value increasing in both radial directions
from the center (F l.587–601). -/
structure Growth (d : ℝ → ℝ) : Prop where
  zero : d 0 = 0
  continuous : ContinuousAt d 0
  regular : ∀ᶠ t in 𝓝 0, t ≠ 0 →
    ContDiffAt ℝ ∞ d t ∧ 0 < d t ∧ 0 < t * deriv d t

theorem Axis.squared (h : Axis j) : Growth (fun t => j t ^ 2) := by
  refine ⟨by simp [h.zero], h.continuous.pow 2, ?_⟩
  obtain ⟨U, hu, hi⟩ := h.inj
  obtain ⟨a, b, hz, hm, he⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hu h.regular)
  have hc : ContinuousOn j (Icc a b) := by
    intro t h'
    rcases eq_or_ne t 0 with rfl | hn
    · exact h.continuous.continuousWithinAt
    exact ((he h').2 hn).1.continuousAt.continuousWithinAt
  have hin : InjOn j (Icc a b) := hi.mono fun _ h => (he h).1
  filter_upwards [isOpen_Ioo.eventually_mem (Icc_mem_nhds_iff.mp hm)] with t ht hn
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hs, hn'⟩ := (he ht').2 hn
  have hv : j t ≠ 0 := by rw [← h.zero]; exact hin.ne ht' hz hn
  refine ⟨hs.pow 2, sq_pos_of_ne_zero hv, ?_⟩
  have hd : HasDerivAt (fun t => j t ^ 2) (2 * j t * deriv j t) t := by
    simpa using! (hs.differentiableAt (by simp)).hasDerivAt.pow 2
  rw [hd.deriv, show t * (2 * j t * deriv j t) = 2 * (t * j t) * deriv j t by ring]
  have h' : derivWithin j (Icc a b) t = deriv j t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  rcases hc.strictMonoOn_of_injOn_Icc' (hz.1.trans hz.2) hin with ho | ho
  · have hp : 0 < deriv j t :=
      (h' ▸ ho.monotoneOn.derivWithin_nonneg (x := t) : 0 ≤ deriv j t).lt_of_ne hn'.symm
    refine mul_pos (mul_pos two_pos ?_) hp
    rcases hn.lt_or_gt with h₁ | h₁
    · exact mul_pos_of_neg_of_neg h₁ ((ho ht' hz h₁).trans_eq h.zero)
    exact mul_pos h₁ (h.zero.symm.trans_lt (ho hz ht' h₁))
  have hp : deriv j t < 0 :=
    (h' ▸ ho.antitoneOn.derivWithin_nonpos (x := t) : deriv j t ≤ 0).lt_of_ne hn'
  refine mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos ?_) hp
  rcases hn.lt_or_gt with h₁ | h₁
  · exact mul_neg_of_neg_of_pos h₁ (h.zero.symm.trans_lt (ho ht' hz h₁))
  exact mul_neg_of_pos_of_neg h₁ ((ho hz ht' h₁).trans_eq h.zero)

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending the boundary value along rays -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {t a : ℝ} {x z : ℂ} {h u : ℂ → ℂ} {d : ℝ → ℝ}

namespace Growth

/-- Angular interpolation weight for the two boundary rays (F l.587–601). -/
def weight (z : ℂ) : ℝ := (1 + z.re / ‖z‖) / 2

theorem weight_mem (z : ℂ) : weight z ∈ Icc (0 : ℝ) 1 := by
  have h : |z.re / ‖z‖| ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    rw [abs_div, abs_of_nonneg (norm_nonneg _), div_le_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact Complex.abs_re_le_norm _
  unfold weight
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- Interpolate between the two values of the same absolute boundary
coordinate (F l.587–601). -/
def blend (d : ℝ → ℝ) (z : ℂ) : ℝ :=
  weight z * d ‖z‖ + (1 - weight z) * d (-‖z‖)

theorem symmetric (d : ℝ → ℝ) (t : ℝ) : blend d t = d t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [blend, weight, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht, ht.ne]
  · simp [blend, weight]; ring
  simp [blend, weight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ht.ne']

theorem zero_blend (h : Growth d) : blend d 0 = 0 := by
  simp [blend, h.zero]

theorem center (h : Growth d) : ContinuousAt (blend d) 0 := by
  rw [ContinuousAt, h.zero_blend]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) :=
    continuous_norm.tendsto' _ _ norm_zero
  have hu : Tendsto (fun z : ℂ => -‖z‖) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  have hd : Tendsto d (𝓝 0) (𝓝 0) := by simpa only [h.zero] using h.continuous.tendsto
  filter_upwards [(hd.comp ht).eventually (ball_mem_nhds _ hε),
    (hd.comp hu).eventually (ball_mem_nhds _ hε)] with x hx hy
  exact (convex_ball (0 : ℝ) ε) hx hy (weight_mem x).1
    (sub_nonneg.mpr (weight_mem x).2) (add_sub_cancel _ _)

theorem blend_pos {u v a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hv : 0 < v) :
    0 < a * u + (1 - a) * v :=
  convex_Ioi (0 : ℝ) hu hv ha.1 (sub_nonneg.mpr ha.2) (add_sub_cancel _ _)

theorem weight_scale (z : ℂ) (ht : 0 < t) : weight (t • z) = weight z := by
  rw [weight, weight, Complex.smul_re, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_div_mul_left _ _ ht.ne']

end Growth

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Strict radial growth off the center -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {t : ℝ} {z : ℂ} {h u : ℂ → ℂ} {d : ℝ → ℝ}

namespace Growth

theorem radial (h : Growth d) :
    ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ContDiffAt ℝ ∞ (blend d) z ∧
      0 < blend d z ∧ 0 < fderiv ℝ (blend d) z z := by
  have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) :=
    continuous_norm.tendsto' _ _ norm_zero
  have hu : Tendsto (fun z : ℂ => -‖z‖) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  filter_upwards [ht.eventually h.regular, hu.eventually h.regular] with z hz hz' hn
  obtain ⟨h₁, h₂, h₃⟩ := hz (norm_ne_zero_iff.mpr hn)
  obtain ⟨h₄, h₅, h₆⟩ := hz' (neg_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_id.norm ℝ hn
  have hw : ContDiffAt ℝ ∞ weight z :=
    (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.div hc
      (norm_ne_zero_iff.mpr hn))).div_const _
  have hs : ContDiffAt ℝ ∞ (blend d) z :=
    (hw.mul (h₁.comp z hc)).add ((contDiffAt_const.sub hw).mul (h₄.comp z hc.neg))
  refine ⟨hs, blend_pos (weight_mem _) h₂ h₅, ?_⟩
  let γ := fun t : ℝ => t • z
  have hd : HasDerivAt γ z 1 := by simpa using! (hasDerivAt_id' (1 : ℝ)).smul_const z
  have he : γ 1 = z := one_smul _ _
  have h₇ := ((show ContDiffAt ℝ ∞ (blend d) (γ 1) from he.symm ▸ hs).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 1 hd
  rw [he] at h₇
  have e (u : ℝ) (h : ContDiffAt ℝ ∞ d u) :
      HasDerivAt (fun t => d (t * u)) (u * deriv d u) 1 := by
    have ht : HasDerivAt (fun t => t * u) u 1 := by
      simpa using! (hasDerivAt_id' (1 : ℝ)).mul_const u
    rw [mul_comm u (deriv d u)]
    simpa only [one_mul, comp_def] using!
      ((show ContDiffAt ℝ ∞ d (1 * u) from by rwa [one_mul]).differentiableAt
        (by simp)).hasDerivAt.comp 1 ht
  have h₈ := ((e _ h₁).const_mul (weight z)).add ((e _ h₄).const_mul (1 - weight z))
  rw [h₇.unique (h₈.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with t ht
    change blend d (t • z) = _
    simp only [blend, weight_scale z ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_neg,
      Pi.add_apply]))]
  exact blend_pos (weight_mem _) h₃ h₆

end Growth

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A decreasing function on a closed side -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R t a : ℝ} {x : ℂ} {C U : Set ℂ} {h : ℂ → ℂ} {k d : ℝ → ℝ}

/-- A function on a closed side, extending the square of the signed
arc parameter, with smooth regular representatives off the center (F l.587–601). -/
structure Portion (g : ℝ → ℂ) (U : Set ℂ) where
  /-- The value on this side. -/
  value : ℂ → ℝ
  along : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ U ∧ value (g t) = t ^ 2
  continuous : ContinuousWithinAt value U (g 0)
  regular : ∀ᶠ x in 𝓝 (g 0), x ∈ U → x ≠ g 0 → 0 < value x ∧
    ∃ h : ℂ → ℝ, ContDiffAt ℝ ∞ h x ∧ value =ᶠ[𝓝[U] x] h ∧
      ∃ v, fderiv ℝ h x v < 0

theorem Coordinate.portion (P : Coordinate U C (g 0)) (l : Line g R)
    (he : ∀ᶠ t in 𝓝 0, g t ∈ C) (hs : C ⊆ U) :
    Nonempty (Portion g U) := by
  obtain ⟨k, hk, hi, _⟩ := (P.axis l he hs).inverse
  let d := fun s => k s ^ 2
  have hd : Growth d := hk.squared
  have h₁ := l.continuous.continuousAt (Icc_mem_nhds l.zero_mem.1 l.zero_mem.2)
  refine ⟨⟨Growth.blend d ∘ P.coord, ?_, ?_, ?_⟩⟩
  · filter_upwards [hi, h₁.eventually P.real, he] with t ht hu hx
    have e : ((P.coord (g t)).re : ℂ) = P.coord (g t) := Complex.ext rfl (hu hx).symm
    refine ⟨hs hx, ?_⟩
    rw [comp_apply, ← e, Growth.symmetric]
    exact congrArg (fun y : ℝ => y ^ 2) ht
  · have hc : ContinuousAt (Growth.blend d) (P.coord (g 0)) := by
      rw [P.zero]; exact hd.center
    exact hc.comp_continuousWithinAt P.continuous
  obtain ⟨W, hw, hin⟩ := P.inj
  have ht : Tendsto P.coord (𝓝[U] (g 0)) (𝓝 0) :=
    by simpa only [P.zero] using! P.continuous.tendsto
  filter_upwards [P.regular, eventually_nhdsWithin_iff.mp (ht.eventually hd.radial), hw]
    with x hx hy hx' hm hn
  have hne : P.coord x ≠ 0 := fun h => hn (hin ⟨hm, hx'⟩
    ⟨hs he.self_of_nhds, mem_of_mem_nhds hw⟩ (h.trans P.zero.symm))
  obtain ⟨h₂, h₃, h₄⟩ := hy hm hne
  obtain ⟨H, hH, hh⟩ := hx hm hn
  have ee := hh.eq_of_nhdsWithin hm
  rw [ee] at h₂ h₄
  refine ⟨h₃, Growth.blend d ∘ H, h₂.comp x hH.smooth,
    hh.mono fun _ h => congrArg _ h, ?_⟩
  obtain ⟨v, hv⟩ := hH.rank.2 (H x)
  refine ⟨-v, ?_⟩
  rw [fderiv_comp _ (h₂.differentiableAt (by simp)) (hH.smooth.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, map_neg, map_neg, hv]
  exact neg_neg_of_pos h₄

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing
