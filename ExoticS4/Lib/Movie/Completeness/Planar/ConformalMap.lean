module

public import ExoticS4.Lib.Movie.Completeness.Planar.JordanCurve
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Complex.Conformal.Reflection.Injective
public import Mathlib.Analysis.Complex.Convex

/-! # Schwarz reflection across an analytic arc (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Conformal changes of coordinates along a boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {x z : ℂ} {U : Set ℂ} {h u : ℂ → ℂ}

/-- A holomorphic coordinate germ with nonzero derivative, expressed
by local injectivity (F l.587–601). -/
structure Regular (f : ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ f x
  inj : ∃ U ∈ 𝓝 x, InjOn f U

namespace Regular

theorem of_open (ho : IsOpen U) (hx : x ∈ U) (hd : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : Regular f x :=
  ⟨hd.analyticAt (ho.mem_nhds hx), U, ho.mem_nhds hx, hi⟩

theorem continuous (h : Regular f x) : ContinuousAt f x := h.analytic.continuousAt

theorem comp (hh : Regular h (f x)) (hf : Regular f x) : Regular (h ∘ f) x := by
  obtain ⟨U, hu, hi⟩ := hf.inj
  obtain ⟨W, hw, hj⟩ := hh.inj
  exact ⟨hh.analytic.comp hf.analytic, U ∩ f ⁻¹' W,
    inter_mem hu (hf.continuous.preimage_mem_nhds hw),
    fun _ h₁ _ h₂ he => hi h₁.1 h₂.1 (hj h₁.2 h₂.2 he)⟩

theorem nearby (hf : Regular f x) : ∀ᶠ y in 𝓝 x, Regular f y := by
  obtain ⟨U, hu, hi⟩ := hf.inj
  filter_upwards [hf.analytic.eventually_analyticAt, eventually_eventually_nhds.mpr hu] with y hy h
  exact ⟨hy, U, h, hi⟩

theorem inverse (hf : Regular f x) :
    ∃ u, Regular u (f x) ∧ (∀ᶠ z in 𝓝 x, u (f z) = z) ∧ ∀ᶠ y in 𝓝 (f x), f (u y) = y := by
  obtain ⟨U, hu, hi⟩ := hf.inj
  obtain ⟨W, hw, ho, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hf.analytic.eventually_analyticAt)
  have hd : DifferentiableOn ℂ f W := fun y hy => (hw hy).2.differentiableAt.differentiableWithinAt
  have hin := hi.mono (fun _ hy => (hw hy).1 : W ⊆ U)
  have hp := isOpen_image_of_differentiableOn_of_injOn ho hd hin
  have hm := mem_image_of_mem f hx
  have hr : RightInvOn (invFunOn f W) f (f '' W) :=
    (show SurjOn f W (f '' W) from Subset.rfl).rightInvOn_invFunOn
  refine ⟨invFunOn f W, of_open hp hm (DifferentiableOn.invFunOn hd ho hin) ?_, ?_, ?_⟩
  · exact (show LeftInvOn f (invFunOn f W) (f '' W) from hr).injOn
  · filter_upwards [ho.eventually_mem hx] with y hy
    exact hin.leftInvOn_invFunOn hy
  filter_upwards [hp.eventually_mem hm] with y hy
  exact hr hy

theorem smooth (hf : Regular f x) : ContDiffAt ℝ ∞ f x :=
  (hf.analytic.contDiffAt (n := ∞)).restrict_scalars ℝ

theorem rank (hf : Regular f x) : Bijective (fderiv ℝ f x) := by
  obtain ⟨u, hu, h₁, _⟩ := hf.inverse
  have he := (show u ∘ f =ᶠ[𝓝 x] id from h₁).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ (hu.smooth.differentiableAt (by simp))
    (hf.smooth.differentiableAt (by simp))] at he
  have hi := (show LeftInverse (fderiv ℝ u (f x)) (fderiv ℝ f x) from
    fun y => DFunLike.congr_fun he y).injective
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f x).toLinearMap) rfl).mp hi⟩

end Regular

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The analytic boundary condition on the punctured arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R t a b : ℝ} {x : ℂ} {C : Set ℂ} {h u : ℂ → ℂ}

/-- A holomorphic chart straightening a boundary into the real line
(F l.587–601). -/
def AnalyticBoundary (C : Set ℂ) (x : ℂ) :=
  ∃ d : ℂ → ℂ, Regular d x ∧ ∀ᶠ y in 𝓝 x, y ∈ C ↔ (d y).im = 0

theorem boundary_of_extension (hd : Regular u a)
    (he : ∀ᶠ t : ℝ in 𝓝 a, u t = g t)
    (ht : a ∈ Ioo (-R) R) (hc : ContinuousOn g (Icc (-R) R))
    (hi : InjOn g (Icc (-R) R)) (hm : ∀ᶠ y in 𝓝 (g a), y ∈ C ↔ y ∈ g '' Icc (-R) R) :
    AnalyticBoundary C (g a) := by
  obtain ⟨d, hd', hl, hr⟩ := hd.inverse
  have e := he.self_of_nhds
  have h₀ : d (g a) = a := e ▸ hl.self_of_nhds
  rw [e] at hd' hr
  have hj : ∀ᶠ y in 𝓝 (g a), ∀ t ∈ Icc (-R) R, g t = y → (d y).im = 0 := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝 a, (d (g t)).im = 0 := by
      filter_upwards [he, Complex.continuous_ofReal.continuousAt.eventually hl] with t ht hh
      rw [← ht, hh, Complex.ofReal_im]
    obtain ⟨W, hw, ho, ha⟩ := _root_.mem_nhds_iff.mp h₁
    have hK := (isCompact_Icc (a := -R) (b := R)).diff ho
      |>.image_of_continuousOn (hc.mono sdiff_subset)
    have hn : g a ∉ g '' (Icc (-R) R \ W) := by
      rintro ⟨t, ht', he⟩
      exact ht'.2 ((hi (Ioo_subset_Icc_self ht) ht'.1 he.symm) ▸ ha)
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hn] with y hy t ht' e
    rw [← e]
    exact hw (by_contra fun h => hy ⟨t, ⟨ht', h⟩, e⟩)
  have hk : Tendsto (fun y => (d y).re) (𝓝 (g a)) (𝓝 a) :=
    by simpa only [comp_apply, h₀, Complex.ofReal_re] using!
      (Complex.continuous_re.continuousAt.comp hd'.continuous).tendsto
  refine ⟨d, hd', ?_⟩
  filter_upwards [hj, hm, hr, hk.eventually (he.and (isOpen_Ioo.eventually_mem ht))]
    with y hy hm hr h
  rw [hm]
  constructor
  · rintro ⟨t, ht, e⟩
    exact hy t ht e
  intro h'
  exact ⟨(d y).re, Ioo_subset_Icc_self h.2, h.1.symm.trans
    ((congrArg u (show ((d y).re : ℂ) = d y from Complex.ext rfl h'.symm)).trans hr)⟩

theorem Line.analytic_boundary (d : Line g R)
    (hm : ∀ᶠ y in 𝓝 (g 0), y ∈ C ↔ y ∈ g '' Icc (-R) R) :
    ∀ᶠ y in 𝓝 (g 0), y ∈ C → y ≠ g 0 → AnalyticBoundary C y := by
  have hK : IsCompact (g '' ({-R, R} : Set ℝ)) :=
    ((finite_singleton R).insert (-R)).image g |>.isCompact
  have h₀ : g 0 ∉ g '' ({-R, R} : Set ℝ) := by
    rintro ⟨t, ht, e⟩
    have h := d.pos
    rcases ht with rfl | ht
    · exact (neg_ne_zero.mpr h.ne') (d.inj (left_mem_Icc.mpr (by linarith))
        (Ioo_subset_Icc_self d.zero_mem) e)
    have ht' : t = R := ht
    rw [ht'] at e
    exact h.ne' (d.inj (right_mem_Icc.mpr (by linarith))
      (Ioo_subset_Icc_self d.zero_mem) e)
  filter_upwards [eventually_eventually_nhds.mpr hm, hK.isClosed.isOpen_compl.eventually_mem h₀]
    with y hy hn hc he
  obtain ⟨a, ha, rfl⟩ := hy.self_of_nhds.mp hc
  have ht : a ∈ Ioo (-R) R :=
    ⟨ha.1.lt_of_ne fun h => hn ⟨a, Or.inl h.symm, rfl⟩,
      ha.2.lt_of_ne fun h => hn ⟨a, Or.inr h, rfl⟩⟩
  have ha' : a ≠ 0 := fun e => he (congrArg g e)
  obtain ⟨u, hu, he'⟩ := analytic_extension (d.analytic _ ht ha')
  have hd : deriv u a ≠ 0 := by
    have e : HasDerivAt g (deriv u a) a :=
      hu.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
        (he'.mono fun _ h => h.symm)
    rw [← e.deriv]
    exact d.regular _ ht ha'
  exact boundary_of_extension ⟨hu, (exists_injOn_nhds_iff_deriv_ne_zero hu).mpr hd⟩ he'
    ht d.continuous d.inj hy

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Conformal reflection in a straightened boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {r a : ℝ} {x z : ℂ} {U : Set ℂ} {h : ℂ → ℂ} {w : ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
local notation "Upper" => (Set.ofPred fun z : ℂ => 0 < z.im)

/-- An honest holomorphic extension through a point on the edge of the
parameter half-plane (F l.587–601). -/
def Continues (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ h, Regular h x ∧ f =ᶠ[𝓝[Half] x] h

theorem reflect_pos (hr : 0 < r)
    (hc : ContinuousOn f (ball (a : ℂ) r ∩ Half))
    (hd : DifferentiableOn ℂ f (ball (a : ℂ) r ∩ Upper))
    (hi : InjOn f (ball (a : ℂ) r ∩ Half))
    (he : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0)
    (hp : ∀ z ∈ ball (a : ℂ) r ∩ Upper, 0 < (f z).im) :
    Continues f a := by
  have hm : MapsTo (starRingEnd ℂ) (ball (a : ℂ) r) (ball (a : ℂ) r) := by
    intro z hz
    rw [mem_ball, ← Complex.conj_ofReal a, Complex.dist_conj_conj]
    exact hz
  obtain ⟨h, hh, hj, he', _⟩ :=
    exists_differentiableOn_injOn_eqOn_conj_of_symmetric isOpen_ball hm hc hd he
      (fun _ hz => hp _ hz) hi
  refine ⟨h, Regular.of_open isOpen_ball (mem_ball_self hr) hh hj, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), self_mem_nhdsWithin]
    with z hz hu
  exact (he' ⟨hz, hu⟩).symm

theorem reflect (hr : 0 < r)
    (hc : ContinuousOn f (ball (a : ℂ) r ∩ Half))
    (hd : DifferentiableOn ℂ f (ball (a : ℂ) r ∩ Upper))
    (hi : InjOn f (ball (a : ℂ) r ∩ Half))
    (he : ∀ z ∈ ball (a : ℂ) r ∩ Half, (f z).im = 0 ↔ z.im = 0) :
    Continues f a := by
  have he' (z : ℂ) (hz : z ∈ ball (a : ℂ) r) (h : z.im = 0) :=
    (he z ⟨hz, h.ge⟩).mpr h
  have hn (z : ℂ) (hz : z ∈ ball (a : ℂ) r ∩ Upper) : (f z).im ≠ 0 :=
    (he z ⟨hz.1, (show 0 < z.im from hz.2).le⟩).not.mpr ((show 0 < z.im from hz.2).ne')
  by_cases h : ∀ z ∈ ball (a : ℂ) r ∩ Upper, 0 < (f z).im
  · exact reflect_pos hr hc hd hi he' h
  push Not at h
  obtain ⟨z, hz, hz'⟩ := h
  have hneg (w : ℂ) (hw : w ∈ ball (a : ℂ) r ∩ Upper) : (f w).im < 0 := by
    by_contra! h
    have hpc : IsPreconnected (ball (a : ℂ) r ∩ Upper) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    obtain ⟨v, hv, hv'⟩ := hpc.intermediate_value hz hw
      (Complex.continuous_im.comp_continuousOn hd.continuousOn) ⟨hz', h⟩
    exact hn _ hv hv'
  obtain ⟨h, hh, heq⟩ := reflect_pos hr hc.neg hd.neg
    (fun _ hx _ hy e => hi hx hy (neg_injective e)) (by
      intro y hy h
      simp only [Pi.neg_apply, Complex.neg_im, he' y hy h, neg_zero])
    (fun y hy => by simpa using hneg y hy)
  have hreg : Regular (-h) (a : ℂ) := by
    obtain ⟨U, hu, hi⟩ := hh.inj
    exact ⟨hh.analytic.neg, U, hu, fun _ hx _ hy e => hi hx hy (neg_injective e)⟩
  refine ⟨-h, hreg, ?_⟩
  filter_upwards [heq] with y hy
  change -f y = h y at hy
  change f y = -h y
  rw [← hy, neg_neg]

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Continuation across a regular piece of the arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {r : ℝ} {x z : ℂ} {C : Set ℂ} {u : ℂ → ℂ} {w : ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
local notation "Upper" => (Set.ofPred fun z : ℂ => 0 < z.im)

theorem continues_of_boundary (hc : ContinuousOn f Half) (hd : DifferentiableOn ℂ f Upper)
    (hi : InjOn f Half) (hr : ∀ z ∈ Half, f z ∈ C ↔ z.im = 0)
    (hx : x.im = 0) (he : AnalyticBoundary C (f x)) : Continues f x := by
  obtain ⟨d, hd', he⟩ := he
  obtain ⟨u, hu, hl, _⟩ := hd'.inverse
  have ht : Tendsto f (𝓝[Half] x) (𝓝 (f x)) := hc x hx.ge
  obtain ⟨r, hr', hm⟩ := Metric.mem_nhdsWithin_iff.mp
    (ht.eventually (hd'.nearby.and (he.and hl)))
  have h₁ : ContinuousOn (d ∘ f) (ball x r ∩ Half) := by
    intro z hz
    exact (hm hz).1.continuous.comp_continuousWithinAt (hc z hz.2 |>.mono inter_subset_right)
  have h₂ : DifferentiableOn ℂ (d ∘ f) (ball x r ∩ Upper) := by
    intro z hz
    have hr := (hm ⟨hz.1, (show 0 < z.im from hz.2).le⟩).1.analytic.differentiableAt
    exact hr.comp_differentiableWithinAt z
      ((hd z hz.2).mono inter_subset_right)
  have h₃ : InjOn (d ∘ f) (ball x r ∩ Half) := by
    intro z hz w hw e
    exact hi hz.2 hw.2 ((hm hz).2.2.symm.trans ((congrArg u e).trans (hm hw).2.2))
  have h₄ : ∀ z ∈ ball x r ∩ Half, ((d ∘ f) z).im = 0 ↔ z.im = 0 :=
    fun z hz => (hm hz).2.1.symm.trans (hr z hz.2)
  have h₅ : Continues (d ∘ f) x := by
    have e : (x.re : ℂ) = x := Complex.ext rfl hx.symm
    rw [← e] at h₁ h₂ h₃ h₄ ⊢
    exact reflect hr' h₁ h₂ h₃ h₄
  obtain ⟨H, hH, h₆⟩ := h₅
  have e : d (f x) = H x := h₆.eq_of_nhdsWithin hx.ge
  refine ⟨u ∘ H, (show Regular u (H x) from e ▸ hu).comp hH, ?_⟩
  filter_upwards [h₆, ht.eventually hl] with y hy he'
  exact he'.symm.trans (congrArg u hy)

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing
