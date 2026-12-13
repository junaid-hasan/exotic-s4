module

public import ExoticS4.Lib.Movie.Completeness.Arcs.FixedEnds

/-! # A closing arc with straight ends (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Changing from arbitrary end speeds to the original depth -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {f : ℝ → ℂ} {j k : ℝ → ℝ} {s r c : ℝ} {l R : ℝ}
variable {d m : ℝ}

theorem Forward.inverse_near (hj : ∀ᶠ y in 𝓝 t, Forward j y) :
    ∃ k, k (j t) = t ∧ (∀ᶠ y in 𝓝 (j t), Forward k y) ∧
      ∀ᶠ y in 𝓝 (j t), j (k y) = y := by
  have h := hj.self_of_nhds
  have hi : Injective (fderiv ℝ j t) := by
    rw [(h.1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
    exact fun _ _ he => smul_left_injective ℝ h.2.ne' he
  obtain ⟨k, hk, he⟩ := PlaneCurves.inverse_near (isCompact_singleton (x := t))
    (f := j) (by simpa using hj.mono fun _ h => h.1) (injOn_singleton _ _) (by simpa)
  obtain ⟨h₁, h₂⟩ := he t rfl
  have e := h₁.self_of_nhds
  refine ⟨k, e, ?_, h₂⟩
  have hm := hk.continuous.tendsto' (j t) t e
  filter_upwards [hm.eventually hj, eventually_eventually_nhds.mpr h₂] with y hy he'
  have h' := HasDerivAt.of_local_left_inverse hk.continuous.continuousAt
    (hy.1.differentiableAt (by simp)).hasDerivAt hy.2.ne' he'
  exact ⟨hk.contDiffAt, h'.deriv.symm ▸ inv_pos.mpr hy.2⟩

theorem speed_at (hj : ∀ᶠ y in 𝓝 t, Forward j y)
    (he : ∀ᶠ y in 𝓝 t, g y = f (j y)) (c : ℝ) :
    ∃ k, k c = t ∧ (∀ᶠ s in 𝓝 c, Forward k s) ∧
      ∀ᶠ s in 𝓝 c, g (k s) = f (j t + (s - c)) := by
  obtain ⟨k, hk, hs, hi⟩ := Forward.inverse_near hj
  let m := fun s => j t + (s - c)
  have hm : Tendsto m (𝓝 c) (𝓝 (j t)) := (show Continuous m by unfold m; fun_prop).tendsto'
    _ _ (by simp [m])
  have hn : Tendsto (k ∘ m) (𝓝 c) (𝓝 t) := by
    simpa only [hk] using (hs.self_of_nhds.1.continuousAt.tendsto.comp hm)
  refine ⟨k ∘ m, by simpa [m] using hk, ?_, ?_⟩
  · filter_upwards [hm.eventually hs] with x hx
    exact Forward.follow (j := m) ⟨by unfold m; fun_prop, by simp [m]⟩ hx
  filter_upwards [hm.eventually hi, hn.eventually he] with x hx hx'
  exact hx'.trans (congrArg f hx)

theorem closingArc_of_segment (q : Segment g c d)
    (hj : ∀ᶠ t in 𝓝 c, Forward j t) (hk : ∀ᶠ t in 𝓝 d, Forward k t)
    (h₁ : ∀ᶠ t in 𝓝 c, g t = f (j t)) (h₂ : ∀ᶠ t in 𝓝 d, g t = f (k t))
    (hb : j c = b) (ha : k d = a)
    (hl : l ∈ Ioc (-R) a) (hr : r ∈ Ico b R)
    (he : ∀ y ∈ Icc (-R) R, f y ∈ g '' Icc c d ↔ y ∈ Icc l a ∨ y ∈ Icc b r) :
    ∃ h, ClosingArc f h a b R ∧ h '' Icc (-1) 1 = g '' Icc c d := by
  obtain ⟨u, hu, hu', h₃⟩ := speed_at hj h₁ (-1)
  obtain ⟨v, hv, hv', h₄⟩ := speed_at hk h₂ 1
  obtain ⟨h, hh, heq, h₅, h₆⟩ := match_ends q hu' hv' hu hv
  simp only [hb, sub_neg_eq_add] at h₃
  rw [ha] at h₄
  exact ⟨h, ⟨hh, (h₅.and h₃).mono fun _ e => e.1.trans e.2,
    (h₆.and h₄).mono fun _ e => e.1.trans e.2, l, hl, r, hr, by rwa [heq]⟩, heq⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A small regular arc in a one-sided chart -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {s c : ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ}
variable {W A : Set ℂ}

/-- A one-sided chart at zero. Along the punctured domain we require
ordinary smooth germs with injective differential (F l.587–601). -/
structure Sector (u : ℂ → ℂ) (A : Set ℂ) : Prop where
  continuous : ContinuousWithinAt u A 0
  inj : ∃ W ∈ 𝓝 0, InjOn u (W ∩ A)
  regular : ∀ᶠ z in 𝓝 0, z ∈ A → z ≠ 0 →
    ∃ v : ℂ → ℂ, ContDiffAt ℝ ∞ v z ∧ Injective (fderiv ℝ v z) ∧ u =ᶠ[𝓝[A] z] v

/-- A scaled copy of a fixed arc (F l.587–601). -/
def scaled (g : ℝ → ℂ) (s t : ℝ) : ℂ := s • g t

theorem Segment.scaled (q : Segment g a b) (hs : 0 < s) :
    Segment (PlaneCurves.scaled g s) a b := by
  refine ⟨q.lt, fun t ht => (q.smooth t ht).mono fun _ h => (contDiffAt_const (c := s)).smul h,
    fun t ht => ?_, fun _ hy _ ht h => q.simple hy ht (smul_right_injective ℂ hs.ne' h)⟩
  have hd := ((q.at_point ht).differentiableAt (by simp)).hasDerivAt.const_smul s
  change deriv (s • g) t ≠ 0
  rw [hd.deriv]
  exact smul_ne_zero hs.ne' (q.regular t ht)

theorem Segment.small (q : Segment g a b) (hw : W ∈ 𝓝 0) :
    ∀ᶠ s in 𝓝 0, MapsTo (PlaneCurves.scaled g s) (Icc a b) W := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ g '' Icc a b, s • z ∈ W := by
    apply q.compact.eventually_forall_of_forall_eventually
    intro z _
    exact ((show Continuous (fun p : ℝ × ℂ => p.1 • p.2) by fun_prop).tendsto'
      (0, z) 0 (zero_smul _ _)).eventually hw
  exact h.mono fun _ h _ ht => h _ (mem_image_of_mem _ ht)

theorem Sector.small (q : Sector u A) (w : Segment g a b)
    (hm : ∀ s > 0, MapsTo (scaled g s) (Icc a b) A) (hw : W ∈ 𝓝 (u 0)) :
    ∀ᶠ s in 𝓝[>] 0, MapsTo (u ∘ scaled g s) (Icc a b) W := by
  obtain ⟨V, hv, he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (q.continuous hw)
  filter_upwards [self_mem_nhdsWithin, (w.small hv).filter_mono nhdsWithin_le_nhds]
    with s hs hh _ ht
  exact he ⟨hh ht, hm _ hs ht⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Pushing the closing arc through an arbitrarily small sector -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {p : ℂ} {j : ℝ → ℝ} {s : ℝ} {W A : Set ℂ}

theorem Sector.push (q : Sector u A) (w : Segment g a b)
    (hm : ∀ s > 0, ∀ t, scaled g s t ∈ A)
    (hn : ∀ t ∈ Icc a b, g t ≠ 0) :
    ∀ᶠ s in 𝓝[>] 0, Segment (u ∘ scaled g s) a b := by
  obtain ⟨W, hw, hi⟩ := q.inj
  have h := w.small (inter_mem hw (eventually_eventually_nhds.mpr q.regular))
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with s hs h
  have hs' : 0 < s := hs
  have p := w.scaled hs'
  have h₀ (t : ℝ) (ht : t ∈ Icc a b) : scaled g s t ≠ 0 :=
    smul_ne_zero hs'.ne' (hn t ht)
  have h₁ (t : ℝ) (ht : ContDiffAt ℝ ∞ (scaled g s) t) :
      Tendsto (scaled g s) (𝓝 t) (𝓝[A] (scaled g s t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.continuousAt, Eventually.of_forall (hm _ hs)⟩
  refine ⟨p.lt, ?_, ?_, hi.comp p.simple (fun t ht => ⟨(h ht).1, hm _ hs t⟩)⟩
  · intro t ht
    have hc := (p.at_point ht).continuousAt
    filter_upwards [p.smooth _ ht, hc.eventually_ne (h₀ _ ht), hc.eventually (h ht).2]
      with y hy hn' hr
    obtain ⟨v, hv, _, he⟩ := hr (hm _ hs y) hn'
    exact (hv.comp _ hy).congr_of_eventuallyEq ((h₁ _ hy).eventually he)
  intro t ht
  obtain ⟨v, hv, hin, he⟩ := (h ht).2.self_of_nhds (hm _ hs t) (h₀ _ ht)
  have he' : u ∘ scaled g s =ᶠ[𝓝 t] v ∘ scaled g s :=
    (h₁ t (p.at_point ht)).eventually he
  have hd := (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((p.at_point ht).differentiableAt (by simp)).hasDerivAt
  rw [he'.deriv_eq, hd.deriv]
  exact fun e => p.regular t ht (hin (e.trans (map_zero _).symm))

theorem Forward.scale (hj : Forward j t) (hs : 0 < s) :
    Forward (fun y => s * j y) t := by
  refine ⟨contDiffAt_const.mul hj.1, ?_⟩
  have hd := (hj.1.differentiableAt (by simp)).hasDerivAt.const_mul s
  exact hd.deriv.symm ▸ mul_pos hs hj.2

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Regular plane curves with flat ends -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {j k : ℝ → ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ}

theorem glue_forward (ht : 0 < t) : Forward expNegInvGlue t := by
  refine ⟨expNegInvGlue.contDiff.contDiffAt, ?_⟩
  have h : expNegInvGlue =ᶠ[𝓝 t] (fun x => Real.exp (-(x⁻¹))) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [expNegInvGlue, not_le.mpr hx]
  have hd := (((hasDerivAt_id' t).inv ht.ne').neg).exp
  rw [h.deriv_eq, show deriv (fun x => Real.exp (-(x⁻¹))) t = _ from hd.deriv]
  simp only [neg_div, neg_neg]
  positivity

theorem glue_eq (ht : 0 < t) (h : expNegInvGlue t = expNegInvGlue a) : t = a := by
  have ha : 0 < a := lt_of_not_ge fun e => (expNegInvGlue.pos_of_pos ht).ne'
    (h.trans (expNegInvGlue.zero_of_nonpos e))
  simpa [expNegInvGlue, not_le.mpr ht, not_le.mpr ha, neg_div] using h

/-- The plane curve with prescribed real and imaginary parts (F l.587–601). -/
def tracePair (j k : ℝ → ℝ) (t : ℝ) : ℂ := ⟨j t, k t⟩

theorem trace_smooth (hj : ContDiff ℝ ∞ j) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (tracePair j k) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hj.prodMk hk)

theorem trace_regular (hj : ContDiff ℝ ∞ j) (hk : ContDiff ℝ ∞ k)
    (h : deriv j t ≠ 0 ∨ deriv k t ≠ 0) : deriv (tracePair j k) t ≠ 0 := by
  let e := Complex.equivRealProdCLM.symm
  have hd := e.hasFDerivAt.comp_hasDerivAt t
    (((hj.differentiable (by simp)) t).hasDerivAt.prodMk
      (((hk.differentiable (by simp)) t).hasDerivAt))
  intro h'
  have hh := e.injective (hd.deriv.symm.trans h' |>.trans (map_zero e).symm)
  exact h.elim (fun hn => hn (congrArg Prod.fst hh)) (fun hn => hn (congrArg Prod.snd hh))

theorem Forward.image_Icc (h : a ≤ b) (hj : ∀ t ∈ Icc a b, Forward j t) :
    j '' Icc a b = Icc (j a) (j b) := by
  have hm := (Forward.mono hj).monotoneOn
  have hc : ContinuousOn j (Icc a b) := fun _ ht =>
    (hj _ ht).1.continuousAt.continuousWithinAt
  refine Subset.antisymm ?_ (intermediate_value_Icc h hc)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm (left_mem_Icc.mpr h) hx hx.1, hm hx (right_mem_Icc.mpr h) hx.2⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A smooth arch with straight ends on the real axis -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ}

/-- Horizontal coordinate of the arch. The two ends point right
and the middle passes from right to left (F l.587–601). -/
def archX (t : ℝ) : ℝ := t ^ 3 - 2 * t

/-- Vertical coordinate of the arch (F l.587–601). -/
def archY (t : ℝ) := expNegInvGlue (1 - t ^ 2)

/-- A cap above an interval with a nonempty horizontal segment at
each end (F l.587–601). -/
def arch := tracePair archX archY

theorem archX_smooth : ContDiff ℝ ∞ archX := by unfold archX; fun_prop
theorem archY_smooth : ContDiff ℝ ∞ archY :=
  expNegInvGlue.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 1 - t ^ 2) by fun_prop)

theorem archX_deriv (t : ℝ) : deriv archX t = 3 * t ^ 2 - 2 := by
  have h := (((hasDerivAt_id' t).pow 3).sub ((hasDerivAt_id' t).const_mul 2)).deriv
  norm_num at h
  exact h

theorem archX_forward (h : 1 ≤ t ^ 2) : Forward archX t :=
  ⟨archX_smooth.contDiffAt, by rw [archX_deriv]; linarith⟩

theorem arch_regular (t : ℝ) : deriv arch t ≠ 0 := by
  apply trace_regular archX_smooth archY_smooth
  rw [archX_deriv]
  by_cases h : 3 * t ^ 2 - 2 = 0
  · have h₀ : t ≠ 0 := by rintro rfl; norm_num at h
    have hd := (glue_forward (show 0 < 1 - t ^ 2 by linarith))
    have he := (hd.1.differentiableAt (by simp)).hasDerivAt.comp t
      (((hasDerivAt_id' t).pow 2).const_sub 1)
    right
    exact he.deriv.trans_ne (mul_ne_zero hd.2.ne' (by norm_num; exact h₀))
  exact Or.inl h

theorem arch_real (h : 1 ≤ t ^ 2) : arch t = (archX t : ℂ) :=
  Complex.ext rfl (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h))

theorem archX_start :
    archX '' Icc (-(5 / 4)) (-1) = Icc (35 / 64) 1 := by
  rw [Forward.image_Icc (by norm_num) (fun t ht => archX_forward
    (by nlinarith [ht.2]))]
  norm_num [archX]

theorem archX_finish :
    archX '' Icc 1 (5 / 4) = Icc (-1) (-(35 / 64)) := by
  rw [Forward.image_Icc (by norm_num) (fun t ht => archX_forward
    (by nlinarith [ht.1]))]
  norm_num [archX]

theorem arch_outer (h : 1 ≤ t ^ 2) : t ≤ -1 ∨ 1 ≤ t := by
  by_contra! h'
  nlinarith [h'.1, h'.2]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Simplicity and exact attachment intervals of the arch -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {s : ℝ}

theorem arch_simple : InjOn arch (Icc (-(5 / 4)) (5 / 4)) := by
  intro t ht s hs e
  have hx : archX t = archX s := congrArg Complex.re e
  have hy : archY t = archY s := congrArg Complex.im e
  have h : (t - s) * (t ^ 2 + t * s + s ^ 2 - 2) = 0 := by
    unfold archX at hx
    linear_combination hx
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  rcases lt_or_ge (t ^ 2) 1 with h' | h'
  · have h₀ : t ^ 2 = s ^ 2 := sub_right_inj.mp
      (glue_eq (sub_pos.mpr h') hy)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h₀ with h₁ | h₁
    · exact h₁
    nlinarith
  have h'' : 1 ≤ s ^ 2 := by
    have he : archY s = 0 := hy.symm.trans (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h'))
    exact sub_nonpos.mp (expNegInvGlue.zero_iff_nonpos.mp he)
  have h₁ {t : ℝ} (hl : -(5 / 4) ≤ t) (hr : t ≤ -1) : 35 / 64 ≤ archX t :=
    (show archX t ∈ Icc (35 / 64) 1 by rw [← archX_start]; exact ⟨t, ⟨hl, hr⟩, rfl⟩).1
  have h₂ {t : ℝ} (hl : 1 ≤ t) (hr : t ≤ 5 / 4) : archX t ≤ -(35 / 64) :=
    (show archX t ∈ Icc (-1) (-(35 / 64)) by
      rw [← archX_finish]; exact ⟨t, ⟨hl, hr⟩, rfl⟩).2
  rcases arch_outer h' with h₃ | h₃ <;> rcases arch_outer h'' with h₄ | h₄
  · nlinarith
  · linarith [h₁ ht.1 h₃, h₂ h₄ hs.2]
  · linarith [h₂ h₃ ht.2, h₁ hs.1 h₄]
  nlinarith

theorem arch_segment : Segment arch (-(5 / 4)) (5 / 4) :=
  ⟨by norm_num, fun _ _ => Eventually.of_forall fun _ =>
    (trace_smooth archX_smooth archY_smooth).contDiffAt, fun _ _ => arch_regular _,
    arch_simple⟩

theorem arch_hits (x : ℝ) :
    (x : ℂ) ∈ arch '' Icc (-(5 / 4)) (5 / 4) ↔
      x ∈ Icc (-1) (-(35 / 64)) ∨ x ∈ Icc (35 / 64) 1 := by
  rw [← archX_start, ← archX_finish]
  constructor
  · rintro ⟨t, ht, e⟩
    have h : archY t = 0 := congrArg Complex.im e
    have h' := sub_nonpos.mp (expNegInvGlue.zero_iff_nonpos.mp h)
    rcases arch_outer h' with h₁ | h₁
    · exact Or.inr ⟨t, ⟨ht.1, h₁⟩, congrArg Complex.re e⟩
    exact Or.inl ⟨t, ⟨h₁, ht.2⟩, congrArg Complex.re e⟩
  rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, arch_real (by nlinarith [ht.1])⟩
  exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, arch_real (by nlinarith [ht.2])⟩

theorem arch_ne (t : ℝ) (ht : t ∈ Icc (-(5 / 4)) (5 / 4)) : arch t ≠ 0 := by
  intro h
  have he := (arch_hits 0).mp ⟨t, ht, by simpa using h⟩
  norm_num at he

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Rescaling the arch with horizontal ends -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {s : ℝ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

theorem arch_half (s : ℝ) (hs : 0 < s) (t : ℝ) : scaled arch s t ∈ Half := by
  change 0 ≤ (s • arch t).im
  rw [Complex.smul_im, smul_eq_mul]
  exact mul_nonneg hs.le (expNegInvGlue.nonneg _)

theorem arch_meets (hs : 0 < s) (x : ℝ) :
    (x : ℂ) ∈ scaled arch s '' Icc (-(5 / 4)) (5 / 4) ↔
      x ∈ Icc (-s) (-(s * (35 / 64))) ∨ x ∈ Icc (s * (35 / 64)) s := by
  have he : (x : ℂ) = s • ((x / s : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_div,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hm : (x : ℂ) ∈ scaled arch s '' Icc (-(5 / 4)) (5 / 4) ↔
      ((x / s : ℝ) : ℂ) ∈ arch '' Icc (-(5 / 4)) (5 / 4) := by
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, smul_right_injective ℂ hs.ne' (h.trans he)⟩
    rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (congrArg (s • ·) h).trans he.symm⟩
  rw [hm, arch_hits]
  simp only [mem_Icc, le_div_iff₀ hs, div_le_iff₀ hs]
  ring_nf

theorem arch_ends (hs : 0 < s) (ht : 1 < t ^ 2) :
    ∀ᶠ y in 𝓝 t, Forward (fun x => s * archX x) y ∧
      scaled arch s y = (↑(s * archX y) : ℂ) := by
  filter_upwards [(show Continuous (fun t : ℝ => t ^ 2) by fun_prop).continuousAt.eventually
    (lt_mem_nhds ht)] with y hy
  have h : 1 ≤ y ^ 2 := le_of_lt hy
  exact ⟨(archX_forward h).scale hs, by rw [scaled, arch_real h, Complex.real_smul,
    Complex.ofReal_mul]⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
