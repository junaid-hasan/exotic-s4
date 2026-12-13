module

public import ExoticS4.Lib.Movie.Completeness.Arcs.Isotopy

/-! # Closing two arcs with the same end germs (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Gluing a smooth periodic curve at an ordinary point -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t a b : ℝ} {g h : ℝ → ℂ} {f : ℝ → ℂ} {s : ℝ}

theorem periodic_filling (hab : a < b)
    (hs : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f t ∧ deriv f t ≠ 0)
    (hi : InjOn f (Ico a b)) (he : ∀ᶠ t in 𝓝 a, f (t + (b - a)) = f t) :
    Nonempty (Filling (f '' Icc a b)) := by
  let T := b - a
  have ht : 0 < T := sub_pos.mpr hab
  have ht' : a + T = b := add_sub_cancel _ _
  let : Fact (0 < T) := ⟨ht⟩
  let g (t : ℝ) := AddCircle.liftIco T a f (t : AddCircle T)
  have hg : Periodic g T := by intro t; simp only [g, AddCircle.coe_add_period]
  have hj (t : ℝ) (h : t ∈ Ico a b) : g t = f t :=
    AddCircle.liftIco_coe_apply (by rwa [ht'])
  have h₁ (x : ℝ) : ∃ t ∈ Ico a b, (t : AddCircle T) = x := by
    have h : (x : AddCircle T) ∈ (↑) '' Ico a (a + T) := by
      rw [AddCircle.coe_image_Ico_eq]; trivial
    rwa [ht'] at h
  have h₂ (t : ℝ) (h : t ∈ Ico a b) : g =ᶠ[𝓝 t] f := by
    rcases h.1.eq_or_lt with h' | h'
    · subst t
      filter_upwards [gt_mem_nhds hab, he,
        ((continuousAt_id (x := a)).add continuousAt_const).eventually
          (lt_mem_nhds (show a < id a + T by simpa only [id, ht']))] with s hs hh h₀
      rcases le_or_gt a s with hy | hy
      · exact hj _ ⟨hy, hs⟩
      exact (hg s).symm.trans ((hj (s + T) ⟨le_of_lt h₀, by linarith⟩).trans hh)
    filter_upwards [Ioo_mem_nhds h' h.2] with s hs
    exact hj _ (Ioo_subset_Ico_self hs)
  have h₃ (x : ℝ) : ContDiffAt ℝ ∞ g x ∧ deriv g x ≠ 0 := by
    obtain ⟨t, h, e⟩ := h₁ x
    let q := fun y => y + (t - x)
    have hx : q x = t := add_sub_cancel _ _
    have hq : Tendsto q (𝓝 x) (𝓝 t) := (continuous_id.add continuous_const).tendsto' _ _ hx
    have he' : g =ᶠ[𝓝 x] f ∘ q := by
      filter_upwards [hq.eventually (h₂ _ h)] with y hy
      change g y = f (q y)
      rw [← hy]
      simp only [g, q, AddCircle.coe_add, AddCircle.coe_sub, e, sub_self, add_zero]
    have h' : q x ∈ Icc a b := hx ▸ Ico_subset_Icc_self h
    obtain ⟨hf, hd⟩ := hs _ h'
    have hq' : ContDiffAt ℝ ∞ q x := contDiffAt_id.add contDiffAt_const
    refine ⟨(hf.comp x hq').congr_of_eventuallyEq he', ?_⟩
    have hu : HasDerivAt q 1 x := (hasDerivAt_id' x).add_const _
    rw [he'.deriv_eq, ((hf.differentiableAt (by simp)).hasDerivAt.scomp _ hu).deriv,
      one_smul]
    exact hd
  have d : Loop g T := by
    refine ⟨ht, hg, contDiff_iff_contDiffAt.mpr fun x => (h₃ x).1,
      fun t => (h₃ t).2, fun x y h => ?_⟩
    obtain ⟨s, hs', ex⟩ := h₁ x
    obtain ⟨t, ht', ey⟩ := h₁ y
    have e : f s = f t := by
      rw [← hj _ hs', ← hj _ ht']
      simpa only [g, ex, ey] using! h
    rw [← ex, ← ey, hi hs' ht' e]
  have h₄ : EqOn g f (Icc a b) := by
    intro t h
    rcases h.2.eq_or_lt with rfl | h'
    · simpa only [ht', add_sub_cancel] using! (hg a).trans
        ((hj _ (left_mem_Ico.mpr hab)).trans he.self_of_nhds.symm)
    exact hj t ⟨h.1, h'⟩
  rw [← image_congr h₄, ← ht', d.range_eq]
  exact d.filling

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Two regular arcs with matching end germs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {f : ℝ → ℂ} {s : ℝ}

/-- An embedded smooth arc with full speed up to the ends (F l.587–601). -/
structure Segment (f : ℝ → ℂ) (a b : ℝ) : Prop where
  lt : a < b
  smooth : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ f s
  regular : ∀ t ∈ Icc a b, deriv f t ≠ 0
  simple : InjOn f (Icc a b)

theorem Segment.at_point (p : Segment f a b) (ht : t ∈ Icc a b) :
    ContDiffAt ℝ ∞ f t := (p.smooth _ ht).self_of_nhds

theorem Segment.continuous (p : Segment f a b) : ContinuousOn f (Icc a b) :=
  fun _ ht => (p.at_point ht).continuousAt.continuousWithinAt

theorem Segment.compact (p : Segment f a b) : IsCompact (f '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn p.continuous

/-- Closed curve obtained by adding the second arc (F l.587–601). -/
def boundary (f g : ℝ → ℂ) (a b : ℝ) := f '' Icc a b ∪ g '' Icc (-1 : ℝ) 1

/-- The second arc continues the first one at both ends, at matching
speed. Their interiors are disjoint (F l.587–601). -/
structure Closes (f g : ℝ → ℂ) (a b : ℝ) : Prop where
  active : Segment f a b
  back : Segment g (-1) 1
  start : ∀ᶠ t in 𝓝 (-1 : ℝ), g t = f (b + (t + 1))
  finish : ∀ᶠ t in 𝓝 (1 : ℝ), g t = f (a + (t - 1))
  off : ∀ t ∈ Ioo a b, f t ∉ g '' Icc (-1) 1

namespace Closes

variable (d : Closes f g a b)

include d

theorem left : f a = g 1 := by simpa using d.finish.self_of_nhds.symm
theorem right : f b = g (-1) := by simpa using d.start.self_of_nhds.symm

theorem start_eq : ∀ᶠ t in 𝓝 b, f t = g (t - b - 1) := by
  have ht : Tendsto (fun t => t - b - 1) (𝓝 b) (𝓝 (-1)) :=
    (show Continuous (fun t => t - b - 1) by fun_prop).tendsto' _ _ (by ring)
  filter_upwards [ht.eventually d.start] with t ht
  exact (congrArg f (show t = b + (t - b - 1 + 1) by ring)).trans ht.symm

theorem end_eq : ∀ᶠ t in 𝓝 a, f t = g (t - a + 1) := by
  have ht : Tendsto (fun t => t - a + 1) (𝓝 a) (𝓝 1) :=
    (show Continuous (fun t => t - a + 1) by fun_prop).tendsto' _ _ (by ring)
  filter_upwards [ht.eventually d.finish] with t ht
  exact (congrArg f (show t = a + (t - a + 1 - 1) by ring)).trans ht.symm

theorem back_near (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ s in 𝓝 t, g s ∈ boundary f g a b := by
  have ha := d.active.lt
  rcases ht.1.eq_or_lt with h | h
  · subst t
    filter_upwards [d.start, gt_mem_nhds (show (-1 : ℝ) < 1 by norm_num),
      lt_mem_nhds (show a - b - 1 < (-1 : ℝ) by linarith)] with s hs h₁ h₂
    rcases le_total (-1) s with he | he
    · exact Or.inr ⟨s, ⟨he, h₁.le⟩, rfl⟩
    exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, hs.symm⟩
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    filter_upwards [d.finish, lt_mem_nhds h, gt_mem_nhds (show 1 < b - a + 1 by linarith)]
      with s hs h₁ h₂
    rcases le_total s 1 with he | he
    · exact Or.inr ⟨s, ⟨h₁.le, he⟩, rfl⟩
    exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, hs.symm⟩
  filter_upwards [Icc_mem_nhds h h'] with s hs
  exact Or.inr ⟨s, hs, rfl⟩

end Closes

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The shared arc as a cap on a closed boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {p : ℂ} {f : ℝ → ℂ} {s : ℝ}

namespace Closes

variable (d : Closes f g a b)

include d

theorem front : Front f g a b (boundary f g a b) := by
  have ha := d.active.lt
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr ha
  refine ⟨ha, ⟨fun t ht => (d.back.smooth _ ht).and (d.back_near ht), d.back.regular,
    f u, Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩, d.off u hu⟩,
    fun t ht => (d.active.smooth _ ht).and ?_, d.active.regular, d.active.simple, d.left,
    d.right, d.off⟩
  rcases ht.1.eq_or_lt with h | h
  · subst t
    filter_upwards [d.end_eq, gt_mem_nhds ha, lt_mem_nhds (show a - 2 < a by linarith)]
      with s hs h₁ h₂
    rcases le_total a s with he | he
    · exact Or.inl ⟨s, ⟨he, h₁.le⟩, rfl⟩
    exact Or.inr ⟨s - a + 1, ⟨by linarith, by linarith⟩, hs.symm⟩
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    filter_upwards [d.start_eq, lt_mem_nhds ha, gt_mem_nhds (show b < b + 2 by linarith)]
      with s hs h₁ h₂
    rcases le_total s b with he | he
    · exact Or.inl ⟨s, ⟨h₁.le, he⟩, rfl⟩
    exact Or.inr ⟨s - b - 1, ⟨by linarith, by linarith⟩, hs.symm⟩
  filter_upwards [Icc_mem_nhds h h'] with s hs
  exact Or.inl ⟨s, hs, rfl⟩

theorem other (p : Segment h a b) (h₁ : f =ᶠ[𝓝 a] h) (h₂ : f =ᶠ[𝓝 b] h)
    (ho : ∀ t ∈ Ioo a b, h t ∉ g '' Icc (-1) 1) :
    Closes h g a b := by
  have hb : Tendsto (fun t : ℝ => b + (t + 1)) (𝓝 (-1)) (𝓝 b) :=
    (show Continuous (fun t : ℝ => b + (t + 1)) by fun_prop).tendsto' _ _ (by ring)
  have ha : Tendsto (fun t : ℝ => a + (t - 1)) (𝓝 1) (𝓝 a) :=
    (show Continuous (fun t : ℝ => a + (t - 1)) by fun_prop).tendsto' _ _ (by ring)
  exact ⟨p, d.back, (d.start.and (hb.eventually h₂)).mono fun _ h => h.1.trans h.2,
    (d.finish.and (ha.eventually h₁)).mono fun _ h => h.1.trans h.2, ho⟩

theorem apart (ht : t ∈ Icc a b) (hs : s ∈ Ioo (-1 : ℝ) 1) : f t ≠ g s := by
  intro h
  rcases ht.1.eq_or_lt with h₁ | h₁
  · subst t
    exact hs.2.ne (d.back.simple (Ioo_subset_Icc_self hs) (by norm_num) (h.symm.trans d.left))
  rcases ht.2.eq_or_lt with h₂ | h₂
  · subst t
    exact hs.1.ne' (d.back.simple (Ioo_subset_Icc_self hs) (by norm_num) (h.symm.trans d.right))
  exact d.off t ⟨h₁, h₂⟩ ⟨s, Ioo_subset_Icc_self hs, h.symm⟩

end Closes

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Increasing coordinates near a compact interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {j k : ℝ → ℝ}

/-- Positive smooth speed at a parameter value (F l.587–601). -/
def Forward (j : ℝ → ℝ) (t : ℝ) := ContDiffAt ℝ ∞ j t ∧ 0 < deriv j t

theorem Forward.congr (h : Forward j t) (he : k =ᶠ[𝓝 t] j) : Forward k t :=
  ⟨h.1.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact h.2⟩

theorem Forward.mono (hj : ∀ t ∈ Icc a b, Forward j t) : StrictMonoOn j (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (hj _ ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hj _ (interior_subset ht)).2)

theorem Forward.follow (h : Forward j t) (h' : Forward k (j t)) : Forward (k ∘ j) t := by
  refine ⟨h'.1.comp t h.1, ?_⟩
  rw [deriv_comp t (h'.1.differentiableAt (by simp)) (h.1.differentiableAt (by simp))]
  exact mul_pos h'.2 h.2

theorem Forward.blend {w : ℝ → ℝ} (hj : Forward j t) (hk : Forward k t)
    (hw : ContDiffAt ℝ ∞ w t) (hm : w t ∈ Icc (0 : ℝ) 1)
    (hd : 0 ≤ deriv w t) (he : j t ≤ k t) :
    Forward (fun x => j x + w x * (k x - j x)) t := by
  refine ⟨hj.1.add (hw.mul (hk.1.sub hj.1)), ?_⟩
  have hf := (hj.1.differentiableAt (by simp)).hasDerivAt
  have hg := (hk.1.differentiableAt (by simp)).hasDerivAt
  have hh := hf.add ((hw.differentiableAt (by simp)).hasDerivAt.mul (hg.sub hf))
  change 0 < deriv (j + w * (k - j)) t
  rw [hh.deriv, Pi.sub_apply]
  have h₀ := mul_nonneg hd (sub_nonneg.mpr he)
  rcases hm.1.eq_or_lt with e | h
  · rw [← e, zero_mul]
    linarith [hj.2]
  linarith [mul_pos h hk.2, mul_le_of_le_one_left hj.2.le hm.2]

theorem ramp (hab : a < b) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      Monotone w ∧ (∀ x, x ≤ a → w x = 0) ∧ ∀ x, b ≤ x → w x = 1 := by
  have hp := sub_pos.mpr hab
  let w := fun x => Real.smoothTransition ((x - a) / (b - a))
  refine ⟨w, Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x y h => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right h _) hp.le), ?_, ?_⟩
  · exact fun _ hx => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)
  intro x hx
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr
    (by rw [one_mul]; exact sub_le_sub_right hx _))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Interpolating two prescribed endpoint speeds -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {j k : ℝ → ℝ} {r : ℝ}

theorem bridge (ha : a < b) (hj : ∀ᶠ y in 𝓝 a, Forward j y)
    (hk : ∀ᶠ y in 𝓝 b, Forward k y) (he : j a < k b) :
    ∃ l : ℝ → ℝ, (∀ t ∈ Icc a b, Forward l t) ∧ l =ᶠ[𝓝 a] j ∧ l =ᶠ[𝓝 b] k := by
  let r := (k b - j a) / (3 * (b - a))
  have hr : 0 < r := div_pos (sub_pos.mpr he) (mul_pos (by norm_num) (sub_pos.mpr ha))
  let m := fun t => j a + (k b - j a) / 3 + r * (t - a)
  have hm (t : ℝ) : Forward m t := by
    refine ⟨by unfold m; fun_prop, ?_⟩
    have hd := (((hasDerivAt_id' t).sub_const a).const_mul r).const_add (j a + (k b - j a) / 3)
    have e : deriv m t = r * 1 := hd.deriv
    rwa [e, mul_one]
  have h₁ : j a < m a := by unfold m; rw [sub_self, mul_zero]; linarith
  have h₂ : m b < k b := by
    have eq : r * (b - a) = (k b - j a) / 3 := by
      have h := (sub_pos.mpr ha).ne'
      unfold r; field_simp
    unfold m; rw [eq]; linarith
  obtain ⟨u, hu, hf⟩ := Metric.mem_nhds_iff.mp (hj.and
    (hj.self_of_nhds.1.continuousAt.eventually_lt (hm a).1.continuousAt h₁))
  obtain ⟨v, hv, hg⟩ := Metric.mem_nhds_iff.mp (hk.and
    ((hm b).1.continuousAt.eventually_lt hk.self_of_nhds.1.continuousAt h₂))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (lt_min hu (lt_min hv (half_pos (sub_pos.mpr ha))))
  simp only [lt_min_iff] at hδ'
  obtain ⟨hu', hv', hab⟩ := hδ'
  obtain ⟨w, hw, hw₀, hwm, hw₁, hw₂⟩ := ramp (show a + δ / 2 < a + δ by linarith)
  obtain ⟨z, hz, hz₀, hzm, hz₁, hz₂⟩ := ramp (show b - δ < b - δ / 2 by linarith)
  let J := fun x => j x + w x * (m x - j x)
  have hJ (x : ℝ) (hx : a + δ < x) : J =ᶠ[𝓝 x] m := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [J, hw₂ _ (le_of_lt hy), one_mul, add_sub_cancel]
  have hs (x : ℝ) (hx : a ≤ x) : Forward J x := by
    rcases le_or_gt x (a + δ) with h | h
    · obtain ⟨hy, hy'⟩ := hf (show x ∈ ball a u by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]; linarith)
      exact hy.blend (hm x) hw.contDiffAt (hw₀ _) hwm.deriv_nonneg hy'.le
    exact (hm x).congr (hJ x h)
  refine ⟨fun x => J x + z x * (k x - J x), fun x hx => ?_, ?_, ?_⟩
  · rcases lt_or_ge x (b - δ) with h | h
    · apply (hs x hx.1).congr
      filter_upwards [gt_mem_nhds h] with y hy
      rw [hz₁ _ (le_of_lt hy), zero_mul, add_zero]
    obtain ⟨hy, hy'⟩ := hg (show x ∈ ball b v by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith)
    apply (hs x hx.1).blend hy hz.contDiffAt (hz₀ x) hzm.deriv_nonneg
    rw [(hJ _ (by linarith : a + δ < x)).eq_of_nhds]
    exact hy'.le
  · filter_upwards [gt_mem_nhds (show a < a + δ / 2 by linarith)] with y hy
    simp only [J, hw₁ _ (le_of_lt hy), hz₁ y (by linarith), zero_mul, add_zero]
  filter_upwards [lt_mem_nhds (show b - δ / 2 < b by linarith)] with y hy
  simp only [hz₂ _ (le_of_lt hy), one_mul, add_sub_cancel]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Matching arbitrary positive speeds at the two ends -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {f : ℝ → ℂ} {j k : ℝ → ℝ} {s r : ℝ}

theorem Segment.change (p : Segment f a b) (h : r < s)
    (hj : ∀ t ∈ Icc r s, ∀ᶠ y in 𝓝 t, Forward j y) (hl : j r = a) (hr : j s = b) :
    Segment (f ∘ j) r s ∧ (f ∘ j) '' Icc r s = f '' Icc a b := by
  have hq (x : ℝ) (hx : x ∈ Icc r s) := (hj x hx).self_of_nhds
  have hi := Forward.mono hq
  have hc : ContinuousOn j (Icc r s) := fun _ hx =>
    (hq _ hx).1.continuousAt.continuousWithinAt
  have he : j '' Icc r s = Icc a b := by
    rw [← hl, ← hr]
    refine Subset.antisymm ?_ (intermediate_value_Icc h.le hc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hi.monotoneOn (left_mem_Icc.mpr h.le) hx hx.1,
      hi.monotoneOn hx (right_mem_Icc.mpr h.le) hx.2⟩
  have hm : MapsTo j (Icc r s) (Icc a b) := mapsTo_iff_image_subset.mpr he.subset
  refine ⟨⟨h, ?_, ?_, p.simple.comp hi.injOn hm⟩, by rw [image_comp, he]⟩
  · intro t ht
    filter_upwards [hj t ht, (hq t ht).1.continuousAt.eventually (p.smooth _ (hm ht))]
      with y hy hf
    exact hf.comp y hy.1
  intro t ht
  have h₁ := (hq _ ht).1.differentiableAt (by simp)
  have h₂ := (p.at_point (hm ht)).differentiableAt (by simp)
  rw [(h₂.hasDerivAt.scomp _ h₁.hasDerivAt).deriv]
  exact smul_ne_zero (hq _ ht).2.ne' (p.regular _ (hm ht))

theorem bridge_near (ha : a < b) (hj : ∀ᶠ y in 𝓝 a, Forward j y)
    (hk : ∀ᶠ y in 𝓝 b, Forward k y) (he : j a < k b) :
    ∃ l : ℝ → ℝ, (∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 t, Forward l y) ∧
      l =ᶠ[𝓝 a] j ∧ l =ᶠ[𝓝 b] k := by
  obtain ⟨l, hl, h₁, h₂⟩ := bridge ha hj hk he
  refine ⟨l, fun t ht => ?_, h₁, h₂⟩
  rcases ht.1.eq_or_lt with rfl | h
  · filter_upwards [hj, h₁.eventuallyEq_nhds] with _ h' e
    exact h'.congr e
  rcases ht.2.eq_or_lt with rfl | h'
  · filter_upwards [hk, h₂.eventuallyEq_nhds] with _ h' e
    exact h'.congr e
  filter_upwards [Icc_mem_nhds h h'] with x hx
  exact hl x hx

theorem match_ends (p : Segment g r s)
    (hj : ∀ᶠ y in 𝓝 (-1 : ℝ), Forward j y) (hk : ∀ᶠ y in 𝓝 (1 : ℝ), Forward k y)
    (hl : j (-1) = r) (hr : k 1 = s) :
    ∃ h : ℝ → ℂ, Segment h (-1) 1 ∧ h '' Icc (-1) 1 = g '' Icc r s ∧
      h =ᶠ[𝓝 (-1)] g ∘ j ∧ h =ᶠ[𝓝 1] g ∘ k := by
  have h₀ : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨l, h, h₁, h₂⟩ := bridge_near h₀ hj hk (by rw [hl, hr]; exact p.lt)
  obtain ⟨h₃, h₄⟩ := p.change h₀ h (h₁.eq_of_nhds.trans hl) (h₂.eq_of_nhds.trans hr)
  exact ⟨_, h₃, h₄, h₁.fun_comp g, h₂.fun_comp g⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Filling the curve after matching the two pairs of germs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {f : ℝ → ℂ} {s : ℝ}

namespace Closes

variable (d : Closes f g a b)

include d

theorem filling : Nonempty (Filling (boundary f g a b)) := by
  let F (t : ℝ) := if t ≤ b then f t else g (t - b - 1)
  have h₁ (t : ℝ) (ht : t ≤ b) : F =ᶠ[𝓝 t] f := by
    rcases ht.eq_or_lt with rfl | h
    · filter_upwards [d.start_eq] with y hy
      simp only [F, ← hy, ite_self]
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  have h₂ (t : ℝ) (ht : b ≤ t) : F =ᶠ[𝓝 t] fun x => g (x - b - 1) := by
    rcases ht.eq_or_lt with rfl | h
    · filter_upwards [d.start_eq] with y hy
      simp only [F, hy, ite_self]
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right (not_le_of_gt hy)
  have hab := d.active.lt
  have h₃ (t : ℝ) (h : t ∈ Icc b (b + 2)) : t - b - 1 ∈ Icc (-1) 1 :=
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have he : F '' Icc a (b + 2) = boundary f g a b := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t b with h | h
      · exact Or.inl ⟨_, ⟨ht.1, h⟩, (h₁ t h).eq_of_nhds.symm⟩
      exact Or.inr ⟨_, h₃ t ⟨h, ht.2⟩, (h₂ t h).eq_of_nhds.symm⟩
    rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, (h₁ t ht.2).eq_of_nhds⟩
    refine ⟨b + (t + 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [(h₂ _ (by linarith [ht.1] : b ≤ b + (t + 1))).eq_of_nhds]
    congr 1
    ring
  rw [← he]
  apply periodic_filling (by linarith)
  · intro t ht
    rcases le_total t b with h | h
    · have hi : t ∈ Icc a b := ⟨ht.1, h⟩
      exact ⟨(d.active.at_point hi).congr_of_eventuallyEq (h₁ _ h),
        (h₁ _ h).deriv_eq.trans_ne (d.active.regular t hi)⟩
    have hi := h₃ t ⟨h, ht.2⟩
    have hg := d.back.at_point hi
    have hd : HasDerivAt (fun x => x - b - 1) 1 t := ((hasDerivAt_id' t).sub_const b).sub_const 1
    refine ⟨(hg.comp (f := fun x => x - b - 1) t (by fun_prop)).congr_of_eventuallyEq
      (h₂ _ h), ?_⟩
    have e := ((hg.differentiableAt (by simp)).hasDerivAt.scomp t hd).deriv
    rw [one_smul] at e
    exact ((h₂ t h).deriv_eq.trans e).trans_ne (d.back.regular _ hi)
  · intro t ht u hu e
    rcases le_or_gt t b with h | h <;> rcases le_or_gt u b with h' | h'
    · rw [(h₁ t h).eq_of_nhds, (h₁ u h').eq_of_nhds] at e
      exact d.active.simple ⟨ht.1, h⟩ ⟨hu.1, h'⟩ e
    · rw [(h₁ t h).eq_of_nhds, (h₂ u h'.le).eq_of_nhds] at e
      exact False.elim (d.apart ⟨ht.1, h⟩ (s := u-b-1)
        ⟨by linarith, by linarith [hu.2]⟩ e)
    · rw [(h₂ t h.le).eq_of_nhds, (h₁ u h').eq_of_nhds] at e
      exact False.elim (d.apart ⟨hu.1, h'⟩ (s := t-b-1)
        ⟨by linarith, by linarith [ht.2]⟩ e.symm)
    rw [(h₂ t h.le).eq_of_nhds, (h₂ u h'.le).eq_of_nhds] at e
    linarith [d.back.simple (h₃ t ⟨h.le, ht.2.le⟩) (h₃ u ⟨h'.le, hu.2.le⟩) e]
  filter_upwards [d.end_eq, gt_mem_nhds hab, lt_mem_nhds (show a - 2 < a by linarith)]
    with t hy h ht
  rw [(h₁ t h.le).eq_of_nhds, (h₂ (t + (b + 2 - a)) (by linarith)).eq_of_nhds, hy]
  congr 1
  ring

end Closes

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Sliding the first arc while avoiding the second one -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {f : ℝ → ℂ}

namespace Closes

variable (d : Closes f g a b)

include d

theorem slide (q : Segment h a b) (h₁ : f =ᶠ[𝓝 a] h) (h₂ : f =ᶠ[𝓝 b] h)
    (ho : ∀ y ∈ Ioo a b, h y ∉ g '' Icc (-1) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hx : ∃ᶠ w in 𝓝 (g t),
      w ∉ filledHull (boundary f g a b) ∧ w ∉ filledHull (boundary h g a b)) :
    ∃ F, Slide f h a b ((filledHull (boundary f g a b) ∪
      filledHull (boundary h g a b)) \ g '' Icc (-1) 1) F := by
  have d' := d.other q h₁ h₂ ho
  refine PlaneCurves.slide d.filling d'.filling d.front d'.front ?_ ht hx
  rintro t (rfl | ht)
  · exact h₁
  rw [show t = b from ht]
  exact h₂

end Closes

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
