module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Depth

/-! # Inserting the model in a crossing neighborhood (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Fitting all parameters of the local replacement -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {e x y : ℝ} {χ P : ℝ → ℝ} {φ : ℝ → ℝ} {ρ : ℝ}

/-- Data for inserting a fixed model over a small interval of levels.
The cut is taken strictly less than twice the positive crossing depth
(F l.587–601). -/
structure Fit (f : ℝ → ℂ) (e R : ℝ) (U : Set ℂ) where
  /-- Positive continuation used for the model arms. -/
  P : ℝ → ℝ
  /-- Cutoff for the moving term. -/
  χ : ℝ → ℝ
  /-- Scale in the crossing chart. -/
  scale : ℝ
  /-- Depth in the prototype. -/
  depth : ℝ → ℝ
  root : RootScale P
  modelCutoff : ModelCutoff χ
  small : e ≤ 1
  narrow : 3 * scale < e
  chart : Crossed f e R
  coord : Depth depth e scale
  fits : Placement f e R scale (extent P χ) U

theorem Crossed.fit (q : Crossed f e R) (he : e ≤ 1) (hu : U ∈ 𝓝 (f e)) :
    Nonempty (Fit f e R U) := by
  obtain ⟨P, hp⟩ := root_scale
  obtain ⟨χ, hχ⟩ := modelCutoff
  have h := q.placement (extent_compact hp hχ) hu
  have ht := (show Continuous (fun r : ℝ => 3 * r) by fun_prop).tendsto' 0 0 (mul_zero _)
  obtain ⟨ρ, hr, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (h.and ((ht.eventually (gt_mem_nhds q.pos)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨φ, hφ⟩ := depth q.pos hr
  exact ⟨⟨P, χ, ρ, φ, hp, hχ, he, h₂, q, hφ, h₁⟩⟩

namespace Fit

variable (D : Fit f e R U)

/-- Depth where the model meets the old curve (F l.587–601). -/
def cut := e + 3 * D.scale

/-- The plane chart on the prototype (F l.587–601). -/
def transform := place f e D.scale ∘ straighten D.P

/-- The rescaled prototype inside the two cuts (F l.587–601). -/
def inner (t y : ℝ) :=
  D.transform (prototype D.χ (clock D.depth t) (D.depth y))

theorem wider : e < D.cut := lt_add_of_pos_right _ (mul_pos (by norm_num) D.coord.scale)

theorem narrower : D.cut < 2 * e := by unfold cut; linarith [D.narrow]

theorem regular (ht : t ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-2 : ℝ) 2) :
    Change D.transform (prototype D.χ t x) :=
  (D.root.change _).follow (D.fits.change _ (mem_extent ht hx))

theorem level (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) :
    Level (D.inner t) t D.cut := by
  have hh := D.coord.clock_mem D.small ht
  apply D.coord.level (f := D.transform ∘ prototype D.χ (clock D.depth t))
  apply (D.modelCutoff.level hh.2 2).post
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact D.root.inverse.injective (D.fits.inj (mem_extent hh hx) (mem_extent hh hy) h)
  exact fun _ hx => D.regular hh hx

theorem inside (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) :
    MapsTo (D.inner t) (Icc (-D.cut) D.cut) U :=
  fun _ hy => D.fits.small (mem_extent (D.coord.clock_mem D.small ht) (D.coord.closed hy))

theorem off (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) (hx : x ∈ Ioo (-D.cut) D.cut)
    (hy : y ∈ Icc (-R) R) (hn : y ∉ Ioo (-D.cut) D.cut) : D.inner t x ≠ f y :=
  D.fits.off D.root D.coord.scale (D.coord.clock_mem D.small ht) (D.coord.inside hx) hy hn

theorem smooth (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) (hx : x ∈ Icc (-D.cut) D.cut) :
    ContDiffAt ℝ ∞ (uncurry D.inner) (t, x) := by
  have hd := (D.coord.time_smooth.comp (contDiff_fst (E := ℝ) (F := ℝ))).prodMk
    (D.coord.smooth.comp contDiff_snd)
  exact (D.regular (D.coord.clock_mem D.small ht) (D.coord.closed hx)).smooth.comp (t, x)
    (D.modelCutoff.smooth_model.comp hd).contDiffAt

theorem standard : Standard D.inner := by
  have hr := D.regular (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
    (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)
  have he : prototype D.χ 0 0 = 0 := D.modelCutoff.zero.1
  rw [he] at hr
  refine ⟨D.χ, D.transform, D.modelCutoff, hr, ?_⟩
  filter_upwards [continuousAt_fst.eventually D.coord.near,
    continuousAt_snd.eventually D.coord.central] with z ht hx
  simp only [inner, ht, hx, id_eq]

end Fit

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The stationary germs at the cuts and at the positive crossing -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {U : Set ℂ} {f : ℝ → ℂ} {R : ℝ} {e x y : ℝ} {χ P : ℝ → ℝ}

namespace Fit

variable (D : Fit f e R U)

theorem right (hx : e ≤ x) :
    ∀ᶠ y in 𝓝 x, ∀ t, t = e ^ 2 ∨ D.χ (D.depth y) = 0 → D.inner t y = f y := by
  filter_upwards [D.coord.quadratic hx] with y hy t he
  have h : radius D.χ (clock D.depth t) (D.depth y) = D.depth y ^ 2 - 1 := by
    rcases he with rfl | h
    · simp [radius, D.coord.time_edge]
    simp [radius, h]
  have eq := D.root.right_arm h hy.1 hy.2.1
  have hr : D.scale • upright (1 - D.depth y ^ 2) = upright (e - y) := by
    apply Complex.ext
    · rw [Complex.smul_re, smul_eq_mul]
      exact mul_zero _
    rw [Complex.smul_im, smul_eq_mul]
    change D.scale * (1 - D.depth y ^ 2) = e - y
    linarith [hy.2.2]
  change place f e D.scale (arms D.P D.χ _ _) = _
  rw [eq, place, hr, frame_up D.chart.meet, sub_sub_cancel]

theorem left (hx : x ≤ -e) :
    ∀ᶠ y in 𝓝 x, ∀ t, t = e ^ 2 ∨ D.χ (D.depth y) = 0 → D.inner t y = f y := by
  filter_upwards [continuous_neg.continuousAt.eventually
    (D.coord.quadratic (le_neg.mp hx))] with y hy t he
  rw [D.coord.odd, neg_sq] at hy
  have h : radius D.χ (clock D.depth t) (D.depth y) = D.depth y ^ 2 - 1 := by
    rcases he with rfl | h
    · simp [radius, D.coord.time_edge]
    simp [radius, h]
  have eq := D.root.left_arm h hy.1 (neg_pos.mp hy.2.1)
  have hr : D.scale • ((1 - D.depth y ^ 2 : ℝ) : ℂ) = ((y + e : ℝ) : ℂ) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by linarith [hy.2.2])
  change place f e D.scale (arms D.P D.χ _ _) = _
  rw [eq, place, hr, frame_real]
  congr 1
  ring

theorem holds (hx : x ∉ Ioo (-e) e) :
    ∀ᶠ y in 𝓝 x, ∀ t, t = e ^ 2 ∨ D.χ (D.depth y) = 0 → D.inner t y = f y := by
  rcases le_or_gt x (-e) with h | h
  · exact D.left h
  exact D.right (le_of_not_gt fun e => hx ⟨h, e⟩)

theorem fixed (hx : x ∉ Ioo (-e) e) : D.inner (e ^ 2) =ᶠ[𝓝 x] f :=
  (D.holds hx).mono fun _ h => h _ (Or.inl rfl)

theorem stopped (hx : x ∉ Ioo (-D.cut) D.cut) :
    ∀ᶠ y in 𝓝 x, ∀ t, D.inner t y = f y := by
  have h : 3 < D.depth x ^ 2 := by
    rcases le_or_gt x (-D.cut) with h | h
    · have he := D.coord.strict.monotone h
      unfold cut at he
      rw [D.coord.odd, D.coord.end_eq] at he
      nlinarith
    have he := D.coord.strict.monotone (le_of_not_gt fun e => hx ⟨h, e⟩ : D.cut ≤ x)
    unfold cut at he
    rw [D.coord.end_eq] at he
    nlinarith
  have hn : x ∉ Ioo (-e) e :=
    fun he => hx (Ioo_subset_Ioo (neg_le_neg D.wider.le) D.wider.le he)
  filter_upwards [D.holds hn, (D.coord.smooth.continuous.pow 2).continuousAt.eventually
    (lt_mem_nhds h)] with y hy hh t
  exact hy t (Or.inr (D.modelCutoff.end_eq _ (le_of_lt hh)))

end Fit

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## All curves after insertion, including both outer strands -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}

theorem paired_bound (hp : paired t x y) (hn : x ≠ y) (he : 0 ≤ e) (ht : t ≤ e ^ 2) :
    x ∈ Icc (-e) e := by
  have h := (hp.resolve_left hn).1
  exact abs_le.mp (le_of_sq_le_sq (by rw [sq_abs, h]; exact ht) he)

namespace Fit

variable (D : Fit f e R U)

/-- The new family on the whole interval of depths (F l.587–601). -/
def full := insertSlide f (-D.cut) D.cut D.inner

theorem full_outer (hx : x ∉ Ioo (-D.cut) D.cut) :
    ∀ᶠ y in 𝓝 x, ∀ t, D.full t y = f y := by
  filter_upwards [D.stopped hx] with y hy t
  simp [full, insertSlide, hy]

theorem full_inner (hx : x ∈ Ioo (-D.cut) D.cut) :
    ∀ᶠ y in 𝓝 x, ∀ t, D.full t y = D.inner t y := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy t
  exact ite_eq_left hy

theorem full_smooth (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) (hx : x ∈ Icc (-R) R) :
    ContDiffAt ℝ ∞ (uncurry D.full) (t, x) := by
  by_cases h : x ∈ Ioo (-D.cut) D.cut
  · apply (D.smooth ht (Ioo_subset_Icc_self h)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (D.full_inner h)] with z hz
    exact hz z.1
  apply ((D.chart.smooth _ hx).comp (f := Prod.snd) (t, x)
    contDiffAt_snd).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (D.full_outer h)] with z hz
  exact hz z.1

theorem full_standard : Standard D.full := by
  have h := D.chart.pos.trans D.wider
  apply D.standard.congr
  filter_upwards [continuousAt_snd.eventually (D.full_inner
    (show 0 ∈ Ioo (-D.cut) D.cut from ⟨neg_lt_zero.mpr h, h⟩))] with z hz
  exact hz z.1

theorem full_fixed (hx : x ∉ Ioo (-e) e) : D.full (e ^ 2) =ᶠ[𝓝 x] f := by
  filter_upwards [D.fixed hx] with y hy
  simp [full, insertSlide, hy]

theorem within (hx : x ∈ Icc (-e) e) : x ∈ Ioo (-D.cut) D.cut :=
  ⟨(neg_lt_neg D.wider).trans_le hx.1, hx.2.trans_lt D.wider⟩

theorem full_inside (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) :
    MapsTo (D.full t) (Ioo (-D.cut) D.cut) U := by
  intro x hx
  rw [(D.full_inner hx).self_of_nhds t]
  exact D.inside ht (Ioo_subset_Icc_self hx)

theorem full_outer_unique (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2))
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hn : x ∉ Ioo (-D.cut) D.cut)
    (he : D.full t x = D.full t y) : x = y := by
  rw [(D.full_outer hn).self_of_nhds t] at he
  by_cases h : y ∈ Ioo (-D.cut) D.cut
  · rw [(D.full_inner h).self_of_nhds t] at he
    exact (D.off ht h hx hn he.symm).elim
  rw [(D.full_outer h).self_of_nhds t] at he
  rcases D.chart.only x hx y hy he with e | e | e
  · exact e
  · exact (hn (D.within (e.symm ▸ left_mem_Icc.mpr (neg_le_self D.chart.pos.le)))).elim
  exact (hn (D.within (e.symm ▸ right_mem_Icc.mpr (neg_le_self D.chart.pos.le)))).elim

theorem full_pair (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2))
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    D.full t x = D.full t y ↔ paired t x y := by
  by_cases h : x = y
  · simp [h, paired]
  by_cases h₁ : x ∈ Ioo (-D.cut) D.cut
  · by_cases h₂ : y ∈ Ioo (-D.cut) D.cut
    · rw [(D.full_inner h₁).self_of_nhds t, (D.full_inner h₂).self_of_nhds t]
      exact (D.level ht).same _ (Ioo_subset_Icc_self h₁) _ (Ioo_subset_Icc_self h₂)
    exact iff_of_false (fun e => (Ne.symm h) (D.full_outer_unique ht hy hx h₂ e.symm))
      (fun e => h₂ (D.within (paired_bound (paired_symm e) (Ne.symm h) D.chart.pos.le ht.2)))
  exact iff_of_false (fun e => h (D.full_outer_unique ht hx hy h₁ e))
    (fun e => h₁ (D.within (paired_bound e h D.chart.pos.le ht.2)))

end Fit

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A strong family ending at the prescribed loop up to a regular isotopy -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t : ℝ} {h : ℝ → ℂ} {p : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}

namespace Fit

variable (D : Fit f e R U)

theorem germ (hx : x ∈ Ioo (-D.cut) D.cut) (t : ℝ) : D.full t =ᶠ[𝓝 x] D.inner t :=
  (D.full_inner hx).mono fun _ h => h t

theorem full_level (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) : Level (D.full t) t R := by
  have h := D.level ht
  refine ⟨?_, ?_, fun _ hx _ hy => D.full_pair ht hx hy, ?_⟩
  · intro x hx
    exact (D.full_smooth ht hx).comp (f := fun y => (t, y)) x (by fun_prop)
  · intro x hx
    by_cases h₁ : x ∈ Ioo (-D.cut) D.cut
    · rw [(D.germ h₁ t).deriv_eq]
      exact h.branch _ (Ioo_subset_Icc_self h₁)
    have he : D.full t =ᶠ[𝓝 x] f := (D.full_outer h₁).mono fun _ h => h t
    rw [he.deriv_eq]
    exact iff_of_false (D.chart.regular _ hx) (fun e => h₁
      (e.2.symm ▸ D.within ⟨neg_nonpos.mpr D.chart.pos.le, D.chart.pos.le⟩))
  intro x hx y hy hn he
  have hp := (D.full_pair ht hx hy).mp he
  have h₁ := D.within (paired_bound hp hn D.chart.pos.le ht.2)
  have h₂ := D.within (paired_bound (paired_symm hp) hn.symm D.chart.pos.le ht.2)
  have h₃ := D.germ h₁ t
  have h₄ := D.germ h₂ t
  rw [h₃.eq_of_nhds, h₄.eq_of_nhds] at he
  exact (h.cross _ (Ioo_subset_Icc_self h₁) _ (Ioo_subset_Icc_self h₂) hn he).congr h₃ h₄

theorem shift (hu : U ⊆ ball p ε) (hi : MapsTo f (Icc (-e) e) (ball p ε))
    (hl : f (-R) ∉ ball p ε) (hr : f R ∉ ball p ε) :
    ∃ F, Shift (D.full (e ^ 2)) f (-e) e R p ε F := by
  have he := D.chart.pos
  have h := D.chart.lt
  have ht := right_mem_Icc.mpr (neg_le_self (sq_nonneg e))
  have h₁ : -R ∉ Ioo (-e) e := fun h' => (neg_lt_neg h).not_ge h'.1.le
  have h₂ : R ∉ Ioo (-e) e := fun h' => h.not_ge h'.2.le
  exact ((D.full_level ht).crossed ⟨he, h⟩).shift D.chart (fun _ _ => D.full_fixed)
    (fun _ hy => hu (D.full_inside ht (D.within hy))) hi
    (by rwa [(D.full_fixed h₁).eq_of_nhds]) (by rwa [(D.full_fixed h₂).eq_of_nhds])

end Fit

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
