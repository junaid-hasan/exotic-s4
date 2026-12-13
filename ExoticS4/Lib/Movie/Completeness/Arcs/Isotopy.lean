module

public import ExoticS4.Lib.Movie.Completeness.Arcs.Parameters

/-! # Relative isotopy of crosscuts (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A moving regular arc inside one filling -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {s r : ℝ}

open Complex
open scoped ComplexConjugate

variable {e : ℂ ≃ₜ ℂ} {β : ℝ → ℝ} {D : Filling C} {f : ℝ → ℂ} {j : ℝ → ℝ}

/-- The moving arc in disk coordinates (F l.587–601). -/
def moving (D : Filling C) (β : ℝ → ℝ) (s : ℝ) (j : ℝ → ℝ) (t : ℝ) :=
  D.map (squeeze β s (toDisk I (j t)))

theorem advance (D : Filling C) (hw : Weight β)
    (hs : s ∈ Ico (0 : ℝ) 1) (z : ℂ) (hz : z ∈ Disk) :
    Change (D.map ∘ squeeze β s) z :=
  Change.follow (u := squeeze β s) ⟨Eventually.of_forall fun _ => (hw.slice s).contDiffAt,
    (hw.regular hs).2 _⟩ (D.change (hw.maps (Ico_subset_Icc_self hs) hz))

theorem moving_inj (D : Filling C) (hw : Weight β)
    (hs : s ∈ Ico (0 : ℝ) 1) (hj : InjOn j (Icc a b)) :
    InjOn (moving D β s j) (Icc a b) := by
  have hm (t : ℝ) := hw.maps (Ico_subset_Icc_self hs) (toDisk_real_disk (j t))
  exact fun _ hx _ hy e => hj hx hy (toDisk_real_inj ((hw.regular hs).1
    (D.onto.injOn (hm _) (hm _) e)))

theorem moving_deriv (D : Filling C) (hw : Weight β)
    (hs : s ∈ Ico (0 : ℝ) 1) (hj : DifferentiableAt ℝ j t) (hd : deriv j t ≠ 0) :
    deriv (moving D β s j) t ≠ 0 := by
  have H := (toDisk_real_change (j t)).follow (advance D hw hs _ (toDisk_real_disk (j t)))
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivAt t hj.hasDerivAt
  have e := ((H.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h).deriv
  change deriv (moving D β s j) t = _ at e
  rw [e]
  exact fun he => hd (Complex.ofReal_eq_zero.mp (H.rank (he.trans (map_zero _).symm)))

theorem moving_mem (D : Filling C) (hw : Weight β) (hs : s ∈ Icc (0 : ℝ) 1)
    (j : ℝ → ℝ) (t : ℝ) : moving D β s j t ∈ filledHull C :=
  D.onto.mapsTo (hw.maps hs (toDisk_real_disk _))

theorem smooth_moving (D : Filling C) (hw : Weight β) {r : ℝ → ℝ} {l : ℝ → ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hl : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => l p.1 p.2) (s, t)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => moving D β (r p.1) (l p.1) p.2) (s, t) := by
  have hc := ofRealCLM.contDiff.contDiffAt.comp (s, t) hl
  have hi : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => toDisk I (l p.1 p.2)) (s, t) :=
    (toDisk_real_change (l s t)).smooth.comp (f := fun p : ℝ × ℝ => (l p.1 p.2 : ℂ)) (s, t) hc
  exact D.smooth.contDiffAt.comp _ (hw.smooth_squeeze.contDiffAt.comp _
    ((hr.comp contDiff_fst).contDiffAt.prodMk hi))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Interpolating the two increasing parameters -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {y : ℂ} {e : ℂ ≃ₜ ℂ} {A : Set ℂ} {f : ℝ → ℂ} {j k : ℝ → ℝ}

/-- A smooth change between two arc parameters (F l.587–601). -/
def blend (j k : ℝ → ℝ) (s y : ℝ) :=
  j y + Real.smoothTransition s * (k y - j y)

theorem blend_smooth (hj : ContDiffAt ℝ ∞ j t) (hk : ContDiffAt ℝ ∞ k t) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => blend j k p.1 p.2) (s, t) := by
  have hj' := hj.comp (f := Prod.snd) (s, t) contDiffAt_snd
  have hk' := hk.comp (f := Prod.snd) (s, t) contDiffAt_snd
  exact hj'.add ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul
    (hk'.sub hj'))

theorem blend_velocity (hj : ContDiffAt ℝ ∞ j t) (hk : ContDiffAt ℝ ∞ k t)
    (hj' : 0 < deriv j t) (hk' : 0 < deriv k t) (s : ℝ) :
    DifferentiableAt ℝ (blend j k s) t ∧ 0 < deriv (blend j k s) t := by
  have h₁ := (hj.differentiableAt (by simp)).hasDerivAt
  have h₂ := (hk.differentiableAt (by simp)).hasDerivAt
  have hd := h₁.add ((h₂.sub h₁).const_mul (Real.smoothTransition s))
  refine ⟨hd.differentiableAt, ?_⟩
  have he := hd.deriv
  change deriv (blend j k s) t = _ at he
  rw [he]
  rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | h
  · rwa [← e, zero_mul, add_zero]
  linarith [mul_pos h hk', mul_le_of_le_one_left hj'.le (Real.smoothTransition.le_one s)]

theorem blend_strict (hj : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ j t)
    (hk : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ k t)
    (hj' : ∀ t ∈ Icc a b, 0 < deriv j t) (hk' : ∀ t ∈ Icc a b, 0 < deriv k t)
    (s : ℝ) : StrictMonoOn (blend j k s) (Icc a b) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) :=
    blend_velocity (hj _ ht) (hk _ ht) (hj' _ ht) (hk' _ ht) s
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ ht => (h _ ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (interior_subset ht)).2)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Joining the two motions within the common collar -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {s r : ℝ}

open Complex
open scoped ComplexConjugate

variable {x : ℂ} {β : ℝ → ℝ} {A : Set ℂ} {D : Filling C} {E : Filling A} {j k : ℝ → ℝ}

/-- Time in one disk, capped at the chosen squeeze level (F l.587–601). -/
def stage (r s : ℝ) := r * Real.smoothTransition (2 * s)

theorem stage_mem (hr : r ∈ Ioo (0 : ℝ) 1) (s : ℝ) : stage r s ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.1.le (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right hr.1.le (Real.smoothTransition.le_one _)).trans_lt hr.2⟩

theorem stage_smooth (r : ℝ) : ContDiff ℝ ∞ (stage r) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

/-- Move the first arc into the collar and then out along the other
disk. The subtracted term is the shared intermediate arc (F l.587–601). -/
def sweep (D : Filling C) (E : Filling A) (β : ℝ → ℝ) (r : ℝ)
    (j k : ℝ → ℝ) (s : ℝ) :=
  moving D β (stage r s) (blend j k s) +
    (moving E β (stage r (1 - s)) (blend j k s) - moving E β r (blend j k s))

theorem first_sweep (D : Filling C) (E : Filling A) (β : ℝ → ℝ) (r : ℝ)
    (j k : ℝ → ℝ) (hs : 2 * s ≤ 1) :
    sweep D E β r j k s = moving D β (stage r s) (blend j k s) := by
  have h : stage r (1 - s) = r :=
    by rw [stage, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  rw [sweep, h, sub_self, add_zero]

theorem last_sweep (he : ∀ z ∈ Disk, D.map (squeeze β r z) = E.map (squeeze β r z))
    (j k : ℝ → ℝ) (hs : 1 ≤ 2 * s) :
    sweep D E β r j k s = moving E β (stage r (1 - s)) (blend j k s) := by
  have h : stage r s = r := by rw [stage, Real.smoothTransition.one_of_one_le hs, mul_one]
  have hh : moving D β r (blend j k s) = moving E β r (blend j k s) :=
    funext fun t => he _ (toDisk_real_disk _)
  rw [sweep, h, hh, add_sub_cancel]

theorem smooth_sweep (D : Filling C) (E : Filling A) (hw : Weight β)
    (hj : ContDiffAt ℝ ∞ j t) (hk : ContDiffAt ℝ ∞ k t) (r s : ℝ) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => sweep D E β r j k x.1 x.2) (s, t) := by
  have hl := blend_smooth hj hk s
  exact (smooth_moving D hw (l := blend j k) (stage_smooth r) hl).add
    ((smooth_moving E hw (l := blend j k)
      (r := fun s => stage r (1 - s)) ((stage_smooth r).comp (by fun_prop)) hl).sub
      (smooth_moving E hw (l := blend j k) (r := fun _ => r) contDiff_const hl))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Holding the endpoints fixed throughout the sweep -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {z p : ℂ} {C U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {w : ℂ → ℂ} {s r : ℝ}

open Complex
open scoped ComplexConjugate

variable {q y : ℂ} {β : ℝ → ℝ}
variable {A : Set ℂ} {D : Filling C} {E : Filling A} {f : ℝ → ℂ} {j k : ℝ → ℝ}

theorem first_constant (p : Parameter f a b D j) (E : Filling A) (β : ℝ → ℝ)
    (r : ℝ) (k : ℝ → ℝ) (ht : t ∈ Icc a b) :
    ∀ᶠ y in 𝓝 t, ∀ s ≤ 0, sweep D E β r j k s y = f y := by
  filter_upwards [p.recover t ht] with y hy s hs
  rw [first_sweep _ _ _ _ _ _ (by linarith)]
  simpa only [moving, stage, blend, Real.smoothTransition.zero_of_nonpos hs,
    Real.smoothTransition.zero_of_nonpos (show 2 * s ≤ 0 by linarith),
    zero_mul, mul_zero, zero_smul, add_zero, squeeze] using! hy

theorem last_constant (q : Parameter h a b E k)
    (he : ∀ z ∈ Disk, D.map (squeeze β r z) = E.map (squeeze β r z))
    (j : ℝ → ℝ) (ht : t ∈ Icc a b) :
    ∀ᶠ y in 𝓝 t, ∀ s ≥ 1, sweep D E β r j k s y = h y := by
  filter_upwards [q.recover t ht] with y hy s hs
  rw [last_sweep he _ _ (by linarith)]
  simpa only [moving, stage, blend, Real.smoothTransition.one_of_one_le hs,
    Real.smoothTransition.zero_of_nonpos (show 2 * (1 - s) ≤ 0 by linarith),
    one_mul, mul_zero, zero_mul, zero_smul, add_zero, squeeze, add_sub_cancel] using! hy

theorem sweep_fixed (p : Parameter f a b D j) (q : Parameter h a b E k)
    (w : Together D E g) (hw : Weight β) (r : ℝ) (ht : t ∈ Icc a b)
    (ht' : t ∈ ({a, b} : Set ℝ)) (he : f =ᶠ[𝓝 t] h) :
    ∀ᶠ y in 𝓝 t, ∀ s, sweep D E β r j k s y = f y := by
  filter_upwards [p.recover t ht, p.agree q w ht ht' he, p.fixed hw ht ht'] with y hy hy' hh s
  simp only [sweep, Pi.add_apply, Pi.sub_apply, moving, blend, ← hy', sub_self, mul_zero,
    add_zero, hh, hy]

/-- A smooth family of simple regular arcs in a prescribed region.
It is constant at the ends of the parameter interval and on the two
outer time intervals (F l.587–601). -/
structure Slide (f h : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) (F : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ s, ∀ t ∈ Icc a b,
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) (s, t)
  simple : ∀ s, InjOn (F s) (Icc a b)
  regular : ∀ s, ∀ t ∈ Icc a b, deriv (F s) t ≠ 0
  inside : ∀ s, MapsTo (F s) (Ioo a b) U
  start : ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 t, ∀ s ≤ 0, F s y = f y
  finish : ∀ t ∈ Icc a b, ∀ᶠ y in 𝓝 t, ∀ s ≥ 1, F s y = h y
  outer : ∀ t ∈ ({a, b} : Set ℝ), ∀ᶠ y in 𝓝 t, ∀ s, F s y = f y

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Keeping the moving interior off the fixed arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {w : ℂ → ℂ} {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {q x : ℂ} {β : ℝ → ℝ}
variable {A : Set ℂ} {D : Filling C} {E : Filling A} {f : ℝ → ℂ} {j k : ℝ → ℝ}

theorem lower_strict (ht : t ∈ Ioo (-1 : ℝ) 1) : toDisk I t ∉ top := by
  intro h
  have hh := h.2
  rw [toDisk_height] at hh
  exact (div_neg_of_neg_of_pos (by nlinarith [ht.1, ht.2] : t ^ 2 - 1 < 0)
    (show 0 < t ^ 2 + 1 by positivity)).not_ge hh

theorem Together.off (w : Together D E g) (hw : Weight β) (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : j t ∈ Ioo (-1 : ℝ) 1) : moving D β s j t ∉ g '' Icc (-1) 1 := by
  rw [← w.left]
  rintro ⟨x, hx, he⟩
  have h₁ := D.onto.injOn (sphere_subset_closedBall hx.1)
    (hw.maps (Ico_subset_Icc_self hs) (toDisk_real_disk (j t))) he
  have h₂ := (hw.regular hs).1 ((squeeze_top hx _ _).trans h₁)
  exact lower_strict ht (h₂ ▸ hx)

theorem blend_mem (p : Parameter f a b D j) (q : Parameter h a b E k)
    (hs : StrictMonoOn (blend j k s) (Icc a b)) (ht : t ∈ Ioo a b) :
    blend j k s t ∈ Ioo (-1 : ℝ) 1 := by
  have ha := hs (left_mem_Icc.mpr (ht.1.trans ht.2).le) (Ioo_subset_Icc_self ht) ht.1
  have hb := hs (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (ht.1.trans ht.2).le) ht.2
  have h₁ : blend j k s a = -1 := by simp [blend, p.start, q.start]
  have h₂ : blend j k s b = 1 := by simp [blend, p.finish, q.finish]
  exact ⟨h₁.symm.trans_lt ha, hb.trans_eq h₂⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Relative isotopy of the two moving arcs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {w : ℂ → ℂ} {s r : ℝ}

open Complex
open scoped ComplexConjugate

variable {q : ℂ} {β : ℝ → ℝ} {A : Set ℂ} {D : Filling C} {E : Filling A} {f : ℝ → ℂ} {j k : ℝ → ℝ}

theorem Together.slide (w : Together D E g) (p : Front f g a b C) (q : Front h g a b A)
    (ho : ∀ t ∈ ({a, b} : Set ℝ), f =ᶠ[𝓝 t] h) :
    ∃ F, Slide f h a b ((filledHull C ∪ filledHull A) \ g '' Icc (-1) 1) F := by
  obtain ⟨j, hj⟩ := p.parameter w
  obtain ⟨k, hk⟩ := q.parameter w.swap
  obtain ⟨β, hw, r, hr, he⟩ := w.collar
  have hm (s : ℝ) := blend_strict hj.smooth hk.smooth (hj.pos p) (hk.pos q) s
  have hi (s : ℝ) := (hm s).injOn
  have hd (s t : ℝ) (ht : t ∈ Icc a b) :=
    blend_velocity (hj.smooth _ ht) (hk.smooth _ ht) (hj.pos p _ ht) (hk.pos q _ ht) s
  refine ⟨sweep D E β r j k,
    fun s t ht => smooth_sweep D E hw (hj.smooth _ ht) (hk.smooth _ ht) r s,
    fun s => ?_, fun s t ht => ?_, fun s => ?_,
    fun _ ht => first_constant hj E β r k ht, fun _ ht => last_constant hk he j ht, ?_⟩
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [first_sweep _ _ _ _ _ _ hs]
      exact moving_inj _ hw (stage_mem hr _) (hi _)
    rw [last_sweep he _ _ hs]
    exact moving_inj _ hw (stage_mem hr _) (hi _)
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [first_sweep _ _ _ _ _ _ hs]
      exact moving_deriv D hw (stage_mem hr _) (hd s t ht).1 (hd s t ht).2.ne'
    rw [last_sweep he _ _ hs]
    exact moving_deriv E hw (stage_mem hr _) (hd s t ht).1 (hd s t ht).2.ne'
  · rcases le_total (2 * s) 1 with hs | hs
    · rw [first_sweep _ _ _ _ _ _ hs]
      exact fun _ ht => ⟨Or.inl (moving_mem D hw (Ico_subset_Icc_self (stage_mem hr _)) _ _),
        w.off hw (stage_mem hr _) (blend_mem hj hk (hm _) ht)⟩
    rw [last_sweep he _ _ hs]
    exact fun _ ht => ⟨Or.inr (moving_mem E hw (Ico_subset_Icc_self (stage_mem hr _)) _ _),
      w.swap.off hw (stage_mem hr _) (blend_mem hj hk (hm _) ht)⟩
  intro t ht
  have h : t ∈ Icc a b := by
    rcases ht with rfl | h
    · exact left_mem_Icc.mpr p.lt.le
    rw [show t = b from h]
    exact right_mem_Icc.mpr p.lt.le
  exact sweep_fixed hj hk w hw r h ht (ho _ ht)

theorem slide (hC : Nonempty (Filling C)) (hA : Nonempty (Filling A))
    (p : Front f g a b C) (q : Front h g a b A)
    (ho : ∀ t ∈ ({a, b} : Set ℝ), f =ᶠ[𝓝 t] h)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hx : ∃ᶠ w in 𝓝 (g t), w ∉ filledHull C ∧ w ∉ filledHull A) :
    ∃ F, Slide f h a b ((filledHull C ∪ filledHull A) \ g '' Icc (-1) 1) F := by
  obtain ⟨D⟩ := hC
  obtain ⟨E⟩ := hA
  obtain ⟨_, _, hw⟩ := together D E p.cap q.cap ht hx
  exact hw.slide p q ho

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
