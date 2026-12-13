module

public import ExoticS4.Lib.Movie.Completeness.Arcs.CommonCollar

/-! # Deformation into a collar of the fixed semicircle (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Vertical fibers of the disk -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {x : ℂ} {β : ℝ → ℝ}

/-- Top of the vertical fiber through a point (F l.587–601). -/
def high (x : ℝ) : ℂ := x + (Real.sqrt (1 - x ^ 2) : ℂ) * I

theorem high_re (t : ℝ) : (high t).re = t := by simp [high]

theorem high_im (t : ℝ) : (high t).im = Real.sqrt (1 - t ^ 2) := by simp [high]

theorem high_top (hz : z ∈ Disk) : high z.re ∈ top := by
  have h := (abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)
  have h₀ := abs_le.mp h
  have h₁ : 0 ≤ 1 - z.re ^ 2 := by nlinarith
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_, by rw [high_im]; exact Real.sqrt_nonneg _⟩
  have he := sq_norm_sub_sq_re (high z.re)
  rw [high_re, high_im, Real.sq_sqrt h₁] at he
  nlinarith [norm_nonneg (high z.re)]

theorem high_eq (hz : z ∈ top) : high z.re = z := by
  have he := sq_norm_sub_sq_re z
  rw [mem_sphere_zero_iff_norm.mp hz.1, one_pow] at he
  exact Complex.ext (high_re _) (by rw [high_im, he, Real.sqrt_sq hz.2])

theorem re_interior (hz : z ∈ Disk) (hn : z ∉ top) : z.re ∈ Ioo (-1 : ℝ) 1 := by
  have h₁ := mem_closedBall_zero_iff.mp hz
  have h := (abs_re_le_norm z).trans h₁
  apply abs_lt.mp
  refine h.lt_of_ne (fun he => hn ?_)
  have he' := h₁.antisymm (he ▸ abs_re_le_norm z)
  refine ⟨mem_sphere_zero_iff_norm.mpr he', ?_⟩
  have ht := sq_norm_sub_sq_re z
  rw [he', ← sq_abs z.re, he] at ht
  nlinarith

/-- A cutoff supported on the open projection of the disk (F l.587–601). -/
structure Weight (β : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  range : ∀ x, β x ∈ Icc (0 : ℝ) 1
  inside : tsupport β ⊆ Ioo (-1) 1

/-- Squeezing the disk toward its fixed semicircle (F l.587–601). -/
def squeeze (β : ℝ → ℝ) (s : ℝ) (z : ℂ) :=
  z + (s * β z.re) • (high z.re - z)

theorem squeeze_re (β : ℝ → ℝ) (s : ℝ) (z : ℂ) : (squeeze β s z).re = z.re := by
  simp [squeeze, high_re]

theorem squeeze_top (hz : z ∈ top) (β : ℝ → ℝ) (s : ℝ) : squeeze β s z = z := by
  rw [squeeze, high_eq hz, sub_self, smul_zero, add_zero]

theorem Weight.maps (h : Weight β) (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Disk) :
    squeeze β s z ∈ Disk := by
  have h₀ := mul_nonneg hs.1 (h.range z.re).1
  have h₁ := (mul_le_of_le_one_right hs.1 (h.range z.re).2).trans hs.2
  have he := convex_closedBall (0 : ℂ) 1 hz (sphere_subset_closedBall (high_top hz).1)
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)
  rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub] at he
  exact he

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Regularity during the vertical squeeze -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {v : ℂ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {x y : ℂ} {β : ℝ → ℝ}

theorem Weight.smooth_squeeze (h : Weight β) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => squeeze β p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := reCLM.contDiff.comp contDiff_snd
  by_cases hp : p.2.re ∈ tsupport β
  · have hi := h.inside hp
    have h₁ : ContDiffAt ℝ ∞ high p.2.re := by
      have he : 1 - p.2.re ^ 2 ≠ 0 := by nlinarith [hi.1, hi.2]
      exact ofRealCLM.contDiff.contDiffAt.add ((ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt he)).mul contDiffAt_const)
    exact contDiffAt_snd.add ((contDiffAt_fst.mul (h.smooth.comp hc).contDiffAt).smul
      ((h₁.comp (f := fun p : ℝ × ℂ => p.2.re) p hc.contDiffAt).sub contDiffAt_snd))
  apply contDiffAt_snd.congr_of_eventuallyEq
  filter_upwards [hc.continuous.continuousAt.eventually
    ((isClosed_tsupport β).isOpen_compl.eventually_mem hp)] with y hy
  change y.2.re ∉ tsupport β at hy
  simp only [squeeze, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul, add_zero]

theorem Weight.slice (h : Weight β) (s : ℝ) : ContDiff ℝ ∞ (squeeze β s) :=
  h.smooth_squeeze.comp (contDiff_const.prodMk contDiff_id)

theorem Weight.fixed (h : Weight β) (hs : s ∈ Ico (0 : ℝ) 1) (x : ℂ) :
    1 - s * β x.re ≠ 0 := by
  have hl := mul_le_of_le_one_right hs.1 (h.range x.re).2
  exact (sub_pos.mpr (hl.trans_lt hs.2)).ne'

theorem Weight.regular (h : Weight β) (hs : s ∈ Ico (0 : ℝ) 1) :
    Injective (squeeze β s) ∧ ∀ z, Injective (fderiv ℝ (squeeze β s) z) := by
  let f := squeeze β s
  let v := fun z : ℂ => (1 - s * β z.re)⁻¹ • (z - f (z.re : ℂ)) + (z.re : ℂ)
  have hf := h.slice s
  have hv : ContDiff ℝ ∞ v := by
    have h₀ : ContDiff ℝ ∞ (fun z : ℂ => (z.re : ℂ)) :=
      ofRealCLM.contDiff.comp reCLM.contDiff
    exact (((contDiff_const.sub (contDiff_const.mul (h.smooth.comp reCLM.contDiff))).inv
      (h.fixed hs)).smul (contDiff_id.sub (hf.comp h₀))).add h₀
  have hl : LeftInverse v f := by
    intro z
    unfold v f
    rw [squeeze_re]
    have he : squeeze β s z - squeeze β s z.re =
        (1 - s * β z.re) • (z - z.re) := by
      rw [squeeze, squeeze, ofReal_re, sub_smul, one_smul, add_sub_add_comm, ← smul_sub]
      rw [show high z.re - z - (high z.re - z.re) = -(z - z.re) by abel, smul_neg]
      abel
    rw [he, inv_smul_smul₀ (h.fixed hs z), sub_add_cancel]
  exact ⟨hl.injective, rank_cancel hf hv hl⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Moving the whole disk into a collar -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {z : ℂ} {C U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {x : ℂ} {β : ℝ → ℝ}

theorem squeeze_collar (ho : IsOpen U) (ht : top ⊆ U) :
    ∃ β : ℝ → ℝ, Weight β ∧ ∃ t ∈ Ioo (0 : ℝ) 1, MapsTo (squeeze β t) Disk U := by
  have hk := ((isCompact_closedBall (0 : ℂ) 1).diff ho).image continuous_re
  obtain ⟨β, hβ, hr, he, _, hb⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) (by
      rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩
      exact re_interior hx (fun h => hn (ht h)))
  have h : Weight β := ⟨hβ, fun x => hr (mem_range_self _), hb⟩
  have hh (z : ℂ) (hz : z ∈ Disk) : squeeze β 1 z ∈ U := by
    by_contra hn
    have ha := h.maps (right_mem_Icc.mpr zero_le_one) hz
    have hm := (he _ (mem_image_of_mem re
      (show squeeze β 1 z ∈ Disk \ U from ⟨ha, hn⟩))).self_of_nhds
    rw [squeeze_re] at hm
    apply hn
    rw [squeeze, hm, one_mul, one_smul, add_sub_cancel]
    exact ht (high_top hz)
  have hl : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ z ∈ Disk, squeeze β t z ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x hx
    exact (h.smooth_squeeze.continuous.continuousAt (x := (1, x))).eventually
      (ho.eventually_mem (hh _ hx))
  obtain ⟨t, ⟨ht, he⟩, ht'⟩ :=
    (((eventually_mem_set.mpr (lt_mem_nhds zero_lt_one)).and hl).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ))) |>.and self_mem_nhdsWithin).exists
  exact ⟨β, h, t, ⟨ht, ht'⟩, fun _ => he _⟩

theorem Together.collar {A : Set ℂ} {D : Filling C} {E : Filling A}
    (h : Together D E g) :
    ∃ β : ℝ → ℝ, Weight β ∧ ∃ t ∈ Ioo (0 : ℝ) 1,
      ∀ z ∈ Disk, D.map (squeeze β t z) = E.map (squeeze β t z) := by
  let U := interior {z | D.map z = E.map z}
  obtain ⟨β, hβ, t, ht, he⟩ := squeeze_collar (U := U) isOpen_interior
    (fun _ hz => mem_interior_iff_mem_nhds.mpr (h.common _ hz))
  exact ⟨β, hβ, t, ht, fun _ hz => interior_subset (he hz)⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Coordinates along the moving arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {v : ℂ → ℂ} {p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {e : ℂ ≃ₜ ℂ} {A : Set ℂ} {D : Filling C} {E : Filling A} {f : ℝ → ℂ} {j : ℝ → ℝ}

theorem toDisk_one : toDisk I (1 : ℝ) = 1 := by
  apply Complex.ext <;> norm_num [toDisk, mul_re, mul_im, div_re, div_im, normSq_apply]

theorem toDisk_neg_one : toDisk I (-1 : ℝ) = -1 := by
  apply Complex.ext <;> norm_num [toDisk, mul_re, mul_im, div_re, div_im, normSq_apply]

theorem toDisk_start : toDisk (-I) (1 : ℝ) = toDisk I (-1 : ℝ) := by
  rw [show toDisk (-I) (1 : ℝ) = -toDisk I (1 : ℝ) from neg_mul _ _, toDisk_one, toDisk_neg_one]

theorem toDisk_end : toDisk (-I) (-1 : ℝ) = toDisk I (1 : ℝ) := by
  rw [show toDisk (-I) (-1 : ℝ) = -toDisk I (-1 : ℝ) from neg_mul _ _, toDisk_neg_one,
    neg_neg, toDisk_one]

/-- Moving half of a smooth simple closed curve. The fixed half is
traversed from the last endpoint back to the first (F l.587–601). -/
structure Front (f g : ℝ → ℂ) (a b : ℝ) (C : Set ℂ) : Prop where
  lt : a < b
  cap : Cap g C
  near : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ f s ∧ f s ∈ C
  regular : ∀ t ∈ Icc a b, deriv f t ≠ 0
  simple : InjOn f (Icc a b)
  start : f a = g 1
  finish : f b = g (-1)
  off : ∀ t ∈ Ioo a b, f t ∉ g '' Icc (-1) 1

/-- Real coordinates lifting the moving half to the lower semicircle
(F l.587–601). -/
structure Parameter (f : ℝ → ℂ) (a b : ℝ) (D : Filling C) (j : ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ j t
  start : j a = -1
  finish : j b = 1
  recover : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, D.map (toDisk I (j s)) = f s

theorem Front.parameter (p : Front f g a b C) (h : Together D E g) :
    ∃ j, Parameter f a b D j := by
  obtain ⟨v, hv, he, hr⟩ := D.back
  have h₀ (t : ℝ) (ht : t ∈ Icc a b) := (p.near _ ht).self_of_nhds
  have ha : v (f a) = toDisk I (-1 : ℝ) := by
    rw [p.start, ← h.cap 1 (by norm_num), toDisk_start,
      he _ (sphere_subset_closedBall ((toDisk_lower _).mpr (by norm_num)).1)]
  have hb : v (f b) = toDisk I (1 : ℝ) := by
    rw [p.finish, ← h.cap (-1) (by norm_num), toDisk_end,
      he _ (sphere_subset_closedBall ((toDisk_lower _).mpr (by norm_num)).1)]
  have hm (t : ℝ) (ht : t ∈ Icc a b) : v (f t) ∈ bottom := by
    rcases ht.1.eq_or_lt with e | h₁
    · rw [← e, ha]; exact (toDisk_lower _).mpr (by norm_num)
    rcases ht.2.eq_or_lt with e | h₂
    · rw [e, hb]; exact (toDisk_lower _).mpr (by norm_num)
    obtain ⟨_, hx, hh⟩ := hr _ (h₀ _ ht).2
    refine ⟨hx, le_of_not_gt ?_⟩
    intro hn
    exact p.off _ ⟨h₁, h₂⟩ (h.left ▸
      (show f t ∈ D.map '' top from ⟨_, ⟨hx, hn.le⟩, hh.self_of_nhds⟩))
  have hn (t : ℝ) (ht : t ∈ Icc a b) : v (f t) ≠ I :=
    fun e => one_pos.not_ge (e ▸ (hm _ ht).2)
  refine ⟨fun t => (toHalfPlane I (v (f t))).re, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h' := toHalfPlane_regular pole_top
      ⟨sphere_subset_closedBall (hm t ht).1, hn t ht⟩
    exact reCLM.contDiff.contDiffAt.comp t
      (h'.smooth.comp (f := v ∘ f) t (hv.contDiffAt.comp t (h₀ _ ht).1))
  · rw [ha, toHalfPlane_toDisk pole_top (add_I_ne_zero_of_im_nonneg (by simp)), ofReal_re]
  · rw [hb, toHalfPlane_toDisk pole_top (add_I_ne_zero_of_im_nonneg (by simp)), ofReal_re]
  intro t ht
  filter_upwards [p.near t ht,
    (hv.continuous.continuousAt.comp (h₀ _ ht).1.continuousAt).eventually_ne (hn t ht)]
    with s hs hn'
  obtain ⟨_, hx, hh⟩ := hr _ hs.2
  have he' : v (f s) ∈ Disk \ {I} := ⟨sphere_subset_closedBall hx, hn'⟩
  have h' : ((toHalfPlane I (v (f s))).re : ℂ) = toHalfPlane I (v (f s)) :=
    Complex.ext rfl ((toHalfPlane_edge pole_top he').mp hx).symm
  rw [h', (toDisk_toHalfPlane pole_top he').2]
  exact hh.self_of_nhds

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Increasing parameters on the moving half -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {z p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
variable {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {e : ℂ ≃ₜ ℂ} {D : Filling C} {f : ℝ → ℂ} {j : ℝ → ℝ}

theorem toDisk_real_edge (t : ℝ) : toDisk I t ∈ Edge :=
  (toDisk_edge pole_top (z := t) (show (0 : ℝ) ≤ 0 from le_rfl)).mpr rfl

theorem toDisk_real_disk (t : ℝ) : toDisk I t ∈ Disk :=
  sphere_subset_closedBall (toDisk_real_edge t)

theorem toDisk_real_change (t : ℝ) : Change (toDisk I) t :=
  Change.of_regular (toDisk_regular pole_top (z := t) (show (0 : ℝ) ≤ 0 from le_rfl))

theorem toDisk_real_inj : Injective (fun t : ℝ => toDisk I t) :=
  fun _ _ h => Complex.ofReal_injective ((toDisk_disk pole_top).injOn
    (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) h)

theorem Parameter.pos (p : Parameter f a b D j) (h : Front f g a b C) :
    ∀ t ∈ Icc a b, 0 < deriv j t := by
  have hc : ContinuousOn j (Icc a b) :=
    fun t ht => (p.smooth t ht).continuousAt.continuousWithinAt
  have hi : InjOn j (Icc a b) := by
    intro t ht s hs e
    apply h.simple ht hs
    rw [← (p.recover _ ht).self_of_nhds, ← (p.recover _ hs).self_of_nhds, e]
  obtain hm | hm := hc.strictMonoOn_of_injOn_Icc' h.lt.le hi
  · intro t ht
    have hj := (p.smooth _ ht).differentiableAt (by simp)
    have hh : 0 ≤ derivWithin j (Icc a b) t := hm.monotoneOn.derivWithin_nonneg
    rw [hj.derivWithin (uniqueDiffOn_Icc h.lt _ ht)] at hh
    refine hh.lt_of_ne (fun he => h.regular _ ht ?_)
    have hd := ofRealCLM.hasFDerivAt.comp_hasDerivAt t hj.hasDerivAt
    have h₁ := ((toDisk_real_change (j t)).smooth.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    have h₂ := (D.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₁
    have hf : HasDerivAt f _ t := h₂.congr_of_eventuallyEq
      ((p.recover _ ht).mono fun _ h => h.symm)
    rw [hf.deriv, ← he, map_zero, map_zero, map_zero]
  have h' := hm (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt
  rw [p.start, p.finish] at h'
  linarith

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Common end germs of the two parameters -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {p : ℂ} {C : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {w : ℂ → ℂ} {s : ℝ}

open Complex
open scoped ComplexConjugate

variable {q x : ℂ} {β : ℝ → ℝ}
variable {A : Set ℂ} {D : Filling C} {E : Filling A} {f : ℝ → ℂ} {j k : ℝ → ℝ}

theorem Parameter.ends (p : Parameter f a b D j) (ht : t ∈ ({a, b} : Set ℝ)) :
    toDisk I (j t) ∈ top ∧ (toDisk I (j t)).re ∉ Ioo (-1 : ℝ) 1 := by
  rcases ht with h | h
  · rw [show t = a from h, p.start, ← toDisk_start]
    exact ⟨(toDisk_upper _).mpr (by norm_num), by rw [toDisk_start, toDisk_neg_one]; simp⟩
  rw [show t = b from h, p.finish, ← toDisk_end]
  exact ⟨(toDisk_upper _).mpr (by norm_num), by rw [toDisk_end, toDisk_one]; simp⟩

theorem Parameter.tends (p : Parameter f a b D j) (ht : t ∈ Icc a b) :
    ContinuousAt (fun t => toDisk I (j t)) t :=
  (toDisk_real_change (j t)).smooth.continuousAt.comp
    (f := fun x => (j x : ℂ))
    (continuous_ofReal.continuousAt.comp (p.smooth _ ht).continuousAt)

theorem Parameter.agree (p : Parameter f a b D j) (q : Parameter h a b E k)
    (w : Together D E g) (ht : t ∈ Icc a b) (ht' : t ∈ ({a, b} : Set ℝ))
    (he : f =ᶠ[𝓝 t] h) : j =ᶠ[𝓝 t] k := by
  have hh := w.common _ (p.ends ht').1
  filter_upwards [(p.tends ht).eventually hh, p.recover _ ht, q.recover _ ht, he]
    with s hs h₁ h₂ h₃
  exact toDisk_real_inj (E.onto.injOn (toDisk_real_disk _) (toDisk_real_disk _)
    (hs.symm.trans (h₁.trans (h₃.trans h₂.symm))))

theorem Parameter.fixed (p : Parameter f a b D j) (hw : Weight β)
    (ht : t ∈ Icc a b) (ht' : t ∈ ({a, b} : Set ℝ)) :
    ∀ᶠ u in 𝓝 t, ∀ s, squeeze β s (toDisk I (j u)) = toDisk I (j u) := by
  have hn : (toDisk I (j t)).re ∉ tsupport β :=
    fun h => (p.ends ht').2 (hw.inside h)
  filter_upwards [(continuous_re.continuousAt.comp (p.tends ht)).eventually
    ((isClosed_tsupport β).isOpen_compl.eventually_mem hn)] with u hu s
  change (toDisk I (j u)).re ∉ tsupport β at hu
  simp only [squeeze, image_eq_zero_of_notMem_tsupport hu, mul_zero, zero_smul, add_zero]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
