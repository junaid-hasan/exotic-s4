module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Levels

/-! # Uniform stability of the regular tails (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Local injectivity along the regular parts with parameters -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {v : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {d : ℝ} {A : Set ℂ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {z : V}
local notation "Q" => (V × ℝ)
variable {M : V → ℝ → ℂ} {w : V}

theorem vertical_derivative (h : ContDiffAt ℝ ∞ (uncurry M) (w, y)) :
    deriv (M w) y = fderiv ℝ (uncurry M) (w, y) (0, 1) := by
  have hd : HasDerivAt (fun x => (w, x)) (0, 1) y :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd).deriv

theorem regular_near (h : ContDiffAt ℝ ∞ (uncurry M) (w, y)) (hn : deriv (M w) y ≠ 0) :
    ∀ᶠ z : Q in 𝓝 (w, y), deriv (M z.1) z.2 ≠ 0 := by
  have hc := (h.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0, 1) : Q)))
  rw [vertical_derivative h] at hn
  filter_upwards [hc.eventually_ne hn, (h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
    (by simp)] with z hz h'
  have hd : HasDerivAt (fun x => (z.1, x)) (0, 1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd).deriv.trans_ne hz

theorem local_inj (h : ContDiffAt ℝ ∞ (uncurry M) (w, y)) (hn : deriv (M w) y ≠ 0) :
    ∃ U ∈ 𝓝 ((w, y) : Q), ∀ v x z, (v, x) ∈ U → (v, z) ∈ U → M v x = M v z → x = z := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (deriv (M w) y) ≠ 0 := by
    by_cases e : (deriv (M w) y).re = 0
    · exact ⟨Complex.imCLM, fun h => hn (Complex.ext e h)⟩
    exact ⟨Complex.reCLM, e⟩
  rw [vertical_derivative h] at hL
  let A := fun z : Q => (z.1, L (M z.1 z.2))
  have hs : ContDiffAt ℝ ∞ A (w, y) :=
    contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp _ h)
  have hd : HasFDerivAt A _ (w, y) :=
    hasFDerivAt_fst.prodMk (L.hasFDerivAt.comp _ (h.differentiableAt (by simp)).hasFDerivAt)
  have hi : Injective (fderiv ℝ A (w, y)) := by
    rw [hd.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v, x⟩ e
    have he : v = 0 := congrArg Prod.fst e
    subst v
    have hx : L (fderiv ℝ (uncurry M) (w, y) (0, x)) = 0 := congrArg Prod.snd e
    rw [show ((0, x) : Q) = x • ((0, 1) : Q) by ext <;> simp, map_smul, map_smul] at hx
    exact Prod.ext rfl ((smul_eq_zero.mp hx).resolve_right hL)
  obtain ⟨d⟩ := Inverse.exists_of_injective rfl hs hi
  refine ⟨_, d.left, ?_⟩
  intro v x z hx hz he
  have e : A (v, x) = A (v, z) := Prod.ext rfl (congrArg L he)
  exact congrArg Prod.snd ((show d.back (A (v, x)) = (v, x) from hx).symm.trans
    ((congrArg d.back e).trans hz))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Uniform exclusion of double points away from the center -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z p : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {e x y δ : ℝ}
local notation "V" => FlagSourcePlane
variable {z : V} {M : V → ℝ → ℂ} {w : V}

theorem no_double (hx : ContDiffAt ℝ ∞ (uncurry M) (w, x))
    (hy : ContDiffAt ℝ ∞ (uncurry M) (w, y)) (hn : deriv (M w) x ≠ 0)
    (he : M w x = M w y → x = y) :
    ∀ᶠ z : V × V in 𝓝 (w, x, y), deriv (M z.1) z.2.1 ≠ 0 ∧
      (M z.1 z.2.1 = M z.1 z.2.2 → z.2.1 = z.2.2) := by
  have h₁ : ContinuousAt (fun z : V × V => (z.1, z.2.1)) (w, x, y) := by fun_prop
  have h₂ : ContinuousAt (fun z : V × V => (z.1, z.2.2)) (w, x, y) := by fun_prop
  refine (h₁.eventually (regular_near hx hn)).and ?_
  rcases eq_or_ne x y with e | e
  · subst y
    obtain ⟨U, hu, h⟩ := local_inj hx hn
    filter_upwards [h₁.eventually hu, h₂.eventually hu] with z hz hz'
    exact h _ _ _ hz hz'
  have hc := (hx.continuousAt.comp (f := fun z : V × V => (z.1, z.2.1)) h₁).sub
    (hy.continuousAt.comp (f := fun z : V × V => (z.1, z.2.2)) h₂)
  filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (mt he e))] with z hz h
  exact (hz (sub_eq_zero.mpr h)).elim

/-- Outside the central interval all points are regular and simple
in the entire curve (F l.587–601). -/
def clearOutside (f : ℝ → ℂ) (δ R : ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, x ∉ Ioo (-δ) δ → deriv f x ≠ 0 ∧
    ∀ y ∈ Icc (-R) R, f x = f y → x = y

theorem clear_nearby (hδ : 0 < δ)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R) R,
      ContDiffAt ℝ ∞ (uncurry M) ((0, s), y))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, Level (M (0, s)) 0 R) :
    ∀ᶠ t in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, clearOutside (M (t, s)) δ R := by
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R \ Ioo (-δ) δ) ×ˢ Icc (-R) R
  have hk : IsCompact K := isCompact_Icc.prod
    ((isCompact_Icc.diff isOpen_Ioo).prod isCompact_Icc)
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ K,
      deriv (M (t, p.1)) p.2.1 ≠ 0 ∧
        (M (t, p.1) p.2.1 = M (t, p.1) p.2.2 → p.2.1 = p.2.2) := by
    apply hk.eventually_forall_of_forall_eventually
    rintro ⟨s, x, y⟩ ⟨h₁, ⟨hx, hx'⟩, hy⟩
    have hn : deriv (M (0, s)) x ≠ 0 := fun e =>
      hx' ((((hl s h₁).branch x hx).mp e).2.symm ▸
        (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ, hδ⟩))
    have ht : ContinuousAt (fun z : ℝ × ℝ × V => ((z.1, z.2.1), z.2.2))
        (0, s, x, y) := by fun_prop
    exact ht.eventually
      (no_double (hs s h₁ x hx) (hs s h₁ y hy) hn ((hl s h₁).zero_inj hx hy))
  filter_upwards [h] with t ht s hs x hx hx'
  exact ⟨(ht (s, x, x) ⟨hs, ⟨hx, hx'⟩, hx⟩).1, fun y hy => (ht (s, x, y) ⟨hs, ⟨hx, hx'⟩, hy⟩).2⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Stability when the central interval is unchanged -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x y δ : ℝ}
variable {G : ℝ → ℝ → ℂ}

theorem paired_inside (ht : t < δ ^ 2) (hd : 0 < δ) (hn : x ≠ y) (h : paired t x y) :
    x ∈ Ioo (-δ) δ := by
  have h' := (h.resolve_left hn).1
  apply abs_lt.mp
  by_contra! h₀
  exact ht.not_ge ((pow_le_pow_left₀ hd.le h₀ 2).trans_eq ((sq_abs x).trans h'))

theorem clearOutside.level (h : clearOutside g δ R) (hd : 0 < δ) (ht : t < δ ^ 2)
    (q : Level f t R) (hs : ∀ x ∈ Icc (-R) R, ContDiffAt ℝ ∞ g x)
    (he : ∀ x ∈ Ioo (-δ) δ, g =ᶠ[𝓝 x] f) : Level g t R := by
  have hh (x : ℝ) (hx : x ∈ Icc (-R) R) (y : ℝ) (hy : y ∈ Icc (-R) R) :
      g x = g y ↔ paired t x y := by
    rcases eq_or_ne x y with rfl | hn
    · exact iff_of_true rfl (Or.inl rfl)
    constructor
    · intro e
      have h₁ := by_contra fun h' => hn ((h x hx h').2 y hy e)
      have h₂ := by_contra fun h' => hn.symm ((h y hy h').2 x hx e.symm)
      rw [(he x h₁).eq_of_nhds, (he y h₂).eq_of_nhds] at e
      exact (q.same _ hx _ hy).mp e
    intro e
    rw [(he x (paired_inside ht hd hn e)).eq_of_nhds,
      (he y (paired_inside ht hd hn.symm (paired_symm e))).eq_of_nhds]
    exact (q.same _ hx _ hy).mpr e
  refine ⟨hs, ?_, hh, ?_⟩
  · intro x hx
    by_cases e : x ∈ Ioo (-δ) δ
    · rw [(he _ e).deriv_eq, q.branch _ hx]
    exact iff_of_false (h _ hx e).1 (fun h => e (h.2.symm ▸
      (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hd, hd⟩)))
  intro x hx y hy hn e
  have hp := (hh _ hx _ hy).mp e
  have h₁ := he _ (paired_inside ht hd hn hp)
  have h₂ := he _ (paired_inside ht hd hn.symm (paired_symm hp))
  rw [h₁.eq_of_nhds, h₂.eq_of_nhds] at e
  exact (q.cross _ hx _ hy hn e).congr h₁ h₂

/-- Data on a square before the local change (F l.587–601). -/
structure Original (G : ℝ → ℝ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  band : ∀ t ∈ Icc (-R) R, Band G t R

theorem Original.zero (q : Original G R) : Band G 0 R :=
  q.band _ ⟨neg_nonpos.mpr q.pos.le, q.pos.le⟩

theorem Original.window (q : Original G R) : Icc (-R) R ∈ 𝓝 (0 : ℝ) :=
  Icc_mem_nhds (neg_lt_zero.mpr q.pos) q.pos

theorem Original.slice (q : Original G R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → ℝ} {u : E → ℝ}
    {y : E} (hv : ContDiffAt ℝ ∞ v y) (hu : ContDiffAt ℝ ∞ u y)
    (ht : v y ∈ Icc (-R) R) (hy : u y ∈ Icc (-R) R) : ContDiffAt ℝ ∞ (fun x => G (v x) (u x)) y :=
  (show ContDiffAt ℝ ∞ (uncurry G) (v y, u y) from (q.band _ ht).smooth _ hy).comp
    (f := fun x => (v x, u x)) _ (hv.prodMk hu)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Uniform stability of the level conditions under time cutoffs -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {f : ℝ → ℂ} {j : ℝ → ℝ} {s r : ℝ}
variable {l R : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {x y δ : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {z : V}
local notation "Q" => (V × ℝ)
variable {M : V → ℝ → ℂ} {B : ℝ → ℝ → ℝ}

/-- A smooth weight for time at each depth, with an additional
interpolation parameter. A fixed central interval is unchanged
throughout (F l.587–601). -/
structure TimeWeight (B : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry B)
  range : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, B s y ∈ Icc 0 1
  one : ∀ᶠ y in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, B s y = 1

/-- Curves evaluated at the modified times (F l.587–601). -/
def slowed (G : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (p : V) (y : ℝ) :=
  G (p.1 * B p.2 y) y

theorem time_bound (ht : t ∈ Icc (-R) R) (hs : s ∈ Icc (0 : ℝ) 1) :
    t * s ∈ Icc (-R) R := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right (abs_nonneg t) hs.2).trans (abs_le.mpr ht)

namespace TimeWeight

variable (w' : TimeWeight B) (q : Original G R)

include w' q

theorem joint (ht : t ∈ Icc (-R) R) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (-R) R) :
    ContDiffAt ℝ ∞ (uncurry (slowed G B)) ((t, s), y) := by
  have h : ContDiff ℝ ∞ (fun z : Q => B z.1.2 z.2) :=
    w'.smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact q.slice (v := fun z : Q => z.1.1 * B z.1.2 z.2) (u := Prod.snd)
    (contDiffAt_fst.fst.mul h.contDiffAt) contDiffAt_snd (time_bound ht (w'.range _ hs y)) hy

theorem stable :
    ∀ᶠ t in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, Level (slowed G B (t, s)) t R := by
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp w'.one
  have h₀ := q.zero.level
  have hc := clear_nearby (M := slowed G B) (R := R) hd
    (fun s hs _ hy => w'.joint q (mem_of_mem_nhds q.window) hs hy)
    (fun s _ => by
      rw [show slowed G B (0, s) = G 0 by funext; simp [slowed]]
      exact h₀)
  filter_upwards [hc, q.window, gt_mem_nhds (sq_pos_of_pos hd)] with t h ht ht' s hs
  apply (h s hs).level hd ht' (q.band _ ht).level
  · intro x hx
    exact (w'.joint q ht hs hx).comp (f := fun y => ((t, s), y)) x (by fun_prop)
  intro x hx
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have h' := hδ (show y ∈ ball (0 : ℝ) δ by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hy)
  simp [slowed, h' s hs]

theorem band (ht : t ∈ Icc (-R) R)
    (hs : ContDiffAt ℝ ∞ j t) (hj : j t ∈ Icc (0 : ℝ) 1)
    (hl : Level (slowed G B (t, j t)) t R) :
    Band (fun r => slowed G B (r, j r)) t R := by
  refine ⟨fun y hy => ?_, hl⟩
  exact (w'.joint q ht hj hy).comp (f := fun z : V => ((z.1, j z.1), z.2)) (t, y)
    ((contDiffAt_fst.prodMk (hs.comp _ contDiffAt_fst)).prodMk contDiffAt_snd)

end TimeWeight

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Cutoffs for the central and outer families -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {k : ℝ → ℝ} {s r : ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {y : ℝ}
variable {G : ℝ → ℝ → ℂ} {β γ κ : ℝ → ℝ} {η : ℝ}

/-- A smooth cutoff between two concentric intervals (F l.587–601). -/
structure Mask (β : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ContDiff ℝ ∞ β
  range : ∀ t, β t ∈ Icc 0 1
  one : ∀ t, |t| ≤ r / 2 → β t = 1
  zero : ∀ t, r ≤ |t| → β t = 0

theorem mask (hr : 0 < r) : ∃ β, Mask β r := by
  obtain ⟨k, hk, hm, _, hl, hh⟩ := ramp (show (r / 2) ^ 2 < r ^ 2 by nlinarith)
  refine ⟨fun t => 1 - k (t ^ 2), hr,
    contDiff_const.sub (hk.comp (contDiff_id.pow 2)), fun t => ?_, ?_, ?_⟩
  · exact ⟨sub_nonneg.mpr (hm _).2, sub_le_self _ (hm _).1⟩
  · intro t ht
    rw [hl _ (by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2), sub_zero]
  intro t ht
  rw [hh _ (by rw [← sq_abs t]; exact pow_le_pow_left₀ hr.le ht 2), sub_self]

theorem Mask.one_near (h : Mask β r) (ht : |t| < r / 2) :
    ∀ᶠ y in 𝓝 t, β y = 1 :=
  (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ h' =>
    h.one _ (le_of_lt h')

theorem Mask.zero_near (h : Mask β r) (ht : r < |t|) :
    ∀ᶠ y in 𝓝 t, β y = 0 :=
  (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ h' =>
    h.zero _ (le_of_lt h')

theorem Mask.fixed (h : Mask β r) : TimeWeight (fun _ => β) :=
  ⟨h.smooth.comp contDiff_snd, fun _ _ => h.range,
    (h.one_near (by simpa using half_pos h.pos : |(0 : ℝ)| < r / 2)).mono
      fun _ hy _ _ => hy⟩

/-- Interpolate to the unmodified time near the outside of the
chosen square (F l.587–601). -/
def timeWeight (β γ : ℝ → ℝ) (s y : ℝ) := 1 - (1 - s) * γ y * (1 - β y)

theorem unit_mul (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem unit_compl (ha : a ∈ Icc (0 : ℝ) 1) : 1 - a ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

theorem Mask.variable_time (h : Mask β η) (h' : Mask γ r) :
    TimeWeight (timeWeight β γ) := by
  have hc := h.smooth
  have hc' := h'.smooth
  refine ⟨by unfold uncurry timeWeight; fun_prop,
    fun s hs y => unit_compl (unit_mul (unit_mul (unit_compl hs) (h'.range y))
      (unit_compl (h.range y))), ?_⟩
  filter_upwards [h.fixed.one] with y hy s hs
  simp [timeWeight, hy s hs]

/-- The original time is frozen in the outer part of each level
for the comparison of the two loops (F l.587–601). -/
def freeze (G : ℝ → ℝ → ℂ) (β : ℝ → ℝ) (t y : ℝ) := G (t * β y) y

/-- Restore the original time on the outer collar of the square
and on all distant levels (F l.587–601). -/
def outerFamily (G : ℝ → ℝ → ℂ) (β γ κ : ℝ → ℝ) (t y : ℝ) :=
  G (t * timeWeight β γ (1 - κ t) y) y

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Freezing the outer strands on a small interval of levels -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {z : ℂ} {j : ℝ → ℝ} {s r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {x y δ : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {H J : ℝ → ℝ → ℂ} {z : V} {β γ κ : ℝ → ℝ} {η : ℝ}

theorem small_interval {Q' : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, Q' t) (hr : 0 < r) :
    ∃ b ∈ Ioo 0 r, ∀ t ∈ Icc (-b) b, Q' t := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp h
  have h₀ := lt_min hδ hr
  refine ⟨_, ⟨half_pos h₀, (half_lt_self h₀).trans_le (min_le_right _ _)⟩, ?_⟩
  intro t ht
  apply h
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans_lt ((half_lt_self h₀).trans_le (min_le_left _ _))

/-- Two time modifications on a square. One has frozen tails for
the deformation, the other keeps the original data on the outer
boundary. They agree on a common rectangle (F l.587–601). -/
structure Freezing (G H J : ℝ → ℝ → ℂ) (R r η b : ℝ) : Prop where
  small : b ∈ Ioo 0 η
  core : ∀ t ∈ Icc (-b) b, Band H t R
  outer : ∀ t ∈ Icc (-R) R, Band J t R
  fixed : ∀ t x, η < |x| → H t =ᶠ[𝓝 x] G 0
  shell : ∀ t x, r ≤ |t| ∨ r ≤ |x| → J t x = G t x
  overlap : ∀ t x, |t| < b / 2 → |x| < r / 2 → uncurry J =ᶠ[𝓝 (t, x)] uncurry H
  inner_time : ∀ t x, ∃ s, |s| ≤ |t| ∧ H t x = G s x
  outer_time : ∀ t x, ∃ s, |s| ≤ |t| ∧ J t x = G s x

theorem equal_outer (hκ : Mask κ b) (hγ : Mask γ r)
    (ht : |t| < b / 2) (hx : |x| < r / 2) (G : ℝ → ℝ → ℂ) (β : ℝ → ℝ) :
    uncurry (outerFamily G β γ κ) =ᶠ[𝓝 (t, x)] uncurry (freeze G β) := by
  filter_upwards [continuousAt_fst.eventually (hκ.one_near ht),
    continuousAt_snd.eventually (hγ.one_near hx)] with z hz hy
  simp [uncurry, outerFamily, freeze, timeWeight, hz, hy]

theorem Original.freezing (q : Original G R) (hη : 0 < η) (hr : η < r) :
    ∃ b H J, Freezing G H J R r η b := by
  obtain ⟨β, hβ⟩ := mask hη
  obtain ⟨γ, hγ⟩ := mask (hη.trans hr)
  have h := hβ.variable_time hγ
  have he := (hβ.fixed.stable q).and ((h.stable q).and (eventually_mem_set.mpr q.window))
  obtain ⟨b, hb, hb'⟩ := small_interval he hη
  obtain ⟨κ, hκ⟩ := mask hb.1
  refine ⟨b, freeze G β, outerFamily G β γ κ, hb, ?_, ?_, ?_, ?_,
    fun _ _ ht hx => equal_outer hκ hγ ht hx _ _, ?_, ?_⟩
  · intro t ht
    exact hβ.fixed.band q (hb' t ht).2.2 (j := fun _ => 0)
      contDiffAt_const (by norm_num) ((hb' t ht).1 _ (by norm_num))
  · intro t ht
    apply h.band q ht (j := fun t => 1 - κ t) (contDiffAt_const.sub hκ.smooth.contDiffAt)
      (unit_compl (hκ.range t))
    rcases le_or_gt b |t| with h | h
    · have he : slowed G (timeWeight β γ) (t, 1 - κ t) = G t := by
        funext y
        simp [slowed, timeWeight, hκ.zero _ h]
      rw [he]
      exact (q.band t ht).level
    exact (hb' t (abs_le.mp h.le)).2.1 _ (unit_compl (hκ.range t))
  · intro t x hx
    filter_upwards [hβ.zero_near hx] with y hy
    simp [freeze, hy]
  · rintro t x (ht | hx)
    · simp [outerFamily, timeWeight, hκ.zero _ ((hb.2.trans hr).le.trans ht)]
    simp [outerFamily, timeWeight, hγ.zero _ hx]
  · exact fun t x => ⟨_, abs_le.mpr (time_bound (abs_le.mp (le_refl |t|)) (hβ.range x)), rfl⟩
  exact fun t x => ⟨_, abs_le.mpr (time_bound (abs_le.mp (le_refl |t|))
    (h.range _ (unit_compl (hκ.range t)) x)), rfl⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
