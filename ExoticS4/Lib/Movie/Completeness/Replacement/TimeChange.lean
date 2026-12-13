module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Neighborhood

/-! # Changing depth and flattening time (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A smooth pause on either side of the critical time -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {c : ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ} {x δ : ℝ} {κ : ℝ → ℝ}
variable {L : ℝ}

/-- Scale factor before taking the square root. Multiplying time
by this factor gives the required plateau (F l.587–601). -/
def clockRatio (T : ℝ) (κ : ℝ → ℝ) (t : ℝ) := 1 + κ (|t| - T) * (T / |t| - 1)

theorem ratio_one (hκ : Mask κ δ) (h : δ ≤ (abs (|t| - T))) : clockRatio T κ t = 1 := by
  rw [clockRatio, hκ.zero _ h, zero_mul, add_zero]

theorem ratio_smooth (hκ : Mask κ δ) (hd : δ < T) : ContDiff ℝ ∞ (clockRatio T κ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hn
  · have h₀ := hκ.pos.trans hd
    have hh : δ < abs (|(0 : ℝ)| - T) := by
      rw [abs_zero, zero_sub, abs_neg, abs_of_pos h₀]
      exact hd
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    have hc : Continuous (fun t : ℝ => abs (|t| - T)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually
      (lt_mem_nhds hh)] with t ht
    exact ratio_one hκ (le_of_lt ht)
  have ha : ContDiffAt ℝ ∞ (fun t : ℝ => |t|) x := contDiffAt_id.abs hn
  exact contDiffAt_const.add
    ((hκ.smooth.contDiffAt.comp _ (ha.sub contDiffAt_const)).mul
      ((contDiffAt_const.div ha (abs_ne_zero.mpr hn)).sub contDiffAt_const))

theorem ratio_near (hT : 0 < T) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 (T / 2), ∀ κ, Mask κ δ → ∀ t, |clockRatio T κ t - 1| < ε := by
  have hc : ContinuousAt (fun x : ℝ => T / x - 1) T :=
    (continuousAt_const.div continuousAt_id hT.ne').sub continuousAt_const
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  have hp := lt_min hδ (half_pos hT)
  refine ⟨_, ⟨half_pos hp, (half_lt_self hp).trans_le (min_le_right _ _)⟩, ?_⟩
  intro κ hκ t
  rcases le_or_gt (min δ (T / 2) / 2) (abs (|t| - T)) with he | he
  · rw [ratio_one hκ he, sub_self, abs_zero]; exact hε
  have hh := h (show dist |t| T < δ by
    rw [Real.dist_eq]; exact he.trans ((half_lt_self hp).trans_le (min_le_left _ _)))
  rw [div_self hT.ne', sub_self, dist_zero_right, Real.norm_eq_abs] at hh
  rw [clockRatio, add_sub_cancel_left, abs_mul, abs_of_nonneg (hκ.range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hκ.range _).2).trans_lt hh

theorem ratio_bound (hκ : Mask κ δ) (h : T ≤ L) (ht : |t| ≤ L) :
    clockRatio T κ t * |t| ≤ L := by
  rcases eq_or_ne t 0 with rfl | hn
  · rw [abs_zero, mul_zero]; simpa using ht
  let u := κ (|t| - T)
  have hu : u ∈ Icc (0 : ℝ) 1 := hκ.range _
  have he : clockRatio T κ t * |t| = (1 - u) * |t| + u * T := by
    unfold clockRatio
    rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ (abs_ne_zero.mpr hn), one_mul]
    unfold u; ring
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left h hu.1)).trans_eq (by ring)

theorem ratio_flat (hκ : Mask κ δ) (hd : δ < T) (ht : (abs (|t| - T)) ≤ δ / 2) :
    clockRatio T κ t * |t| = T := by
  have hn : |t| ≠ 0 := by linarith [(abs_le.mp ht).1, hκ.pos]
  rw [clockRatio, hκ.one _ ht, one_mul, show 1 + (T / |t| - 1) = T / |t| by ring,
    div_mul_cancel₀ _ hn]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Flattening time on two small plateaus by a common rescaling -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t a : ℝ} {h : ℝ → ℂ} {c : ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ} {x δ : ℝ} {κ : ℝ → ℝ} {L : ℝ}

/-- The two pauses, with control of the size of the depth correction
and of the times attained (F l.587–601). -/
structure Pause (T ε : ℝ) where
  /-- Radius of each time interval for a regular deformation. -/
  span : ℝ
  /-- Depth scaling, whose square is the time scaling. -/
  rate : ℝ → ℝ
  pos : 0 < T
  radius : span ∈ Ioo 0 (T / 4)
  smooth : ContDiff ℝ ∞ rate
  increasing : ∀ t, 0 < rate t
  small : ∀ t, |rate t - 1| < ε
  stopped : ∀ t, abs (|t| - T) ≤ 2 * span → rate t ^ 2 * |t| = T
  bound : ∀ t L, T ≤ L → |t| ≤ L → rate t ^ 2 * |t| ≤ L
  fixed : ∀ t, T / 2 ≤ abs (|t| - T) → rate t = 1

theorem pause (hT : 0 < T) (hε : 0 < ε) : Nonempty (Pause T ε) := by
  obtain ⟨δ, hδ, h⟩ := ratio_near hT (lt_min hε one_pos)
  obtain ⟨κ, hκ⟩ := mask hδ.1
  have hd := hδ.2.trans (half_lt_self hT)
  have h₀ (t : ℝ) : 0 < clockRatio T κ t := by
    have ht := (abs_lt.mp ((h κ hκ t).trans_le (min_le_right _ _))).1
    linarith
  let c := fun t => Real.sqrt (clockRatio T κ t)
  have hp (t : ℝ) : 0 < c t := Real.sqrt_pos.mpr (h₀ _)
  have he (t : ℝ) : c t ^ 2 = clockRatio T κ t := Real.sq_sqrt (h₀ t).le
  refine ⟨⟨δ / 4, c, hT, ⟨by linarith [hδ.1], by linarith⟩,
    (ratio_smooth hκ hd).sqrt (fun x => (h₀ x).ne'), hp, ?_, ?_, ?_, ?_⟩⟩
  · intro t
    refine lt_of_le_of_lt ?_ ((h κ hκ t).trans_le (min_le_left _ _))
    have h' := le_mul_of_one_le_right (abs_nonneg (c t - 1))
      (show 1 ≤ |c t + 1| by rw [abs_of_pos (by linarith [hp t])]; linarith [hp t])
    rw [← abs_mul, show (c t - 1) * (c t + 1) = clockRatio T κ t - 1 by
      rw [← he]; ring] at h'
    exact h'
  · intro t ht
    rw [he]
    exact ratio_flat hκ hd (by linarith)
  · intro t L hl ht
    rw [he]
    exact ratio_bound hκ hl ht
  intro t ht
  simp [c, ratio_one hκ (hδ.2.le.trans ht)]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Times on the two plateaus and the intervening interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t : ℝ} {h : ℝ → ℂ} {s : ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ}

namespace Pause

variable (C' : Pause T ε)

/-- Time with separate pauses for the two regular deformations (F l.587–601). -/
def tick (t : ℝ) := C'.rate t ^ 2 * t

theorem tick_smooth : ContDiff ℝ ∞ C'.tick := (C'.smooth.pow 2).mul contDiff_id

theorem tick_abs (t : ℝ) : |C'.tick t| = C'.rate t ^ 2 * |t| := by
  rw [tick, abs_mul, abs_of_nonneg (sq_nonneg _)]

theorem negative (ht : |t + T| < 2 * C'.span) :
    ∀ᶠ s in 𝓝 t, C'.tick s = -T := by
  have hc : Continuous (fun s : ℝ => |s + T|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  change |s + T| < 2 * C'.span at hs
  have h : s < 0 := by linarith [(abs_lt.mp hs).2, C'.radius.2, C'.pos]
  have he : abs (|s| - T) ≤ 2 * C'.span := by
    rw [abs_of_neg h, show -s - T = -(s + T) by ring, abs_neg]
    exact hs.le
  have hh := C'.stopped s he
  rw [abs_of_neg h, mul_neg] at hh
  exact (neg_neg _).symm.trans (congrArg Neg.neg hh)

theorem positive (ht : |t - T| < 2 * C'.span) :
    ∀ᶠ s in 𝓝 t, C'.tick s = T := by
  have hc : Continuous (fun s : ℝ => |s - T|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  change |s - T| < 2 * C'.span at hs
  have h : 0 < s := by linarith [(abs_lt.mp hs).1, C'.radius.2, C'.pos]
  have hh := C'.stopped s (by rw [abs_of_pos h]; exact hs.le)
  rwa [abs_of_pos h] at hh

theorem small_time (ht : |t| ≤ 3 * T) : |C'.tick t| ≤ 3 * T := by
  rw [C'.tick_abs]
  exact C'.bound _ _ (by linarith [C'.pos]) ht

theorem inner (ht : |t| ≤ T + C'.span) : C'.tick t ∈ Icc (-T) T := by
  apply abs_le.mp
  rw [C'.tick_abs]
  rcases le_or_gt |t| T with h | h
  · exact C'.bound _ _ le_rfl h
  exact (C'.stopped _ (by rw [abs_of_pos (sub_pos.mpr h)]; linarith [C'.radius.1])).le

theorem outside (ht : |t| < T / 2 ∨ 3 * T / 2 < |t|) :
    ∀ᶠ s in 𝓝 t, C'.tick s = s ∧ C'.rate s = 1 := by
  have hh : T / 2 < abs (|t| - T) := by
    rcases ht with h | h
    · exact lt_of_lt_of_le (by linarith : T / 2 < -(|t| - T)) (neg_le_abs _)
    exact lt_of_lt_of_le (by linarith : T / 2 < |t| - T) (le_abs_self _)
  have hc : Continuous (fun t : ℝ => abs (|t| - T)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with s hs
  have h := C'.fixed s (le_of_lt hs)
  exact ⟨by simp [tick, h], h⟩

end Pause

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A compactly supported depth correction with positive derivative -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t : ℝ} {g h : ℝ → ℂ} {p : ℂ} {f : ℝ → ℂ} {c : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {β : ℝ → ℝ} {η : ℝ}

/-- Change depth by the given factor on the central interval only
(F l.587–601). -/
def stretch (β : ℝ → ℝ) (c x : ℝ) := x + (c - 1) * (β x * x)

theorem stretch_one (β : ℝ → ℝ) : stretch β 1 = id := by
  funext x
  simp [stretch]

theorem Mask.stretched (q : Mask β η) (h : |x| ≤ η / 2) (c : ℝ) :
    stretch β c x = c * x := by
  rw [stretch, q.one _ h]
  ring

theorem Mask.unstretched (q : Mask β η) (h : η ≤ |x|) (c : ℝ) : stretch β c x = x := by
  simp [stretch, q.zero _ h]

theorem Mask.stretch_smooth (q : Mask β η) :
    ContDiff ℝ ∞ (uncurry (stretch β)) := by
  have h := q.smooth
  unfold uncurry stretch
  fun_prop

theorem Mask.forward (q : Mask β η) (R : ℝ) :
    ∃ ε > 0, ∀ c : ℝ, |c - 1| < ε → ∀ x ∈ Icc (-R) R, Forward (stretch β c) x := by
  let g := fun y => β y * y
  have hg : ContDiff ℝ ∞ g := q.smooth.mul contDiff_id
  have hd : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hh : ∀ᶠ c : ℝ in 𝓝 1, ∀ x ∈ Icc (-R) R, 0 < 1 + (c - 1) * deriv g x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun p : V => 1 + (p.1 - 1) * deriv g p.2) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (show 0 < 1 + (1 - 1) * deriv g x by simp))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨ε, hε, fun c hc x hx => ?_⟩
  have h₁ := (hasDerivAt_id' x).fun_add
    (((hg.differentiable (by simp)) x).hasDerivAt.const_mul (c - 1))
  have h₂ := h (show c ∈ ball (1 : ℝ) ε by rwa [mem_ball, Real.dist_eq]) x hx
  exact ⟨q.stretch_smooth.contDiffAt.comp (f := fun y => (c, y)) x (by fun_prop),
    h₁.deriv.symm ▸ h₂⟩

/-- Simultaneous choices of time and depth parameters. The interval
of the central model has endpoints at the two squared marked depths
with opposite signs (F l.587–601). -/
structure Timing (e η R : ℝ) where
  /-- Tolerance on the central rate. -/
  tolerance : ℝ
  /-- Time change. -/
  pause : Pause (e ^ 2) tolerance
  /-- Spatial cutoff. -/
  cutoff : ℝ → ℝ
  mask : Mask cutoff η
  small : η < R
  narrow : 4 * e < η
  pos : 0 < e
  forward : ∀ t, ∀ x ∈ Icc (-R) R, Forward (stretch cutoff (pause.rate t)) x

theorem timing (he : 0 < e) (hn : 4 * e < η) (hr : η < R) :
    Nonempty (Timing e η R) := by
  obtain ⟨β, hβ⟩ := mask (show 0 < η by linarith)
  obtain ⟨ε, hε, h⟩ := hβ.forward R
  obtain ⟨q⟩ := pause (sq_pos_of_pos he) hε
  exact ⟨⟨ε, q, β, hβ, hr, hn, he, fun t => h _ (q.small t)⟩⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The depth adjustment on an entire level -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {z : ℂ} {f : ℝ → ℂ} {l R : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {z : V} {η : ℝ}

namespace Timing

variable (Z : Timing e η R)

/-- Adjust depth simultaneously with the time change (F l.587–601). -/
def move (t : ℝ) := stretch Z.cutoff (Z.pause.rate t)

theorem smooth : ContDiff ℝ ∞ (uncurry Z.move) :=
  Z.mask.stretch_smooth.comp (f := fun z : V => (Z.pause.rate z.1, z.2))
    ((Z.pause.smooth.comp contDiff_fst).prodMk contDiff_snd)

theorem mono (t : ℝ) : StrictMonoOn (Z.move t) (Icc (-R) R) := Forward.mono (Z.forward t)

theorem fixed (t : ℝ) (hx : η ≤ |x|) : Z.move t x = x := Z.mask.unstretched hx _

theorem closed (t : ℝ) : MapsTo (Z.move t) (Icc (-R) R) (Icc (-R) R) := by
  have hr : 0 < R := by linarith [Z.pos, Z.narrow, Z.small]
  intro x hx
  have h := (Z.mono t).monotoneOn
  have hl := h (left_mem_Icc.mpr (neg_le_self hr.le)) hx hx.1
  have hu := h hx (right_mem_Icc.mpr (neg_le_self hr.le)) hx.2
  rw [Z.fixed t (by rw [abs_neg, abs_of_pos hr]; exact Z.small.le)] at hl
  rw [Z.fixed (x := R) t (by rw [abs_of_pos hr]; exact Z.small.le)] at hu
  exact ⟨hl, hu⟩

theorem interior (hl : a < -η) (hu : η < b) (hs : Icc a b ⊆ Icc (-R) R)
    (t : ℝ) : MapsTo (Z.move t) (Ioo a b) (Ioo a b) := by
  intro x hx
  have h := hs (Ioo_subset_Icc_self hx)
  have hab := hx.1.le.trans hx.2.le
  have h₁ := Z.mono t (hs (left_mem_Icc.mpr hab)) h hx.1
  have h₂ := Z.mono t h (hs (right_mem_Icc.mpr hab)) hx.2
  rw [Z.fixed t (by linarith [neg_le_abs a])] at h₁
  rw [Z.fixed t (hu.le.trans (le_abs_self b))] at h₂
  exact ⟨h₁, h₂⟩

theorem linear (t : ℝ) (hx : x ^ 2 ≤ 3 * e ^ 2) :
    x ∈ Icc (-R) R ∧ Z.move t x = Z.pause.rate t * x := by
  have h : |x| ≤ 2 * e := by
    apply le_of_sq_le_sq _ (by linarith [Z.pos])
    rw [sq_abs]
    nlinarith [sq_nonneg e]
  exact ⟨abs_le.mp (by linarith [Z.narrow, Z.small, Z.pos]),
    Z.mask.stretched (by linarith [Z.narrow]) _⟩

theorem sq_iff (ht : |t| ≤ 3 * e ^ 2) (hx : x ∈ Icc (-R) R) :
    Z.move t x ^ 2 = Z.pause.tick t ↔ x ^ 2 = t := by
  have ht' := (le_abs_self t).trans ht
  constructor
  · intro h
    let y := Z.move t x / Z.pause.rate t
    have hy : y ^ 2 = t := by
      dsimp only [y]
      rw [div_pow, h, Pause.tick, mul_comm]
      exact mul_div_cancel_right₀ t (pow_ne_zero _ (Z.pause.increasing t).ne')
    obtain ⟨hy', he⟩ := Z.linear t (hy.le.trans ht')
    rw [show Z.pause.rate t * y = Z.move t x from
      mul_div_cancel₀ _ (Z.pause.increasing t).ne'] at he
    exact ((Z.mono t).injOn hy' hx he) ▸ hy
  intro h
  rw [(Z.linear t (h.le.trans ht')).2, mul_pow, h]
  rfl

end Timing

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Crossings under a simultaneous change of time and depth -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {s r : ℝ} {R : ℝ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {G : ℝ → ℝ → ℂ} {φ : ℝ → ℝ} {H : ℝ → ℝ → ℂ} {z : V} {η : ℝ}

namespace Timing

variable (Z : Timing e η R)

theorem paired_iff (ht : |t| ≤ 3 * e ^ 2) (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    paired (Z.pause.tick t) (Z.move t x) (Z.move t y) ↔ paired t x y := by
  rw [paired, paired, (Z.mono t).injOn.eq_iff hx hy, Z.sq_iff ht hx]
  refine or_congr Iff.rfl (and_congr_right fun he => ?_)
  have h₀ := he.le.trans ((le_abs_self t).trans ht)
  obtain ⟨hn, hn'⟩ := Z.linear (x := -x) t (by rwa [neg_sq])
  have hh : Z.move t (-x) = - Z.move t x := by
    rw [hn', (Z.linear t h₀).2, mul_neg]
  rw [← hh, (Z.mono t).injOn.eq_iff hy hn]

theorem level (ht : |t| ≤ 3 * e ^ 2) (hf : Level f (Z.pause.tick t) R) :
    Level (f ∘ Z.move t) t R := by
  apply hf.pre (φ := Z.move t) (Z.forward t) (Z.closed t) _ (fun _ hx _ hy => Z.paired_iff ht hx hy)
  intro x hx
  obtain ⟨h, h₀⟩ := Z.linear (x := 0) t (by simpa using
    (show 0 ≤ 3 * e ^ 2 by positivity))
  rw [mul_zero] at h₀
  exact and_congr (by simp [Pause.tick, (Z.pause.increasing t).ne'])
    (by simpa only [h₀] using (Z.mono t).injOn.eq_iff hx h)

end Timing

namespace Region

variable {D : Region G R r U}

theorem Stage.adjust (Z : Timing e D.width R) (ht : |t| ≤ 3 * e ^ 2)
    (h : D.Stage H t (Z.pause.tick t)) :
    D.Stage (fun s => H s ∘ Z.move s) t t := by
  refine ⟨?_, Z.level ht h.level, ⟨?_, ?_⟩⟩
  · intro x hx
    exact (h.smooth _ (Z.closed t hx)).comp (f := fun z : V => (z.1, Z.move z.1 z.2)) (t, x)
      (contDiffAt_fst.prodMk Z.smooth.contDiffAt)
  · exact h.confined.inside.comp (Z.interior D.lo.2 D.hi.1
      (D.closingArc.subset.trans Ioo_subset_Icc_self) t)
  intro x hx
  rw [comp_apply, Z.fixed t (le_of_not_ge fun e => hx (D.core e)), h.confined.outer x hx]

end Region

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
