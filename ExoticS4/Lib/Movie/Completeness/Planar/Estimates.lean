module

public import ExoticS4.Lib.Movie.Completeness.Planar.Contraction
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-! # Uniform estimates for a decreasing function (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {t r : ℝ} {x y p w : V} {f : V → V}
local notation "E" => (V × V)
variable {a b : ℝ} {F G : V → ℝ} {v : V} {q : ℝ}

/-! ## Uniform decrease directions for piecewise smooth functions -/

section

/-- A lower bound for the decrease on all short segments starting nearby
and pointing in nearby directions (F l.587–601). -/
def Rate (F : V → ℝ) (x v : V) (q : ℝ) : Prop :=
  ∀ᶠ p : (E × ℝ) in 𝓝 ((x, v), 0), 0 < p.2 →
    F (p.1.1 + p.2 • p.1.2) ≤ F p.1.1 - q * p.2

/-- Directions in which the function is strictly decreasing (F l.587–601). -/
def descent (F : V → ℝ) (x : V) : Set V := {v | ∃ q > 0, Rate F x v q}

namespace Rate

theorem mono (h : Rate F x v q) (ha : a ≤ q) : Rate F x v a := by
  filter_upwards [h] with y hy hp
  exact (hy hp).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ha hp.le) _)

theorem nearby (h : Rate F x v q) : ∀ᶠ y : E in 𝓝 (x, v), Rate F y.1 y.2 q :=
  (show ContinuousAt (fun y : E => (y, (0 : ℝ))) (x, v) by
    fun_prop).eventually (eventually_eventually_nhds.mpr h)

theorem along {γ : ℝ → V} (h : Rate F (γ t) v q) (d : HasDerivAt γ v t) :
    ∀ᶠ s in 𝓝[>] t, F (γ s) ≤ F (γ t) - q * (s - t) := by
  have h₁ : Tendsto (fun s => ((γ t, slope γ t s), s - t)) (𝓝[>] t) (𝓝 ((γ t, v), 0)) :=
    (tendsto_const_nhds.prodMk_nhds (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))).prodMk_nhds
      (by simpa using! ((tendsto_id.sub_const t).mono_left (nhdsWithin_le_nhds
        (s := Ioi t) (a := t))))
  filter_upwards [h₁.eventually h, self_mem_nhdsWithin] with s hs ht
  have hp : 0 < s - t := sub_pos.mpr ht
  simpa only [slope_def_module, smul_inv_smul₀ hp.ne', add_sub_cancel] using hs hp

theorem convex_combination (h : Rate F x v q) (h' : Rate F x w q)
    (ha : 0 < a) (hb : 0 < b) (he : a + b = 1) :
    Rate F x (a • v + b • w) q := by
  let d := fun p : E × ℝ => p.1.2 - (a • v + b • w)
  let H := fun p : E × ℝ => ((p.1.1, v + d p), a * p.2)
  let K := fun p : E × ℝ => ((p.1.1 + (a * p.2) • (v + d p), w + d p), b * p.2)
  let p₀ : E × ℝ := ((x, a • v + b • w), 0)
  have hH : Tendsto H (𝓝 p₀) (𝓝 ((x, v), 0)) :=
    (show Continuous H by unfold H d; fun_prop).tendsto' _ _ (by simp [H, d, p₀])
  have hK : Tendsto K (𝓝 p₀) (𝓝 ((x, w), 0)) :=
    (show Continuous K by unfold K d; fun_prop).tendsto' _ _ (by simp [K, d, p₀])
  filter_upwards [hH.eventually h, hK.eventually h'] with p hh hk hp
  have h₁ := hh (mul_pos ha hp)
  have h₂ := hk (mul_pos hb hp)
  dsimp only [H, K] at h₁ h₂
  have h₃ : p.1.1 + (a * p.2) • (v + d p) + (b * p.2) • (w + d p) =
      p.1.1 + p.2 • p.1.2 := by
    rw [add_assoc, mul_comm a, mul_comm b, mul_smul, mul_smul, ← smul_add,
      smul_add a, smul_add b, add_add_add_comm, ← add_smul, he, one_smul]
    simp [d]
  rw [h₃] at h₂
  linarith [congrArg (fun t => q * t * p.2) he]

end Rate

theorem descent_convex (F : V → ℝ) (x : V) : Convex ℝ (descent F x) := by
  rintro v ⟨r, hr, hv⟩ w ⟨s, hs, hw⟩ a b ha hb he
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_add] at he
    rw [he, zero_smul, zero_add, one_smul]
    exact ⟨s, hs, hw⟩
  rcases hb.eq_or_lt with rfl | hb
  · simp only [add_zero] at he
    rw [he, zero_smul, add_zero, one_smul]
    exact ⟨r, hr, hv⟩
  exact ⟨min r s, lt_min hr hs, (hv.mono (min_le_left _ _)).convex_combination
    (hw.mono (min_le_right _ _)) ha hb he⟩

end

/-! ## Local tests for a function with two smooth representatives -/

section

namespace Rate

private theorem smaller {g : ℝ → ℝ} (hd : HasDerivAt g a t) (ha : a < -q) :
    ∀ᶠ s in 𝓝[>] t, g s < g t - q * (s - t) := by
  filter_upwards [(hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually
    (gt_mem_nhds ha), self_mem_nhdsWithin] with s hs hst
  have h : slope g t s < -q := hs
  rw [slope_def_field] at h
  linarith [(div_lt_iff₀ (sub_pos.mpr (show t < s from hst))).mp h]

private theorem decrease {H g : ℝ → ℝ} (hc : ContinuousAt H t) (hd : HasDerivAt g a t)
    (ha : a < -q) : ∀ᶠ s in 𝓝[>] t, H s = g s → H s < H t - q * (s - t) := by
  by_cases h : H t = g t
  · filter_upwards [smaller hd ha] with s hs he
    rwa [he, h]
  filter_upwards [((hc.sub hd.continuousAt).eventually_ne (sub_ne_zero.mpr h)).filter_mono
    nhdsWithin_le_nhds] with s hs
  exact fun he => False.elim (hs (sub_eq_zero.mpr he))

variable {J : V → ℝ}

theorem segment (hb : 0 < b)
    (h : ∀ s ∈ Icc 0 b, let y := x + s • v
      ContinuousAt F y ∧ DifferentiableAt ℝ G y ∧ DifferentiableAt ℝ J y ∧
      fderiv ℝ G y v < -q ∧ fderiv ℝ J y v < -q ∧ (F y = G y ∨ F y = J y)) :
    F (x + b • v) ≤ F x - q * b := by
  let γ := fun s : ℝ => x + s • v
  have hd (s : ℝ) : HasDerivAt γ v s := by
    simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add x)
  let H := fun s => F (γ s) + q * s
  have hc : ContinuousOn H (Icc 0 b) := fun s hs =>
    (((h s hs).1.comp (f := γ) (hd s).continuousAt).add ((continuousAt_const (y := q)).mul
      continuousAt_id)).continuousWithinAt
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hc
  rcases hs.2.eq_or_lt with rfl | hl
  · have h₀ : H s ≤ H 0 := hm (left_mem_Icc.mpr hb.le)
    simp only [H, γ, zero_smul, add_zero, mul_zero] at h₀
    linarith
  obtain ⟨h₀, h₁, h₂, h₃, h₄, _⟩ := h s hs
  have H₀ : ContinuousAt (F ∘ γ) s := h₀.comp (f := γ) (hd s).continuousAt
  have e : ∀ᶠ t in 𝓝[>] s, H t < H s := by
    filter_upwards [decrease H₀ (h₁.hasFDerivAt.comp_hasDerivAt s (hd s)) h₃,
      decrease H₀ (h₂.hasFDerivAt.comp_hasDerivAt s (hd s)) h₄,
      self_mem_nhdsWithin, (gt_mem_nhds hl : Iio b ∈ 𝓝 s) |> mem_nhdsWithin_of_mem_nhds]
      with t ht ht' hst htb
    have e := (h t ⟨hs.1.trans (le_of_lt hst), le_of_lt htb⟩).2.2.2.2.2.elim ht ht'
    simp only [H, comp_apply] at e ⊢
    linarith
  obtain ⟨t, hlt, hgt, htb⟩ := (e.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl))))).exists
  exact False.elim (hlt.not_ge (hm ⟨hs.1.trans (le_of_lt hgt), le_of_lt htb⟩))

end Rate

end

/-! ## Testing the cone of decreasing directions -/

section

theorem descent_of_pieces {J : V → ℝ} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt F y)
    (he : ∀ᶠ y in 𝓝 x, F y = G y ∨ F y = J y) (hG : ContDiffAt ℝ ∞ G x)
    (hJ : ContDiffAt ℝ ∞ J x) (dG : fderiv ℝ G x v < 0) (dJ : fderiv ℝ J x v < 0) :
    v ∈ descent F x := by
  obtain ⟨q, hq, h₁⟩ := exists_between (lt_min (neg_pos.mpr dG) (neg_pos.mpr dJ))
  have h₂ (K : V → ℝ) (hK : ContDiffAt ℝ ∞ K x) (dK : q < -fderiv ℝ K x v) :
      ∀ᶠ p : E in 𝓝 (x, v), DifferentiableAt ℝ K p.1 ∧ fderiv ℝ K p.1 p.2 < -q := by
    have hd : ContinuousAt (fun p : E => fderiv ℝ K p.1 p.2) (x, v) :=
      ((hK.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_apply continuousAt_snd
    exact ((continuousAt_fst (p := (x, v))).eventually
      (((hK.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ h => h.differentiableAt (by simp))).and
      (hd.eventually (gt_mem_nhds (by change fderiv ℝ K x v < -q; linarith)))
  let B (p : E) := ContinuousAt F p.1 ∧ DifferentiableAt ℝ G p.1 ∧ DifferentiableAt ℝ J p.1 ∧
    fderiv ℝ G p.1 p.2 < -q ∧ fderiv ℝ J p.1 p.2 < -q ∧ (F p.1 = G p.1 ∨ F p.1 = J p.1)
  have hB : ∀ᶠ p in 𝓝 (x, v), B p := by
    filter_upwards [h₂ G hG (lt_min_iff.mp h₁).1, h₂ J hJ (lt_min_iff.mp h₁).2,
      (continuousAt_fst (p := (x, v))).eventually (hc.and he)] with y hy hz h
    exact ⟨h.1, hy.1, hz.1, hy.2, hz.2, h.2⟩
  let Z := fun (p : E × ℝ) (s : ℝ) => (p.1.1 + (s * p.2) • p.1.2, p.1.2)
  have hu : ∀ᶠ p in 𝓝 ((x, v), 0), ∀ s ∈ Icc (0 : ℝ) 1, B (Z p s) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    exact ((show Continuous (uncurry Z) by unfold uncurry Z; fun_prop).tendsto'
      (((x, v), 0), s) (x, v) (by simp [uncurry, Z])).eventually hB
  refine ⟨q, hq, ?_⟩
  filter_upwards [hu] with p hp hb
  apply Rate.segment (G := G) (J := J) hb
  intro s hs
  have h := hp (s / p.2) ⟨div_nonneg hs.1 hb.le, (div_le_one hb).mpr hs.2⟩
  simpa only [Z, div_mul_cancel₀ _ hb.ne'] using! h

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {u t : ℝ} {x y p z w : V} {f : V → V}
local notation "E" => (V × V)
variable {a b : ℝ} {F : V → ℝ} {v : V} {q : ℝ}

/-! ## Trapping regions around a singular arc -/

section

/-- A continuous measure of distance to the branch point with compact
small sublevel sets (F l.587–601). -/
structure Gauge (p : V) where
  /-- Value on the plane. -/
  value : V → ℝ
  continuous : Continuous value
  center : value p = 0
  positive : ∀ x, x ≠ p → 0 < value x
  /-- Highest level used for trapping. -/
  top : ℝ
  pos : 0 < top
  compact : IsCompact {x | value x ≤ top}

/-- A vector field on the moving planes with the correct velocities on
the sheets. At height zero it contracts a punctured neighborhood (F l.587–601). -/
structure Driver (f : V → V) (R : ℝ) where
  /-- Measure controlling convergence. -/
  gauge : Gauge (f 0)
  /-- Velocity in planes indexed by physical height. -/
  field : S → V
  smooth : ∀ y : S, y ≠ (0, f 0) → ContDiffAt ℝ ∞ field y
  follows : ∀ z ∈ square R, z ≠ 0 → field (trace f z) = fderiv ℝ f z (velocity z)
  inward : ∀ x, x ≠ f 0 → gauge.value x ≤ gauge.top →
    field (0, x) ∈ descent gauge.value x

namespace Gauge

variable (D : Gauge p)

/-- A compact region on which there is a uniform rate of decrease (F l.587–601). -/
def shell (a b : ℝ) := {x | D.value x ∈ Icc a b}

theorem shell_compact (hb : b ≤ D.top) (a : ℝ) : IsCompact (D.shell a b) :=
  D.compact.of_isClosed_subset (isClosed_Icc.preimage D.continuous)
    (fun _ hx => hx.2.trans hb)

theorem small {ε : ℝ} (he : 0 < ε) :
    ∃ a > 0, ∀ x, D.value x ≤ a → dist x p < ε := by
  have h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ {x | D.value x ≤ D.top},
      D.value x ≤ a → dist x p < ε := by
    apply D.compact.eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x = p
    · subst x
      filter_upwards [(continuousAt_snd (p := ((0 : ℝ), p))).eventually
        (ball_mem_nhds p he)] with y hy
      exact fun _ => hy
    have h₁ : (0 : ℝ) < D.value x := D.positive _ hx
    filter_upwards [continuousAt_fst.eventually_lt (D.continuous.continuousAt.comp
      (continuousAt_snd (p := ((0 : ℝ), x)))) h₁] with y hy
    exact fun h => False.elim (hy.not_ge h)
  obtain ⟨a, ⟨ha, h₁⟩, h₂⟩ :=
    (h.and (eventually_mem_set.mpr (gt_mem_nhds D.pos)) |>.filter_mono (nhdsWithin_le_nhds
      (s := Ioi 0)) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨a, h₂, fun x hx => ha x (hx.trans h₁.le) hx⟩

end Gauge

end

/-! ## A comparison estimate with an inner stopping level -/

section

namespace Rate

theorem bound {γ : ℝ → V} (hF : Continuous F) (hγ : Continuous γ)
    (h₀ : F (γ u) ≤ b) (ha : a ≤ b) (hq : 0 < q)
    (h : ∀ t ≥ u, F (γ t) ∈ Icc a b →
      ∃ v, HasDerivAt γ v t ∧ Rate F (γ t) v q)
    (ht : u ≤ t) : F (γ t) ≤ max a (b - q * (t - u)) := by
  let K := {s | F (γ s) ≤ max a (b - q * (s - u))}
  have hc : IsClosed K :=
    isClosed_le (hF.comp hγ) (continuous_const.max (by fun_prop))
  have hk : u ∈ K := by
    change F (γ u) ≤ _
    simp only [sub_self, mul_zero, sub_zero]
    exact h₀.trans (le_max_right _ _)
  refine (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    hk ?_ (right_mem_Icc.mpr ht)
  intro s hs hK
  have h₁ : F (γ s) ≤ max a (b - q * (s - u)) := hK (right_mem_Icc.mpr hs.1)
  rcases lt_or_ge (F (γ s)) a with hy | hy
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hF.comp hγ).continuousAt.eventually
      (gt_mem_nhds hy))] with z hz
    exact (le_of_lt hz).trans (le_max_left _ _)
  have h₂ : F (γ s) ≤ b := h₁.trans (max_le ha
    (sub_le_self _ (mul_nonneg hq.le (sub_nonneg.mpr hs.1))))
  obtain ⟨v, hv, he⟩ := h s hs.1 ⟨hy, h₂⟩
  filter_upwards [he.along hv, self_mem_nhdsWithin] with z hz hsz
  rcases le_max_iff.mp h₁ with h' | h'
  · exact hz.trans ((sub_le_self _ (mul_nonneg hq.le (sub_nonneg.mpr
      (le_of_lt hsz)))).trans (h'.trans (le_max_left _ _)))
  exact hz.trans (le_max_of_le_right (by linarith))

end Rate

end

/-! ## Uniform bounds on compact sets of levels -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R)

theorem uniform (ha : 0 < a) (hb : b ≤ D.gauge.top) :
    ∃ q > 0, ∀ t : ℝ, |t| ≤ q → ∀ x ∈ D.gauge.shell a b,
      Rate D.gauge.value x (D.field (t, x)) q := by
  have h : ∀ᶠ z : V in 𝓝 0, ∀ x ∈ D.gauge.shell a b,
      Rate D.gauge.value x (D.field (z.1, x)) z.2 := by
    apply (D.gauge.shell_compact hb a).eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ f 0 := fun he => ha.not_ge (hx.1.trans_eq
      ((congrArg _ he).trans D.gauge.center))
    obtain ⟨q, hq, hv⟩ := D.inward _ hn (hx.2.trans hb)
    have hc : ContinuousAt (fun y : E => (y.2, D.field (y.1.1, y.2))) (0, x) :=
      continuousAt_snd.prodMk ((D.smooth (0, x)
        (fun he => hn (congrArg Prod.snd he))).continuousAt.comp
        (f := fun y : E => (y.1.1, y.2)) (continuousAt_fst.fst.prodMk continuousAt_snd))
    filter_upwards [hc.eventually hv.nearby,
      (continuousAt_fst (p := ((0 : V), x))).snd.eventually (gt_mem_nhds hq)] with y hy hy'
    exact hy.mono (le_of_lt hy')
  obtain ⟨d, hd, h₁⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨d / 2, half_pos hd, fun t ht => h₁ (show (t, d / 2) ∈ ball (0 : V) d from ?_)⟩
  rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (half_pos hd)]
  exact max_lt (ht.trans_lt (half_lt_self hd)) (half_lt_self hd)

theorem boundary (h : Kink f (square R)) (hR : 0 < R) :
    ∃ b > 0, b ≤ D.gauge.top ∧ ∀ w : V, |w.1| ≤ b → ‖w‖ = R → b < D.gauge.value (f w) := by
  have hp : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ w ∈ {w : V | ‖w‖ = R},
      |w.1| ≤ b → b < D.gauge.value (f w) := by
    have hc : IsCompact {w : V | ‖w‖ = R} :=
      (square_compact R).of_isClosed_subset (isClosed_eq continuous_norm continuous_const)
        (fun _ he => le_of_eq he)
    apply hc.eventually_forall_of_forall_eventually
    intro w hw
    change ‖w‖ = R at hw
    by_cases he : w.1 = 0
    · have hn : f w ≠ f 0 := by
        intro he'
        have h₀ : (0 : V) ∈ square R := mem_of_mem_nhds (square_mem hR)
        have e := related_norm ((h.same w hw.le 0 h₀).mp ⟨he', he⟩)
        exact hR.ne (norm_zero.symm.trans (e.symm.trans hw))
      have h₁ := D.gauge.continuous.continuousAt.comp (h.smooth _ hw.le).continuousAt
      filter_upwards [(continuousAt_fst (p := ((0 : ℝ), w))).eventually_lt
        (h₁.comp (g := D.gauge.value ∘ f) continuousAt_snd)
          (D.gauge.positive (f w) hn)] with _ hy
      exact fun _ => hy
    filter_upwards [(continuousAt_fst (p := ((0 : ℝ), w))).eventually_lt
      continuousAt_snd.fst.abs (abs_pos.mpr he)] with _ hy
    exact fun ht => False.elim (hy.not_ge ht)
  obtain ⟨b, ⟨h₁, h₂⟩, h₃⟩ :=
    (hp.and (eventually_mem_set.mpr (gt_mem_nhds D.gauge.pos)) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨b, h₃, le_of_lt h₂, fun w hw he => h₁ w he hw⟩

end Driver

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
variable {u t r : ℝ} {x y p z : V} {f : V → V}
local notation "E" => (V × V)
variable {a c : ℝ} {X : E → V} {F : V → ℝ}

/-! ## The prescribed part of a moving plane -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R)

/-- Height after transporting for time `u` (F l.587–601). -/
def level (u t : ℝ) : ℝ := Real.exp (-u) ^ 2 * t

theorem level_le (hu : 0 ≤ u) (t : ℝ) : |level u t| ≤ |t| := by
  have hp := Real.exp_pos (-u)
  have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  rw [level, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)

/-- The sheets to be followed, including both lifts along the moving
crossing (F l.587–601). -/
def protectedSheets (f : V → V) (R r : ℝ) : Set E :=
  {p | ∃ z ∈ square R, z.1 = level p.1.1 p.1.2 ∧ f z = p.2 ∧ r ≤ ‖contract (-p.1.1) z‖}

theorem closed_sheets (h : Kink f (square R)) (r : ℝ) :
    IsClosed (protectedSheets f R r) := by
  let : CompactSpace (square R) := isCompact_iff_compactSpace.mp (square_compact R)
  have hc : Continuous (fun z : square R => f z) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt)
  let K := {p : E × square R | p.2.val.1 = level p.1.1.1 p.1.1.2 ∧
    f p.2 = p.1.2 ∧ r ≤ ‖contract (-p.1.1.1) p.2‖}
  have hK : IsClosed K :=
    (isClosed_eq (by fun_prop) (by unfold level; fun_prop)).inter
      ((isClosed_eq (hc.comp continuous_snd) continuous_fst.snd).inter
        (isClosed_le continuous_const (smooth_contract.continuous.comp
          (f := fun p : E × square R => (-p.1.1.1, p.2.val)) (by fun_prop)).norm))
  have he : protectedSheets f R r = Prod.fst '' K := by
    ext p
    constructor
    · rintro ⟨z, hz, he⟩; exact ⟨(p, ⟨z, hz⟩), he, rfl⟩
    rintro ⟨⟨y, z⟩, hy, rfl⟩
    exact ⟨z, z.property, hy⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hK

theorem punctured (h : Kink f (square R)) (hr : 0 < r)
    {y : E} (hy : y ∈ protectedSheets f R r) :
    (level y.1.1 y.1.2, y.2) ≠ ((0, f 0) : S) := by
  obtain ⟨z, hz, ht, he, hm⟩ := hy
  intro hn
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have h₀ : (0 : V) ∈ square R := (norm_zero.le.trans hR)
  have e := related_norm ((h.same z hz 0 h₀).mp
    ⟨he.trans (congrArg Prod.snd hn), ht.trans (congrArg Prod.fst hn)⟩)
  rw [norm_eq_zero.mp (e.trans norm_zero), contract_origin, norm_zero] at hm
  exact hr.not_ge hm

end Driver

end

/-! ## Cutting the velocity off away from the moving sheets -/

section

namespace Driver

variable {R : ℝ} (D : Driver f R)

open scoped Manifold

/-- In the annuli away from the center the transport uses the given
velocity, eventually on every fixed annulus (F l.587–601). -/
def Matches (a : ℝ) (T : Transport f R r) : Prop :=
  ∀ u t : ℝ, |t| ≤ R → ∀ x ∈ D.gauge.shell (min a (Real.exp (-u))) D.gauge.top,
    T.field ((u, t), x) = D.field (level u t, x)

theorem exists_transport (h : Kink f (square R)) (ha : 0 < a) (hr : 0 < r) :
    ∃ T : Transport f R r, D.Matches a T := by
  let K := Icc (-R) R ×ˢ (f '' square R ∪ {x | D.gauge.value x ≤ D.gauge.top})
  have hk : IsCompact K := isCompact_Icc.prod (((square_compact R).image_of_continuousOn
    (f := f) (fun _ hx => (h.smooth _ hx).continuousAt.continuousWithinAt)).union D.gauge.compact)
  let A := {p : E | p ∈ protectedSheets f R r ∨ min a (Real.exp (-p.1.1)) ≤ D.gauge.value p.2}
  have hA : IsClosed A := (closed_sheets h r).union (isClosed_le (by fun_prop)
    (D.gauge.continuous.comp continuous_snd))
  let W : E → S := fun y => (level y.1.1 y.1.2, y.2)
  have hw : ContDiff ℝ ∞ W := by unfold W level; fun_prop
  let O := W ⁻¹' ({(0, f 0)}ᶜ)
  have ho : IsOpen O := isClosed_singleton.isOpen_compl.preimage hw.continuous
  have hs : A ⊆ O := by
    rintro y (hy | hy)
    · exact punctured h hr hy
    intro he
    have h₁ : y.2 = f 0 := congrArg Prod.snd (show W y = _ from he)
    rw [h₁, D.gauge.center] at hy
    exact (lt_min ha (Real.exp_pos _)).not_ge hy
  obtain ⟨β, hβ, _, ht, he⟩ := hA.exists_contMDiff_tsupport_subset_eq_one_iff
    (I := 𝓘(ℝ, E)) ho hs
  obtain ⟨γ, hγ, _, h₀, hc, _⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  let X : E → V := fun y => γ (y.1.2, y.2) • β y • D.field (W y)
  have hX : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · exact ((hγ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt).smul
        (hβ.contDiff.contDiffAt.smul ((D.smooth _ (ht hy)).comp y hw.contDiffAt))
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hy] with z hz
    simp only [X, image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]
  obtain ⟨P⟩ := Evolution.exists_all hX ⟨_, hc.isCompact, fun u t x hx => by
    simp only [X, image_eq_zero_of_notMem_tsupport hx, zero_smul]⟩
  have eq (u t : ℝ) (x : V) (hk : (t, x) ∈ K) (ha : ((u, t), x) ∈ A) :
      X ((u, t), x) = D.field (level u t, x) := by
    simp only [X, (he _).mp ha, (h₀ _ hk).self_of_nhds, one_smul, W]
  refine ⟨⟨X, hX, P, ?_⟩, fun u t hu x hx =>
    eq u t x ⟨abs_le.mp hu, Or.inr hx.2⟩ (Or.inr hx.1)⟩
  intro u _ z ht hz hm
  have hn : contract u z ≠ 0 := by
    intro h'
    have e := contract_inv u z
    rw [h', contract_origin] at e
    rw [← e, norm_zero] at hm
    exact hr.not_ge hm
  rw [eq u z.1 _ ⟨abs_le.mp ht, Or.inl (mem_image_of_mem _ hz)⟩
    (Or.inl ⟨_, hz, rfl, rfl, by rwa [contract_inv]⟩)]
  exact D.follows _ hz hn

end Driver

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {δ : ℝ} {u t r : ℝ} {x y z w : V} {f : V → V} {a b c L : ℝ} {F : V → ℝ} {v : V} {q : ℝ}

/-! ## Controlling the motion by the value on each plane -/

section

namespace Driver

variable {R : ℝ} {D : Driver f R} {T : Transport f R r}

theorem estimate (hT : D.Matches c T) (ht : |t| ≤ R) (h₀ : 0 < q)
    (hu : D.gauge.value (T.flow.move u t x) ≤ b)
    (ha : a ≤ b) (hb : b ≤ D.gauge.top)
    (hs : ∀ s ≥ u, min c (Real.exp (-s)) ≤ a ∧ |level s t| ≤ q)
    (hd : ∀ v : ℝ, |v| ≤ q → ∀ y ∈ D.gauge.shell a b,
      Rate D.gauge.value y (D.field (v, y)) q) (h : u ≤ L) :
    D.gauge.value (T.flow.move L t x) ≤ max a (b - q * (L - u)) := by
  have hc : Continuous (fun s => T.flow.move s t x) :=
    continuous_iff_continuousAt.mpr fun s => (T.flow.solves s trivial t x).continuousAt
  refine Rate.bound D.gauge.continuous hc hu ha h₀ ?_ h
  intro s hsu hy
  refine ⟨_, T.flow.solves s trivial t x, ?_⟩
  rw [hT s t ht _ ⟨(hs s hsu).1.trans hy.1, hy.2.trans hb⟩]
  exact hd _ (hs s hsu).2 _ hy

theorem stays (hT : D.Matches (b / 2) T) (ht : |t| ≤ R)
    (hb : 0 < b) (hb' : b ≤ D.gauge.top) (h₀ : 0 < q) (ht' : |t| ≤ q)
    (hd : ∀ v : ℝ, |v| ≤ q → ∀ y ∈ D.gauge.shell (b / 2) b,
      Rate D.gauge.value y (D.field (v, y)) q) (hx : D.gauge.value x ≤ b)
    (hu : 0 ≤ u) : D.gauge.value (T.flow.move u t x) ≤ b := by
  have h₁ : D.gauge.value (T.flow.move 0 t x) ≤ b := by rwa [T.flow.initial]
  exact (estimate hT ht h₀ h₁ (half_le_self hb.le) hb'
    (fun s hs => ⟨min_le_left _ _, (level_le hs _).trans ht'⟩) hd hu).trans
    (max_le (half_le_self hb.le) (sub_le_self _ (mul_nonneg h₀.le (sub_nonneg.mpr hu))))

theorem tends (hT : D.Matches c T)
    (hb : 0 < b) (hb' : b ≤ D.gauge.top) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ t : ℝ, |t| ≤ R → ∀ x, (∀ u ≥ 0, D.gauge.value (T.flow.move u t x) ≤ b) →
      dist (T.flow.move L t x) (f 0) < ε := by
  obtain ⟨a, ha, hs⟩ := D.gauge.small hε
  obtain ⟨q, hq, hd⟩ := D.uniform (lt_min ha hb) hb'
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ := (h₁.pow 2).mul_const R
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at h₂
  obtain ⟨u, hu⟩ := eventually_atTop.mp (((eventually_ge_atTop 0).and
    (h₁.eventually (gt_mem_nhds (lt_min ha hb)))).and (h₂.eventually (gt_mem_nhds hq)))
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (b / q + u)] with L hL he t ht x hx
  have h₃ (s : ℝ) (hs : u ≤ s) : min c (Real.exp (-s)) ≤ min a b ∧ |level s t| ≤ q := by
    obtain ⟨⟨_, h₄⟩, h₅⟩ := hu s hs
    refine ⟨(min_le_right _ _).trans (le_of_lt h₄), ?_⟩
    rw [level, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans (le_of_lt h₅)
  apply hs
  have h₄ : b ≤ (L - u) * q := (div_le_iff₀ hq).mp (le_sub_iff_add_le.mpr he)
  exact (estimate hT ht hq (hx u (hu u le_rfl).1.1) (min_le_right _ _) hb' h₃ hd hL).trans
    (max_le (min_le_left _ _) (by linarith))

end Driver

end

/-! ## From one local repair to a continuous replacement -/

section

/-- A single strong replacement in any prescribed small neighborhood,
with the same double points. No isotopy of the original singular arc
is required here (F l.587–601). -/
def Patchable (f : V → V) (R : ℝ) : Prop :=
  ∀ δ > 0, ∃ r < δ, ∃ P : Patch f R r, ∀ z ∈ square r, dist (P.g z) (f 0) < δ

variable {R : ℝ}

theorem Driver.contracts (D : Driver f R) (hR : 0 < R) (h : Kink f (square R))
    (hp : Patchable f R) :
    ∃ r, ∃ P : Patch f R r, ∃ T : Transport f R r, Contracts P T := by
  obtain ⟨b, hb, hb', he⟩ := D.boundary h hR
  obtain ⟨q, hq, hd⟩ := D.uniform (half_pos hb) hb'
  obtain ⟨δ, hδ, h₀⟩ := Metric.continuousAt_iff.mp (D.gauge.continuous.continuousAt
    (x := f 0)) b hb
  obtain ⟨r, hr, P, hP⟩ := hp _ (lt_min hδ (lt_min hq hb))
  obtain ⟨_, h₂⟩ := lt_min_iff.mp hr
  obtain ⟨T, hT⟩ := D.exists_transport h (half_pos hb) P.positive
  have hs (z : V) (hz : z ∈ square r) (u : ℝ) (hu : 0 ≤ u) :
      D.gauge.value (T.flow.move u z.1 (P.g z)) ≤ b := by
    have h' := h₀ ((hP z hz).trans_le (min_le_left _ _))
    rw [D.gauge.center, dist_zero_right, Real.norm_eq_abs] at h'
    exact Driver.stays hT ((square_fst hz).trans P.lt.le) hb hb' hq
      ((square_fst hz).trans (h₂.trans_le (min_le_left _ _)).le) hd
      (le_of_lt (lt_of_le_of_lt (le_abs_self _) h')) hu
  refine ⟨r, P, T, ?_, ?_⟩
  · intro u hu z hz w ht hw he'
    have h₃ : |w.1| ≤ b := by
      rw [ht]
      exact (Driver.level_le hu _).trans ((square_fst hz).trans
        (h₂.trans_le (min_le_right _ _)).le)
    exact (he _ h₃ hw).not_ge (he' ▸ hs _ hz _ hu)
  intro ε hε
  filter_upwards [Driver.tends hT hb hb' hε] with u hu z hz
  exact hu z.1 ((square_fst hz).trans P.lt.le) (P.g z) (hs z hz)

theorem replaceable_of_driver
    (H : ∀ f : V → V, (∃ O ∈ 𝓝 0, Kink f O) →
      ∃ R > 0, Kink f (square R) ∧ Nonempty (Driver f R) ∧ Patchable f R) :
    Replaceable := by
  intro f hf
  obtain ⟨R, hR, h, ⟨D⟩, hp⟩ := H f hf
  obtain ⟨r, P, T, hT⟩ := D.contracts hR h hp
  exact ⟨square R, square_mem hR, fun _ hε => hT.replacement h hε⟩

end

end ExoticS4.Movie.BranchEnd.Smoothing
