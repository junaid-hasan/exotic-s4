module

public import ExoticS4.Lib.Movie.Completeness.Planar.VectorField
public import TauCeti.Analysis.Analytic.Approximation

/-! # Analytic approximation away from the origin (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {u t : ℝ} {x y p z : V}

/-! ## Analytic approximation of planar parametrizations -/

section

namespace Arc

variable {g h : ℝ → V}

theorem approximate (hg : ContDiff ℝ ∞ g) {ε : ℝ → ℝ}
    (hc : Continuous ε) (he : ∀ t, 0 < ε t) :
    ∃ h : ℝ → V, AnalyticOnNhd ℝ h univ ∧ ∀ t,
      ‖h t - g t‖ < ε t ∧ ‖deriv h t - deriv g t‖ < ε t := by
  obtain ⟨u, hu, hv⟩ := (hg.fst.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    |>.exists_analyticOnNhd_abs_sub_lt hc he
  obtain ⟨v, hw, hz⟩ := (hg.snd.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    |>.exists_analyticOnNhd_abs_sub_lt hc he
  refine ⟨fun t => (u t, v t), fun t ht => (hu t ht).prod (hw t ht), fun t => ?_⟩
  have hd := ((hu t trivial).differentiableAt.hasDerivAt.prodMk
    (hw t trivial).differentiableAt.hasDerivAt).deriv
  have h' := (((hg.fst.differentiable (by simp) t).hasDerivAt).prodMk
    (hg.snd.differentiable (by simp) t).hasDerivAt).deriv
  change deriv g t = _ at h'
  rw [hd, h']
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff]
  exact ⟨⟨(hv t).1, (hz t).1⟩, (hv t).2, (hz t).2⟩

end Arc

end

/-! ## Changes flat to first order at the singular endpoint -/

section

namespace Arc

variable {h : ℝ → V} {H : V → V}

/-- A displacement smooth away from one end, with zero first derivative
at that end (F l.587–601). -/
structure Small (p : V) (H : V → V) : Prop where
  smooth : ∀ x, x ≠ p → ContDiffAt ℝ ∞ H x
  value : ∀ x, ‖H x‖ ≤ dist x p ^ 2
  bound : ∀ x, x ≠ p → ‖fderiv ℝ H x‖ ≤ dist x p ^ 2

namespace Small

theorem zero (h : Small p H) : H p = 0 := by
  simpa using h.value p

theorem derivative (h : Small p H) : HasFDerivAt H (0 : V →L[ℝ] V) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds p hc] with y hy
  change ‖H y - H p - 0‖ ≤ c * ‖y - p‖
  rw [h.zero, sub_zero, sub_zero, ← dist_eq_norm]
  exact (h.value y).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mem_ball.mp hy).le dist_nonneg)

theorem regular (h : Small p H) : ContDiff ℝ 1 H := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro x
    by_cases hx : x = p
    · rw [hx]; exact h.derivative.differentiableAt
    exact (h.smooth _ hx).differentiableAt (by simp)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = p
  · subst x
    rw [ContinuousAt, h.derivative.fderiv, tendsto_zero_iff_norm_tendsto_zero]
    have hc : Tendsto (fun x => dist x p ^ 2) (𝓝 p) (𝓝 0) :=
      (show Continuous (fun x => dist x p ^ 2) by fun_prop).tendsto' _ _ (by simp)
    apply squeeze_zero (fun _ => norm_nonneg _) _ hc
    intro x
    by_cases hx : x = p
    · rw [hx, h.derivative.fderiv, norm_zero]; exact sq_nonneg _
    exact h.bound _ hx
  exact (h.smooth x hx).continuousAt_fderiv (by simp)

end Small

end Arc

end

/-! ## Controlling approximation along an arc approaching a singular point -/

section

namespace Arc

variable {g h : ℝ → V} {K : Set V} {a b : ℝ} {T W : V → ℝ}

/-- Select a tolerance depending only on the arc coordinate, even when
the required precision increases without bound toward its end. -/
theorem tolerance (hp : ∀ t, g t ≠ p) (hc : Continuous g)
    (hW : ∀ x, x ≠ p → ContinuousAt W x ∧ 0 < W x) (hK : IsCompact K) (T : V → ℝ) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ x ∈ K,
      dist (g (T x)) p ≤ 2 * dist x p → ε (T x) ≤ W x := by
  let U := fun t => {a : ℝ | 0 < a ∧ ∀ x ∈ K, dist (g t) p ≤ 2 * dist x p → a ≤ W x}
  have h₁ (t : ℝ) : Convex ℝ (U t) := by
    rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb he
    refine ⟨convex_Ioi (0 : ℝ) hy hz ha hb he, fun x hx hm =>
      convex_Iic (W x) (hy' x hx hm) (hz' x hx hm) ha hb he⟩
  have h₂ (s : ℝ) : ∃ a, ∀ᶠ t in 𝓝 s, a ∈ U t := by
    let L := K ∩ {x | dist (g s) p / 2 ≤ 2 * dist x p}
    have hL : IsCompact L := hK.inter_right (isClosed_le continuous_const (by fun_prop))
    have hn : ∀ x ∈ L, x ≠ p := by
      intro x hx he
      have h' : dist (g s) p / 2 ≤ 2 * dist x p := hx.2
      rw [he, dist_self, mul_zero] at h'
      exact (half_pos (dist_pos.mpr (hp s))).not_ge h'
    obtain ⟨a, ha, h⟩ : ∃ a > 0, ∀ x ∈ L, a ≤ W x := by
      rcases L.eq_empty_or_nonempty with e | e
      · exact ⟨1, one_pos, by simp [e]⟩
      obtain ⟨x, hx, he⟩ := hL.exists_isMinOn e
        (show ContinuousOn W L from fun x hx => (hW _ (hn x hx)).1.continuousWithinAt)
      exact ⟨W x, (hW _ (hn x hx)).2, fun _ hz => he hz⟩
    refine ⟨a, ?_⟩
    filter_upwards [(hc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (half_lt_self (dist_pos.mpr (hp s))))] with t ht
    exact ⟨ha, fun x hx he => h x ⟨hx, (le_of_lt ht).trans he⟩⟩
  obtain ⟨ε, he⟩ := exists_continuous_forall_mem_convex_of_local_const h₁ h₂
  exact ⟨ε, ε.continuous, fun s => (he s).1, fun x => (he (T x)).2 x⟩

end Arc

end

/-! ## Bounds for a weighted change in arc coordinates -/

section

namespace Arc

variable {g h : ℝ → V} {a : ℝ} {T β : V → ℝ}

/-- Sufficient accuracy in the one-dimensional approximation (F l.587–601). -/
def accuracy (p : V) (T β : V → ℝ) (x : V) :=
  dist x p ^ 2 / (1 + ‖β x‖ + ‖β x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ β x‖)

theorem accuracy_pos (h : x ≠ p) : 0 < accuracy p T β x := by
  have hp := dist_pos.mpr h
  unfold accuracy
  positivity

theorem accuracy_continuous (p : V) (hT : ContDiffAt ℝ ∞ T x) (hβ : ContDiffAt ℝ ∞ β x) :
    ContinuousAt (accuracy p T β) x := by
  have h₁ := hT.continuousAt_fderiv (by simp)
  have h₂ := hβ.continuousAt_fderiv (by simp)
  have h₃ := hβ.continuousAt
  unfold accuracy
  exact (continuousAt_id.dist continuousAt_const |>.pow 2).div
    (((continuousAt_const.add h₃.norm).add (h₃.norm.mul h₁.norm)).add h₂.norm) (by positivity)

theorem weighted_bounds (hT : DifferentiableAt ℝ T x) (hβ : DifferentiableAt ℝ β x)
    (hd : DifferentiableAt ℝ g (T x))
    (hv : ‖g (T x)‖ ≤ accuracy p T β x)
    (he : ‖deriv g (T x)‖ ≤ accuracy p T β x) :
    ‖(β • (g ∘ T)) x‖ ≤ dist x p ^ 2 ∧ ‖fderiv ℝ (β • (g ∘ T)) x‖ ≤ dist x p ^ 2 := by
  let a := accuracy p T β x
  have ha : 0 ≤ a := (norm_nonneg _).trans hv
  have h : (1 + ‖β x‖ + ‖β x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ β x‖) * a =
      dist x p ^ 2 := by
    unfold a accuracy
    exact mul_div_cancel₀ _ (by positivity)
  constructor
  · rw [Pi.smul_apply', norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
      (by
        rw [← h]
        exact mul_le_mul_of_nonneg_right (by
          linarith [norm_nonneg (fderiv ℝ β x), mul_nonneg (norm_nonneg (β x))
            (norm_nonneg (fderiv ℝ T x))]) ha)
  rw [fderiv_smul hβ (hd.comp x hT), fderiv_comp x hd hT]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, comp_apply]
  rw [norm_deriv_eq_norm_fderiv] at he
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans ?_
  rw [← h]
  change ‖β x‖ * (a * _) + _ * a ≤ _
  nlinarith [mul_nonneg (norm_nonneg (β x)) ha]

end Arc

end

end ExoticS4.Movie.BranchEnd.Smoothing

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {u t r : ℝ} {x y p : V}

/-! ## A smooth cutoff on one side of a punctured arc -/

section

namespace Arc

variable {g h : ℝ → V} {K B : Set V} {a b : ℝ}

theorem cutoff (hk : IsCompact K) (hb : IsClosed B)
    (he : ∀ x ∈ K, x ∈ B → x = p) (hc : Continuous g)
    (T : V → ℝ) (hT : ∀ x, x ≠ p → ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ K, x ≠ p → g (T x) = x) :
    ∃ (β : V → ℝ) (C : Set V), IsCompact C ∧ β p = 0 ∧
      (∀ x, x ≠ p → ContDiffAt ℝ ∞ β x) ∧ (∀ x ∈ K, x ≠ p → β x = 1) ∧
      (∀ x ∈ B, β x = 0) ∧ (∀ x ∈ tsupport β, x ≠ p →
        x ∈ C ∧ dist (g (T x)) p ≤ 2 * dist x p) := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball p
  let U := {x | x ∉ B ∧ x ∈ ball p r ∧ dist (g (T x)) p < 2 * dist x p}
  have hU (x : V) (hx : x ≠ p) (hu : x ∈ U) : U ∈ 𝓝 x := by
    have h₁ := (hc.continuousAt.comp (hT _ hx).continuousAt).dist
      (continuousAt_const (y := p))
    exact inter_mem (hb.isOpen_compl.mem_nhds hu.1)
      (inter_mem (isOpen_ball.mem_nhds hu.2.1) (h₁.eventually_lt
        (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)) hu.2.2))
  have h₁ (x : V) (hx : x ≠ p) (hu : x ∈ K) : x ∈ U :=
    ⟨fun h => hx (he _ hu h), hr hu, by rw [hi _ hu hx]; linarith [dist_pos.mpr hx]⟩
  let A (x : V) := {t : ℝ | (x ∈ K → t = 1) ∧ (x ∉ U → t = 0)}
  have ha (x : V) (_ : x ∈ ({p}ᶜ : Set V)) : Convex ℝ (A x) := by
    rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ a b _ _ he
    constructor
    · intro h; rw [hu h, hv h, ← add_smul, he, one_smul]
    intro h; rw [hu' h, hv' h, smul_zero, smul_zero, add_zero]
  obtain ⟨γ, hγ⟩ := select_open isClosed_singleton.isOpen_compl A ha (by
    intro x hx
    by_cases hy : x ∈ K
    · exact ⟨fun _ => 1, (eventually_mem_set.mpr (hU _ hx (h₁ _ hx hy))).mono fun _ h =>
        ⟨contDiffAt_const, fun _ => rfl, fun h' => False.elim (h' h)⟩⟩
    exact ⟨fun _ => 0, (hk.isClosed.isOpen_compl.eventually_mem hy).mono fun _ h =>
      ⟨contDiffAt_const, fun h' => False.elim (h h'), fun _ => rfl⟩⟩)
  let β := fun x => if x = p then 0 else γ x
  have hβ (x : V) (hx : x ≠ p) : β x = γ x := ite_eq_right hx
  have h₂ : support β ⊆ U := by
    intro x hx
    by_cases he : x = p
    · exact False.elim (hx (ite_eq_left he))
    exact by_contra fun h => hx ((hβ x he).trans ((hγ _ he).2.2 h))
  refine ⟨β, closedBall p r, isCompact_closedBall _ _, ite_eq_left rfl, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => (hγ x hx).1.congr_of_eventuallyEq
      ((eventually_ne_nhds hx).mono hβ)
  · exact fun x hx hn => (hβ x hn).trans ((hγ _ hn).2.1 hx)
  · intro x hx
    by_contra hn
    exact (h₂ hn).1 hx
  intro x hx hn
  have hm := closure_mono h₂ hx
  refine ⟨closure_minimal (s := U) (fun _ h => ball_subset_closedBall h.2.1)
    isClosed_closedBall hm, ?_⟩
  by_contra! he
  have hl : ∀ᶠ y in 𝓝 x, 2 * dist y p < dist (g (T y)) p :=
    (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually_lt
      ((hc.continuousAt.comp (hT _ hn).continuousAt).dist continuousAt_const) he
  obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_nhds.mp hm _ hl)
  exact (lt_asymm (show 2 * dist y p < _ from hy) hy'.2.2)

end Arc

end

/-! ## A small displacement making one side analytic -/

section

namespace Arc

variable {g h : ℝ → V} {H : V → V} {K B : Set V}

theorem edit (hk : IsCompact K) (hb : IsClosed B)
    (he : ∀ x ∈ K, x ∈ B → x = p) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g t ≠ p)
    (T : V → ℝ) (hT : ∀ x, x ≠ p → ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ K, x ≠ p → g (T x) = x) :
    ∃ (H : V → V) (h : ℝ → V), Small p H ∧ AnalyticOnNhd ℝ h univ ∧
      (∀ x ∈ K, x ≠ p → x + H x = h (T x)) ∧ ∀ x ∈ B, H x = 0 := by
  obtain ⟨β, C, hC, h₀, hβ, hk', hb', hc⟩ := cutoff hk hb he hg.continuous T hT hi
  obtain ⟨ε, h₁, h₂, h₃⟩ := tolerance hp hg.continuous (W := accuracy p T β)
    (fun x hx => ⟨accuracy_continuous _ (hT _ hx) (hβ _ hx), accuracy_pos hx⟩) hC T
  obtain ⟨h, hh, hε⟩ := approximate hg h₁ h₂
  let D := h - g
  have hd : ContDiff ℝ ∞ D := hh.contDiff.sub hg
  let H := β • (D ∘ T)
  have hs (x : V) (hx : x ≠ p) : ContDiffAt ℝ ∞ H x :=
    (hβ x hx).smul (hd.contDiffAt.comp x (hT _ hx))
  have hw (x : V) (hx : x ≠ p) :
      ‖H x‖ ≤ dist x p ^ 2 ∧ ‖fderiv ℝ H x‖ ≤ dist x p ^ 2 := by
    by_cases hm : x ∈ tsupport β
    · obtain ⟨hy, hy'⟩ := hc x hm hx
      have hv := h₃ x hy hy'
      refine weighted_bounds ((hT _ hx).differentiableAt (by simp))
        ((hβ _ hx).differentiableAt (by simp)) (hd.differentiable (by simp) _)
        ((hε _).1.le.trans hv) ?_
      rw [show D = h - g from rfl, deriv_sub (hh _ trivial).differentiableAt
        (hg.differentiable (by simp) _)]
      exact (hε _).2.le.trans hv
    have he' : H =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hm] with y hy
      simp only [H, Pi.smul_apply', image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rw [he'.eq_of_nhds, he'.fderiv_eq, (hasFDerivAt_const _ _).fderiv, norm_zero, norm_zero]
    exact ⟨sq_nonneg _, sq_nonneg _⟩
  refine ⟨H, h, ⟨hs, ?_, fun x hx => (hw x hx).2⟩, hh, ?_, ?_⟩
  · intro x
    rcases eq_or_ne x p with rfl | hx
    · simp [H, h₀]
    exact (hw _ hx).1
  · intro x hx hn
    simp only [H, Pi.smul_apply', hk' _ hx hn, one_smul, comp_apply, D, Pi.sub_apply,
      hi _ hx hn, add_sub_cancel]
  intro x hx
  simp only [H, Pi.smul_apply', hb' _ hx, zero_smul]

end Arc

end

end ExoticS4.Movie.BranchEnd.Smoothing
