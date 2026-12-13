module

public import ExoticS4.Lib.Movie.Completeness.Planar.BoundaryValues
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Analytic approximation of a regular Jordan curve (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Periodic analytic primitives modulo the constant term -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t : ℝ} {g h : ℝ → ℂ} {z : ℂ} {C : Set ℂ}

theorem primitive (hT : 0 < T) {F : C(AddCircle T, ℂ)}
    (hF : F ∈ Submodule.span ℂ (range (@AddCircle.fourier T))) :
    ∃ (g : ℝ → ℂ) (c : ℂ), Periodic g T ∧ (∀ t, AnalyticAt ℝ g t) ∧
      ∀ t : ℝ, HasDerivAt g (F t - c) t := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨n, rfl⟩ := h
    by_cases hn : n = 0
    · exact ⟨fun _ => 0, 1, fun _ => rfl, fun _ => analyticAt_const,
        fun t => by simpa [hn] using hasDerivAt_const (x := t) (0 : ℂ)⟩
    let c : ℂ := 2 * Real.pi * Complex.I * n / T
    have hc : c ≠ 0 := by
      unfold c
      have h := Real.pi_ne_zero
      have ht := hT.ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr h)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn))
        (Complex.ofReal_ne_zero.mpr ht)
    refine ⟨fun t => c⁻¹ * AddCircle.fourier n (t : AddCircle T), 0,
      fun t => by dsimp only; rw [AddCircle.coe_add_period], ?_, ?_⟩
    · intro t
      have ha : AnalyticAt ℂ (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * n * z / T))
          (t : ℂ) := by
        apply AnalyticAt.cexp
        exact (analyticAt_const.mul analyticAt_id).div_const
      simp_rw [AddCircle.fourier_coe_apply]
      exact analyticAt_const.mul ((ha.restrictScalars (𝕜 := ℝ)).comp
        (Complex.ofRealCLM.analyticAt _))
    intro t
    convert (AddCircle.hasDerivAt_fourier T n t).const_mul c⁻¹ using 1
    rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  | zero =>
    exact ⟨fun _ => 0, 0, fun _ => rfl, fun _ => analyticAt_const, fun t =>
      by simpa using hasDerivAt_const (x := t) (0 : ℂ)⟩
  | add F G _ _ hF hG =>
    obtain ⟨f, c, hf, ha, hd⟩ := hF
    obtain ⟨g, d, hg, hb, he⟩ := hG
    refine ⟨f + g, c + d, hf.add hg, fun t => (ha t).add (hb t), fun t => ?_⟩
    rw [ContinuousMap.add_apply, add_sub_add_comm]
    exact (hd t).add (he t)
  | smul c F _ hF =>
    obtain ⟨f, d, hf, ha, hd⟩ := hF
    refine ⟨fun t => c * f t, c * d, fun t => by dsimp only; rw [hf t],
      fun t => analyticAt_const.mul (ha t), fun t => ?_⟩
    rw [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub]
    exact (hd t).const_mul _

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Periodic approximation of velocities -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t : ℝ} {g h : ℝ → ℂ} {C : Set ℂ}

theorem periodic_deriv (hg : Periodic g T) (hs : ContDiff ℝ ∞ g) (hT : 0 < T)
    (hε : 0 < ε) : ∃ h : ℝ → ℂ, Periodic h T ∧ (∀ t, AnalyticAt ℝ h t) ∧
      ∀ t, ‖deriv h t - deriv g t‖ ≤ ε + ε := by
  let : Fact (0 < T) := ⟨hT⟩
  have ph' := Periodic.deriv hg
  have hc : Continuous ph'.lift :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (hs.continuous_deriv (by simp))
  let F : C(AddCircle T, ℂ) := ⟨ph'.lift, hc⟩
  have hm : F ∈ closure (Submodule.span ℂ (range (@AddCircle.fourier T)) :
      Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨H, hH, he⟩ := Metric.mem_closure_iff.mp hm _ hε
  obtain ⟨h, c, ph, ha, hd⟩ := primitive hT hH
  have hh (t : ℝ) : ‖H t - deriv g t‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := F) (g := H) (t : AddCircle T)).trans he.le
  let d := fun t : ℝ => h t - g t + t • c
  have hv (t : ℝ) : HasDerivAt d (H t - deriv g t) t := by
    convert ((hd t).sub (hs.differentiable (by simp) t).hasDerivAt).add
      ((hasDerivAt_id' t).smul_const c) using 1
    rw [one_smul]; abel
  have hb : ‖d T - d 0‖ ≤ ε * ‖T - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hv x).differentiableAt)
      (fun x _ => (hv x).deriv.symm ▸ hh x) convex_univ (mem_univ _) (mem_univ _)
  have h' : ‖c‖ ≤ ε := by
    have h₁ : d T - d 0 = T • c := by simp [d, ph.eq, hg.eq]
    rw [h₁, norm_smul, sub_zero, mul_comm ε, Real.norm_of_nonneg hT.le] at hb
    exact le_of_mul_le_mul_left hb hT
  refine ⟨h, ph, ha, fun t => ?_⟩
  rw [(hd t).deriv, sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add (hh t) h')

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Analytic approximation of a closed smooth curve -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T ε t : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ}

theorem approximate (hg : Periodic g T) (hs : ContDiff ℝ ∞ g) (hT : 0 < T)
    (hε : 0 < ε) : ∃ h : ℝ → ℂ, Periodic h T ∧ (∀ t, AnalyticAt ℝ h t) ∧
      (∀ t, ‖h t - g t‖ < ε) ∧ ∀ t, ‖deriv h t - deriv g t‖ < ε := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε (div_pos hε hT))
  obtain ⟨h, ph, ha, hd⟩ := periodic_deriv hg hs hT (half_pos hr)
  simp only [add_halves] at hd
  let u := fun x => h x - h 0 + g 0
  have pu : Periodic u T := fun x => by simp only [u, ph x]
  have hu (t : ℝ) : HasDerivAt u (deriv h t) t :=
    (((ha t).differentiableAt.hasDerivAt.sub_const _).add_const _)
  refine ⟨u, pu, fun x => ((ha x).sub analyticAt_const).add analyticAt_const,
    fun x => ?_, fun t => ?_⟩
  · obtain ⟨t, ht, he⟩ := (pu.sub hg).exists_mem_Ico hT x 0
    rw [zero_add] at ht
    have hv (s : ℝ) : HasDerivAt (u - g) (deriv h s - deriv g s) s :=
      (hu s).sub (hs.differentiable (by simp) s).hasDerivAt
    have hb : ‖(u - g) t - (u - g) 0‖ ≤ r * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hv s).differentiableAt)
        (fun s _ => by rw [(hv s).deriv]; exact hd s) convex_univ (mem_univ _) (mem_univ _)
    rw [show (u - g) 0 = 0 by simp [u], sub_zero, sub_zero, Real.norm_of_nonneg ht.1,
      ← he] at hb
    exact hb.trans_lt ((mul_lt_mul_of_pos_left ht.2 hr).trans
      ((lt_div_iff₀ hT).mp (lt_min_iff.mp hr').2))
  rw [(hu t).deriv]
  exact (hd t).trans_lt (lt_min_iff.mp hr').1

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Local parameters for a simple closed curve -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {U : Set ℂ}

theorem time {K : Set ℝ} (hk : IsCompact K) (hg : ContDiff ℝ ∞ g)
    (hi : InjOn g K) (hd : ∀ t ∈ K, deriv g t ≠ 0) :
    ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ ∀ t ∈ K, F (g t) = t := by
  let A (x : ℂ) := {u : ℝ | ∀ t ∈ K, g t = x → u = t}
  have ha (x : ℂ) (_ : x ∈ (univ : Set ℂ)) : Convex ℝ (A x) := by
    intro y hy z hz a b _ _ he t ht h
    rw [hy t ht h, hz t ht h, ← add_smul, he, one_smul]
  obtain ⟨F, hF⟩ := select_open isOpen_univ A ha (by
    intro x _
    by_cases hm : x ∈ g '' K
    · obtain ⟨t, ht, rfl⟩ := hm
      have hr : Injective (fderiv ℝ g t) := by
        rw [(hg.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]
        intro u v huv
        exact (smul_left_injective ℝ (hd _ ht)) huv
      obtain ⟨U, hU, hu⟩ := extend_sheet (a := t)
        (Eventually.of_forall fun _ => hg.contDiffAt) hr (g := id)
        (Eventually.of_forall fun _ => contDiffAt_id)
      refine ⟨U, hU.and (hk.eventually_forall_of_forall_eventually ?_)⟩
      intro w hw
      rcases eq_or_ne w t with rfl | hn
      · filter_upwards [(continuousAt_snd (p := (g w, w))).eventually hu] with y hy
        exact fun e => (congrArg U e.symm).trans hy
      filter_upwards [((hg.continuous.continuousAt.comp
        (continuousAt_snd (p := (g t, w)))).sub continuousAt_fst).eventually_ne
          (sub_ne_zero.mpr (hi.ne hw ht hn))] with y hy
      exact fun e => False.elim (hy (sub_eq_zero.mpr e))
    exact ⟨fun _ => 0, ((hk.image hg.continuous).isClosed.isOpen_compl.eventually_mem hm).mono
      fun _ h => ⟨contDiffAt_const, fun w hw he => False.elim (h ⟨w, hw, he⟩)⟩⟩)
  exact ⟨F, contDiff_iff_contDiffAt.mpr fun x => (hF x trivial).1,
    fun _ ht => (hF _ trivial).2 _ ht rfl⟩

/-- A regular closed curve, traversed once per period (F l.587–601). -/
structure Loop (g : ℝ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  period : Periodic g T
  smooth : ContDiff ℝ ∞ g
  regular : ∀ t, deriv g t ≠ 0
  simple : ∀ s t, g s = g t → (s : AddCircle T) = t

theorem Loop.inj (d : Loop g T) (ha : b < a + T) : InjOn g (Icc a b) := by
  let : Fact (0 < T) := ⟨d.pos⟩
  have hs : Icc a b ⊆ Ico a (a + T) := fun _ h => ⟨h.1, h.2.trans_lt ha⟩
  exact fun s h t k e => AddCircle.injOn_coe_Ico T a (hs h) (hs k) (d.simple _ _ e)

theorem Loop.compact (d : Loop g T) : IsCompact (range g) := by
  have he : g '' Icc 0 T = range g := by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, e⟩ := d.period.exists_mem_Ico d.pos t 0
    rw [zero_add] at hs
    exact ⟨s, Ico_subset_Icc_self hs, e.symm⟩
  rw [← he]
  exact isCompact_Icc.image d.smooth.continuous

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending periodic data using two local parameters -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t a b : ℝ} {g h : ℝ → ℂ} {A B : ℂ → ℝ}

theorem Loop.parameters (d : Loop g T) :
    ∃ (A B β γ : ℂ → ℝ), ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ ContDiff ℝ ∞ γ ∧ HasCompactSupport γ ∧
      ∀ (h : ℝ → ℂ), Periodic h T → ∀ t,
        β (g t) • h (A (g t)) + γ (g t) • h (B (g t)) = h t := by
  have ht := d.pos
  obtain ⟨A, ha, he⟩ := time isCompact_Icc d.smooth
    (d.inj (a := 0) (b := 3 * T / 4) (by linarith)) (fun _ _ => d.regular _)
  obtain ⟨B, hb, hf⟩ := time isCompact_Icc d.smooth
    (d.inj (a := T / 2) (b := T + T / 4) (by linarith)) (fun _ _ => d.regular _)
  have hk (a b : ℝ) : IsCompact (g '' Icc a b) := isCompact_Icc.image d.smooth.continuous
  have hs : g '' Icc (T / 4) (T / 2) ⊆ (g '' Icc (3 * T / 4) T)ᶜ := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, e⟩
    have h := d.inj (a := T / 4) (b := T) (by linarith)
      ⟨by linarith, hy'⟩ ⟨hx, by linarith⟩ e
    linarith
  obtain ⟨β, hβ, _, h₁, hβ', h₀⟩ :=
    (hk _ _).exists_contDiff_cutoff_eventuallyEq_one (hk _ _).isClosed.isOpen_compl hs
  obtain ⟨φ, hφ, _, hφ', hc, _⟩ := d.compact.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_univ (subset_univ _)
  refine ⟨A, B, β, φ - β, ha, hb, hβ, hβ', hφ.sub hβ, hc.sub hβ', fun h hp t => ?_⟩
  have he' (s : ℝ) (hs : s ∈ Ico 0 T) :
      β (g s) • h (A (g s)) + (φ - β) (g s) • h (B (g s)) = h s := by
    rw [Pi.sub_apply, (hφ' _ (mem_range_self _)).self_of_nhds]
    have hi : s ≤ 3 * T / 4 → A (g s) = s := fun h => he _ ⟨hs.1, h⟩
    have hj : T / 2 ≤ s → B (g s) = s := fun h => hf _ ⟨h, by linarith [hs.2]⟩
    rcases le_total s (T / 4) with h | h
    · have e := hf (s + T) ⟨by linarith [hs.1], by linarith⟩
      rw [d.period] at e
      rw [hi (by linarith), e, hp, ← add_smul, add_sub_cancel, one_smul]
    rcases le_total s (T / 2) with h' | h'
    · rw [(h₁ _ ⟨s, ⟨h, h'⟩, rfl⟩).self_of_nhds, hi (by linarith)]
      simp
    rcases le_total s (3 * T / 4) with h'' | h''
    · rw [hi h'', hj h', ← add_smul, add_sub_cancel, one_smul]
    have hz := image_eq_zero_of_notMem_tsupport (f := β) (x := g s)
      (fun e => h₀ e ⟨s, ⟨h'', hs.2.le⟩, rfl⟩)
    rw [hz, hj h']
    simp
  have hgh : Periodic (fun t => (g t, h t)) T := fun t => Prod.ext (d.period t) (hp t)
  obtain ⟨s, hs, hgs⟩ := hgh.exists_mem_Ico ht t 0
  rw [zero_add] at hs
  rw [show g t = g s from congrArg Prod.fst hgs, show h t = h s from congrArg Prod.snd hgs]
  exact he' s hs

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Derivative bounds for the change of coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ}

theorem weight (A β : ℂ → ℝ) (ha : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h →
      (∀ t, ‖h t‖ ≤ r) → (∀ t, ‖deriv h t‖ ≤ r) →
        ∀ z, ‖fderiv ℝ (β • (h ∘ A)) z‖ ≤ 1 / 4 := by
  have hm : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ tsupport β,
      ‖β z‖ * (r * ‖fderiv ℝ A z‖) + ‖fderiv ℝ β z‖ * r < 1 / 4 := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro x _
    have hu : Continuous (fun y : ℝ × ℂ =>
        ‖β y.2‖ * (y.1 * ‖fderiv ℝ A y.2‖) + ‖fderiv ℝ β y.2‖ * y.1) :=
      ((hb.continuous.comp continuous_snd).norm.mul (continuous_fst.mul
        ((ha.continuous_fderiv (by simp)).comp continuous_snd).norm)).add
        (((hb.continuous_fderiv (by simp)).comp continuous_snd).norm.mul continuous_fst)
    exact (hu.continuousAt (x := (0, x))).eventually_lt
      (continuousAt_const (y := (1 / 4 : ℝ))) (by norm_num)
  filter_upwards [hm] with r hr h hd hv he z
  by_cases hz : z ∈ tsupport β
  · have hA := ha.differentiable (by simp) z
    have hβ := hb.differentiable (by simp) z
    have hh := hd.differentiable (by simp) (A z)
    rw [fderiv_smul hβ (hh.comp z hA), fderiv_comp z hh hA]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, comp_apply]
    have h₁ := he (A z)
    rw [norm_deriv_eq_norm_fderiv] at h₁
    exact (add_le_add (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _))).trans (hr z hz).le
  have he' : β • (h ∘ A) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hz] with y hy
    simp only [Pi.smul_apply', image_eq_zero_of_notMem_tsupport hy, zero_smul]
  rw [he'.fderiv_eq, (hasFDerivAt_const _ _).fderiv, norm_zero]
  norm_num

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Small smooth displacements of the plane -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {u v : ℂ → ℂ} {z p : ℂ} {C : Set ℂ}

theorem shift (hu : ContDiff ℝ ∞ u) (hb : ∀ z, ‖fderiv ℝ u z‖ ≤ 1 / 2) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ ∀ z, e z = z + u z := by
  let f := fun z => z + u z
  have hd := hu.differentiable (by simp)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hu
  have hc (x : ℂ) : ContractingWith ⟨1 / 2, by norm_num⟩ (fun z => x - u z) := by
    refine ⟨show (1 : ℝ) / 2 < 1 by norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    rw [dist_sub_left]
    exact (lipschitzWith_of_nnNorm_fderiv_le (C := ⟨1 / 2, by norm_num⟩) hd hb).dist_le_mul p q
  have hi : Bijective f := by
    constructor
    · intro x y he
      apply (hc (f x)).fixedPoint_unique'
      · exact add_sub_cancel_right _ _
      rw [he]
      exact add_sub_cancel_right _ _
    intro y
    refine ⟨_, (eq_sub_iff_add_eq.mp (hc y).fixedPoint_isFixedPt.symm)⟩
  have hj (z : ℂ) : Injective (fderiv ℝ f z) := by
    have he : fderiv ℝ f z = _ := ((hasFDerivAt_id z).add (hd z).hasFDerivAt).fderiv
    rw [he]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hl := (fderiv ℝ u z).le_of_opNorm_le (hb _) v
    have hh : fderiv ℝ u z v = -v := eq_neg_of_add_eq_zero_left
      ((add_comm _ _).trans (show v + _ = 0 from hv))
    rw [hh, norm_neg] at hl
    exact norm_le_zero_iff.mp (by linarith)
  let e := Equiv.ofBijective f hi
  have he : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨d⟩ := Inverse.exists_of_injective (f := f) (e.apply_symm_apply y)
      hf.contDiffAt (hj _)
    apply d.regular.congr_of_eventuallyEq
    filter_upwards [d.right] with z hz
    exact hi.1 ((e.apply_symm_apply z).trans hz.symm)
  exact ⟨⟨e, hf.continuous, he.continuous⟩, hf, he, fun _ => rfl⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Analytic coordinates on a smooth closed curve -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

theorem Loop.change (d : Loop g T) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ t, AnalyticAt ℝ (e ∘ g) t := by
  obtain ⟨A, B, β, γ, ha, hb, hβ, hβ', hγ, hγ', he⟩ := d.parameters
  obtain ⟨r, ⟨h₁, h₂⟩, hr⟩ := (((weight A β ha hβ hβ').and
    (weight B γ hb hγ hγ')).filter_mono (nhdsWithin_le_nhds
      (s := Ioi (0 : ℝ))) |>.and self_mem_nhdsWithin).exists
  obtain ⟨h, ph, hh, hv, hd⟩ := approximate d.period d.smooth d.pos hr
  let w := h - g
  have hs : ContDiff ℝ ∞ h := (show AnalyticOnNhd ℝ h univ from
    fun t _ => hh t).contDiff
  have hw : ContDiff ℝ ∞ w := hs.sub d.smooth
  have h₃ (t : ℝ) : ‖w t‖ ≤ r := (hv t).le
  have h₄ (t : ℝ) : ‖deriv w t‖ ≤ r := by
    rw [show w = h - g from rfl, deriv_sub (hh t).differentiableAt
      (d.smooth.differentiable (by simp) _)]
    exact (hd t).le
  have h₅ := hβ.smul (hw.comp ha)
  have h₆ := hγ.smul (hw.comp hb)
  obtain ⟨e, hf, hi, h₇⟩ := shift (u := β • (w ∘ A) + γ • (w ∘ B)) (h₅.add h₆)
      (fun z => by
    rw [fderiv_add (h₅.differentiable (by simp) z) (h₆.differentiable (by simp) z)]
    exact (norm_add_le _ _).trans ((add_le_add (h₁ w hw h₃ h₄ z)
      (h₂ w hw h₃ h₄ z)).trans (by norm_num)))
  have eq : e ∘ g = h := by
    funext t
    rw [comp_apply, h₇, Pi.add_apply]
    change g t + (β (g t) • w (A (g t)) + γ (g t) • w (B (g t))) = _
    rw [he w (ph.sub d.period)]
    simp [w]
  exact ⟨e, hf, hi, eq.symm ▸ hh⟩

theorem Loop.image (d : Loop g T) (e : ℂ ≃ₜ ℂ) (hf : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) : Loop (e ∘ g) T := by
  have hs := hf.comp d.smooth
  refine ⟨d.pos, fun t => congrArg e (d.period t), hs, ?_,
    fun s t h => d.simple _ _ (e.injective h)⟩
  intro t he
  have h := ((hi.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hs.differentiable (by simp) _).hasDerivAt).deriv
  rw [he, map_zero, show (⇑e.symm ∘ (⇑e ∘ g)) = g by ext; simp] at h
  exact d.regular _ h

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
