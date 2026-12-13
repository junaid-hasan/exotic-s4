module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import ExoticS4.Lib.Movie.Completeness.Planar.LocalModel

/-! # Smooth radial changes of the projection plane (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A smooth sum with positive weights -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem control {g : E → F} (h : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ (1 / 2 : ℝ) ^ n ∧
      ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (a • g) x‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hb (j : ℕ) : ∃ b : ℝ, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ b :=
    (hc.iteratedFDeriv (𝕜 := ℝ) (n := j)).exists_bound_of_continuous
      (h.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose b hb using hb
  obtain ⟨L, hL⟩ := ((finite_Iic n).image b).bddAbove
  let R := max L 1
  have hR : 1 ≤ R := le_max_right _ _
  have hr : 0 < R := zero_lt_one.trans_le hR
  let a := (1 / 2 : ℝ) ^ n / R
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, div_le_self (by positivity) hR, ?_⟩
  intro j hj x
  have hu : ‖iteratedFDeriv ℝ j g x‖ ≤ R :=
    (hb j x).trans ((hL (mem_image_of_mem _ hj)).trans (le_max_left _ _))
  rw [iteratedFDeriv_const_smul_apply (h.contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp)),
    norm_smul, Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_left hu ha.le).trans_eq (div_mul_cancel₀ _ hr.ne')

theorem smooth_sum {g : ℕ → E → F}
    (h : ∀ n, ContDiff ℝ ∞ (g n)) (hc : ∀ n, HasCompactSupport (g n)) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Summable a ∧
      (∀ x, Summable (fun n => a n • g n x)) ∧
      ContDiff ℝ ∞ (fun x => ∑' n, a n • g n x) := by
  choose a ha hb hd using fun n => control (h n) (hc n) n
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨a, ha, Summable.of_nonneg_of_le (fun i => (ha i).le) hb hs, fun x => ?_, ?_⟩
  · exact .of_norm_bounded hs fun n => by
      simpa only [norm_iteratedFDeriv_zero, Pi.smul_apply] using hd n 0 (Nat.zero_le _) x
  · apply contDiff_tsum_of_eventually (f := fun i => a i • g i)
      (v := fun _ n => (1 / 2 : ℝ) ^ n) (fun i => (h i).const_smul _) (fun _ _ => hs)
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun n hn => hd n k hn

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Nondecreasing weights vanishing at the origin -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

/-- A transition from zero to one, strictly positive for every positive
argument and constant outside a prescribed interval (F l.587–601). -/
structure Profile (δ : ℝ) where
  /-- Multiplier in the radial change. -/
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  zero : val 0 = 0
  pos : ∀ r, 0 < r → 0 < val r
  mono : Monotone val
  one : ∀ r, δ ≤ r → val r = 1

/-- Smooth steps that vanish in successively smaller neighborhoods of
the origin (F l.587–601). -/
def step (δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 2) * x / δ - 1)

variable {δ : ℝ}

theorem step_smooth (δ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (step δ n) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem step_zero (δ : ℝ) (n : ℕ) : ∀ᶠ x in 𝓝 0, step δ n x = 0 := by
  have hh : Continuous (fun x : ℝ => ((n : ℝ) + 2) * x / δ - 1) := by fun_prop
  have hn : ((n : ℝ) + 2) * 0 / δ - 1 < 0 := by simp
  filter_upwards [hh.continuousAt.eventually (eventually_lt_nhds hn)] with x hx
  exact Real.smoothTransition.zero_of_nonpos hx.le

theorem step_one (hδ : 0 < δ) (n : ℕ) {x : ℝ} (hx : δ ≤ x) : step δ n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  exact mul_le_mul (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) hx hδ.le (by positivity)

theorem step_mono (hδ : 0 < δ) (n : ℕ) : Monotone (step δ n) := by
  intro x y h
  apply Real.smoothTransition.monotone
  gcongr

theorem step_positive (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) : ∃ n, 0 < step δ n x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / x)
  refine ⟨n, Real.smoothTransition.pos_of_pos ?_⟩
  rw [sub_pos, lt_div_iff₀ hδ, one_mul, ← div_lt_iff₀ hx]
  exact hn.trans (lt_add_of_pos_right _ (by norm_num))

/-- Weighted average of the steps (F l.587–601). -/
def average (δ : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑' n, a n * step δ n x) / ∑' n, a n

variable {a : ℕ → ℝ}

theorem step_sum (ha : ∀ n, 0 < a n) (hs : Summable a) (δ x : ℝ) :
    Summable (fun n => a n * step δ n x) :=
  .of_nonneg_of_le (fun n => mul_nonneg (ha n).le (Real.smoothTransition.nonneg _))
    (fun n => mul_le_of_le_one_right (ha n).le (Real.smoothTransition.le_one _)) hs

theorem profile (hδ : 0 < δ) (ha : ∀ n, 0 < a n) (hs : Summable a)
    (hv : ContDiff ℝ ∞ (average δ a)) :
    ∃ b : Profile δ, b.val = average δ a := by
  have h : 0 < ∑' n, a n := hs.tsum_pos (fun i => (ha i).le) 0 (ha 0)
  refine ⟨⟨average δ a, hv, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [average, fun n => (step_zero δ n).self_of_nhds]
  · intro x hx
    obtain ⟨n, hn⟩ := step_positive hδ hx
    exact div_pos ((step_sum ha hs _ _).tsum_pos
      (fun i => mul_nonneg (ha i).le (Real.smoothTransition.nonneg _)) n (mul_pos (ha n) hn)) h
  · intro x y hxy
    exact div_le_div_of_nonneg_right ((step_sum ha hs δ x).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (step_mono hδ n hxy) (ha n).le)
      (step_sum ha hs δ y)) h.le
  · intro x hx
    simp [average, fun n => step_one hδ n hx, div_self h.ne']

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A common smooth multiplier for a punctured germ -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {δ : ℝ} {g : E → ℝ} {f : E → F}

/-- The scalar step and the step applied to the possibly singular
function, put in one series for simultaneous estimates (F l.587–601). -/
def joint (δ : ℝ) (g : E → ℝ) (f : E → F) (n : ℕ) (z : ℝ × E) : ℝ × F :=
  (step δ n z.1, step δ n (g z.2) • f z.2)

omit [CompleteSpace F] in
theorem smooth_step_near (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝 0, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ f x) (δ : ℝ) :
    ∀ᶠ x in 𝓝 0, ∀ n, ContDiffAt ℝ ∞ (fun y => step δ n (g y) • f y) x := by
  filter_upwards [hf] with x hx
  intro n
  by_cases h : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hg.eventually (step_zero δ n)] with y hy
    rw [hy, zero_smul]
  exact ((step_smooth δ n).contDiffAt.comp x (hx h).1).smul (hx h).2

theorem local_sum [FiniteDimensional ℝ E] (δ : ℝ) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝 0, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ f x) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Summable a ∧ ∀ r ∈ Icc 0 δ,
      ContDiffAt ℝ ∞ (fun z => ∑' n, a n • joint δ g f n z) (r, 0) := by
  obtain ⟨O, h₁, h₂, h₃⟩ := _root_.mem_nhds_iff.mp (smooth_step_near hg hf δ)
  let K := Icc 0 δ ×ˢ ({0} : Set E)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hp : K ⊆ (univ : Set ℝ) ×ˢ O := prod_mono (subset_univ _) (singleton_subset_iff.mpr h₃)
  obtain ⟨β, hβ, _, he, hc, hs⟩ :=
    hk.exists_contDiff_cutoff_eventuallyEq_one (isOpen_univ.prod h₂) hp
  let J (n : ℕ) (z : ℝ × E) := β z • joint δ g f n z
  have hJ (n : ℕ) : ContDiff ℝ ∞ (J n) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport β
    · have ha : ContDiffAt ℝ ∞ (joint δ g f n) z := by
        exact ((step_smooth δ n).contDiffAt.comp z contDiffAt_fst).prodMk
          ((h₁ (hs hz).2 n).comp z contDiffAt_snd)
      exact hβ.contDiffAt.smul ha
    refine (contDiffAt_const (c := (0 : ℝ × F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem hz] with y hy
    simp only [J, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hK (n : ℕ) : HasCompactSupport (J n) :=
    HasCompactSupport.intro hc.isCompact fun x hx => by
      simp only [J, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  obtain ⟨a, ha, hb, _, hu⟩ := smooth_sum hJ hK
  refine ⟨a, ha, hb, fun r hr => hu.contDiffAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [he (r, 0) ⟨hr, rfl⟩] with y hy
  exact tsum_congr fun n => by simp only [J, hy, one_smul]

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Smoothing a singularity by multiplication with a monotone weight -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {δ : ℝ} {g : E → ℝ} {f : E → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F] in
theorem sum_formula {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable a) (z : ℝ × E) :
    (∑' n, a n • joint δ g f n z) =
      ((∑' n, a n * step δ n z.1), (∑' n, a n * step δ n (g z.2)) • f z.2) := by
  have h := (step_sum ha hs δ z.1).hasSum.prodMk
    ((step_sum ha hs δ (g z.2)).hasSum.smul_const (f z.2))
  refine HasSum.tsum_eq ?_
  convert h using 1
  exact funext fun n => Prod.ext rfl (smul_smul _ _ _)

theorem smooth_average (hδ : 0 < δ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable a)
    (hi : ∀ r ∈ Icc 0 δ, ContDiffAt ℝ ∞ (average δ a) r) :
    ContDiff ℝ ∞ (average δ a) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases h : r < 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with x hx
    have hz (n : ℕ) : step δ n x = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le) hδ.le).trans zero_le_one)
    simp [average, hz]
  by_cases h' : δ < r
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h'] with x hx
    have h₁ := hs.tsum_pos (fun i => (ha i).le) 0 (ha 0)
    simp [average, fun n => step_one hδ n hx.le, div_self h₁.ne']
  exact hi _ ⟨not_lt.mp h, not_lt.mp h'⟩

theorem exists_profile [FiniteDimensional ℝ E] (hδ : 0 < δ) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hf : ∀ᶠ x in 𝓝 0, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ f x) :
    ∃ b : Profile δ, ContDiffAt ℝ ∞ (fun x => b.val (g x) • f x) 0 := by
  obtain ⟨a, ha, hs, hj⟩ := local_sum δ hg hf
  simp only [sum_formula ha hs] at hj
  have hv : ContDiff ℝ ∞ (average δ a) := by
    apply smooth_average hδ ha hs
    intro r hr
    exact ((hj r hr).fst.comp r (f := fun x : ℝ => (x, (0 : E)))
      (contDiffAt_id.prodMk contDiffAt_const)).div_const _
  obtain ⟨b, hb⟩ := profile hδ ha hs hv
  refine ⟨b, ?_⟩
  have hu := (hj 0 ⟨le_rfl, hδ.le⟩).snd.comp 0 (f := fun x : E => ((0 : ℝ), x))
    (contDiffAt_const.prodMk contDiffAt_id)
  have he (x : E) : b.val (g x) • f x = (∑' n, a n)⁻¹ •
      ((∑' n, a n * step δ n (g x)) • f x) := by
    rw [hb, average, div_eq_inv_mul, smul_smul]
  simp_rw [he]
  exact contDiffAt_const.smul hu

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Injectivity of the radial change of planar coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {r : ℝ} {x y : V}

/-- Squared Euclidean radius in the two planar coordinates (F l.587–601). -/
def radius (x : V) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem radius_nonneg (x : V) : 0 ≤ radius x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radius_zero : radius 0 = 0 := by simp [radius]

theorem radius_pos (h : x ≠ 0) : 0 < radius x := by
  by_cases he : x.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero fun h₂ =>
      h (Prod.ext he h₂))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (sq_nonneg _)

theorem radius_smul (a : ℝ) (x : V) : radius (a • x) = a ^ 2 * radius x := by
  simp [radius, mul_pow, mul_add]

theorem radius_norm (x : V) : ‖x‖ ^ 2 ≤ radius x := by
  rw [Prod.norm_def, radius]
  rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
  · rw [h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem smooth_radius : ContDiff ℝ ∞ radius := by unfold radius; fun_prop

/-- A nondecreasing multiplier, allowed to vanish at the center (F l.587–601). -/
structure Weight (a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  mono : Monotone a
  nonneg : ∀ r, 0 ≤ r → 0 ≤ a r
  pos : ∀ r, 0 < r → 0 < a r

namespace Weight

variable {a : ℝ → ℝ} (h : Weight a)

include h

theorem scale_eq (hx : radius x ≤ radius y) (he : a (radius x) • x = a (radius y) • y) :
    x = y := by
  by_cases hy : y = 0
  · rw [hy, radius_zero] at hx
    exact (by_contra fun hi => (not_lt.mpr hx) (radius_pos hi)).trans hy.symm
  have hp := h.pos _ (radius_pos hy)
  have eq : radius x = radius y := by
    have hv := congrArg radius he
    rw [radius_smul, radius_smul] at hv
    have hl : a (radius x) ^ 2 * radius x ≤ a (radius y) ^ 2 * radius x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.nonneg _ (radius_nonneg _))
        (h.mono hx) 2) (radius_nonneg _)
    exact hx.antisymm (le_of_mul_le_mul_left (hv.symm.trans_le hl) (by positivity))
  rw [eq] at he
  exact smul_right_injective _ hp.ne' he

theorem inj : Injective (fun x => a (radius x) • x) := by
  intro x y hxy
  rcases le_total (radius x) (radius y) with h₁ | h₁
  · exact h.scale_eq h₁ hxy
  · exact (h.scale_eq h₁ hxy.symm).symm

end Weight

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Rank of the radial change away from its center -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {δ : ℝ} {u t r : ℝ} {x : V} {f : V → V}

theorem radius_deriv (x : V) : fderiv ℝ radius x x = 2 * radius x := by
  have h := ((smooth_radius.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => s • x) 1 ((hasDerivAt_id' (1 : ℝ)).smul_const x)).deriv
  have h₁ : radius ∘ (fun t : ℝ => t • x) = fun t => t ^ 2 * radius x :=
    funext fun t => radius_smul t x
  have h₂ := (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (radius x)).deriv
  rw [h₁, one_smul] at h
  simp only [Pi.pow_def, one_pow, mul_one, Nat.cast_ofNat] at h₂
  exact h.symm.trans h₂

theorem Weight.regular {a : ℝ → ℝ} (h : Weight a) (hx : 0 < a (radius x)) :
    Injective (fderiv ℝ (fun v => a (radius v) • v) x) := by
  let R := fderiv ℝ radius x
  let k := deriv a (radius x)
  have h₁ := (h.smooth.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp
    x (smooth_radius.differentiable (by simp) x).hasFDerivAt
  have h₂ := (h₁.smul (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv
  change fderiv ℝ (fun v => a (radius v) • v) x = _ at h₂
  rw [h₂]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change a (radius x) • v + (R v * k) • x = 0 at hv
  have h₃ := congrArg R hv
  have h₄ : R x = 2 * radius x := radius_deriv x
  rw [map_add, map_smul, map_smul, h₄, map_zero, smul_eq_mul, smul_eq_mul] at h₃
  have hk : 0 ≤ k := h.mono.deriv_nonneg
  have hp : 0 < a (radius x) + k * (2 * radius x) :=
    add_pos_of_pos_of_nonneg hx (mul_nonneg hk (mul_nonneg (by norm_num) (radius_nonneg _)))
  have hr : R v = 0 := by
    have h : R v * (a (radius x) + k * (2 * radius x)) = 0 := by linear_combination h₃
    exact (mul_eq_zero.mp h).resolve_right hp.ne'
  rw [hr, zero_mul, zero_smul, add_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_left hx.ne'

namespace Profile

variable (b : Profile δ)

theorem nonneg (h : 0 ≤ r) : 0 ≤ b.val r := b.zero ▸ b.mono h

theorem le_one (r : ℝ) : b.val r ≤ 1 := by
  rcases le_total r δ with h | h
  · exact (b.mono h).trans_eq (b.one _ le_rfl)
  · exact (b.one _ h).le

/-- Interpolation between the identity multiplier and the chosen profile (F l.587–601). -/
def weight (u t r : ℝ) : ℝ := (1 - u) + u * b.val (t + r)

theorem weight_pos (hu : u ∈ Icc (0 : ℝ) 1) (hr : 0 < t + r) :
    0 < b.weight u t r := by
  by_cases h : u = 0
  · simp [weight, h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2)
    (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h)) (b.pos _ hr))

theorem isWeight (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) : Weight (b.weight u t) where
  smooth := by
    have hs := b.smooth
    unfold weight
    fun_prop
  mono := fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (b.mono (add_le_add le_rfl h)) hu.1)
  nonneg _ h := add_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg hu.1 (b.nonneg (add_nonneg ht h)))
  pos _ h := b.weight_pos hu (add_pos_of_nonneg_of_pos ht h)

end Profile

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Centering the radial change at the projected branch -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "north" => ((0, 1) : V)
variable {δ : ℝ} {u t : ℝ} {x y p z : V} {f : V → V}

/-- Original height together with the planar location (F l.587–601). -/
def trace (f : V → V) (z : V) : S := (z.1, f z)

namespace Profile

variable (b : Profile δ) {s : ℝ}

/-- The planar map at a fixed physical height (F l.587–601). -/
def onPlane (p : V) (u t : ℝ) (x : V) : V :=
  p + b.weight u t (radius (x - p)) • (x - p)

theorem plane_injective (p : V) (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    Injective (b.onPlane p u t) := by
  intro x y h
  exact sub_left_inj.mp ((b.isWeight hu ht).inj (add_left_cancel h))

theorem plane_rank (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (hp : 0 < t + radius (x - p)) :
    Injective (fderiv ℝ (b.onPlane p u t) x) := by
  let g (y : V) := b.weight u t (radius y) • y
  have hs : ContDiff ℝ ∞ g := ((b.isWeight hu ht).smooth.comp smooth_radius).smul contDiff_id
  have hd := (((hs.differentiable (by simp) _).hasFDerivAt.comp
    (f := fun y => y - p) x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)).const_add p).fderiv
  change fderiv ℝ (b.onPlane p u t) x = _ at hd
  rw [hd]
  exact (b.isWeight hu ht).regular (b.weight_pos hu hp)

/-- The height-dependent change on planar curves at smoothing scale `s` (F l.587–601). -/
def field (p : V) (u s : ℝ) (q : S) : V :=
  b.onPlane p u (s ^ 2 + q.1 ^ 2) q.2

theorem field_smooth (p : V) (u s : ℝ) : ContDiff ℝ ∞ (b.field p u s) := by
  have hs := b.smooth
  have hr := smooth_radius
  unfold field onPlane weight
  fun_prop

end Profile

variable {H : S → V}

theorem field_vertical (hc : ContDiff ℝ ∞ H) (t : ℝ) (x v : V) :
    fderiv ℝ H (t, x) (0, v) = fderiv ℝ (fun y => H (t, y)) x v := by
  have h := ((hc.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv
  exact (DFunLike.congr_fun h v).symm

theorem vertical (hc : ContDiff ℝ ∞ H) (hf : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (H ∘ trace f) z north =
      fderiv ℝ (fun y => H (z.1, y)) (f z) (fderiv ℝ f z north) := by
  have h := ((hc.differentiable (by simp) (trace f z)).hasFDerivAt.comp z
    (hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change fderiv ℝ (H ∘ trace f) z = _ at h
  rw [h]
  exact field_vertical hc _ _ _

end ExoticS4.Movie.BranchEnd.Smoothing
