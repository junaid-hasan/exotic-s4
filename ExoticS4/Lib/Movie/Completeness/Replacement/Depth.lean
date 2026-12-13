module

public import ExoticS4.Lib.Movie.Completeness.Replacement.Model

/-! # Depth coordinates for the local model (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Rescaling depth between the crossing and the two fixed tails -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {j k : ℝ → ℝ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ}
variable {e x y : ℝ} {φ : ℝ → ℝ} {ρ : ℝ}

/-- A rescaling from the old depths to the model depths, with the
identity germ at the branch and quadratic coordinates on the two
fixed arms (F l.587–601). -/
structure Depth (φ : ℝ → ℝ) (e ρ : ℝ) : Prop where
  positive : 0 < e
  scale : 0 < ρ
  forward : ∀ y, Forward φ y
  odd : ∀ y, φ (-y) = -φ y
  central : φ =ᶠ[𝓝 0] id
  outer : ∀ x ≥ e, ∀ᶠ y in 𝓝 x, φ y = Real.sqrt (1 + (y - e) / ρ)

theorem scaled_root (hs : 0 < ρ) (h : 0 < 1 + (x - e) / ρ) :
    Forward (fun y => Real.sqrt (1 + (y - e) / ρ)) x := by
  refine ⟨ContDiffAt.sqrt (by fun_prop) h.ne', ?_⟩
  have hd := ((((hasDerivAt_id' x).sub_const e).div_const ρ).const_add 1).sqrt h.ne'
  exact hd.deriv.symm ▸ div_pos (div_pos one_pos hs) (mul_pos two_pos (Real.sqrt_pos.mpr h))

theorem half_depth (he : 0 < e) (hs : 0 < ρ) :
    ∃ j : ℝ → ℝ, (∀ x ≥ 0, Forward j x) ∧ j =ᶠ[𝓝 0] id ∧
      ∀ x ≥ e, ∀ᶠ y in 𝓝 x, j y = Real.sqrt (1 + (y - e) / ρ) := by
  let k := fun y => Real.sqrt (1 + (y - e) / ρ)
  have hp (x : ℝ) (hx : e ≤ x) : 0 < 1 + (x - e) / ρ :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hx) hs.le)
  have h₁ : ∀ᶠ y in 𝓝 e, Forward k y := by
    have hc : Continuous (fun y : ℝ => 1 + (y - e) / ρ) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (hp _ le_rfl))).mono
      fun _ h => scaled_root hs h
  obtain ⟨l, hl, hl₀, hl₁⟩ := bridge (j := id) he (Eventually.of_forall fun y =>
    ⟨contDiffAt_id, by simp⟩) h₁ (by simp [k])
  let j := fun x => if x ≤ e then l x else k x
  have hj₁ (x : ℝ) (hx : x ≤ e) : j =ᶠ[𝓝 x] l := by
    rcases hx.eq_or_lt with rfl | h
    · filter_upwards [hl₁] with y hy
      simp only [j, hy, ite_self]
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  have hj₂ (x : ℝ) (hx : e ≤ x) : j =ᶠ[𝓝 x] k := by
    rcases hx.eq_or_lt with rfl | h
    · filter_upwards [hl₁] with y hy
      simp only [j, hy, ite_self]
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right (not_le_of_gt hy)
  refine ⟨j, ?_, (hj₁ 0 he.le).trans hl₀, hj₂⟩
  intro x hx
  rcases le_total x e with h | h
  · exact (hl x ⟨hx, h⟩).congr (hj₁ _ h)
  exact (scaled_root hs (hp _ h)).congr (hj₂ _ h)

theorem depth (he : 0 < e) (hs : 0 < ρ) : ∃ φ, Depth φ e ρ := by
  obtain ⟨j, hj, h₁, h₂⟩ := half_depth he hs
  let φ := fun x => if 0 ≤ x then j x else -j (-x)
  have hc : φ =ᶠ[𝓝 0] id := by
    have hm : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) :=
      continuous_neg.tendsto' _ _ neg_zero
    filter_upwards [h₁, hm.eventually h₁] with y hy hy'
    simp only [φ, hy, hy', id_eq, neg_neg, ite_self]
  have hp (x : ℝ) (hx : 0 < x) : φ =ᶠ[𝓝 x] j := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_left (le_of_lt hy)
  refine ⟨φ, he, hs, ?_, ?_, hc, fun x hx => (hp _ (he.trans_le hx)).trans (h₂ _ hx)⟩
  · intro y
    rcases lt_trichotomy 0 y with h | h | h
    · exact (hj y h.le).congr (hp _ h)
    · subst y
      exact Forward.congr (j := id) ⟨contDiffAt_id, by simp⟩ hc
    have h' := hj _ (neg_nonneg.mpr h.le)
    have he : φ =ᶠ[𝓝 y] fun y => -j (-y) := by
      filter_upwards [gt_mem_nhds h] with t ht
      exact ite_eq_right (not_le_of_gt ht)
    apply Forward.congr _ he
    have hd := ((h'.1.differentiableAt (by simp)).hasDerivAt.comp y
      (hasDerivAt_id' y).neg).neg
    exact ⟨(h'.1.comp (f := fun x => -x) y (by fun_prop)).neg,
      hd.deriv.symm ▸ (by simpa using h'.2)⟩
  intro y
  rcases lt_trichotomy 0 y with h | h | h
  · simp [φ, h.le, not_le.mpr (neg_lt_zero.mpr h)]
  · subst y
    simp [hc.eq_of_nhds]
  simp [φ, not_le.mpr h, neg_nonneg.mpr h.le]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The inverse square-root clock of the model -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {e x y : ℝ} {φ : ℝ → ℝ} {ρ : ℝ}

/-- Time in the model. Oddness of the depth parameter puts both
crossing points at their prescribed depths (F l.587–601). -/
def clock (φ : ℝ → ℝ) (t : ℝ) := if t ≤ 0 then t else φ (Real.sqrt t) ^ 2

namespace Depth

variable (q : Depth φ e ρ)

include q

theorem zero : φ 0 = 0 := q.central.eq_of_nhds

theorem edge : φ e = 1 := by simpa using (q.outer _ le_rfl).self_of_nhds

theorem end_eq : φ (e + 3 * ρ) = 2 := by
  have h := q.scale
  rw [(q.outer _ (by linarith : e ≤ e + 3 * ρ)).self_of_nhds,
    add_sub_cancel_left, mul_div_cancel_right₀ _ h.ne']
  norm_num

theorem smooth : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun y => (q.forward y).1

theorem strict : StrictMono φ := strictMono_of_deriv_pos fun y => (q.forward y).2

theorem inside (hy : y ∈ Ioo (-(e + 3 * ρ)) (e + 3 * ρ)) :
    φ y ∈ Ioo (-2) 2 := by
  have h := q.strict hy.1
  rw [q.odd, q.end_eq] at h
  exact ⟨h, (q.strict hy.2).trans_eq q.end_eq⟩

theorem near : clock φ =ᶠ[𝓝 0] id := by
  have h := Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero
  filter_upwards [h.eventually q.central] with t ht
  rcases le_or_gt t 0 with h | h
  · exact ite_eq_left h
  rw [clock, ite_eq_right h.not_ge, ht, id_eq, Real.sq_sqrt h.le, id_eq]

theorem time_smooth : ContDiff ℝ ∞ (clock φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases lt_trichotomy t 0 with h | h | h
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  · subst t; exact contDiffAt_id.congr_of_eventuallyEq q.near
  have hc := q.smooth.contDiffAt.comp (f := Real.sqrt) t
    (Real.contDiffAt_sqrt h.ne')
  apply (hc.pow 2).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  exact ite_eq_right (not_le_of_gt hy)

theorem time_sq (x : ℝ) : clock φ (x ^ 2) = φ x ^ 2 := by
  rcases eq_or_ne x 0 with e | e
  · subst x; simp [clock, q.zero]
  rw [clock, ite_eq_right (sq_pos_of_ne_zero e).not_ge, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, q.odd, neg_sq]

theorem time_edge : clock φ (e ^ 2) = 1 := by rw [q.time_sq, q.edge, one_pow]

theorem time_le (ht : t ≤ e ^ 2) : clock φ t ≤ 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [clock, ite_eq_left h]; exact h.trans zero_le_one
  have h₁ := q.strict.monotone (Real.sqrt_le_iff.mpr ⟨q.positive.le, ht⟩)
  have h₂ := q.strict.monotone (Real.sqrt_nonneg t)
  rw [q.edge] at h₁
  rw [q.zero] at h₂
  rw [clock, ite_eq_right h.not_ge]
  exact pow_le_one₀ h₂ h₁

theorem clock_iff (x t : ℝ) : φ x ^ 2 = clock φ t ↔ x ^ 2 = t := by
  rcases lt_or_ge t 0 with h | h
  · rw [clock, ite_eq_left h.le]
    exact iff_of_false (fun e => h.not_ge (e ▸ sq_nonneg _))
      (fun e => h.not_ge (e ▸ sq_nonneg _))
  rw [← Real.sq_sqrt h, q.time_sq]
  constructor
  · intro e
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h | h
    · exact congrArg (· ^ 2) (q.strict.injective h)
    rw [← q.odd] at h
    rw [q.strict.injective h, neg_sq]
  intro h
  rw [← q.time_sq, h, q.time_sq]

theorem paired_iff (x y t : ℝ) : paired (clock φ t) (φ x) (φ y) ↔ paired t x y := by
  simp only [paired, ← q.odd x, q.strict.injective.eq_iff, q.clock_iff]

end Depth

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Transport of crossing and branch data under depth rescaling -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {f : ℝ → ℂ} {r : ℝ} {R : ℝ} {e x y : ℝ} {τ : ℝ} {φ : ℝ → ℝ} {ρ : ℝ}

theorem Level.pre (q : Level f τ R) (hh : ∀ x ∈ Icc (-r) r, Forward φ x)
    (hm : MapsTo φ (Icc (-r) r) (Icc (-R) R))
    (he : ∀ x ∈ Icc (-r) r, τ = 0 ∧ φ x = 0 ↔ t = 0 ∧ x = 0)
    (hp : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, paired τ (φ x) (φ y) ↔ paired t x y) :
    Level (f ∘ φ) t r := by
  refine ⟨fun x hx => (q.smooth _ (hm hx)).comp _ (hh _ hx).1, ?_, ?_, ?_⟩
  · intro x hx
    have hd := ((q.smooth _ (hm hx)).differentiableAt (by simp)).hasDerivAt.scomp x
      ((hh _ hx).1.differentiableAt (by simp)).hasDerivAt
    rw [hd.deriv, smul_eq_zero, or_iff_right (hh _ hx).2.ne', q.branch _ (hm hx), he _ hx]
  · exact fun _ hx _ hy => (q.same _ (hm hx) _ (hm hy)).trans (hp _ hx _ hy)
  intro x hx y hy hn e
  exact (q.cross _ (hm hx) _ (hm hy) ((Forward.mono hh).injOn.ne hx hy hn) e).pre
    (q.smooth _ (hm hx)) (q.smooth _ (hm hy)) (hh _ hx) (hh _ hy)

namespace Depth

variable (q : Depth φ e ρ)

include q

theorem closed : MapsTo φ (Icc (-(e + 3 * ρ)) (e + 3 * ρ)) (Icc (-2) 2) := by
  intro y hy
  have hl := q.strict.monotone hy.1
  have hr := q.strict.monotone hy.2
  rw [q.odd, q.end_eq] at hl
  rw [q.end_eq] at hr
  exact ⟨hl, hr⟩

theorem clock_mem (h : e ≤ 1) (ht : t ∈ Icc (-(e ^ 2)) (e ^ 2)) :
    clock φ t ∈ Icc (-1) 1 := by
  refine ⟨?_, q.time_le ht.2⟩
  rcases le_or_gt t 0 with h' | h'
  · rw [clock, ite_eq_left h']
    exact (neg_le_neg (pow_le_one₀ q.positive.le h)).trans ht.1
  rw [clock, ite_eq_right h'.not_ge]
  linarith [sq_nonneg (φ (Real.sqrt t))]

theorem level (w : Level f (clock φ t) 2) :
    Level (f ∘ φ) t (e + 3 * ρ) := by
  apply w.pre (fun _ _ => q.forward _) q.closed _ (fun x _ y _ => q.paired_iff x y t)
  intro x _
  have ht : clock φ t = 0 ↔ t = 0 := by
    simpa [q.zero, eq_comm] using (q.clock_iff 0 t)
  exact and_congr ht (by rw [← q.zero, q.strict.injective.eq_iff, q.zero])

theorem quadratic (hx : e ≤ x) :
    ∀ᶠ y in 𝓝 x, 1 / 2 ≤ φ y ^ 2 ∧ 0 < φ y ∧ ρ * (φ y ^ 2 - 1) = y - e := by
  have h : 1 ≤ φ x := q.edge.symm.trans_le (q.strict.monotone hx)
  have h₁ := q.smooth.continuous
  have h₂ : 0 < 1 + (x - e) / ρ := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (sub_nonneg.mpr hx) q.scale.le)
  have hv : Continuous (fun t => 1 + (t - e) / ρ) := by fun_prop
  filter_upwards [(h₁.pow 2).continuousAt.eventually
    (lt_mem_nhds (show 1 / 2 < φ x ^ 2 by nlinarith)),
    h₁.continuousAt.eventually (lt_mem_nhds (one_pos.trans_le h)),
    hv.continuousAt.eventually (lt_mem_nhds h₂), q.outer _ hx] with y hy hp hv he
  exact ⟨le_of_lt hy, hp, by rw [he, Real.sq_sqrt (le_of_lt hv), add_sub_cancel_left,
    mul_div_cancel₀ _ q.scale.ne']⟩

end Depth

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Placing the entire bounded model in the crossing chart -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {z p : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {r : ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {W : Set ℂ} {e x y : ℝ}
local notation "V" => FlagSourcePlane
variable {χ P : ℝ → ℝ} {ρ : ℝ}

/-- The crossing chart after rescaling (F l.587–601). -/
def place (f : ℝ → ℂ) (e ρ : ℝ) (z : ℂ) := frame f e (ρ • z)

/-- The compact range needed in a single chart (F l.587–601). -/
def extent (P χ : ℝ → ℝ) :=
  (fun z : V => arms P χ z.1 z.2) '' (Icc (-1) 1 ×ˢ Icc (-2) 2)

theorem extent_compact (hp : RootScale P) (hc : ModelCutoff χ) :
    IsCompact (extent P χ) :=
  (isCompact_Icc.prod isCompact_Icc).image
    (hp.smooth_map.continuous.comp hc.smooth_model.continuous)

theorem mem_extent (ht : t ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-2 : ℝ) 2) :
    arms P χ t x ∈ extent P χ :=
  ⟨(t, x), ⟨ht, hx⟩, rfl⟩

/-- The model fits inside a specified open region, and it can meet
the old curve only on its two coordinate axes (F l.587–601). -/
structure Placement (f : ℝ → ℂ) (e R ρ : ℝ) (K U : Set ℂ) : Prop where
  change : ∀ z ∈ K, Change (place f e ρ) z
  inj : InjOn (place f e ρ) K
  small : MapsTo (place f e ρ) K U
  width : ∀ z ∈ K, (ρ • z).re < e ∧ (ρ • z).im < e
  axes : ∀ z ∈ K, ∀ y ∈ Icc (-R) R, place f e ρ z = f y → onAxes e y (ρ • z)

variable {K : Set ℂ}

theorem Crossed.placement (q : Crossed f e R) (hk : IsCompact K)
    (hu : U ∈ 𝓝 (f e)) :
    ∀ᶠ ρ in 𝓝[>] 0, Placement f e R ρ K U := by
  have h := frame_change q
  obtain ⟨W, hw, hi⟩ := h.inj_near
  have hf : Tendsto (frame f e) (𝓝 0) (𝓝 (f e)) := by
    simpa only [frame_zero q.meet] using h.smooth.continuousAt.tendsto
  have hs : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ K,
      ρ • z ∈ W ∧ frame f e (ρ • z) ∈ U ∧ Change (frame f e) (ρ • z) ∧
      ∀ y ∈ Icc (-R) R, frame f e (ρ • z) = f y ↔ onAxes e y (ρ • z) := by
    apply hk.eventually_forall_of_forall_eventually
    intro z _
    have ht := (show Continuous (fun p : ℝ × ℂ => p.1 • p.2) by fun_prop).tendsto'
      (0, z) 0 (zero_smul _ _)
    exact ht.eventually ((eventually_mem_set.mpr hw).and ((hf.eventually hu).and
      (h.nhds.and q.axes)))
  have hh : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ K, (ρ • z).re < e ∧ (ρ • z).im < e := by
    apply hk.eventually_forall_of_forall_eventually
    intro z _
    have ht := (show Continuous (fun p : ℝ × ℂ => p.1 • p.2) by fun_prop).tendsto'
      (0, z) 0 (zero_smul _ _)
    exact ht.eventually ((Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (show (0 : ℂ).re < e from q.pos))).and
      (Complex.continuous_im.continuousAt.eventually
        (gt_mem_nhds (show (0 : ℂ).im < e from q.pos))))
  filter_upwards [self_mem_nhdsWithin, (hs.and hh).filter_mono nhdsWithin_le_nhds]
    with r hr ⟨hs, hh⟩
  have hp : 0 < r := hr
  let L := r • ContinuousLinearMap.id ℝ ℂ
  have hL (z : ℂ) : Change L z :=
    ⟨Eventually.of_forall fun _ => L.contDiff.contDiffAt, by
      rw [L.fderiv]; exact smul_right_injective ℂ hp.ne'⟩
  exact ⟨fun z hz => (hL z).follow (hs z hz).2.2.1,
    fun _ ha _ hb e => smul_right_injective ℂ hp.ne' (hi (hs _ ha).1 (hs _ hb).1 e),
    fun _ hz => (hs _ hz).2.1, hh, fun _ hz y hy => ((hs _ hz).2.2.2 y hy).mp⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The model cannot rejoin either exterior strand -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {R : ℝ} {e x y : ℝ} {χ P : ℝ → ℝ}
variable {ρ : ℝ}

theorem Placement.off (w : Placement f e R ρ (extent P χ) U) (hp : RootScale P)
    (hρ : 0 < ρ) (ht : t ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Ioo (-2 : ℝ) 2)
    (hy : y ∈ Icc (-R) R) (hn : y ∉ Ioo (-(e + 3 * ρ)) (e + 3 * ρ)) :
    place f e ρ (arms P χ t x) ≠ f y := by
  let z := arms P χ t x
  have hz : z ∈ extent P χ := mem_extent ht (Ioo_subset_Icc_self hx)
  obtain ⟨hl, hr⟩ := w.width z hz
  intro h
  rcases w.axes _ hz _ hy h with h₁ | h₁
  · have h₂ : (ρ • z).re = y + e := congrArg Complex.re h₁
    have h₃ : (ρ • z).im = 0 := congrArg Complex.im h₁
    have h₄ : y ≤ -(e + 3 * ρ) :=
      le_of_not_gt fun e => hn ⟨e, by linarith⟩
    rw [Complex.smul_re, smul_eq_mul] at h₂
    rw [Complex.smul_im, smul_eq_mul] at h₃
    have h₅ : z.re ≤ -3 := le_of_mul_le_mul_left (by linarith : ρ * z.re ≤ ρ * (-3)) hρ
    apply (arms_small hp hx h₅ t χ).1
    exact Complex.ext rfl ((mul_eq_zero.mp h₃).resolve_left hρ.ne')
  have h₂ : (ρ • z).im = e - y := congrArg Complex.im h₁
  have h₃ : (ρ • z).re = 0 := congrArg Complex.re h₁
  have h₄ : e + 3 * ρ ≤ y := le_of_not_gt fun e => hn ⟨by linarith, e⟩
  rw [Complex.smul_im, smul_eq_mul] at h₂
  rw [Complex.smul_re, smul_eq_mul] at h₃
  have h₅ : z.im ≤ -3 := le_of_mul_le_mul_left (by linarith : ρ * z.im ≤ ρ * (-3)) hρ
  apply (arms_small hp hx h₅ t χ).2
  exact Complex.ext ((mul_eq_zero.mp h₃).resolve_left hρ.ne') rfl

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
