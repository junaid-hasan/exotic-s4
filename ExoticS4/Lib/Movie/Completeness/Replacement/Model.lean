module

public import ExoticS4.Lib.Movie.Completeness.Arcs.PositiveLevel

/-! # A model satisfying the Whitney condition (F l.587–601). -/

@[expose] public noncomputable section

/-! ## The level conditions in complex coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {z : ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ} {l R : ℝ} {F : ℝ → ℝ → ℂ}
variable {A : Set ℂ} {e x y : ℝ}

/-- Coincidence of depths in a movie with the marked critical curve
described by a scalar equation (F l.587–601). -/
def paired (t x y : ℝ) : Prop := x = y ∨ x ^ 2 = t ∧ y = -x

theorem paired_symm (h : paired t x y) : paired t y x := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨by rwa [neg_sq], (neg_neg _).symm⟩

theorem paired_neg (ht : t < 0) : paired t x y ↔ x = y :=
  ⟨fun h => h.resolve_right fun e => ht.not_ge (e.1 ▸ sq_nonneg _), Or.inl⟩

theorem paired_sq (e x y : ℝ) :
    paired (e ^ 2) x y ↔ x = y ∨ x = -e ∧ y = e ∨ x = e ∧ y = -e := by
  constructor
  · rintro (h | ⟨h, rfl⟩)
    · exact Or.inl h
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h | h
    · exact Or.inr (Or.inr ⟨h, congrArg Neg.neg h⟩)
    exact Or.inr (Or.inl ⟨h, by rw [h, neg_neg]⟩)
  rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h, neg_sq], by rw [h, h', neg_neg]⟩
  exact Or.inr ⟨by rw [h], by rw [h, h']⟩

/-- A movie level on the indicated interval. Smoothness in the two
variables together is checked separately (F l.587–601). -/
structure Level (f : ℝ → ℂ) (t R : ℝ) : Prop where
  smooth : ∀ y ∈ Icc (-R) R, ContDiffAt ℝ ∞ f y
  branch : ∀ y ∈ Icc (-R) R, deriv f y = 0 ↔ t = 0 ∧ y = 0
  same : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, f x = f y ↔ paired t x y
  cross : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, x ≠ y → f x = f y → Spans f x y

theorem Level.immersed (q : Level f t R) (h : t ≠ 0) : ImmersedArc f R :=
  ⟨q.smooth, fun _ hy e => h ((q.branch _ hy).mp e).1⟩

theorem Level.simple (q : Level f t R) (h : t < 0) : InjOn f (Icc (-R) R) :=
  fun _ hx _ hy e => (paired_neg h).mp ((q.same _ hx _ hy).mp e)

theorem Level.crossed (q : Level f (e ^ 2) R) (he : e ∈ Ioo 0 R) :
    Crossed f e R := by
  have h : -e ∈ Icc (-R) R := ⟨(neg_le_neg he.2.le), by linarith [he.1, he.2]⟩
  have h' : e ∈ Icc (-R) R := ⟨by linarith [he.1, he.2], he.2.le⟩
  have e' : f (-e) = f e :=
    (q.same _ h _ h').mpr ((paired_sq _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  refine ⟨q.immersed (pow_ne_zero _ he.1.ne'), he.1, he.2, e', ?_,
    q.cross _ h _ h' (by linarith [he.1]) e'⟩
  intro y hy z hz e
  rcases (paired_sq _ _ _).mp ((q.same _ hy _ hz).mp e) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.1)
  exact Or.inr (Or.inr h.1)

theorem Crossed.level (q : Crossed f e R) : Level f (e ^ 2) R := by
  refine ⟨q.smooth, fun t ht => by simp [q.regular _ ht, q.pos.ne'], ?_, ?_⟩
  · intro x hx y hy
    rw [paired_sq]
    constructor
    · intro h
      rcases q.only _ hx _ hy h with h' | h' | h'
      · exact Or.inl h'
      · rcases q.only _ hy _ hx h.symm with e | e | e
        · exact Or.inl e.symm
        · exact Or.inl (h'.trans e.symm)
        exact Or.inr (Or.inl ⟨h', e⟩)
      rcases q.only _ hy _ hx h.symm with e | e | e
      · exact Or.inl e.symm
      · exact Or.inr (Or.inr ⟨h', e⟩)
      exact Or.inl (h'.trans e.symm)
    rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact q.meet
    exact q.meet.symm
  intro x hx y hy hn he
  rcases (q.only _ hx _ hy he).resolve_left hn with h | h <;>
    rcases (q.only _ hy _ hx he.symm).resolve_left hn.symm with k | k
  · exact (hn (h.trans k.symm)).elim
  · rw [h, k]; exact q.span
  · rw [h, k]
    intro z
    obtain ⟨a, b, e⟩ := q.span z
    exact ⟨b, a, (add_comm _ _).trans e⟩
  exact (hn (h.trans k.symm)).elim

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Regular levels under changes of plane coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z p : ℂ} {f : ℝ → ℂ} {j : ℝ → ℝ} {R : ℝ} {e x y : ℝ}

theorem Change.deriv_comp (q : Change u (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    deriv (u ∘ f) x = fderiv ℝ u (f x) (deriv f x) :=
  ((q.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (hf.differentiableAt (by simp)).hasDerivAt).deriv

theorem Spans.post (h : Spans f x y) (hx : ContDiffAt ℝ ∞ f x)
    (hy : ContDiffAt ℝ ∞ f y) (he : f x = f y) (hu : Change u (f x)) :
    Spans (u ∘ f) x y := by
  intro z
  have hv : Change u (f y) := he ▸ hu
  have hs : Surjective (fderiv ℝ u (f x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ u (f x)).toLinearMap) rfl).mp hu.rank
  obtain ⟨p, rfl⟩ := hs z
  obtain ⟨a, b, e⟩ := h p
  exact ⟨a, b, by rw [hu.deriv_comp hx, hv.deriv_comp hy, ← he, ← map_smul, ← map_smul,
    ← map_add, e]⟩

theorem Level.post (q : Level f t R) (hi : InjOn u (f '' Icc (-R) R))
    (h : ∀ x ∈ Icc (-R) R, Change u (f x)) : Level (u ∘ f) t R := by
  have he {x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
      (u ∘ f) x = (u ∘ f) y ↔ f x = f y :=
    ⟨fun h => hi (mem_image_of_mem f hx) (mem_image_of_mem f hy) h, congrArg u⟩
  refine ⟨fun x hx => (h _ hx).smooth.comp _ (q.smooth _ hx), ?_,
    fun _ hx _ hy => (he hx hy).trans (q.same _ hx _ hy), ?_⟩
  · intro x hx
    rw [(h _ hx).deriv_comp (q.smooth _ hx), ← q.branch _ hx]
    exact ⟨fun e => (h _ hx).rank (e.trans (map_zero _).symm), fun e => by rw [e, map_zero]⟩
  intro x hx y hy hn e
  have hh := (he hx hy).mp e
  exact (q.cross x hx y hy hn hh).post (q.smooth _ hx) (q.smooth _ hy) hh (h _ hx)

theorem Spans.pre (h : Spans f (j x) (j y)) (hx : ContDiffAt ℝ ∞ f (j x))
    (hy : ContDiffAt ℝ ∞ f (j y)) (hj : Forward j x) (hk : Forward j y) :
    Spans (f ∘ j) x y := by
  have h₁ := (hx.differentiableAt (by simp)).hasDerivAt.scomp x
    (hj.1.differentiableAt (by simp)).hasDerivAt
  have h₂ := (hy.differentiableAt (by simp)).hasDerivAt.scomp y
    (hk.1.differentiableAt (by simp)).hasDerivAt
  intro z
  obtain ⟨a, b, h⟩ := h z
  exact ⟨a / deriv j x, b / deriv j y, by rw [h₁.deriv, h₂.deriv, smul_smul, smul_smul,
    div_mul_cancel₀ _ hj.2.ne', div_mul_cancel₀ _ hk.2.ne', h]⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The elementary crossing model with stationary outside parts -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a : ℝ} {h : ℝ → ℂ} {z : ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {x y : ℝ}
local notation "V" => FlagSourcePlane
variable {χ : ℝ → ℝ}

/-- The time-dependent term in the model is present up to and beyond
both crossing depths, and vanishes near the ends (F l.587–601). -/
structure ModelCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  pos : ∀ x, 0 ≤ χ x
  core : ∀ x, x ^ 2 ≤ 2 → χ x = 1
  end_eq : ∀ x, 3 ≤ x ^ 2 → χ x = 0

theorem modelCutoff : ∃ χ, ModelCutoff χ := by
  obtain ⟨w, hw, hm, _, hl, hr⟩ := ramp (show (2 : ℝ) < 3 by norm_num)
  refine ⟨fun x => 1 - w (x ^ 2), contDiff_const.sub (hw.comp (contDiff_id.pow 2)),
    fun _ => sub_nonneg.mpr (hm _).2, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hl _ hx, sub_zero]
  rw [hr _ hx, sub_self]

/-- Horizontal coordinate of the model (F l.587–601). -/
def radius (χ : ℝ → ℝ) (t x : ℝ) := x ^ 2 - 1 + (1 - t) * χ x

/-- A family of planar curves with exactly the required crossing
equation and a nondegenerate branch (F l.587–601). -/
def prototype (χ : ℝ → ℝ) (t x : ℝ) : ℂ := ⟨radius χ t x, x * radius χ t x⟩

namespace ModelCutoff

variable (q : ModelCutoff χ)

include q

theorem radius_smooth (t : ℝ) : ContDiff ℝ ∞ (radius χ t) := by
  have h := q.smooth
  unfold radius
  fun_prop

theorem smooth_model : ContDiff ℝ ∞ (fun z : V => prototype χ z.1 z.2) := by
  have h := q.smooth
  have h₀ : ContDiff ℝ ∞ (fun z : V => radius χ z.1 z.2) := by unfold radius; fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h₀.prodMk (contDiff_snd.mul h₀))

theorem smooth_at (t : ℝ) : ContDiff ℝ ∞ (prototype χ t) :=
  trace_smooth (q.radius_smooth t) (contDiff_id.mul (q.radius_smooth t))

theorem near (hx : x ^ 2 < 2) (t : ℝ) : radius χ t =ᶠ[𝓝 x] fun y => y ^ 2 - t := by
  filter_upwards [(show Continuous (fun t : ℝ => t ^ 2) by fun_prop).continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  rw [radius, q.core _ (le_of_lt hy)]
  ring

theorem radius_zero (ht : t ≤ 1) : radius χ t x = 0 ↔ x ^ 2 = t := by
  rcases lt_or_ge (x ^ 2) 2 with hx | hx
  · rw [(q.near hx t).eq_of_nhds, sub_eq_zero]
  have h : 0 < radius χ t x := add_pos_of_pos_of_nonneg
    (by linarith) (mul_nonneg (sub_nonneg.mpr ht) (q.pos _))
  exact iff_of_false h.ne' (by linarith)

theorem same (ht : t ≤ 1) : prototype χ t x = prototype χ t y ↔ paired t x y := by
  constructor
  · intro h
    have h₁ : radius χ t x = radius χ t y := congrArg Complex.re h
    have h₂ : x * radius χ t x = y * radius χ t y := congrArg Complex.im h
    rcases eq_or_ne (radius χ t x) 0 with he | he
    · have h₃ := (q.radius_zero ht).mp he
      have h₄ := (q.radius_zero ht).mp (h₁.symm.trans he)
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (h₄.trans h₃.symm) with h | h
      · exact Or.inl h.symm
      exact Or.inr ⟨h₃, h⟩
    rw [← h₁] at h₂
    exact Or.inl (mul_right_cancel₀ he h₂)
  rintro (rfl | ⟨h, rfl⟩)
  · rfl
  simp [prototype, (q.radius_zero ht).mpr h,
    (q.radius_zero ht).mpr ((neg_sq x).trans h)]

end ModelCutoff

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Vertical derivatives and the transverse double points of the model -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {R : ℝ} {e x y : ℝ} {χ : ℝ → ℝ}

namespace ModelCutoff

variable (q : ModelCutoff χ)

include q

theorem velocity (t x : ℝ) :
    deriv (prototype χ t) x =
      ⟨deriv (radius χ t) x, radius χ t x + x * deriv (radius χ t) x⟩ := by
  have hd := ((q.radius_smooth t).differentiable (by simp) x).hasDerivAt
  have h := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
    (hd.prodMk ((hasDerivAt_id' x).fun_mul hd))).deriv
  rw [one_mul] at h
  exact h

theorem velocity_core (hx : x ^ 2 < 2) (t : ℝ) :
    deriv (prototype χ t) x = ⟨2 * x, 3 * x ^ 2 - t⟩ := by
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 - t) (2 * x) x :=
    by simpa using! (((hasDerivAt_id' x).pow 2).sub_const t)
  rw [q.velocity, (q.near hx t).deriv_eq, (q.near hx t).eq_of_nhds, hd.deriv]
  exact Complex.ext rfl (by change x ^ 2 - t + x * (2 * x) = _; dsimp; ring)

theorem branch (ht : t ≤ 1) : deriv (prototype χ t) x = 0 ↔ t = 0 ∧ x = 0 := by
  constructor
  · intro h
    have h₁ : deriv (radius χ t) x = 0 :=
      congrArg Complex.re ((q.velocity t x).symm.trans h)
    have h₂ : radius χ t x + x * deriv (radius χ t) x = 0 :=
      congrArg Complex.im ((q.velocity t x).symm.trans h)
    rw [h₁, mul_zero, add_zero] at h₂
    have e := (q.radius_zero ht).mp h₂
    have h₃ : 2 * x = 0 :=
      congrArg Complex.re ((q.velocity_core (show x ^ 2 < 2 by linarith) t).symm.trans h)
    have hx : x = 0 := by linarith
    exact ⟨by rw [hx] at e; linarith, hx⟩
  rintro ⟨rfl, rfl⟩
  rw [q.velocity_core (by norm_num)]
  exact Complex.ext (by norm_num) (by norm_num)

theorem spans (ht : t ≤ 1) (he : x ^ 2 = t) (hn : x ≠ 0) :
    Spans (prototype χ t) x (-x) := by
  intro z
  refine ⟨z.re / (4*x) + z.im / (4*x^2), -z.re / (4*x) + z.im / (4*x^2), ?_⟩
  rw [q.velocity_core (show x ^ 2 < 2 by linarith),
    q.velocity_core (show (-x) ^ 2 < 2 by rw [neg_sq]; linarith), ← he]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    field_simp <;> ring

theorem level (ht : t ≤ 1) (R : ℝ) : Level (prototype χ t) t R := by
  refine ⟨fun _ _ => (q.smooth_at t).contDiffAt, fun _ _ => q.branch ht,
    fun _ _ _ _ => q.same ht, ?_⟩
  intro x hx y hy hn e
  obtain ⟨he, rfl⟩ := ((q.same ht).mp e).resolve_left hn
  exact q.spans ht he (by rintro rfl; simp at hn)

end ModelCutoff

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Straightening both arms of the explicit model -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {z : ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ} {A : Set ℂ} {e x : ℝ} {P : ℝ → ℝ}

/-- A positive smooth continuation of the square root used on the two
outer arms of the model (F l.587–601). -/
structure RootScale (P : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  pos : ∀ x, 0 < P x
  exact : ∀ x, -(1 / 2) ≤ x → P x = Real.sqrt (1 + x)

theorem root_scale : ∃ P, RootScale P := by
  obtain ⟨w, hw, hm, _, hl, hr⟩ := ramp (show -(3 / 4 : ℝ) < -(1 / 2) by norm_num)
  have h (x : ℝ) : 0 < 1 + w x * x := by
    rcases le_or_gt x (-(3 / 4)) with e | e
    · rw [hl _ e]; norm_num
    rcases le_total x 0 with h | h
    · nlinarith [(hm x).2]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hm x).1 h)
  refine ⟨fun x => Real.sqrt (1 + w x * x),
    (contDiff_const.add (hw.mul contDiff_id)).sqrt (fun x => (h x).ne'),
    fun x => Real.sqrt_pos.mpr (h x), fun x hx => ?_⟩
  rw [hr _ hx, one_mul]

/-- A single smooth plane map which puts the outer arms on the
coordinate axes with the chosen signs (F l.587–601). -/
def straighten (P : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨(-z.re + z.im / P z.re) / 2, (-z.re - z.im / P z.re) / 2⟩

/-- Explicit inverse to the straightening map (F l.587–601). -/
def restore (P : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨-(z.re + z.im), P (-(z.re + z.im)) * (z.re - z.im)⟩

theorem RootScale.smooth_map (d : RootScale P) : ContDiff ℝ ∞ (straighten P) := by
  have h₁ : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have h₂ : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hd := h₂.div (d.smooth.comp h₁) (fun z => (d.pos _).ne')
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((h₁.neg.add hd).div_const 2).prodMk ((h₁.neg.sub hd).div_const 2))

theorem RootScale.inverse (d : RootScale P) : LeftInverse (restore P) (straighten P) := by
  intro z
  have he : -((straighten P z).re + (straighten P z).im) = z.re := by
    simp only [straighten]; ring
  have h : (straighten P z).re - (straighten P z).im = z.im / P z.re := by
    simp only [straighten]; ring
  exact Complex.ext he (by
    change P (-( _ + _)) * (_ - _) = _
    rw [he, h, mul_div_cancel₀ _ (d.pos _).ne'])

theorem RootScale.change (d : RootScale P) (z : ℂ) : Change (straighten P) z := by
  have h₁ : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have h₂ : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have h := (h₁.add h₂).neg
  have hc : ContDiff ℝ ∞ (restore P) := Complex.equivRealProdCLM.symm.contDiff.comp
    (h.prodMk ((d.smooth.comp h).mul (h₁.sub h₂)))
  exact ⟨Eventually.of_forall fun _ => d.smooth_map.contDiffAt,
    rank_cancel d.smooth_map hc d.inverse z⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Exact ray germs and separation from the outer axes -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {z : ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ} {e x y : ℝ} {χ P : ℝ → ℝ}

/-- The prototype in coordinates adapted to the actual crossing
(F l.587–601). -/
def arms (P χ : ℝ → ℝ) (t x : ℝ) := straighten P (prototype χ t x)

theorem RootScale.arms_eq (d : RootScale P) (x : ℝ)
    (h : radius χ t x = x ^ 2 - 1) (hx : 1 / 2 ≤ x ^ 2) :
    arms P χ t x =
      ⟨(1 - x ^ 2 + x * (x ^ 2 - 1) / |x|) / 2,
       (1 - x ^ 2 - x * (x ^ 2 - 1) / |x|) / 2⟩ := by
  have hp : P (x ^ 2 - 1) = |x| := by
    rw [d.exact _ (by linarith), add_sub_cancel, Real.sqrt_sq_eq_abs]
  simp only [arms, straighten, prototype, h, hp, neg_sub]

theorem RootScale.left_arm (d : RootScale P)
    (h : radius χ t x = x ^ 2 - 1) (hx : 1 / 2 ≤ x ^ 2) (hn : x < 0) :
    arms P χ t x = ((1 - x ^ 2 : ℝ) : ℂ) := by
  rw [d.arms_eq x h hx, abs_of_neg hn]
  have h₀ := hn.ne
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> field_simp <;> ring

theorem RootScale.right_arm (d : RootScale P)
    (h : radius χ t x = x ^ 2 - 1) (hx : 1 / 2 ≤ x ^ 2) (hn : 0 < x) :
    arms P χ t x = upright (1 - x ^ 2) := by
  rw [d.arms_eq x h hx, abs_of_pos hn]
  have h₀ := hn.ne'
  apply Complex.ext <;> simp only [upright] <;> field_simp <;> ring

theorem arms_small (d : RootScale P) (hx : x ∈ Ioo (-2 : ℝ) 2) (hy : y ≤ -3)
    (t : ℝ) (χ : ℝ → ℝ) :
    arms P χ t x ≠ (y : ℂ) ∧ arms P χ t x ≠ upright y := by
  have hs : x ^ 2 < 4 := by nlinarith [hx.1, hx.2]
  have hp : P (-y) ^ 2 = 1 + -y := by
    rw [d.exact _ (by linarith), Real.sq_sqrt (by linarith)]
  have hz : -y ≠ 0 := by linarith
  have h (z : ℂ) (he : arms P χ t x = z) : prototype χ t x = restore P z :=
    (d.inverse _).symm.trans (congrArg (restore P) he)
  constructor
  · intro e
    have he := h _ e
    have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    simp only [prototype, restore, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      sub_zero] at h₁ h₂
    have h₃ : x = -P (-y) := mul_right_cancel₀ hz (by
      rw [h₁] at h₂
      simpa using h₂)
    rw [h₃, neg_sq, hp] at hs
    linarith
  intro e
  have he := h _ e
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp only [prototype, restore, upright, zero_add, zero_sub] at h₁ h₂
  have h₃ : x = P (-y) := mul_right_cancel₀ hz (by rwa [h₁] at h₂)
  rw [h₃, hp] at hs
  linarith

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The mixed second derivative at the model branch -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {z : ℂ} {x y : ℝ}
local notation "V" => FlagSourcePlane
variable {χ : ℝ → ℝ} {G : ℝ → ℝ → ℂ}
local notation "north" => ((0, 1) : V)

theorem deriv_slice {z : V} (h : ContDiffAt ℝ ∞ (uncurry G) z) :
    deriv (G z.1) z.2 = fderiv ℝ (uncurry G) z north := by
  have hd : HasDerivAt (fun y => (z.1, y)) north z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd).deriv

theorem ModelCutoff.zero (q : ModelCutoff χ) :
    uncurry (prototype χ) 0 = 0 ∧ fderiv ℝ (uncurry (prototype χ)) 0 north = 0 := by
  constructor
  · have he := (q.radius_zero (show (0 : ℝ) ≤ 1 by norm_num)).mpr (show (0 : ℝ)^2 = 0 by simp)
    change prototype χ 0 0 = 0
    simp [prototype, he]
    rfl
  rw [← deriv_slice (show ContDiffAt ℝ ∞ (uncurry (prototype χ)) 0 from
    q.smooth_model.contDiffAt)]
  exact (q.branch (by norm_num : (0 : ℝ) ≤ 1)).mpr ⟨rfl, rfl⟩

theorem ModelCutoff.second (q : ModelCutoff χ) (w : V)
    (hw : fderiv ℝ (fderiv ℝ (uncurry (prototype χ))) 0 w north = 0) : w = 0 := by
  let D := fun z : V => fderiv ℝ (uncurry (prototype χ)) z north
  let J := fun z : V => ((⟨2 * z.2, 3 * z.2 ^ 2 - z.1⟩) : ℂ)
  have he : D =ᶠ[𝓝 0] J := by
    have h := (show Continuous (fun z : V => z.2 ^ 2) by fun_prop).tendsto' 0 0 (by simp)
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with z hz
    exact (deriv_slice (G := prototype χ) (z := z) q.smooth_model.contDiffAt).symm.trans
      (q.velocity_core hz _)
  have hd : fderiv ℝ D 0 w = 0 := by
    have hf : ContDiffAt ℝ ∞ (uncurry (prototype χ)) 0 := q.smooth_model.contDiffAt
    have h := (hf.hasFDerivAt_fderiv (by simp)).clm_apply (hasFDerivAt_const north (0 : V))
    rw [show fderiv ℝ D 0 = _ from h.fderiv]
    change fderiv ℝ (uncurry (prototype χ)) 0 0 +
      fderiv ℝ (fderiv ℝ (uncurry (prototype χ))) 0 w north = 0
    rw [map_zero, zero_add, hw]
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0 : V))
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0 : V))
  have hj := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (0 : V)
    ((h₂.const_smul (2 : ℝ)).prodMk ((((h₂.mul h₂).const_smul (3 : ℝ))).sub h₁))
  have he' : J = fun z : V => ((⟨2 * z.2, 3 * (z.2 * z.2) - z.1⟩) : ℂ) := by
    simp only [J, pow_two]
  rw [he.fderiv_eq, he', show fderiv ℝ
    (fun z : V => ((⟨2 * z.2, 3 * (z.2 * z.2) - z.1⟩) : ℂ)) 0 = _ from hj.fderiv] at hd
  have h₃ : 2 * w.2 = 0 := congrArg Complex.re hd
  have h₄ : 3 * (0 * w.2 + 0 * w.2) - w.1 = 0 := congrArg Complex.im hd
  exact Prod.ext (by simpa using h₄) (by simpa using h₃)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The strong condition in arbitrary smooth model coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {l : ℝ} {F : ℝ → ℝ → ℂ} {A : Set ℂ} {e : ℝ}
local notation "V" => FlagSourcePlane
variable {χ : ℝ → ℝ} {G : ℝ → ℝ → ℂ}
local notation "north" => ((0, 1) : V)

/-- A family given near the origin by a model branch in smooth plane
coordinates (F l.587–601). -/
def Standard (G : ℝ → ℝ → ℂ) : Prop :=
  ∃ (χ : ℝ → ℝ) (u : ℂ → ℂ), ModelCutoff χ ∧ Change u 0 ∧
    ∀ᶠ z : V in 𝓝 0, G z.1 z.2 = u (prototype χ z.1 z.2)

theorem Standard.congr (q : Standard G) {F : ℝ → ℝ → ℂ}
    (he : uncurry F =ᶠ[𝓝 (0 : V)] uncurry G) : Standard F := by
  obtain ⟨χ, u, hχ, hu, e⟩ := q
  exact ⟨χ, u, hχ, hu, (he.and e).mono fun _ h => h.1.trans h.2⟩

theorem ModelCutoff.post_strong (q : ModelCutoff χ) {v : ℂ → V}
    (hs : ContDiffAt ℝ ∞ v 0) (hi : Injective (fderiv ℝ v 0)) :
    Strong (v ∘ uncurry (prototype χ)) := by
  have hv : ContDiffAt ℝ 2 v (uncurry (prototype χ) 0) := by
    rw [q.zero.1]
    exact hs.of_le (by norm_num)
  have hf : ContDiffAt ℝ 2 (uncurry (prototype χ)) 0 :=
    q.smooth_model.contDiffAt.of_le (by norm_num)
  intro w hw
  rw [fderiv_fderiv_comp_apply hv hf w north, q.zero.2, map_zero, zero_add, q.zero.1] at hw
  exact q.second w (hi (hw.trans (map_zero _).symm))

theorem Standard.strong (q : Standard G) :
    Strong (Complex.equivRealProdCLM ∘ uncurry G) := by
  obtain ⟨χ, u, hχ, hu, e⟩ := q
  let L := Complex.equivRealProdCLM
  have hd : ContDiffAt ℝ ∞ (L ∘ u) 0 := L.contDiff.contDiffAt.comp _ hu.smooth
  have hi : Injective (fderiv ℝ (L ∘ u) 0) := by
    rw [fderiv_comp _ L.differentiableAt (hu.smooth.differentiableAt (by simp)),
      ContinuousLinearEquiv.fderiv]
    exact L.injective.comp hu.rank
  apply (hχ.post_strong hd hi).congr
  exact e.mono fun _ he => congrArg L he

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
