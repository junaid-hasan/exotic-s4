module

public import ExoticS4.Lib.Movie.Completeness.Planar.Approximation
public import TauCeti.Analysis.Analytic.Complexification.Basic
public import TauCeti.Topology.JordanCurve.Path

/-! # An analytic arc in a Jordan curve (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {u t r : ℝ} {x y p z w : V}

/-! ## A smooth parameter for a punctured side -/

section

namespace Arc

variable {g h : ℝ → V} {a b : ℝ}

/-- A simple arc starting at the point to be repaired. Its tangent
may vanish only at the start (F l.587–601). -/
structure Side (g : ℝ → V) (R : ℝ) : Prop where
  pos : 0 < R
  smooth : ∀ t ∈ Icc 0 R, ContDiffAt ℝ ∞ g t
  inj : InjOn g (Icc 0 R)
  regular : ∀ t ∈ Ioc 0 R, deriv g t ≠ 0

namespace Side

variable {R : ℝ} (d : Side g R)

theorem continuous (d : Side g R) : ContinuousOn g (Icc 0 R) :=
  fun _ hx => (d.smooth _ hx).continuousAt.continuousWithinAt

theorem parameter (d : Side g R) (b : ℝ → ℝ)
    (hb : ∀ t ∈ Ioo 0 R, ContDiffAt ℝ ∞ b t) :
    ∃ T : V → ℝ, (∀ x, x ≠ g 0 → ContDiffAt ℝ ∞ T x) ∧
      ∀ t ∈ Ioc 0 (R / 2), T (g t) = b t := by
  let J := Icc (0 : ℝ) (R / 2)
  let A (x : V) := {a : ℝ | ∀ t ∈ J, g t = x → a = b t}
  have hj : J ⊆ Icc 0 R := Icc_subset_Icc_right (half_le_self d.pos.le)
  have ha (x : V) (_ : x ∈ ({g 0}ᶜ : Set V)) : Convex ℝ (A x) := by
    intro y hy z hz a b _ _ he t ht h
    rw [hy t ht h, hz t ht h, ← add_smul, he, one_smul]
  have hc : IsCompact (g '' J) :=
    isCompact_Icc.image_of_continuousOn (d.continuous.mono hj)
  obtain ⟨T, h₁⟩ := select_open isClosed_singleton.isOpen_compl A ha (by
    intro x hx
    by_cases hm : x ∈ g '' J
    · obtain ⟨t, ht, rfl⟩ := hm
      have hne : t ≠ 0 := fun h => hx (congrArg g h)
      have hi : t ∈ Ioo 0 R := ⟨ht.1.lt_of_ne (Ne.symm hne),
        ht.2.trans_lt (half_lt_self d.pos)⟩
      have hr : Injective (fderiv ℝ g t) := by
        rw [((d.smooth _ (hj ht)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
        intro u v huv
        exact (smul_left_injective ℝ (d.regular _ ⟨hi.1, (hj ht).2⟩)) huv
      obtain ⟨U, hU, hu⟩ := extend_sheet (a := t)
        ((isOpen_Ioo.eventually_mem hi).mono fun _ h => d.smooth _ (Ioo_subset_Icc_self h))
        hr (g := id) (Eventually.of_forall fun _ => contDiffAt_id)
      have hu' : ∀ᶠ y in 𝓝 (g t), b (U y) ∈ A y := by
        apply (isCompact_Icc (a := (0 : ℝ)) (b := R / 2)).eventually_forall_of_forall_eventually
        intro w hw
        by_cases he : g w = g t
        · obtain rfl := d.inj (hj hw) (hj ht) he
          filter_upwards [(continuousAt_snd (p := (g w, w))).eventually hu] with y hy
          exact fun e => congrArg b ((congrArg U e.symm).trans hy)
        have hg := (d.smooth w (hj hw)).continuousAt
        filter_upwards [((hg.comp (continuousAt_snd (p := (g t, w)))).sub
          continuousAt_fst).eventually_ne (sub_ne_zero.mpr he)] with y hy
        exact fun e => False.elim (hy (sub_eq_zero.mpr e))
      have ht' : Tendsto U (𝓝 (g t)) (𝓝 t) := by
        have he' : U (g t) = t := hu.self_of_nhds
        simpa only [he'] using! hU.self_of_nhds.continuousAt.tendsto
      refine ⟨b ∘ U, Eventually.and ?_ hu'⟩
      filter_upwards [hU, ht'.eventually (isOpen_Ioo.eventually_mem hi)] with y hy hm
      exact (hb _ hm).comp y hy
    exact ⟨fun _ => 0, (hc.isClosed.isOpen_compl.eventually_mem hm).mono
      fun _ h => ⟨contDiffAt_const, fun w hw he => False.elim (h ⟨w, hw, he⟩)⟩⟩)
  refine ⟨T, fun x hx => (h₁ x hx).1, fun t ht => ?_⟩
  have hn : g t ≠ g 0 := (d.inj.ne (hj ⟨ht.1.le, ht.2⟩) (left_mem_Icc.mpr d.pos.le)
    ht.1.ne')
  exact (h₁ _ hn).2 _ ⟨ht.1.le, ht.2⟩ rfl

end Side

end Arc

end

/-! ## Analytic parametrization up to a singular end -/

section

namespace Arc

variable {g h : ℝ → V} {H : V → V} {B : Set V}

namespace Side

variable {R : ℝ}

/-- Real coordinate covering an open half-arc (F l.587–601). -/
def depth (R s : ℝ) := R / (1 + Real.exp s)

/-- Inverse coordinate to `depth` (F l.587–601). -/
def index (R t : ℝ) := Real.log (R / t - 1)

theorem depth_mem (hr : 0 < R) (s : ℝ) : depth R s ∈ Ioo 0 R := by
  unfold depth
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
    (by nlinarith [mul_pos hr (Real.exp_pos s)])⟩

theorem analytic_index (ht : t ∈ Ioo 0 R) : AnalyticAt ℝ (index R) t := by
  have hp : 0 < R / t - 1 := sub_pos.mpr ((one_lt_div ht.1).mpr ht.2)
  exact ((analyticAt_const.div analyticAt_id ht.1.ne').sub analyticAt_const).log hp

theorem smooth_index (ht : t ∈ Ioo 0 R) : ContDiffAt ℝ ∞ (index R) t := by
  have hp : 0 < R / t - 1 := sub_pos.mpr ((one_lt_div ht.1).mpr ht.2)
  exact (((contDiffAt_const (c := R)).div contDiffAt_id ht.1.ne').sub
    contDiffAt_const).log hp.ne'

theorem depth_index (ht : t ∈ Ioo 0 R) : depth R (index R t) = t := by
  have hp : 0 < R / t - 1 := sub_pos.mpr ((one_lt_div ht.1).mpr ht.2)
  rw [index, depth, Real.exp_log hp, add_sub_cancel]
  field_simp [ht.1.ne', (ht.1.trans ht.2).ne']

theorem analytic_side (d : Side g R) (hb : IsClosed B)
    (he : ∀ t ∈ Ioc 0 (R / 2), g t ∉ B) :
    ∃ (H : V → V) (h : ℝ → V), Small (g 0) H ∧ AnalyticOnNhd ℝ h univ ∧
      (∀ t ∈ Ioc 0 (R / 2), g t + H (g t) = h (index R t)) ∧ ∀ x ∈ B, H x = 0 := by
  let G := g ∘ depth R
  have hg : ContDiff ℝ ∞ G := by
    have hs : ContDiff ℝ ∞ (depth R) := by
      unfold depth
      fun_prop (disch := intro; positivity)
    exact contDiff_iff_contDiffAt.mpr fun s =>
      (d.smooth _ (Ioo_subset_Icc_self (depth_mem d.pos s))).comp _ hs.contDiffAt
  have h₀ := left_mem_Icc.mpr d.pos.le
  have hp (s : ℝ) : G s ≠ g 0 :=
    d.inj.ne (Ioo_subset_Icc_self (depth_mem d.pos s)) h₀ (depth_mem d.pos s).1.ne'
  obtain ⟨T, hT, hi⟩ := d.parameter (index R) fun _ ht => smooth_index ht
  have hk := isCompact_Icc.image_of_continuousOn (d.continuous.mono
    (Icc_subset_Icc_right (half_le_self d.pos.le)))
  obtain ⟨H, h, h₁, h₂, h₃, h₄⟩ := edit hk hb (p := g 0) (by
    rintro x ⟨t, ht, rfl⟩ hm
    exact congrArg g (by_contra fun hn => he _ ⟨ht.1.lt_of_ne (Ne.symm hn), ht.2⟩ hm))
    hg hp T hT (by
      rintro x ⟨t, ht, rfl⟩ hm
      have h' : 0 < t := ht.1.lt_of_ne fun e => hm (congrArg g e.symm)
      rw [hi t ⟨h', ht.2⟩, show G = g ∘ depth R from rfl, comp_apply,
        depth_index ⟨h', ht.2.trans_lt (half_lt_self d.pos)⟩])
  refine ⟨H, h, h₁, h₂, fun t ht => ?_, h₄⟩
  have hm := d.inj.ne (show t ∈ Icc 0 R from ⟨ht.1.le,
    ht.2.trans (half_le_self d.pos.le)⟩) h₀ ht.1.ne'
  rw [h₃ _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ hm, hi _ ht]

end Side

end Arc

end

/-! ## Analytic coordinates on the punctured singular arc -/

section

namespace Arc

variable {g h : ℝ → V} {H : V → V}

/-- A continuous simple arc with no loss of smooth rank away from the
distinguished point (F l.587–601). -/
structure Simple (g : ℝ → V) (R : ℝ) : Prop where
  pos : 0 < R
  smooth : ∀ t ∈ Icc (-R) R, ContDiffAt ℝ ∞ g t
  inj : InjOn g (Icc (-R) R)
  regular : ∀ t ∈ Icc (-R) R, t ≠ 0 → deriv g t ≠ 0

namespace Simple

variable {R : ℝ} (d : Simple g R)

include d

theorem side : Side g R := by
  have h : Icc 0 R ⊆ Icc (-R) R := Icc_subset_Icc_left (neg_nonpos.mpr d.pos.le)
  exact ⟨d.pos, fun t ht => d.smooth t (h ht), d.inj.mono h,
    fun t ht => d.regular t (h ⟨ht.1.le, ht.2⟩) ht.1.ne'⟩

theorem reverse : Simple (fun t => g (-t)) R := by
  have h (t : ℝ) (ht : t ∈ Icc (-R) R) : -t ∈ Icc (-R) R :=
    ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
  refine ⟨d.pos, fun t ht => (d.smooth _ (h t ht)).comp t contDiffAt_id.neg,
    fun s hs t ht he => neg_injective (d.inj (h _ hs) (h _ ht) he), ?_⟩
  intro t ht hn
  have hd := ((d.smooth _ (h _ ht)).differentiableAt (by simp)).hasDerivAt
  have he := (hd.scomp (h := Neg.neg) t (hasDerivAt_id' t).neg).deriv
  rw [show (fun t => g (-t)) = g ∘ Neg.neg from rfl, he]
  simpa using! d.regular _ (h _ ht) (neg_ne_zero.mpr hn)

theorem change_side : ∃ H, Small (g 0) H ∧ (∀ t ∈ Icc (-R) 0, H (g t) = 0) ∧
    ∀ t ∈ Ioo 0 (R / 2), AnalyticAt ℝ (fun s => g s + H (g s)) t := by
  have hm : Icc (-R) 0 ⊆ Icc (-R) R := Icc_subset_Icc_right d.pos.le
  have hc : ContinuousOn g (Icc (-R) 0) := fun _ hx =>
    (d.smooth _ (hm hx)).continuousAt.continuousWithinAt
  obtain ⟨H, h, hH, hh, he, h₀⟩ := d.side.analytic_side
    (isCompact_Icc.image_of_continuousOn hc).isClosed (by
      rintro t ht ⟨u, hu, he⟩
      have h₁ := d.inj (hm hu)
        ⟨(neg_nonpos.mpr d.pos.le).trans ht.1.le, ht.2.trans (half_le_self d.pos.le)⟩ he
      exact ht.1.not_ge (h₁ ▸ hu.2))
  refine ⟨H, hH, fun t ht => h₀ _ ⟨t, ht, rfl⟩, fun t ht => ?_⟩
  have hi : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans (half_lt_self d.pos)⟩
  apply ((hh _ trivial).comp (Side.analytic_index hi)).congr
  filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy
  exact (he y ⟨hy.1, hy.2.le⟩).symm

theorem change : ∃ A : V → V, ContDiff ℝ 1 A ∧ A (g 0) = g 0 ∧
    fderiv ℝ A (g 0) = ContinuousLinearMap.id ℝ V ∧
    (∀ x, x ≠ g 0 → ContDiffAt ℝ ∞ A x) ∧
    ∀ t ∈ Ioo (-(R / 2)) (R / 2), t ≠ 0 → AnalyticAt ℝ (A ∘ g) t := by
  obtain ⟨H, hH, h₁, h₂⟩ := d.change_side
  obtain ⟨J, hJ, h₃, h₄⟩ := d.reverse.change_side
  simp only [neg_zero] at hJ
  let A := fun x => x + H x + J x
  refine ⟨A, (contDiff_id.add hH.regular).add hJ.regular,
    by simp [A, hH.zero, hJ.zero], ?_,
    fun x hx => (contDiffAt_id.add (hH.smooth x hx)).add (hJ.smooth x hx), ?_⟩
  · simpa using! (((hasFDerivAt_id (𝕜 := ℝ) (g 0)).add hH.derivative).add hJ.derivative).fderiv
  intro t ht hn
  rcases hn.lt_or_gt with h | h
  · have he : -t ∈ Ioo 0 (R / 2) := ⟨neg_pos.mpr h, by linarith [ht.1]⟩
    apply ((h₄ _ he).comp (g := fun s => g (-s) + J (g (-s))) analyticAt_id.neg).congr
    filter_upwards [isOpen_Ioo.eventually_mem (show t ∈ Ioo (-R) 0 from
      ⟨(neg_le_neg (half_le_self d.pos.le)).trans_lt ht.1, h⟩)] with s hs
    simp only [comp_apply, A, neg_neg, h₁ s (Ioo_subset_Icc_self hs), add_zero]
  apply (h₂ t ⟨h, ht.2⟩).congr
  filter_upwards [isOpen_Ioo.eventually_mem (show t ∈ Ioo 0 R from
    ⟨h, ht.2.trans (half_lt_self d.pos)⟩)] with s hs
  have e := h₃ (-s) ⟨neg_le_neg hs.2.le, neg_nonpos.mpr hs.1.le⟩
  simp only [neg_neg] at e
  simp only [A, comp_apply, e, add_zero]

end Simple

end Arc

end

/-! ## Moving the punctured arc into the complex plane -/

section

namespace Arc

variable {g h : ℝ → V} {a : ℝ}

/-- Analytic arc for the conformal coordinates. The center need only
be a point of continuity (F l.587–601). -/
structure Line (g : ℝ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  continuous : ContinuousOn g (Icc (-r) r)
  inj : InjOn g (Icc (-r) r)
  analytic : ∀ t ∈ Ioo (-r) r, t ≠ 0 → AnalyticAt ℝ g t
  regular : ∀ t ∈ Ioo (-r) r, t ≠ 0 → deriv g t ≠ 0

/-- A plane chart regular away from the designated center (F l.587–601). -/
structure Chart (p : V) (P : V → ℂ) : Prop where
  continuous : Continuous P
  chart : ∃ e : OpenPartialHomeomorph V ℂ, p ∈ e.source ∧ ⇑e = P
  regular : ∀ᶠ x in 𝓝 p, x ≠ p →
    ContDiffAt ℝ ∞ P x ∧ Bijective (fderiv ℝ P x)

theorem Chart.distinct {P : V → ℂ} (h : Chart p P) : ∀ᶠ x in 𝓝 p, P x = P p → x = p := by
  obtain ⟨e, he, rfl⟩ := h.chart
  filter_upwards [e.open_source.eventually_mem he] with x hx
  exact fun h => e.injOn hx he h

variable {R : ℝ}

theorem Simple.plane (d : Simple g R) :
    ∃ (P : V → ℂ) (r : ℝ), Chart (g 0) P ∧ Line (P ∘ g) r := by
  obtain ⟨A, hA, _, hd, hs, he⟩ := d.change
  let e := Complex.equivRealProdCLM.symm
  let P : V → ℂ := e ∘ A
  have hP : ContDiff ℝ 1 P := e.contDiff.comp hA
  have h₀ : HasFDerivAt P (e : V →L[ℝ] ℂ) (g 0) := by
    have h := (hA.differentiable one_ne_zero (g 0)).hasFDerivAt
    rw [hd] at h
    exact e.hasFDerivAt.comp _ h
  let hi := (hP.contDiffAt.hasStrictFDerivAt h₀ one_ne_zero).toOpenPartialHomeomorph P
  have hm : g 0 ∈ hi.source :=
    (hP.contDiffAt.hasStrictFDerivAt h₀ one_ne_zero).mem_toOpenPartialHomeomorph_source
  have hj : ∀ᶠ y in 𝓝 (g 0), Bijective (fderiv ℝ P y) := by
    have hinv : (fderiv ℝ P (g 0)).IsInvertible := ⟨e, h₀.fderiv.symm⟩
    filter_upwards [(hP.continuous_fderiv one_ne_zero).continuousAt.eventually
      hinv.eventually_nhds] with y hy
    exact hy.bijective
  have hc : Chart (g 0) P := by
    refine ⟨hP.continuous, ⟨hi, hm, rfl⟩, ?_⟩
    filter_upwards [hj] with x hx hn
    exact ⟨e.contDiff.contDiffAt.comp x (hs _ hn), hx⟩
  have hp := d.pos
  have hg := (d.smooth 0 ⟨neg_nonpos.mpr hp.le, hp.le⟩).continuousAt
  have hh : ∀ᶠ t in 𝓝 0, g t ∈ hi.source ∧ Bijective (fderiv ℝ P (g t)) ∧
      t ∈ Ioo (-(R / 2)) (R / 2) :=
    (hg.eventually (hi.open_source.eventually_mem hm)).and
      ((hg.eventually hj).and (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp hh
  let u := r / 2
  have hb {t : ℝ} (ht : t ∈ Icc (-u) u) := hu (show t ∈ ball (0 : ℝ) r by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (half_lt_self hr))
  have hK : Icc (-u) u ⊆ Icc (-R) R := fun t ht =>
    ⟨by linarith [(hb ht).2.2.1], by linarith [(hb ht).2.2.2]⟩
  refine ⟨P, u, hc, half_pos hr, fun t ht =>
    (hP.continuous.continuousAt.comp (d.smooth _ (hK ht)).continuousAt).continuousWithinAt,
    fun t ht v hv h => d.inj (hK ht) (hK hv) (hi.injOn (hb ht).1 (hb hv).1 h),
    fun t ht hn => ?_, fun t ht hn => ?_⟩
  · exact (e.analyticAt _).comp (he _ (hb (Ioo_subset_Icc_self ht)).2.2 hn)
  have ht' := Ioo_subset_Icc_self ht
  have hd' := (hP.differentiable one_ne_zero (g t)).hasFDerivAt.comp_hasDerivAt t
    ((d.smooth _ (hK ht')).differentiableAt (by simp)).hasDerivAt
  rw [hd'.deriv]
  exact fun h => d.regular _ (hK ht') hn ((hb ht').2.1.1 (h.trans (map_zero _).symm))

end Arc

end

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Complexification along one real variable -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

local notation "V" => FlagSourcePlane
variable {u t r : ℝ} {x z : V} {f : V → V}

namespace Arc

variable {h : ℝ → V} {a : ℝ}

private theorem analytic_real {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (a : ℂ) ∧ ∀ᶠ s : ℝ in 𝓝 a, u (s : ℂ) = f s := by
  have h : AnalyticAt ℝ (fun x : Unit → ℝ => f (x ())) (fun _ => a) :=
    hf.comp ((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt _)
  obtain ⟨r, hr, F, hF, he, _⟩ := h.exists_complexification
  let L : ℂ → (Unit → ℂ) := fun z _ => z
  have hL : AnalyticAt ℂ L (a : ℂ) := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hc : ContinuousAt (fun t : ℝ => fun _ : Unit => t) a := by fun_prop
  refine ⟨F ∘ L, (hF _ (mem_ball_self hr)).comp hL, ?_⟩
  filter_upwards [hc.eventually (ball_mem_nhds _ hr)] with s hs
  exact he _ hs

theorem analytic_extension {f : ℝ → ℂ} (hf : AnalyticAt ℝ f a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (a : ℂ) ∧ ∀ᶠ s : ℝ in 𝓝 a, u (s : ℂ) = f s := by
  obtain ⟨u, hu, hv⟩ := analytic_real ((Complex.reCLM.analyticAt _).comp hf)
  obtain ⟨v, hw, hz⟩ := analytic_real ((Complex.imCLM.analyticAt _).comp hf)
  refine ⟨fun z => u z + v z * Complex.I, hu.add (hw.mul analyticAt_const), ?_⟩
  filter_upwards [hv, hz] with s hs ht
  rw [hs, ht]
  exact Complex.re_add_im _

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Closing a simple arc by a circle arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R r t a b : ℝ} {x p : ℂ} {C : Set ℂ}

theorem first_exit (hp : 0 < R) (hc : ContinuousOn g (Icc 0 R))
    (hr : 0 < r) (hd : r < dist (g R) (g 0)) :
    ∃ a ∈ Ioc 0 R, dist (g a) (g 0) = r ∧ ∀ s ∈ Ico 0 a, dist (g s) (g 0) < r := by
  let F := fun s => dist (g s) (g 0)
  have hF : ContinuousOn F (Icc 0 R) := continuous_dist.comp_continuousOn
    (hc.prodMk continuousOn_const)
  have he (t : ℝ) (ht : t ∈ Icc 0 R) (hl : r ≤ F t) :
      ∃ s ∈ Icc 0 t, F s = r :=
    intermediate_value_Icc ht.1 (hF.mono (Icc_subset_Icc_right ht.2))
      ⟨by simpa [F] using hr.le, hl⟩
  obtain ⟨s, hs, hs'⟩ := he R (right_mem_Icc.mpr hp.le) hd.le
  have hk : IsCompact (Icc 0 R ∩ F ⁻¹' {r}) :=
    isCompact_Icc.inter_preimage hF isClosed_singleton
  obtain ⟨a, ⟨ha, ha'⟩, h⟩ := hk.exists_isMinOn ⟨s, hs, hs'⟩ continuousOn_id
  change F a = r at ha'
  have hn : a ≠ 0 := by
    intro ha
    rw [ha, show F 0 = 0 from dist_self _] at ha'
    exact hr.ne ha'
  refine ⟨a, ⟨ha.1.lt_of_ne (Ne.symm hn), ha.2⟩, ha', fun t ht => ?_⟩
  by_contra! ht'
  obtain ⟨u, hu, hu'⟩ := he t ⟨ht.1, ht.2.le.trans ha.2⟩ ht'
  have h₁ : a ≤ u := h ⟨⟨hu.1, hu.2.trans (ht.2.le.trans ha.2)⟩, hu'⟩
  exact ht.2.not_ge (h₁.trans hu.2)

theorem circle_cap (hr : 0 < r) (hab : a < b)
    (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (ha : g a ∈ sphere p r) (hb : g b ∈ sphere p r)
    (hm : MapsTo g (Ioo a b) (ball p r)) :
    ∃ C, IsJordanCurve C ∧ ∀ x ∈ ball p r, x ∈ C ↔ x ∈ g '' Icc a b := by
  have hn := hi.ne (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne
  obtain ⟨α, β, h₁, _, he, _⟩ :=
    (isJordanCurve_sphere p hr).exists_injective_path_range_union_eq_and_inter_eq_pair ha hb hn
  let e := (iccHomeoI a b hab).symm
  let γ : Path (g a) (g b) := {
    toFun := fun t => g (e t)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hc).comp e.continuous
    source' := by simp [e]
    target' := by simp [e] }
  have hγ : Injective γ := fun _ _ h => e.injective (Subtype.ext
    (hi (e _).property (e _).property h))
  have h₂ : range γ = g '' Icc a b := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨e t, (e t).property, rfl⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨e.symm ⟨t, ht⟩, congrArg (fun u : Icc a b => g u) (e.apply_symm_apply _)⟩
  have h₃ : range α ⊆ sphere p r := (subset_union_left.trans he.subset)
  have hm' : range γ ∩ range α = {g a, g b} := by
    refine subset_antisymm ?_ (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
    rw [h₂]
    rintro _ ⟨⟨t, ht, rfl⟩, hy⟩
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    rcases ht.2.eq_or_lt with rfl | h'
    · simp
    exact False.elim ((mem_ball.mp (hm ⟨h, h'⟩)).ne (mem_sphere.mp (h₃ hy)))
  refine ⟨_, isJordanCurve_range_union_range_of_inter_eq_pair hγ h₁ hm', fun y hy => ?_⟩
  rw [mem_union, h₂]
  exact or_iff_left (fun ha => (mem_ball.mp hy).ne (mem_sphere.mp (h₃ ha)))

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A Jordan boundary agreeing with the arc near its center -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {R r t a b : ℝ} {x p : ℂ} {C : Set ℂ}

namespace Line

variable (d : Line g R)

theorem zero_mem (d : Line g R) : 0 ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr d.pos, d.pos⟩

theorem jordan (d : Line g R) : ∃ C : Set ℂ, IsJordanCurve C ∧
    ∀ᶠ x in 𝓝 (g 0), x ∈ C ↔ x ∈ g '' Icc (-R) R := by
  have h := d.pos
  have h₀ := Ioo_subset_Icc_self d.zero_mem
  have h₁ := dist_pos.mpr (d.inj.ne (right_mem_Icc.mpr (by linarith)) h₀ h.ne')
  have h₂ := dist_pos.mpr (d.inj.ne (left_mem_Icc.mpr (by linarith)) h₀
    (neg_ne_zero.mpr h.ne'))
  obtain ⟨r, hr, hu⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨b, hb, hb', hb''⟩ := first_exit h (d.continuous.mono
    (Icc_subset_Icc_left (neg_nonpos.mpr h.le))) hr (lt_min_iff.mp hu).1
  have hc : ContinuousOn (fun t => g (-t)) (Icc 0 R) :=
    d.continuous.comp continuous_neg.continuousOn
      (fun _ hx => ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans h.le⟩)
  obtain ⟨a, ha, ha', ha''⟩ := first_exit h hc hr
    (by simpa using (lt_min_iff.mp hu).2)
  simp only [neg_zero] at ha' ha''
  have hab : -a < b := (neg_lt_zero.mpr ha.1).trans hb.1
  have hs := Icc_subset_Icc (neg_le_neg ha.2) hb.2
  obtain ⟨C, hC, he⟩ := circle_cap (p := g 0) hr hab (d.continuous.mono hs)
    (d.inj.mono hs) ha' hb' (by
      intro t ht
      rcases le_total 0 t with hp | hp
      · exact hb'' t ⟨hp, ht.2⟩
      simpa only [neg_neg] using! ha'' (-t) ⟨neg_nonneg.mpr hp, by linarith [ht.1]⟩)
  have hk := (isCompact_Icc (a := -R) (b := R)).diff isOpen_Ioo
    |>.image_of_continuousOn (d.continuous.mono (sdiff_subset (t := Ioo (-a) b)))
  have hn : g 0 ∉ g '' (Icc (-R) R \ Ioo (-a) b) := by
    rintro ⟨t, ht, e⟩
    exact ht.2 ((d.inj ht.1 h₀ e).symm ▸ (show (0 : ℝ) ∈ Ioo (-a) b from
      ⟨neg_lt_zero.mpr ha.1, hb.1⟩))
  refine ⟨C, hC, ?_⟩
  filter_upwards [ball_mem_nhds _ hr, hk.isClosed.isOpen_compl.eventually_mem hn] with x hx h'
  rw [he x hx]
  refine ⟨fun h => image_mono hs h, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨t, Ioo_subset_Icc_self (by_contra fun h => h' ⟨t, ⟨ht, h⟩, rfl⟩), rfl⟩

end Line

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing
