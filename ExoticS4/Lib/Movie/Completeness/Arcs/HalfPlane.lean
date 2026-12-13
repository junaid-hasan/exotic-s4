module

public import ExoticS4.Lib.Movie.Completeness.Arcs.SmoothDisks
public import Mathlib.Topology.Connected.Clopen

/-! # Changing coordinates on the half-plane (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Compactly supported changes of half-plane coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
variable {K : Set ℂ} {w : ℂ → ℂ}

/-- Smooth changes preserving the half-plane, fixed near infinity
(F l.587–601). -/
structure Preserves (e : ℂ ≃ₜ ℂ) : Prop where
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  half : ∀ z, e z ∈ Half ↔ z ∈ Half
  axis : ∀ z, (e z).im = 0 ↔ z.im = 0
  compact : ∃ K, IsCompact K ∧ ∀ z ∉ K, e z = z

/-- Changing a given parametrization near a compact arc (F l.587–601). -/
def Moves (K : Set ℂ) (u v : ℂ → ℂ) :=
  ∃ e : ℂ ≃ₜ ℂ, Preserves e ∧ ∀ z ∈ K, e ∘ u =ᶠ[𝓝 z] v

theorem Moves.symm (h : Moves K u v) : Moves K v u := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨A, ha, hA⟩ := he.compact
  refine ⟨e.symm, ⟨he.inverse, he.smooth, fun z => ?_, fun z => ?_,
    A, ha, fun z hz => e.symm_apply_eq.mpr (hA _ hz).symm⟩, fun z hz => ?_⟩
  · simpa only [Homeomorph.apply_symm_apply] using (he.half (e.symm z)).symm
  · simpa only [Homeomorph.apply_symm_apply] using (he.axis (e.symm z)).symm
  exact (h z hz).mono fun y hy => e.symm_apply_eq.mpr hy.symm

theorem Moves.trans (h : Moves K u v) (h' : Moves K v w) :
    Moves K u w := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨f, hf, h'⟩ := h'
  obtain ⟨A, ha, hA⟩ := he.compact
  obtain ⟨B, hb, hB⟩ := hf.compact
  refine ⟨e.trans f, ⟨hf.smooth.comp he.smooth, he.inverse.comp hf.inverse,
    fun z => (hf.half _).trans (he.half _), fun z => (hf.axis _).trans (he.axis _),
    A ∪ B, ha.union hb, ?_⟩, ?_⟩
  · intro z hz
    rw [Homeomorph.trans_apply, hA z (fun h => hz (Or.inl h)), hB z (fun h => hz (Or.inr h))]
  intro z hz
  filter_upwards [h z hz, h' z hz] with y hy hy'
  exact (congrArg f hy).trans hy'

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Short steps fixing the real axis setwise -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {u : ℂ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {s : ℝ}

theorem small_preserves (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hr : ∀ z, z.im = 0 → (u z).im = 0) (hd : ∀ z, ‖fderiv ℝ u z‖ ≤ 1 / 2) :
    ∃ e : ℂ ≃ₜ ℂ, Preserves e ∧ ∀ z, e z = z + u z := by
  obtain ⟨e, he, hi, hf⟩ := shift hu hd
  have h (z : ℂ) : |(u z).im| ≤ 1 / 2 * |z.im| := by
    have hl : ‖u z - u z.re‖ ≤ 1 / 2 * ‖z - z.re‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ => hu.differentiable (by simp) _) (fun _ _ => hd _) convex_univ
        (mem_univ _) (mem_univ _)
    have hz : z - z.re = (z.im : ℂ) * Complex.I := by
      rw [sub_eq_iff_eq_add, add_comm, Complex.re_add_im]
    have hh := (Complex.abs_im_le_norm _).trans hl
    rw [Complex.sub_im, hr (z.re : ℂ) rfl, sub_zero, hz, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  refine ⟨e, ⟨he, hi, fun z => ?_, fun z => ?_, tsupport u, hc.isCompact,
    fun z hz => by rw [hf, image_eq_zero_of_notMem_tsupport hz, add_zero]⟩, hf⟩
  · change 0 ≤ (e z).im ↔ 0 ≤ z.im
    rw [hf, Complex.add_im]
    have hh := abs_le.mp (h z)
    constructor
    · contrapose!
      intro hn
      rw [abs_of_neg hn] at hh
      linarith
    intro hz
    rw [abs_of_nonneg hz] at hh
    linarith
  rw [hf, Complex.add_im]
  refine ⟨fun hz => ?_, fun hz => by rw [hz, hr _ hz, add_zero]⟩
  have hl := h z
  rw [eq_neg_of_add_eq_zero_right hz, abs_neg] at hl
  exact abs_eq_zero.mp (by linarith [abs_nonneg z.im])

theorem short_step (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hr : ∀ z, z.im = 0 → (u z).im = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ e : ℂ ≃ₜ ℂ, Preserves e ∧ ∀ z, e z = z + s • u z := by
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ tsupport u,
      ‖s‖ * ‖fderiv ℝ u z‖ < 1 / 2 := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro z _
    exact ((continuousAt_fst (p := ((0 : ℝ), z))).norm.mul
      ((hu.continuous_fderiv (by simp)).continuousAt.comp continuousAt_snd).norm).eventually_lt
        (continuousAt_const (y := (1 / 2 : ℝ))) (by norm_num)
  filter_upwards [h] with s hs
  refine small_preserves (u := s • u) (contDiff_const.smul hu) hc.smul_left ?_ ?_
  · intro z hz
    simp only [Pi.smul_apply, Complex.smul_im, hr z hz, smul_zero]
  intro z
  rw [fderiv_const_smul (hu.differentiable (by simp) _) s, norm_smul]
  by_cases hz : z ∈ tsupport u
  · exact (hs _ hz).le
  rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero, mul_zero]
  norm_num

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The two one-sided derivatives of a coordinate change -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {r : ℝ}

open Complex

/-- Germ preserving the real boundary in half-plane coordinates
(F l.587–601). -/
structure OnAxis (u : ℂ → ℂ) (z : ℂ) : Prop where
  source : z.im = 0
  smooth : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y
  real : ∀ᶠ y in 𝓝 z, y.im = 0 → (u y).im = 0

theorem OnAxis.tangent (d : OnAxis u z) : (fderiv ℝ u z 1).im = 0 := by
  have he : (z.re : ℂ) = z := Complex.ext rfl d.source.symm
  have h : HasDerivAt (fun x : ℝ => (u x).im) (fderiv ℝ u z 1).im z.re := by
    have h₁ : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z.re :=
      by simpa using! (ofRealCLM.hasDerivAt (x := z.re))
    have h₂ := (d.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₃ : HasFDerivAt u (fderiv ℝ u z) ((z.re : ℝ) : ℂ) := he.symm ▸ h₂
    exact imCLM.hasFDerivAt.comp_hasDerivAt _ (h₃.comp_hasDerivAt z.re h₁)
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 z.re) (𝓝 z) :=
    continuous_ofReal.tendsto' _ _ he
  exact h.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((ht.eventually d.real).mono fun _ hy => hy rfl))

theorem OnAxis.slope (d : OnAxis u z) {P : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝 (fderiv ℝ u z I).im, P r) :
    ∀ᶠ y in 𝓝 z, ∃ r : ℝ, P r ∧ (u y).im = y.im * r := by
  have hd := d.smooth.self_of_nhds.continuousAt_fderiv (by simp)
  have hc := continuous_im.continuousAt.comp (hd.clm_apply (continuousAt_const (y := I)))
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
    (d.smooth.and (d.real.and (hc.eventually h)))
  have hz : (z.re : ℂ) = z := Complex.ext rfl d.source.symm
  have ht := (continuous_ofReal.comp continuous_re).tendsto' _ _ hz
  filter_upwards [ball_mem_nhds _ hδ, ht.eventually (ball_mem_nhds _ hδ)] with y hy hy'
  let q (t : ℝ) := (y.re : ℂ) + t • y.im • I
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t ∈ ball z δ := by
    have hh := convex_ball z δ hy' hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have e : q t = (1 - t) • (y.re : ℂ) + t • y := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub]
      have h₁ : y - y.re = y.im • I := by
        rw [Complex.real_smul, sub_eq_iff_eq_add, add_comm, re_add_im]
      rw [h₁]
    exact e.symm ▸ hh
  let F (t : ℝ) := (u (q t)).im
  let F' (t : ℝ) := y.im * (fderiv ℝ u (q t) I).im
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (F' t) t := by
    have hq : HasDerivAt q (y.im • I) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y.im • I)).const_add (y.re : ℂ)
    have hu := ((hs (hm t ht)).1.differentiableAt (by simp)).hasFDerivAt
    simpa only [imCLM_apply, map_smul, smul_im, smul_eq_mul] using!
      imCLM.hasFDerivAt.comp_hasDerivAt t (hu.comp_hasDerivAt t hq)
  obtain ⟨t, ht, h₁⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Ioo_subset_Icc_self ht))
  have h₂ : F 0 = 0 := (hs (hm 0 ⟨le_rfl, zero_le_one⟩)).2.1 (by simp [q])
  have h₃ : F 1 = (u y).im := by simp [F, q, Complex.real_smul]
  rw [h₂, h₃, sub_zero, sub_zero, div_one] at h₁
  exact ⟨_, (hs (hm t (Ioo_subset_Icc_self ht))).2.2, h₁.symm⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Rank along a real interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {r : ℝ}

open Complex

theorem split_map (A : ℂ →L[ℝ] ℂ) (z : ℂ) : A z = z.re • A 1 + z.im • A I := by
  rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
    re_add_im]

theorem OnAxis.rank (d : OnAxis u z)
    (ha : (fderiv ℝ u z 1).re ≠ 0) (hb : (fderiv ℝ u z I).im ≠ 0) :
    Injective (fderiv ℝ u z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [split_map _ v] at hv
  have h₁ := congrArg Complex.im hv
  simp only [add_im, smul_im, d.tangent, smul_eq_mul, mul_zero, zero_add, zero_im] at h₁
  have h₂ := (mul_eq_zero.mp h₁).resolve_right hb
  rw [h₂, zero_smul, add_zero] at hv
  have h₃ := congrArg Complex.re hv
  rw [smul_re, smul_eq_mul, zero_re] at h₃
  exact Complex.ext ((mul_eq_zero.mp h₃).resolve_right ha) h₂

theorem OnAxis.diagonal (d : OnAxis u z) (hi : Injective (fderiv ℝ u z)) :
    (fderiv ℝ u z 1).re ≠ 0 ∧ (fderiv ℝ u z I).im ≠ 0 := by
  refine ⟨fun e => one_ne_zero (hi ((Complex.ext e d.tangent :
    fderiv ℝ u z 1 = 0).trans (map_zero _).symm)), fun e => ?_⟩
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ u z).toLinearMap) rfl).mp hi I
  change fderiv ℝ u z v = I at hv
  rw [split_map _ v] at hv
  have h := congrArg Complex.im hv
  simp [d.tangent, e] at h

/-- Positive directions both along and across the boundary (F l.587–601). -/
structure Direct (u : ℂ → ℂ) (z : ℂ) : Prop extends OnAxis u z where
  across : 0 < (fderiv ℝ u z I).im
  along : 0 < (fderiv ℝ u z 1).re

theorem Direct.injective (d : Direct u z) : Injective (fderiv ℝ u z) :=
  d.toOnAxis.rank d.along.ne' d.across.ne'

theorem Direct.zero (d : Direct u z) :
    ∀ᶠ y in 𝓝 z, (u y).im = 0 ↔ y.im = 0 := by
  filter_upwards [d.toOnAxis.slope (lt_mem_nhds d.across)] with y hy
  obtain ⟨r, hr, he⟩ := hy
  rw [he]
  exact mul_eq_zero_iff_right (show 0 < r from hr).ne'

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Interpolating changes with positive diagonal -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {K : Set ℂ} {s r : ℝ}

open Complex

/-- Straight-line interpolation at a shared boundary (F l.587–601). -/
def mix (u : ℂ → ℂ) (s : ℝ) (z : ℂ) := z + s • (u z - z)

theorem mix_pos (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < r) : 0 < 1 + s * (r - 1) := by
  rcases hs.1.eq_or_lt with e | h'
  · rw [← e, zero_mul, add_zero]
    exact zero_lt_one
  linarith [hs.2, mul_pos h' h]

theorem Direct.interpolate (d : Direct u z) (hs : s ∈ Icc (0 : ℝ) 1) :
    Direct (mix u s) z := by
  have hr : OnAxis (mix u s) z := by
    refine ⟨d.source, ?_, ?_⟩
    · filter_upwards [d.smooth] with y hy
      exact contDiffAt_id.add ((contDiffAt_const (c := s)).smul (hy.sub contDiffAt_id))
    filter_upwards [d.real] with y hy he
    simp only [mix, add_im, smul_im, sub_im, hy he, he, sub_zero, smul_zero, add_zero]
  have hv := (d.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ (mix u s) z = _ :=
    ((hasFDerivAt_id z).add ((hv.sub (hasFDerivAt_id z)).const_smul s)).fderiv
  refine ⟨hr, ?_, ?_⟩
  · rw [h]
    simpa only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, sub_apply, add_im, smul_im, sub_im,
      smul_eq_mul, I_im] using! mix_pos hs d.across
  rw [h]
  simpa only [add_apply, ContinuousLinearMap.id_apply,
    smul_apply, sub_apply, add_re, smul_re, sub_re,
    smul_eq_mul, one_re] using! mix_pos hs d.along

theorem mix_inj (hd : ∀ z ∈ K, Direct u z)
    (hi : ∀ z ∈ K, ∀ y ∈ K, z.re < y.re → (u z).re < (u y).re) (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (mix u s) K := by
  have hm (z : ℂ) (hz : z ∈ K) (y : ℂ) (hy : y ∈ K) (h : z.re < y.re) :
      (mix u s z).re < (mix u s y).re := by
    simp only [mix, add_re, smul_re, sub_re, smul_eq_mul]
    rcases hs.1.eq_or_lt with e | e
    · simpa [← e] using h
    linarith [mul_lt_mul_of_pos_left (hi _ hz _ hy h) e,
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h.le)]
  intro z hz y hy e
  rcases lt_trichotomy z.re y.re with h | h | h
  · exact False.elim ((hm z hz y hy h).ne (congrArg re e))
  · exact Complex.ext h ((hd z hz).source.trans (hd y hy).source.symm)
  exact False.elim ((hm y hy z hz h).ne (congrArg re e.symm))

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending a step of the boundary motion -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {K : Set ℂ} {w : ℂ → ℂ}

theorem displacement (hk : IsCompact K) (hi : InjOn u K)
    (hd : ∀ z ∈ K, Direct u z) (hv : ∀ z ∈ K, OnAxis v z) :
    ∃ w : ℂ → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ z : ℂ, z.im = 0 → (w z).im = 0) ∧
      ∀ z ∈ K, ∀ᶠ y in 𝓝 z, w (u y) = v y := by
  obtain ⟨B, hb, he⟩ := inverse_near hk (fun x hx => (hd x hx).smooth) hi
    (fun x hx => (hd x hx).injective)
  have hc (x : ℂ) (hx : x ∈ K) := (hd x hx).smooth.self_of_nhds.continuousAt
  have hc' := hk.image_of_continuousOn (f := u) fun x hx => (hc x hx).continuousWithinAt
  let A := {y : ℂ | ContDiffAt ℝ ∞ (v ∘ B) y ∧ (y.im = 0 → (v (B y)).im = 0)}
  have hs : u '' K ⊆ interior A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have ht := hb.continuous.tendsto' _ _ (show B (u z) = z from (he _ hz).1.self_of_nhds)
    filter_upwards [(he _ hz).2, ht.eventually (hd z hz).zero,
      ht.eventually (hv z hz).real, ht.eventually (hv z hz).smooth] with y hy h₁ h₂ h₃
    exact ⟨h₃.comp y hb.contDiffAt, fun hy' => h₂ (h₁.mp (by rw [hy, hy']))⟩
  obtain ⟨β, hβ, _, h₀, hcβ, hsβ⟩ := hc'.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_interior hs
  let w := β • (v ∘ B)
  have hw (z : ℂ) (hz : z ∉ tsupport β) : w z = 0 := by
    simp only [w, Pi.smul_apply', image_eq_zero_of_notMem_tsupport hz, zero_smul]
  refine ⟨w, contDiff_iff_contDiffAt.mpr fun z => ?_, hcβ.smul_right, fun z hz => ?_, ?_⟩
  · by_cases hz : z ∈ tsupport β
    · exact hβ.contDiffAt.smul (interior_subset (hsβ hz)).1
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((isClosed_tsupport β).isOpen_compl.eventually_mem hz |>.mono hw)
  · by_cases h : z ∈ tsupport β
    · simp only [w, Pi.smul_apply', comp_apply, Complex.smul_im,
        (interior_subset (hsβ h)).2 hz, smul_zero]
    rw [hw z h, Complex.zero_im]
  intro z hz
  filter_upwards [(hc z hz).eventually (h₀ _ (mem_image_of_mem u hz)),
    (he _ hz).1] with y hy h
  simp only [w, Pi.smul_apply', comp_apply, hy, h, one_smul]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A half-plane diffeomorphism agreeing near the shared arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {K : Set ℂ} {w : ℂ → ℂ} {s : ℝ}

theorem Moves.mix_step (hk : IsCompact K) (hd : ∀ z ∈ K, Direct u z)
    (hi : ∀ z ∈ K, ∀ y ∈ K, z.re < y.re → (u z).re < (u y).re) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝 s, Moves K (mix u s) (mix u t) := by
  have hv (z : ℂ) (hz : z ∈ K) : OnAxis (fun y => u y - y) z := by
    refine ⟨(hd z hz).source, (hd z hz).smooth.mono fun _ h => h.sub contDiffAt_id, ?_⟩
    filter_upwards [(hd z hz).real] with y hy he
    rw [Complex.sub_im, hy he, he, sub_zero]
  obtain ⟨w, hw, hc, hr, he⟩ := displacement hk (mix_inj hd hi hs)
    (fun z hz => (hd z hz).interpolate hs) hv
  have ht : Tendsto (fun t => t - s) (𝓝 s) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
  filter_upwards [ht.eventually (short_step hw hc hr)] with t h
  obtain ⟨e, h₁, h₂⟩ := h
  refine ⟨e, h₁, fun z hz => ?_⟩
  filter_upwards [he z hz] with y hy
  rw [comp_apply, h₂, hy, mix, mix, sub_smul]
  abel

theorem extend_axis (hk : IsCompact K) (hd : ∀ z ∈ K, Direct u z)
    (hi : ∀ z ∈ K, ∀ y ∈ K, z.re < y.re → (u z).re < (u y).re) :
    ∃ e : ℂ ≃ₜ ℂ, Preserves e ∧ ∀ z ∈ K, ⇑e =ᶠ[𝓝 z] u := by
  have hm : Moves K (mix u 0) (mix u 1) := isPreconnected_Icc.induction₂
    (fun s t => Moves K (mix u s) (mix u t))
    (fun _ hs => (Moves.mix_step hk hd hi hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨e, he, h⟩ := hm
  refine ⟨e, he, fun z hz => ?_⟩
  filter_upwards [h z hz] with y hy
  simpa [mix] using hy

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Normalizing the direction of a common parametrization -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {b : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {s : ℝ}

open Complex
open scoped ComplexConjugate

/-- Shared part of the boundary in half-plane coordinates (F l.587–601). -/
def seam : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1

theorem compact_seam : IsCompact seam := isCompact_Icc.image continuous_ofReal

theorem connected_seam : IsPreconnected seam :=
  isPreconnected_Icc.image _ continuous_ofReal.continuousOn

theorem mem_seam : z ∈ seam ↔ z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, fun h => ⟨z.re, h.2, Complex.ext rfl h.1.symm⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨rfl, hs⟩

theorem zero_seam : (0 : ℂ) ∈ seam := mem_seam.mpr ⟨rfl, by norm_num⟩

/-- Optional reflection in the imaginary axis (F l.587–601). -/
def reflect (b : Bool) : ℂ →L[ℝ] ℂ :=
  if b then -conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ ℂ

theorem reflect_false (z : ℂ) : reflect false z = z := rfl
theorem reflect_true (z : ℂ) : reflect true z = -conj z := rfl

theorem reflect_im (b : Bool) (z : ℂ) : (reflect b z).im = z.im := by
  cases b <;> simp [reflect_true, reflect_false]

theorem reflect_twice (b : Bool) (z : ℂ) : reflect b (reflect b z) = z := by
  cases b <;> simp [reflect_true, reflect_false]

theorem reflect_injective (b : Bool) : Injective (reflect b) :=
  (show LeftInverse (reflect b) (reflect b) from reflect_twice b).injective

/-- A regular real boundary map on the chosen interval (F l.587–601). -/
structure AxisMap (u : ℂ → ℂ) : Prop where
  axis : ∀ z ∈ seam, OnAxis u z
  rank : ∀ z ∈ seam, Injective (fderiv ℝ u z)

theorem AxisMap.flip (d : AxisMap u) (b : Bool) :
    AxisMap (reflect b ∘ u) := by
  constructor
  · intro z hz
    have h := d.axis _ hz
    refine ⟨h.source, h.smooth.mono fun y hy =>
      (reflect b).contDiff.contDiffAt.comp y hy, ?_⟩
    filter_upwards [h.real] with y hy he
    rw [comp_apply, reflect_im, hy he]
  intro z hz
  rw [fderiv_comp z (reflect b).differentiableAt
    ((d.axis _ hz).smooth.self_of_nhds.differentiableAt (by simp)), ContinuousLinearMap.fderiv]
  exact (reflect_injective b).comp (d.rank z hz)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Positive diagonal entries on a connected interval -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc Complex

theorem positive_on_seam {h : ℂ → ℝ} (hc : ContinuousOn h seam)
    (hn : ∀ x ∈ seam, h x ≠ 0) (hz : z ∈ seam) (hp : 0 < h z) :
    ∀ x ∈ seam, 0 < h x := by
  intro x hx
  by_contra! hl
  obtain ⟨p, hm, he⟩ := connected_seam.intermediate_value hx hz hc (show (0 : ℝ) ∈ _
    from ⟨hl, hp.le⟩)
  exact hn p hm he

theorem AxisMap.pos (d : AxisMap u) (hz : z ∈ seam)
    (hp : 0 < (fderiv ℝ u z I).im) : ∀ x ∈ seam, 0 < (fderiv ℝ u x I).im := by
  apply positive_on_seam (h := fun x => (fderiv ℝ u x I).im) _
    (fun x hx => ((d.axis _ hx).diagonal (d.rank _ hx)).2) hz hp
  intro x hx
  exact (continuous_im.continuousAt.comp (((d.axis _ hx).smooth.self_of_nhds.continuousAt_fderiv
    (by simp)).clm_apply continuousAt_const)).continuousWithinAt

theorem AxisMap.orient (d : AxisMap u) (hz : z ∈ seam) (hp : 0 < (fderiv ℝ u z I).im) :
    ∃ b, ∀ x ∈ seam, Direct (reflect b ∘ u) x := by
  have h₀ := ((d.axis _ zero_seam).diagonal (d.rank _ zero_seam)).1
  obtain ⟨b, hb⟩ : ∃ b, 0 < (reflect b (fderiv ℝ u 0 1)).re := by
    rcases h₀.lt_or_gt with h | h
    · exact ⟨true, by rw [reflect_true, neg_re, conj_re]; exact neg_pos.mpr h⟩
    exact ⟨false, h⟩
  let f := (reflect b) ∘ u
  have he (x : ℂ) (hx : x ∈ seam) (v : ℂ) :
      fderiv ℝ f x v = reflect b (fderiv ℝ u x v) := by
    unfold f
    rw [fderiv_comp _ (reflect b).differentiableAt
        ((d.axis _ hx).smooth.self_of_nhds.differentiableAt (by simp)),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have d' := d.flip b
  refine ⟨b, fun x hx => ⟨d'.axis _ hx, ?_, ?_⟩⟩
  · rw [he _ hx, reflect_im]
    exact d.pos hz hp _ hx
  refine positive_on_seam (h := fun y => (fderiv ℝ f y 1).re) ?_
    (fun y hy => ((d'.axis _ hy).diagonal (d'.rank _ hy)).1)
    zero_seam (by rw [he _ zero_seam]; exact hb) _ hx
  intro y hy
  exact (continuous_re.continuousAt.comp (((d'.axis _ hy).smooth.self_of_nhds.continuousAt_fderiv
    (by simp)).clm_apply continuousAt_const)).continuousWithinAt

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Extending a regular change of boundary coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t b : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

variable {w : ℂ → ℂ}

open Complex

theorem direct_increases (h : ∀ z ∈ seam, Direct u z) :
    ∀ z ∈ seam, ∀ y ∈ seam, z.re < y.re → (u z).re < (u y).re := by
  let F (t : ℝ) := (u t).re
  have hd (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt F (fderiv ℝ u t 1).re t := by
    have h₁ : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
      by simpa using! (ofRealCLM.hasDerivAt (x := t))
    have h₂ := (h _ (mem_image_of_mem _ ht)).smooth.self_of_nhds.differentiableAt (by simp)
    exact reCLM.hasFDerivAt.comp_hasDerivAt t (h₂.hasFDerivAt.comp_hasDerivAt t h₁)
  have hm : StrictMonoOn F (Icc (-1) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (h _ (mem_image_of_mem _ (interior_subset ht))).along
  rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
  exact fun he => hm hz hy he

theorem AxisMap.extension (d : AxisMap u) (hz : z ∈ seam) (hp : 0 < (fderiv ℝ u z I).im) :
    ∃ (b : Bool) (e : ℂ ≃ₜ ℂ), Preserves e ∧
      ∀ x ∈ seam, reflect b ∘ e =ᶠ[𝓝 x] u := by
  obtain ⟨b, hb⟩ := d.orient hz hp
  obtain ⟨e, he, h⟩ := extend_axis compact_seam hb (direct_increases hb)
  refine ⟨b, e, he, fun x hx => ?_⟩
  filter_upwards [h _ hx] with w hw
  rw [comp_apply, hw, comp_apply, reflect_twice]

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
