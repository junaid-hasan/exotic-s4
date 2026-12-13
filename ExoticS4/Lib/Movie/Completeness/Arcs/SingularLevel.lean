module

public import ExoticS4.Lib.Movie.Completeness.Arcs.Cap
public import ExoticS4.Lib.Movie.Completeness.Planar.Decrease

/-! # Closing the arc at a singular level (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A regular half-plane chart along a punctured arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z p : ℂ} {C : Set ℂ} {f : ℝ → ℂ} {j : ℝ → ℝ} {l R : ℝ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem line_sector (l : Line f R) :
    ∃ u j, Sector u Half ∧ Axis j ∧ ∀ᶠ t in 𝓝 0, u (j t : ℂ) = f t := by
  obtain ⟨C, hC, hm⟩ := l.jordan
  have hp : f 0 ∈ C := hm.self_of_nhds.mpr
    (mem_image_of_mem _ (Ioo_subset_Icc_self l.zero_mem))
  have hdom : ∃ (P : Coordinate (filledHull C) C (f 0)) (u : ℂ → ℂ), ReturnMap P u := by
    have hx := coordinate_pair hC.isJordanDomain_filledHull_sdiff
      (p := f 0) (by rwa [hC.frontier_filledHull_sdiff])
      (by rw [hC.frontier_filledHull_sdiff]; exact l.analytic_boundary hm)
    rwa [hC.frontier_filledHull_sdiff, hC.closure_filledHull_sdiff] at hx
  obtain ⟨P, u, h⟩ := hdom
  have h₀ : ∀ᶠ t in 𝓝 0, t ∈ Ioo (-R) R := isOpen_Ioo.eventually_mem l.zero_mem
  have hf := l.continuous.continuousAt (mem_of_superset h₀ Ioo_subset_Icc_self)
  have he : ∀ᶠ t in 𝓝 0, f t ∈ C := by
    filter_upwards [h₀, hf.eventually hm] with t ht he
    exact he.mpr (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  refine ⟨u, _, ⟨h.continuous, ⟨univ, univ_mem, h.inj.mono inter_subset_right⟩, ?_⟩,
    P.axis l he subset_filledHull, ?_⟩
  · filter_upwards [h.regular] with z hz hm hn
    obtain ⟨v, hv, he⟩ := hz hm hn
    exact ⟨v, hv.smooth, hv.rank.1, he⟩
  filter_upwards [he, hf.eventually P.real, hf.eventually h.returns] with t ht hr hh
  have e : ((P.coord (f t)).re : ℂ) = P.coord (f t) := Complex.ext rfl (hr ht).symm
  exact (congrArg u e).trans (hh ht)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Transporting a one-sided chart back to the original plane -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {d : ℝ} {W A : Set ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem Sector.post (d : Sector u A) (hz : (0 : ℂ) ∈ A)
    (hc : ContinuousAt v (u 0)) (hi : ∃ U ∈ 𝓝 (u 0), InjOn v U)
    (hd : ∀ᶠ z in 𝓝 (u 0), z ≠ u 0 → ContDiffAt ℝ ∞ v z ∧ Injective (fderiv ℝ v z)) :
    Sector (v ∘ u) A := by
  obtain ⟨W, hw, hin⟩ := d.inj
  obtain ⟨U, hu, hj⟩ := hi
  obtain ⟨B, hb, he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (d.continuous hu)
  refine ⟨hc.comp_continuousWithinAt d.continuous, ⟨W ∩ B, inter_mem hw hb, ?_⟩, ?_⟩
  · exact fun _ ha _ h e => hin ⟨ha.1.1, ha.2⟩ ⟨h.1.1, h.2⟩
      (hj (he ⟨ha.1.2, ha.2⟩) (he ⟨h.1.2, h.2⟩) e)
  filter_upwards [d.regular, hw, eventually_nhdsWithin_iff.mp (d.continuous.eventually hd)]
    with z hr hW hv ha hn
  obtain ⟨f, hf, hi, h⟩ := hr ha hn
  have h₀ := hv ha (hin.ne ⟨hW, ha⟩ ⟨mem_of_mem_nhds hw, hz⟩ hn)
  rw [h.eq_of_nhdsWithin ha] at h₀
  refine ⟨v ∘ f, h₀.1.comp _ hf, ?_, h.fun_comp v⟩
  rw [fderiv_comp _ (h₀.1.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact h₀.2.comp hi

local notation "V" => FlagSourcePlane

theorem sector_back {P : V → ℂ} {x : V} (q : Arc.Chart x P)
    (d : Sector u Half) (he : u 0 = P x) :
    ∃ v, Sector (v ∘ u) Half ∧ ∀ᶠ y in 𝓝 x, v (P y) = Complex.equivRealProdCLM.symm y := by
  let L := Complex.equivRealProdCLM.symm
  obtain ⟨e, h, rfl⟩ := q.chart
  have ht : u 0 ∈ e.target := he.symm ▸ e.map_source h
  have h₁ := e.symm.continuousAt ht
  refine ⟨L ∘ e.symm, d.post (le_refl (0 : ℝ)) (L.continuous.continuousAt.comp h₁)
    ⟨e.target, e.open_target.mem_nhds ht, L.injective.injOn.comp e.symm.injOn
      (mapsTo_univ _ _)⟩ ?_, ?_⟩
  · have h₂ : Tendsto e.symm (𝓝 (u 0)) (𝓝 x) := by
      simpa only [he, e.left_inv h] using h₁.tendsto
    filter_upwards [e.open_target.eventually_mem ht, h₂.eventually q.regular]
      with z hz hz' hn
    obtain ⟨hs, hi⟩ := hz' (fun h => hn ((e.right_inv hz).symm.trans
      ((congrArg e h).trans he.symm)))
    let B :=
      (LinearEquiv.ofBijective (fderiv ℝ e (e.symm z)).toLinearMap hi).toContinuousLinearEquiv
    have hD : HasFDerivAt e (B : V →L[ℝ] ℂ) (e.symm z) :=
      (hs.differentiableAt (by simp)).hasFDerivAt
    have hd := e.hasFDerivAt_symm hz hD
    exact ⟨L.contDiff.contDiffAt.comp _ (e.contDiffAt_symm hz hD hs),
      (L.hasFDerivAt.comp _ hd).fderiv.symm ▸ L.injective.comp B.symm.injective⟩
  filter_upwards [e.open_source.eventually_mem h] with y hy
  exact congrArg L (e.left_inv hy)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Orienting the boundary parameter in the direction of increasing depth -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t a b : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ}
variable {l : ℝ} {F : ℝ → ℝ → ℂ} {d : ℝ} {W A : Set ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem Sector.flip (d : Sector u Half) : Sector (u ∘ reflect true) Half := by
  let L := reflect true
  have hm : MapsTo L Half Half := by
    intro z hz
    change 0 ≤ (reflect true z).im
    rwa [reflect_im]
  have he : Tendsto L (𝓝 0) (𝓝 0) := L.continuous.tendsto' _ _ (map_zero L)
  obtain ⟨W, hw, hi⟩ := d.inj
  refine ⟨?_, ⟨L ⁻¹' W, he hw, hi.comp (reflect_injective true).injOn
    (fun _ h => ⟨h.1, hm h.2⟩)⟩, ?_⟩
  · exact (show ContinuousWithinAt u Half (L 0) by rw [map_zero]; exact d.continuous).comp
      L.continuous.continuousWithinAt hm
  filter_upwards [he.eventually d.regular] with z hz hm' hn
  obtain ⟨v, hv, hi', h⟩ := hz (hm hm') ((reflect_injective true).ne hn |>.trans_eq
    (map_zero L))
  refine ⟨v ∘ L, hv.comp _ L.contDiff.contDiffAt, ?_,
    (L.continuous.continuousWithinAt.tendsto_nhdsWithin hm).eventually h⟩
  rw [fderiv_comp _ (hv.differentiableAt (by simp)) L.differentiableAt, L.fderiv]
  exact hi'.comp (reflect_injective true)

/-- A boundary parameter increasing through zero, possibly singular only
at zero (F l.587–601). -/
structure OrderedAxis (k : ℝ → ℝ) : Prop extends Axis k where
  increasing : ∃ U ∈ 𝓝 0, StrictMonoOn k U

theorem OrderedAxis.positive (q : OrderedAxis k) : ∀ᶠ t in 𝓝 0, t ≠ 0 → Forward k t := by
  obtain ⟨U, hu, hm⟩ := q.increasing
  filter_upwards [eventually_eventually_nhds.mpr hu, q.regular] with t ht hr hn
  obtain ⟨hs, hd⟩ := hr hn
  have hp := hm.monotoneOn.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds ht] at hp
  exact ⟨hs, hp.lt_of_ne hd.symm⟩

theorem axis_orient (d : Sector u Half) (q : Axis k)
    (he : ∀ᶠ t : ℝ in 𝓝 0, u (t : ℂ) = f (k t)) :
    ∃ u k, Sector u Half ∧ OrderedAxis k ∧ ∀ᶠ t : ℝ in 𝓝 0, u (t : ℂ) = f (k t) := by
  obtain ⟨U, hu, hi⟩ := q.inj
  obtain ⟨a, b, hz, hm, h⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hu q.regular)
  have hc : ContinuousOn k (Icc a b) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hn
    · exact q.continuous.continuousWithinAt
    exact ((h ht).2 hn).1.continuousAt.continuousWithinAt
  have hin : InjOn k (Icc a b) := hi.mono fun _ e => (h e).1
  rcases hc.strictMonoOn_of_injOn_Icc' (hz.1.trans hz.2) hin with hs | hs
  · exact ⟨u, k, d, ⟨q, _, hm, hs⟩, he⟩
  have h₀ : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    continuous_neg.tendsto' _ _ neg_zero
  let W := (fun t : ℝ => -t) ⁻¹' Icc a b
  have h' : StrictMonoOn (fun t => k (-t)) W := fun _ hx _ hy h => hs hy hx (neg_lt_neg h)
  refine ⟨_, fun t => k (-t), d.flip, ⟨⟨by simpa using q.zero, ?_,
    ⟨W, h₀ hm, h'.injOn⟩, ?_⟩, W, h₀ hm, h'⟩, ?_⟩
  · simpa only [ContinuousAt, neg_zero] using! q.continuous.tendsto.comp h₀
  · filter_upwards [h₀.eventually q.regular] with t ht hn
    obtain ⟨hc, hd⟩ := ht (neg_ne_zero.mpr hn)
    refine ⟨hc.comp (f := fun t => -t) t (by fun_prop), ?_⟩
    have hD := (hc.differentiableAt (by simp)).hasDerivAt.comp t (hasDerivAt_id' t).neg
    exact hD.deriv.trans_ne (mul_ne_zero hd (by norm_num))
  filter_upwards [h₀.eventually he] with t ht
  simpa [reflect_true] using ht

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A half-plane parameter for the original singular arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {f : ℝ → ℂ} {j k : ℝ → ℝ} {r : ℝ} {R : ℝ}
variable {d : ℝ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "V" => FlagSourcePlane

theorem sector_of_simple {γ : ℝ → V} (q : Simple γ R) :
    ∃ u k, Sector u Half ∧ OrderedAxis k ∧
      ∀ᶠ t : ℝ in 𝓝 0, u (t : ℂ) = Complex.equivRealProdCLM.symm (γ (k t)) := by
  obtain ⟨P, r, hP, h⟩ := q.plane
  obtain ⟨u, j, d, hj, he⟩ := line_sector h
  have hz : u 0 = P (γ 0) := by simpa [hj.zero] using he.self_of_nhds
  obtain ⟨v, hd, hv⟩ := sector_back hP d hz
  obtain ⟨k, hk, _, h₁⟩ := hj.inverse
  have hc := (q.smooth 0 ⟨neg_nonpos.mpr q.pos.le, q.pos.le⟩).continuousAt
  have ht : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [hk.zero] using hk.continuous.tendsto
  apply axis_orient (f := Complex.equivRealProdCLM.symm ∘ γ) hd hk
  filter_upwards [h₁, ht.eventually he, (hc.tendsto.comp ht).eventually hv] with t ht h h'
  rw [ht] at h
  exact (congrArg v h).trans h'

theorem OrderedAxis.image (q : OrderedAxis k) {B : Set ℝ} (hU : B ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 0, ∃ t ∈ B, k t = y := by
  obtain ⟨j, hj, _, h⟩ := q.toAxis.inverse
  have ht : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [hj.zero] using hj.continuous.tendsto
  filter_upwards [ht.eventually hU, h] with y hy he
  exact ⟨_, hy, he⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Control of all preimages near the marked point -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {p : ℂ} {C : Set ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ} {s : ℝ}
variable {R : ℝ} {W : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem limit_preimages {B : Set ℝ} (hB : IsCompact B) (hf : ContinuousOn f B)
    {Q : ℝ → Prop} (h : ∀ y ∈ B, f y = p → ∀ᶠ t in 𝓝 y, Q t) :
    ∀ᶠ w in 𝓝 p, ∀ t ∈ B, f t = w → Q t := by
  let D := interior {t | Q t}
  have hc := (hB.diff (show IsOpen D from isOpen_interior)).image_of_continuousOn
    (hf.mono sdiff_subset)
  have hn : p ∉ f '' (B \ D) := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (mem_interior_iff_mem_nhds.mpr (h y hy.1 e))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with w hw t ht he
  exact interior_subset (s := {t | Q t}) (by_contra fun e => hw ⟨t, ⟨ht, e⟩, he⟩)

theorem OrderedAxis.preimages (q : OrderedAxis k)
    (hf : ContinuousOn f (Icc (-R) R)) (hi : InjOn f (Icc (-R) R)) (hR : 0 < R)
    {B : Set ℝ} (hb : B ∈ 𝓝 0) :
    ∀ᶠ w in 𝓝 (f 0), ∀ t ∈ Icc (-R) R, f t = w → ∃ x ∈ B, k x = t := by
  apply limit_preimages isCompact_Icc hf
  intro y hy h
  rw [hi hy ⟨neg_nonpos.mpr hR.le, hR.le⟩ h]
  exact q.image hb

theorem OrderedAxis.trim (q : OrderedAxis k) (he : 0 < ε)
    (hu : ∀ᶠ t : ℝ in 𝓝 0, u t = f (k t)) (hw : W ∈ 𝓝 0) :
    ∃ B ∈ 𝓝 (0 : ℝ), StrictMonoOn k B ∧ ∀ x ∈ B, (x : ℂ) ∈ W ∧
      k x ∈ Ioo (-ε) ε ∧ (∀ᶠ y in 𝓝 x, y ≠ 0 → Forward k y) ∧
      ∀ᶠ y : ℝ in 𝓝 x, u y = f (k y) := by
  obtain ⟨C, hc, hm⟩ := q.increasing
  have ht : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [q.zero] using q.continuous.tendsto
  have h₀ := ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr he) he)
  have h₁ := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually hw
  have h₂ := eventually_eventually_nhds.mpr q.positive
  have h₃ := eventually_eventually_nhds.mpr hu
  exact ⟨_, inter_mem hc (h₁.and (h₀.and (h₂.and h₃))), hm.mono inter_subset_left,
    fun _ h => h.2⟩

theorem interval_test {B : Set ℝ} (hm : StrictMonoOn k B)
    (hx : t ∈ B) (ha : a ∈ B) (hb : b ∈ B) :
    k t ∈ Icc (k a) (k b) ↔ t ∈ Icc a b :=
  and_congr (hm.le_iff_le ha hx) (hm.le_iff_le hx hb)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## The two cut intervals in the original parameter -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {t : ℝ} {h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {f : ℝ → ℂ} {k : ℝ → ℝ} {s : ℝ}
variable {n : ℝ} {W : Set ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem arch_intervals {B : Set ℝ} (hm : StrictMonoOn k B) (hs : 0 < s)
    (ha : Icc (-s) s ⊆ B) (ht : t ∈ B) :
    (t : ℂ) ∈ scaled arch s '' Icc (-(5 / 4)) (5 / 4) ↔
      k t ∈ Icc (k (-s)) (k (-(s * (35 / 64)))) ∨
      k t ∈ Icc (k (s * (35 / 64))) (k s) := by
  rw [arch_meets hs, interval_test hm ht (ha ⟨le_rfl, by linarith⟩)
    (ha ⟨by linarith, by linarith⟩ : -(s * (35 / 64)) ∈ B),
    interval_test hm ht (ha ⟨by linarith, by linarith⟩ : s * (35 / 64) ∈ B)
      (ha ⟨by linarith, le_rfl⟩)]

theorem arch_test {B : Set ℝ} (hm : StrictMonoOn k B) (hs : 0 < s)
    (ha : Icc (-s) s ⊆ B) (h₀ : InjOn u (W ∩ Half))
    (hw : MapsTo (scaled arch s) (Icc (-(5 / 4)) (5 / 4)) W)
    (he : ∀ x ∈ B, (x : ℂ) ∈ W ∧ u x = f (k x))
    (hp : f t ∈ (u ∘ scaled arch s) '' Icc (-(5 / 4)) (5 / 4) → ∃ x ∈ B, k x = t)
    (hq : t ∈ Icc (k (-s)) (k s) → ∃ x ∈ B, k x = t) :
    f t ∈ (u ∘ scaled arch s) '' Icc (-(5 / 4)) (5 / 4) ↔
      t ∈ Icc (k (-s)) (k (-(s * (35 / 64)))) ∨
      t ∈ Icc (k (s * (35 / 64))) (k s) := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := hp h
    apply (arch_intervals hm hs ha hx).mp
    obtain ⟨y, hy, h⟩ := h
    exact ⟨y, hy, h₀ ⟨hw hy, arch_half _ hs y⟩ ⟨(he x hx).1, le_refl (0 : ℝ)⟩
      (h.trans (he _ hx).2.symm)⟩
  intro h
  have h₁ : t ∈ Icc (k (-s)) (k s) := by
    rcases h with h | h
    · exact ⟨h.1, h.2.trans (hm.monotoneOn (ha ⟨by linarith, by linarith⟩)
        (ha ⟨by linarith, le_rfl⟩) (by linarith))⟩
    exact ⟨(hm.monotoneOn (ha ⟨le_rfl, by linarith⟩) (ha ⟨by linarith, by linarith⟩)
      (by linarith)).trans h.1, h.2⟩
  obtain ⟨x, hx, rfl⟩ := hq h₁
  obtain ⟨y, hy, ee⟩ := (arch_intervals hm hs ha hx).mpr h
  exact ⟨y, hy, (congrArg u ee).trans (he x hx).2⟩

theorem on_arch (hs : 0 < s)
    (ht : 1 < t ^ 2) (hn : s * archX t ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (s * archX t), y ≠ 0 → Forward k y)
    (he : ∀ᶠ y : ℝ in 𝓝 (s * archX t), u y = f (k y)) :
    (∀ᶠ y in 𝓝 t, Forward (fun x => k (s * archX x)) y) ∧
      ∀ᶠ y in 𝓝 t, (u ∘ scaled arch s) y = f (k (s * archX y)) := by
  have hh := arch_ends hs ht
  have hc := hh.self_of_nhds.1.1.continuousAt
  constructor
  · filter_upwards [hh, hc.eventually hp, hc.eventually_ne hn] with _ hy h n
    exact hy.1.follow (h n)
  filter_upwards [hh, hc.eventually he] with y hy h
  exact (congrArg u hy.2).trans h

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Small closing arcs at the singular level -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {ε t a b : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ} {U : Set ℂ}
variable {f : ℝ → ℂ} {k : ℝ → ℝ} {s r : ℝ} {l R : ℝ} {d : ℝ} {W : Set ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem OrderedAxis.closingArc (q : OrderedAxis k) (d : Sector u Half)
    (he : ∀ᶠ y : ℝ in 𝓝 0, u y = f (k y))
    (hf : ContinuousOn f (Icc (-R) R)) (hi : InjOn f (Icc (-R) R))
    (hR : 0 < R) (hε : 0 < ε) (hU : U ∈ 𝓝 (f 0)) :
    ∃ a ∈ Ioo (-ε) 0, ∃ b ∈ Ioo 0 ε, ∃ g, ClosingArc f g a b R ∧ MapsTo g (Icc (-1) 1) U := by
  obtain ⟨W, hw, h₀⟩ := d.inj
  obtain ⟨B, hb, hm, hh⟩ := q.trim (lt_min hε hR) he hw
  have hz : u 0 = f 0 := by simpa [q.zero] using he.self_of_nhds
  have hv := q.preimages hf hi hR hb
  have hg := d.small arch_segment (fun s hs t _ => arch_half s hs t)
    (show _ ∈ 𝓝 (u 0) by rw [hz]; exact inter_mem hU hv)
  have hd := d.push arch_segment arch_half arch_ne
  obtain ⟨δ, hδ, hb'⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨s, hs, hs', hp, hW, hd⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and
    (hg.and (((arch_segment.small hw).filter_mono nhdsWithin_le_nhds).and hd)))).exists
  change 0 < s at hs
  change s < δ at hs'
  have ha : Icc (-s) s ⊆ B := by
    intro t ht
    apply hb'
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hs'
  have h₁ : -(s * (35 / 64)) ∈ B := ha ⟨by linarith, by linarith⟩
  have h₂ : s * (35 / 64) ∈ B := ha ⟨by linarith, by linarith⟩
  have hl := ha (left_mem_Icc.mpr (neg_le_self hs.le))
  have hr := ha (right_mem_Icc.mpr (neg_le_self hs.le))
  have hz' := mem_of_mem_nhds hb
  have hmin := min_le_left ε R
  have hmax := min_le_right ε R
  have h₃ : s * archX (-(5 / 4)) = s * (35 / 64) := by norm_num [archX]
  have h₄ : s * archX (5 / 4) = -(s * (35 / 64)) := by norm_num [archX]
  have ends (t : ℝ) (ht : 1 < t ^ 2) (ht' : s * archX t ∈ B)
      (hn : s * archX t ≠ 0) :=
    on_arch hs ht hn (hh _ ht').2.2.1 (hh _ ht').2.2.2
  obtain ⟨l, e₁⟩ := ends (-(5 / 4)) (by norm_num) (by rwa [h₃]) (by rw [h₃]; positivity)
  obtain ⟨r, e₂⟩ := ends (5 / 4) (by norm_num) (by rwa [h₄])
    (by rw [h₄]; exact neg_ne_zero.mpr (by positivity))
  have hc : ContinuousOn k (Icc (-s) s) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hn
    · exact q.continuous.continuousWithinAt
    exact (((hh _ (ha ht)).2.2.1.self_of_nhds hn).1.continuousAt).continuousWithinAt
  have hit (y : ℝ) (hy : y ∈ Icc (-R) R) := arch_test (f := f) hm hs ha h₀ hW
    (fun x hx => ⟨(hh _ hx).1, (hh _ hx).2.2.2.self_of_nhds⟩)
    (t := y) (by
      rintro ⟨t, ht, et⟩
      exact (hp ht).2 _ hy et.symm)
    (fun h => (intermediate_value_Icc (neg_le_self hs.le) hc h).imp
      fun _ hh => ⟨ha hh.1, hh.2⟩)
  obtain ⟨g, hg, eg⟩ := closingArc_of_segment hd l r e₁ e₂ (congrArg k h₃) (congrArg k h₄)
    ⟨by linarith [(hh _ hl).2.1.1], hm.monotoneOn hl h₁ (by linarith)⟩
    ⟨hm.monotoneOn h₂ hr (by linarith), by linarith [(hh _ hr).2.1.2]⟩ hit
  refine ⟨_, ⟨by linarith [(hh _ h₁).2.1.1], (hm h₁ hz' (by linarith)).trans_eq q.zero⟩,
    _, ⟨q.zero.symm.trans_lt (hm hz' h₂ (by linarith)), by linarith [(hh _ h₂).2.1.2]⟩,
    g, hg, mapsTo_iff_image_subset.mpr ?_⟩
  rw [eg]
  exact hp.image_subset.trans inter_subset_left

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
