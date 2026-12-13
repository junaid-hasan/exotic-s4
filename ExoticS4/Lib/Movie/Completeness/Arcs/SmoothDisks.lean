module

public import ExoticS4.Lib.Movie.Completeness.Arcs.AnalyticBoundary
public import TauCeti.Topology.JordanCurve.Interval
public import TauCeti.Analysis.Calculus.TangentCone.Basic
public import TauCeti.Analysis.Complex.Conformal.Caratheodory

/-! # Smooth parametrizations of closed Jordan disks (F l.587–601). -/

@[expose] public noncomputable section

/-! ## A compact boundary with local parameters -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t a b : ℝ} {g h : ℝ → ℂ} {z : ℂ} {U : Set ℂ}

theorem Loop.range_eq (d : Loop g T) (a : ℝ) : g '' Icc a (a + T) = range g := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, e⟩ := d.period.exists_mem_Ico d.pos t a
  exact ⟨s, Ico_subset_Icc_self hs, e.symm⟩

theorem Loop.jordan (d : Loop g T) : IsJordanCurve (range g) := by
  let : Fact (0 < T) := ⟨d.pos⟩
  apply (isJordanCurve_iff_exists_injOn_Ico d.pos).mpr
  refine ⟨g, d.smooth.continuous.continuousOn, d.period.eq.symm, ?_, by
    simpa only [zero_add] using d.range_eq 0⟩
  have hi := AddCircle.injOn_coe_Ico T 0
  rw [zero_add] at hi
  exact fun s hs t ht e => hi hs ht (d.simple _ _ e)

theorem Loop.origin (d : Loop g T) (a : ℝ) : Loop (fun t => g (a + t)) T := by
  refine ⟨d.pos, fun x => by rw [← add_assoc, d.period],
    d.smooth.comp (contDiff_const.add contDiff_id), fun t => ?_, fun s t he => ?_⟩
  · have h := (d.smooth.differentiable (by simp) (a + t)).hasDerivAt.scomp
      (h := fun x => a + x) t ((hasDerivAt_id' t).const_add a)
    have e := h.deriv
    simp only [comp_def, one_smul] at e
    exact e.trans_ne (d.regular _)
  have h := d.simple (a + s) (a + t) he
  rw [AddCircle.coe_add, AddCircle.coe_add] at h
  exact add_left_cancel h

theorem Loop.germ (d : Loop g T) {U : Set ℝ} (hU : U ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 (g 0), z ∈ range g ↔ z ∈ g '' U := by
  obtain ⟨A, ha, ho, h₀⟩ := _root_.mem_nhds_iff.mp hU
  have ht := d.pos
  let a := -(T / 2)
  have hk := (isCompact_Icc (a := a) (b := a + T)).diff ho
    |>.image d.smooth.continuous
  have hn : g 0 ∉ g '' (Icc a (a + T) \ A) := by
    rintro ⟨s, hs, he⟩
    rcases le_total s 0 with h | h
    · have h' := d.inj (a := a) (b := 0) (by unfold a; linarith) ⟨hs.1.1, h⟩
        ⟨by unfold a; linarith, le_rfl⟩ he
      exact hs.2 (h'.symm ▸ h₀)
    have h' := d.inj (a := 0) (b := a + T) (by unfold a; linarith) ⟨h, hs.1.2⟩
      ⟨le_rfl, by unfold a; linarith⟩ he
    exact hs.2 (h'.symm ▸ h₀)
  filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hn] with z hz
  refine ⟨fun h => ?_, fun h => image_subset_range _ _ h⟩
  rw [← d.range_eq a] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, ha (by_contra fun h => hz ⟨s, ⟨hs, h⟩, rfl⟩), rfl⟩

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Straightening a smooth Jordan boundary in analytic coordinates -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T t : ℝ} {g h : ℝ → ℂ} {u : ℂ → ℂ} {z : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem Loop.boundary (d : Loop g T) (ha : ∀ t, AnalyticAt ℝ g t) :
    AnalyticBoundary (range g) (g 0) := by
  obtain ⟨u, hu, he⟩ := analytic_extension (ha 0)
  have hd : deriv u ((0 : ℝ) : ℂ) ≠ 0 := by
    have e : HasDerivAt g (deriv u ((0 : ℝ) : ℂ)) 0 :=
      hu.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
        (he.mono fun _ h => h.symm)
    rw [← e.deriv]
    exact d.regular _
  have ht := d.pos
  have h₀ : 0 ∈ Ioo (-(T / 4)) (T / 4) := ⟨by linarith, by linarith⟩
  exact boundary_of_extension ⟨hu, (exists_injOn_nhds_iff_deriv_ne_zero hu).mpr hd⟩ he
    h₀ d.smooth.continuous.continuousOn (d.inj (by linarith))
    (d.germ (Icc_mem_nhds h₀.1 h₀.2))

theorem Loop.analytic (d : Loop g T) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ z ∈ e '' range g, AnalyticBoundary (e '' range g) z := by
  obtain ⟨e, hf, hi, ha⟩ := d.change
  have h := d.image e hf hi
  refine ⟨e, hf, hi, ?_⟩
  rw [← range_comp]
  rintro _ ⟨t, rfl⟩
  have ht := (h.origin t).boundary (fun u =>
    (ha _).comp (analyticAt_const.add analyticAt_id))
  have he : range (fun s => (e ∘ g) (t + s)) = range (e ∘ g) :=
    (add_left_surjective t).range_comp (e ∘ g)
  rwa [he, add_zero] at ht

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Coordinates on the closed unit disk -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a : ℝ} {h : ℝ → ℂ} {z p : ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Round" => (ball (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
local notation "Upper" => (Set.ofPred fun z : ℂ => 0 < z.im)

open Complex

/-- Cayley coordinates with a specified pole on the circle (F l.587–601). -/
def toDisk (p z : ℂ) := p * ((z - I) / (z + I))

/-- The half-plane coordinate away from the pole (F l.587–601). -/
def toHalfPlane (p z : ℂ) := I * (1 + z / p) / (1 - z / p)

theorem toDisk_disk (hp : p ∈ Edge) : BijOn (toDisk p) Half (Disk \ {p}) :=
  (bijOn_mul_left_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hp)).1.comp
    bijOn_sub_I_div_add_I_im_nonneg

theorem toDisk_round (hp : p ∈ Edge) : BijOn (toDisk p) Upper Round :=
  (bijOn_mul_left_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hp)).2.comp
    bijOn_sub_I_div_add_I_upperHalfPlaneSet

theorem pole_ne (hp : p ∈ Edge) : p ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hp).trans_ne one_ne_zero)

theorem toHalfPlane_toDisk (hp : p ∈ Edge) (hz : z + I ≠ 0) : toHalfPlane p (toDisk p z) = z := by
  rw [toDisk, toHalfPlane, mul_div_cancel_left₀ _ (pole_ne hp)]
  exact I_mul_one_add_sub_I_div_add_I_div_one_sub hz

theorem toDisk_toHalfPlane (hp : p ∈ Edge) (hz : z ∈ Disk \ {p}) :
    toHalfPlane p z ∈ Half ∧ toDisk p (toHalfPlane p z) = z := by
  obtain ⟨w, hw, rfl⟩ := (toDisk_disk hp).surjOn hz
  rw [toHalfPlane_toDisk hp (add_I_ne_zero_of_im_nonneg hw)]
  exact ⟨hw, rfl⟩

theorem toDisk_edge (hp : p ∈ Edge) (hz : z ∈ Half) : toDisk p z ∈ Edge ↔ z.im = 0 := by
  have h : toDisk p z ∈ Round ↔ 0 < z.im := by
    refine ⟨fun h' => ?_, fun h' => (toDisk_round hp).mapsTo h'⟩
    obtain ⟨x, hx, he⟩ := (toDisk_round hp).surjOn h'
    exact (toDisk_disk hp).injOn (show x ∈ Half from (show 0 < x.im from hx).le) hz he ▸
      (show 0 < x.im from hx)
  have h₁ := mem_closedBall.mp ((toDisk_disk hp).mapsTo hz).1
  rw [mem_ball] at h
  rw [mem_sphere]
  exact ⟨fun he => le_antisymm (not_lt.mp fun h' => (h.mpr h').ne he) hz,
    fun he => h₁.antisymm (not_lt.mp fun h' => (h.mp h').ne' he)⟩

theorem toDisk_regular (hp : p ∈ Edge) (hz : z ∈ Half) : Regular (toDisk p) z := by
  let O := {x : ℂ | x + I ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have ho' : z ∈ O := add_I_ne_zero_of_im_nonneg hz
  exact Regular.of_open ho ho' ((differentiableOn_const p).mul differentiableOn_sub_I_div_add_I)
    ((mul_right_injective₀ (pole_ne hp)).comp_injOn injOn_sub_I_div_add_I)

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Coordinates up to the circle -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {h : ℝ → ℂ} {z p : ℂ} {C U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Round" => (ball (0 : ℂ) 1)
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open Complex

theorem toHalfPlane_regular (hp : p ∈ Edge) (hz : z ∈ Disk \ {p}) : Regular (toHalfPlane p) z := by
  obtain ⟨s, hs, rfl⟩ := (toDisk_disk hp).surjOn hz
  obtain ⟨w, hw, hl, hr⟩ := (toDisk_regular hp hs).inverse
  have h : toHalfPlane p =ᶠ[𝓝 (toDisk p s)] w := by
    have hc : w (toDisk p s) + I ≠ 0 := by
      rw [hl.self_of_nhds]
      exact add_I_ne_zero_of_im_nonneg hs
    filter_upwards [hr, (hw.continuous.add continuousAt_const).eventually_ne hc] with y hy hn
    exact (congrArg (toHalfPlane p) hy.symm).trans (toHalfPlane_toDisk hp hn)
  obtain ⟨U, hu, hi⟩ := hw.inj
  exact ⟨hw.analytic.congr h.symm, U ∩ {x | toHalfPlane p x = w x}, inter_mem hu h,
    fun _ h₁ _ h₂ he => hi h₁.1 h₂.1 (h₁.2.symm.trans (he.trans h₂.2))⟩

theorem toHalfPlane_edge (hp : p ∈ Edge) (hz : z ∈ Disk \ {p}) :
    z ∈ Edge ↔ (toHalfPlane p z).im = 0 := by
  have h := toDisk_edge hp (toDisk_toHalfPlane hp hz).1
  rwa [(toDisk_toHalfPlane hp hz).2] at h

theorem toHalfPlane_tends (hp : p ∈ Edge) (hz : z ∈ Disk \ {p}) :
    Tendsto (toHalfPlane p) (𝓝[Disk] z) (𝓝[Half] (toHalfPlane p z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(toHalfPlane_regular hp hz).continuous.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isClosed_singleton.isOpen_compl.mem_nhds hz.2)] with y hy hn
  exact (toDisk_toHalfPlane hp ⟨hy, hn⟩).1

theorem on_edge {f : ℂ → ℂ} (hc : ContinuousOn f Disk)
    (hd : DifferentiableOn ℂ f Round) (hi : InjOn f Disk)
    (he : ∀ z ∈ Disk, f z ∈ C ↔ z ∈ Edge) (hp : p ∈ Edge)
    (hz : z ∈ Edge) (hn : z ≠ p) (ha : AnalyticBoundary C (f z)) :
    ∃ h, Regular h z ∧ f =ᶠ[𝓝[Disk] z] h := by
  have h₀ : z ∈ Disk \ {p} := ⟨sphere_subset_closedBall hz, hn⟩
  obtain ⟨h₁, h₂⟩ := toDisk_toHalfPlane hp h₀
  have hr (w : ℂ) (hw : w ∈ Half) : f (toDisk p w) ∈ C ↔ w.im = 0 :=
    (he _ ((toDisk_disk hp).mapsTo hw).1).trans (toDisk_edge hp hw)
  obtain ⟨H, hH, hh⟩ := continues_of_boundary
    (hc.comp (fun w hw => (toDisk_regular hp hw).continuous.continuousWithinAt)
      (fun _ hw => ((toDisk_disk hp).mapsTo hw).1))
    (hd.comp (fun w hw => (toDisk_regular hp (show 0 < w.im from hw).le).analytic.differentiableAt
      |>.differentiableWithinAt) (toDisk_round hp).mapsTo)
    (hi.comp (toDisk_disk hp).injOn (fun _ hw => ((toDisk_disk hp).mapsTo hw).1))
    hr ((toHalfPlane_edge hp h₀).mp hz) (by simpa only [comp_apply, h₂] using ha)
  refine ⟨H ∘ toHalfPlane p, hH.comp (toHalfPlane_regular hp h₀), ?_⟩
  filter_upwards [(toHalfPlane_tends hp h₀).eventually hh, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hn)] with y hy hy' hn'
  exact (congrArg f (toDisk_toHalfPlane hp ⟨hy', hn'⟩).2.symm).trans hy

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Regularity up to the entire boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {a b : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)
local notation "Round" => (ball (0 : ℂ) 1)

theorem extend_germs {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hk : IsClosed K) {f : E → F}
    (h : ∀ x ∈ K, ∃ g : E → F, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ f =ᶠ[𝓝[K] x] g) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  let P (x : E) := {v : F | x ∈ K → v = f x}
  have hc (x : E) (_ : x ∈ (univ : Set E)) : Convex ℝ (P x) := by
    intro u hu v hv a b _ _ he hx
    rw [hu hx, hv hx, ← add_smul, he, one_smul]
  obtain ⟨g, hg⟩ := select_open isOpen_univ P hc (by
    intro x _
    by_cases hx : x ∈ K
    · obtain ⟨g, h₁, h₂⟩ := h x hx
      refine ⟨g, h₁.and ?_⟩
      exact (eventually_nhdsWithin_iff.mp h₂).mono fun _ hy hz => (hy hz).symm
    exact ⟨fun _ => 0, (hk.isOpen_compl.eventually_mem hx).mono fun _ hy =>
      ⟨contDiffAt_const, fun h => False.elim (hy h)⟩⟩)
  exact ⟨g, contDiff_iff_contDiffAt.mpr fun _ => (hg _ trivial).1,
    fun _ hx => (hg _ trivial).2 hx⟩

theorem disk_extension {f : ℂ → ℂ}
    (h : ∀ x ∈ Disk, ∃ u, Regular u x ∧ f =ᶠ[𝓝[Disk] x] u) :
    ∃ u, ContDiff ℝ ∞ u ∧ EqOn u f Disk ∧ ∀ z ∈ Disk, Injective (fderiv ℝ u z) := by
  obtain ⟨u, hu, he⟩ := extend_germs isClosed_closedBall (f := f) (fun x hx => by
    obtain ⟨g, hg, h'⟩ := h _ hx
    exact ⟨g, hg.nearby.mono fun _ h => h.smooth, h'⟩)
  refine ⟨u, hu, he, fun z hz => ?_⟩
  obtain ⟨g, hg, h'⟩ := h z hz
  have h₁ : u =ᶠ[𝓝[Disk] z] g :=
    (show u =ᶠ[𝓝[Disk] z] f from
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => he h).trans h'
  have hd := h₁.fderivWithin_eq (𝕜 := ℝ) (h₁.eq_of_nhdsWithin hz)
  have hm := uniqueDiffOn_closedBall (0 : ℂ) zero_lt_one z hz
  rw [(hu.differentiable (by simp) _).fderivWithin hm,
    (hg.smooth.differentiableAt (by simp)).fderivWithin hm] at hd
  rw [hd]
  exact hg.rank.1

theorem disk_map (d : IsJordanDomain U)
    (ha : ∀ x ∈ frontier U, AnalyticBoundary (frontier U) x) :
    ∃ u, ContDiff ℝ ∞ u ∧ (∀ z ∈ Disk, Injective (fderiv ℝ u z)) ∧
      BijOn u Disk (closure U) ∧ BijOn u Edge (frontier U) := by
  obtain ⟨f, hc, hd, hb⟩ :=
    exists_continuousOn_closedBall_bijOn_ball_of_isJordanCurve_frontier d.isOpen d.isConnected
      d.isBounded d.isJordanCurve_frontier
  have hi := injOn_closedBall_of_isJordanCurve_frontier hd hb.injOn
    (hb.image_eq ▸ d.isBounded) (hb.image_eq ▸ d.isJordanCurve_frontier) hc (fun _ _ => rfl)
  have he := bijOn_sphere_frontier hc hd (hi.mono sphere_subset_closedBall) hb
  have hr (z : ℂ) (hz : z ∈ Disk) : f z ∈ frontier U ↔ z ∈ Edge := by
    refine ⟨fun h => ?_, fun h => he.mapsTo h⟩
    obtain ⟨x, hx, h⟩ := he.surjOn h
    exact hi (sphere_subset_closedBall hx) hz h ▸ hx
  obtain ⟨u, hu, h₀, hj⟩ := disk_extension (f := f) (by
    intro z hz
    rcases (mem_closedBall.mp hz).lt_or_eq with h | h
    · exact ⟨f, Regular.of_open isOpen_ball (mem_ball.mpr h) hd hb.injOn, .rfl⟩
    have hs := mem_sphere.mpr h
    have h' : z ≠ -z := fun h' => pole_ne hs (by linear_combination h' / 2)
    exact on_edge hc hd hi hr (by simpa using hs : -z ∈ Edge) hs h' (ha _ (he.mapsTo hs)))
  have hh : f '' Disk = closure U := by
    have hcl : closure Round = Disk := closure_ball _ one_ne_zero
    rw [← hcl, image_closure_eq_closure_image isBounded_ball (hcl ▸ hc) (fun _ _ => rfl),
      hb.image_eq]
  refine ⟨u, hu, hj, ?_, he.congr (h₀.symm.mono sphere_subset_closedBall)⟩
  rw [← hh]
  exact hi.bijOn_image.congr h₀.symm

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Smooth fillings of regular plane curves -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {T a : ℝ} {g h : ℝ → ℂ} {u v : ℂ → ℂ} {z : ℂ} {C U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

local notation "Disk" => (closedBall (0 : ℂ) 1)
local notation "Edge" => (sphere (0 : ℂ) 1)

/-- Smooth coordinates on a Jordan disk, regular also at its edge
(F l.587–601). -/
structure Filling (C : Set ℂ) where
  /-- Disk parametrization, extended smoothly past the circle. -/
  map : ℂ → ℂ
  smooth : ContDiff ℝ ∞ map
  rank : ∀ z ∈ Disk, Injective (fderiv ℝ map z)
  onto : BijOn map Disk (filledHull C)
  edge : BijOn map Edge C

theorem filling_of_analytic (h : IsJordanCurve C) (ha : ∀ z ∈ C, AnalyticBoundary C z) :
    Nonempty (Filling C) := by
  obtain ⟨u, hu, hi, hj, he⟩ := disk_map h.isJordanDomain_filledHull_sdiff
    (by rwa [h.frontier_filledHull_sdiff])
  rw [h.frontier_filledHull_sdiff] at he
  rw [h.closure_filledHull_sdiff] at hj
  exact ⟨⟨u, hu, hi, hj, he⟩⟩

theorem homeo_hull (e : ℂ ≃ₜ ℂ) (C : Set ℂ) :
    e '' filledHull C = filledHull (e '' C) := by
  have h (f : ℂ ≃ₜ ℂ) (U : Set ℂ) (hu : Bornology.IsBounded U) :
      Bornology.IsBounded (f '' U) :=
    (hu.isCompact_closure.image f.continuous).isBounded.subset (image_mono subset_closure)
  apply e.image_filledHull
  intro U
  exact ⟨fun he => by simpa [image_image] using h e.symm _ he, h _ _⟩

theorem Loop.filling (d : Loop g T) : Nonempty (Filling (range g)) := by
  obtain ⟨e, hf, hi, ha⟩ := d.analytic
  obtain ⟨D⟩ := filling_of_analytic (d.jordan.image_homeomorph e) ha
  refine ⟨⟨e.symm ∘ D.map, hi.comp D.smooth, ?_, ?_, ?_⟩⟩
  · intro z hz
    have he := (funext fun x => e.apply_symm_apply x : ⇑e ∘ ⇑e.symm = id)
    have h := congrArg (fun f => fderiv ℝ f (D.map z)) he
    change fderiv ℝ (⇑e ∘ ⇑e.symm) (D.map z) = fderiv ℝ id _ at h
    rw [fderiv_comp _ (hf.differentiable (by simp) _) (hi.differentiable (by simp) _),
      fderiv_id] at h
    have hl := (show LeftInverse (fderiv ℝ e (e.symm (D.map z))) (fderiv ℝ e.symm (D.map z))
      from fun v => DFunLike.congr_fun h v).injective
    rw [fderiv_comp _ (hi.differentiable (by simp) _) (D.smooth.differentiable (by simp) _)]
    exact hl.comp (D.rank z hz)
  · have h := e.symm.injective.injOn.bijOn_image.comp D.onto
    rw [← homeo_hull] at h
    simpa [image_image] using h
  simpa [image_image] using e.symm.injective.injOn.bijOn_image.comp D.edge

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## A common inverse on a neighborhood of a compact set -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace PlaneCurves

open TauCeti

variable {b : ℝ} {g h : ℝ → ℂ} {z : ℂ} {U : Set ℂ}

open ExoticS4.Movie.BranchEnd.Smoothing.Arc

theorem smooth_around {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hk : IsCompact K) {f : E → F}
    (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨β, hβ, _, he, _, hb⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one isOpen_interior
    (U := interior {x | ContDiffAt ℝ ∞ f x}) (fun x hx => mem_interior_iff_mem_nhds.mpr (hf x hx))
  refine ⟨β • f, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ tsupport β
    · exact hβ.contDiffAt.smul (show ContDiffAt ℝ ∞ f x from interior_subset (hb h))
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport β).isOpen_compl.eventually_mem h] with y hy
    rw [Pi.smul_apply', image_eq_zero_of_notMem_tsupport hy, zero_smul]
  filter_upwards [he x hx] with y hy
  rw [Pi.smul_apply', hy, one_smul]

theorem inverse_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {f : E → E} (hk : IsCompact K)
    (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hi : InjOn f K) (hr : ∀ x ∈ K, Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hc (x : E) (hx : x ∈ K) := (hf x hx).self_of_nhds.continuousAt
  have hin (x : E) (hx : x ∈ K) : Nonempty (Inverse f x (f x)) :=
    Inverse.exists_of_injective rfl (hf _ hx).self_of_nhds (hr _ hx)
  obtain ⟨O, ho, hs, hj⟩ := hi.exists_isOpen_superset hk hc (by
    intro x hx
    obtain ⟨d⟩ := hin x hx
    exact ⟨_, d.left, fun y hy z hz e => hy.symm.trans ((congrArg d.back e).trans hz)⟩)
  let b := invFunOn f O
  have h₁ (x : E) (hx : x ∈ K) : (∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ b z) ∧
      ∀ᶠ z in 𝓝 (f x), f (b z) = z := by
    obtain ⟨d⟩ := hin x hx
    have he : b =ᶠ[𝓝 (f x)] d.back := by
      filter_upwards [d.tends_back.eventually (ho.eventually_mem (hs hx)), d.right] with y hy he
      exact (congrArg b he.symm).trans (hj.leftInvOn_invFunOn hy)
    rw [← eventually_and]
    filter_upwards [he.eventuallyEq_nhds, d.smooth_back (hf _ hx), d.right] with y hy hs he
    exact ⟨hs.congr_of_eventuallyEq hy, (congrArg f hy.eq_of_nhds).trans he⟩
  obtain ⟨g, hg, he⟩ := smooth_around
    (hk.image_of_continuousOn (f := f) fun _ hx => (hc _ hx).continuousWithinAt)
    (f := b) (by rintro _ ⟨x, hx, rfl⟩; exact (h₁ x hx).1)
  refine ⟨g, hg, fun x hx => ?_⟩
  have e := he _ (mem_image_of_mem f hx)
  constructor
  · filter_upwards [(hc _ hx).eventually e, ho.eventually_mem (hs hx)] with y hy hw
    exact hy.trans (hj.leftInvOn_invFunOn hw)
  filter_upwards [e, (h₁ x hx).2] with y hy h
  exact (congrArg f hy).trans h

end PlaneCurves

end ExoticS4.Movie.BranchEnd.Smoothing
