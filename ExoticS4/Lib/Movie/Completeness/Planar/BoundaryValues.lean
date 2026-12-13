module

public import ExoticS4.Lib.Movie.Completeness.Planar.ConformalMap
public import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-! # Conformal coordinates on both sides of the branch (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Parameters on a closed Jordan domain -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {R : ℝ} {x z p : ℂ} {C U : Set ℂ} {h : ℂ → ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)

open Bornology

theorem parameter_continuous (hc : ContinuousOn f Half) (hi : InjOn f Half)
    (he : Tendsto f (cobounded ℂ ⊓ 𝓟 Half) (𝓝 p)) (hp : p ∉ f '' Half) :
    ContinuousOn (invFunOn f Half) (f '' Half) := by
  rintro _ ⟨x, hx, rfl⟩
  have hn : p ≠ f x := fun h => hp ⟨x, hx, h.symm⟩
  obtain ⟨U, W, hu, hw, h₁, h₂, h₃⟩ := t2_separation hn
  obtain ⟨R, _, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp
    (eventually_inf_principal.mp (he.eventually (hu.eventually_mem h₁)))
  rw [ContinuousWithinAt, hi.leftInvOn_invFunOn hx]
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨O, ho, ho', hx'⟩ := _root_.mem_nhds_iff.mp hv
  have hk := ((isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_im)).diff ho'
  have hm := hk.image_of_continuousOn (hc.mono fun _ hy => hy.1.2)
  have he' : f x ∉ f '' ((closedBall 0 R ∩ Half) \ O) := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (hi hx hy.1.2 e.symm ▸ hx')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hm.isClosed.isOpen_compl.mem_nhds he'),
    mem_nhdsWithin_of_mem_nhds (hw.mem_nhds h₂), self_mem_nhdsWithin] with y hy hy' hm'
  obtain ⟨z, hz, rfl⟩ := hm'
  rw [mem_preimage, hi.leftInvOn_invFunOn hz]
  have hb : z ∈ closedBall (0 : ℂ) R :=
    by_contra fun h => disjoint_left.mp h₃ (hr h hz) hy'
  exact ho (by_contra fun h => hy ⟨z, ⟨⟨hb, hz⟩, h⟩, rfl⟩)

/-- A conformal coordinate on one closed side, normalized to zero at
the singular point and regular across the rest of the arc (F l.587–601). -/
structure Coordinate (U C : Set ℂ) (p : ℂ) where
  /-- Parameter on the chosen side. -/
  coord : ℂ → ℂ
  zero : coord p = 0
  continuous : ContinuousWithinAt coord U p
  inj : ∃ W ∈ 𝓝 p, InjOn coord (U ∩ W)
  real : ∀ᶠ x in 𝓝 p, x ∈ C → (coord x).im = 0
  regular : ∀ᶠ x in 𝓝 p, x ∈ U → x ≠ p →
    ∃ h : ℂ → ℂ, Regular h x ∧ coord =ᶠ[𝓝[U] x] h

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Smooth inverse parameter in the interior and on the boundary -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {x z p : ℂ} {C : Set ℂ} {h u : ℂ → ℂ} {w : ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
local notation "Upper" => (Set.ofPred fun z : ℂ => 0 < z.im)

theorem continues_inverse (hf : Continues f x) (hx : x ∈ Half)
    (hi : InjOn f Half) (hc : ContinuousOn (invFunOn f Half) (f '' Half)) :
    ∃ h, Regular h (f x) ∧ invFunOn f Half =ᶠ[𝓝[f '' Half] (f x)] h := by
  obtain ⟨h, hh, he⟩ := hf
  obtain ⟨u, hu, hl, _⟩ := hh.inverse
  have hm : Tendsto (invFunOn f Half) (𝓝[f '' Half] (f x)) (𝓝 x) := by
    simpa only [hi.leftInvOn_invFunOn hx] using!
      (hc _ (mem_image_of_mem f hx)).tendsto
  refine ⟨u, (he.eq_of_nhdsWithin hx).symm ▸ hu, ?_⟩
  filter_upwards [hm.eventually hl, hm.eventually (eventually_nhdsWithin_iff.mp he),
    self_mem_nhdsWithin] with y hy hy' hm'
  obtain ⟨z, hz, rfl⟩ := hm'
  rw [hi.leftInvOn_invFunOn hz] at hy hy' ⊢
  exact hy.symm.trans (congrArg u (hy' hz).symm)

theorem parameter_regular (hc : ContinuousOn f Half) (hd : DifferentiableOn ℂ f Upper)
    (hi : InjOn f Half) (hr : ∀ z ∈ Half, f z ∈ C ↔ z.im = 0)
    (hv : ContinuousOn (invFunOn f Half) (f '' Half))
    (hx : x ∈ f '' Half) (he : x ∈ C → AnalyticBoundary C x) :
    ∃ h, Regular h x ∧ invFunOn f Half =ᶠ[𝓝[f '' Half] x] h := by
  obtain ⟨w, hw, rfl⟩ := hx
  refine continues_inverse ?_ hw hi hv
  rcases (show 0 ≤ w.im from hw).eq_or_lt with h | h
  · exact continues_of_boundary hc hd hi hr h.symm (he ((hr _ hw).mpr h.symm))
  have ho : IsOpen Upper := isOpen_lt continuous_const Complex.continuous_im
  exact ⟨f, Regular.of_open ho h hd
    (hi.mono fun z hz => (show 0 < z.im from hz).le), EventuallyEq.rfl⟩

theorem parameter_real (hi : InjOn f Half)
    (h : BijOn f {z | z.im = 0} (C \ {p})) (hx : x ∈ C) (hne : x ≠ p) :
    (invFunOn f Half x).im = 0 := by
  obtain ⟨z, hz, rfl⟩ := h.surjOn ⟨hx, hne⟩
  rwa [hi.leftInvOn_invFunOn (show z ∈ Half from (show z.im = 0 from hz).ge)]

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Coordinates on the closed side of an analytic Jordan arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {f : ℂ → ℂ} {x z p : ℂ} {C U : Set ℂ} {h u : ℂ → ℂ} {w : ℂ}
local notation "Half" => (Set.ofPred fun z : ℂ => 0 ≤ z.im)
local notation "Upper" => (Set.ofPred fun z : ℂ => 0 < z.im)

/-- The parametrization going back into the chosen side extends
regularly across the punctured real edge (F l.587–601). -/
structure ReturnMap (P : Coordinate U C p) (u : ℂ → ℂ) : Prop where
  continuous : ContinuousWithinAt u Half 0
  inj : InjOn u Half
  returns : ∀ᶠ x in 𝓝 p, x ∈ C → u (P.coord x) = x
  regular : ∀ᶠ z in 𝓝 0, z ∈ Half → z ≠ 0 → Continues u z

theorem coordinate_pair (hU : IsJordanDomain U) (hp : p ∈ frontier U)
    (ha : ∀ᶠ x in 𝓝 p, x ∈ frontier U → x ≠ p → AnalyticBoundary (frontier U) x) :
    ∃ (P : Coordinate (closure U) (frontier U) p) (u : ℂ → ℂ), ReturnMap P u := by
  obtain ⟨q, hq, hn⟩ := (not_subsingleton_iff.mp
    hU.isJordanCurve_frontier.not_subsingleton).exists_ne p
  obtain ⟨f, hc, hd, _, hi, hr, ht⟩ :=
    exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier
      hU.isOpen hU.isConnected hU.isBounded hU.isJordanCurve_frontier hq
  change BijOn f Half (closure U \ {q}) at hi
  have hv := parameter_continuous hc hi.injOn ht (fun h => by
    rw [hi.image_eq] at h
    exact h.2 rfl)
  have hb (x : ℂ) (hx : x ∈ Half) : f x ∈ frontier U ↔ x.im = 0 := by
    refine ⟨fun h => ?_, fun h => (hr.mapsTo h).1⟩
    obtain ⟨w, hw, he⟩ := hr.surjOn ⟨h, (hi.mapsTo hx).2⟩
    rwa [hi.injOn hx (show w ∈ Half from (show w.im = 0 from hw).ge) he.symm]
  let g := invFunOn f Half
  have hm : ∀ᶠ y in 𝓝 p, 𝓝[f '' Half] y = 𝓝[closure U] y := by
    rw [hi.image_eq]
    filter_upwards [eventually_ne_nhds hn.symm] with y hy
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds hy))
  have hs : p ∈ f '' Half := hi.surjOn ⟨frontier_subset_closure hp, hn.symm⟩
  have hi' : InjOn g (f '' Half) :=
    (show LeftInvOn f g (f '' Half) from
      (show SurjOn f Half (f '' Half) from Subset.rfl).rightInvOn_invFunOn).injOn
  have h₀ : (g p).im = 0 := parameter_real hi.injOn hr hp hn.symm
  let T := fun z => z + g p
  have ht : MapsTo T Half Half := by
    intro z hz
    change 0 ≤ (z + g p).im
    rwa [Complex.add_im, h₀, add_zero]
  have hT : Continuous T := by unfold T; fun_prop
  have he : LeftInvOn f g (f '' Half) :=
    (show SurjOn f Half (f '' Half) from Subset.rfl).rightInvOn_invFunOn
  have hgp : g p ∈ Half := (show (0 : ℝ) ≤ (g p).im by rw [h₀])
  have hz : T 0 = g p := zero_add _
  have hc' : ContinuousWithinAt (f ∘ T) Half 0 :=
    (hc _ (ht (show (0 : ℂ) ∈ Half from (le_refl (0 : ℝ))))).comp hT.continuousWithinAt ht
  refine ⟨⟨fun x => g x - g p, sub_self _, ?_,
    ⟨{q}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hn.symm, ?_⟩, ?_, ?_⟩, f ∘ T,
    hc', hi.injOn.comp (fun _ _ _ _ h => add_right_cancel h) ht, ?_, ?_⟩
  · rw [ContinuousWithinAt, ← hm.self_of_nhds]
    exact (hv p hs).sub continuousWithinAt_const
  · rw [hi.image_eq] at hi'
    exact fun _ h₁ _ h₂ e => hi' h₁ h₂ (sub_left_inj.mp e)
  · filter_upwards [eventually_ne_nhds hn.symm] with x hx hx'
    rw [Complex.sub_im, h₀, sub_zero]
    exact parameter_real hi.injOn hr hx' hx
  · filter_upwards [ha, hm, eventually_ne_nhds hn.symm] with x ha hm hx hxc hne
    obtain ⟨h, hh, he⟩ := parameter_regular hc hd hi.injOn hb hv (hi.surjOn ⟨hxc, hx⟩)
      (fun h => ha h hne)
    obtain ⟨W, hw, hin⟩ := hh.inj
    refine ⟨fun y => h y - g p, ⟨hh.analytic.sub analyticAt_const, W, hw,
      fun _ h₁ _ h₂ e => hin h₁ h₂ (sub_left_inj.mp e)⟩, ?_⟩
    rw [← hm]
    exact he.mono fun _ h => congrArg (fun v => v - g p) h
  · filter_upwards [eventually_ne_nhds hn.symm] with x hx hx'
    change f (g x - g p + g p) = x
    rw [sub_add_cancel]
    exact he (hi.surjOn ⟨frontier_subset_closure hx', hx⟩)
  have htp : Tendsto (f ∘ T) (𝓝[Half] 0) (𝓝 p) := by
    simpa only [comp_apply, hz, he hs] using! hc'.tendsto
  filter_upwards [eventually_nhdsWithin_iff.mp (htp.eventually ha)] with z h hz' hn'
  have hw := ht hz'
  have hne : f (T z) ≠ p := by
    intro e
    exact hn' (add_right_cancel ((hi.injOn hw hgp (e.trans (he hs).symm)).trans
      (zero_add _).symm))
  have hh : Continues f (T z) := by
    rcases (show 0 ≤ (T z).im from hw).eq_or_lt with e | e
    · exact continues_of_boundary hc hd hi.injOn hb e.symm
        (h hz' ((hb _ hw).mpr e.symm) hne)
    have ho : IsOpen Upper := isOpen_lt continuous_const Complex.continuous_im
    exact ⟨f, Regular.of_open ho e hd (hi.injOn.mono fun y hy =>
      (show 0 < y.im from hy).le), EventuallyEq.rfl⟩
  obtain ⟨H, hH, h₁⟩ := hh
  have h₂ : Regular T z :=
    ⟨analyticAt_id.add analyticAt_const, univ, univ_mem, fun _ _ _ _ e => add_right_cancel e⟩
  exact ⟨H ∘ T, hH.comp h₂,
    (hT.continuousWithinAt.tendsto_nhdsWithin ht).eventually h₁⟩

theorem coordinate (hU : IsJordanDomain U) (hp : p ∈ frontier U)
    (ha : ∀ᶠ x in 𝓝 p, x ∈ frontier U → x ≠ p → AnalyticBoundary (frontier U) x) :
    Nonempty (Coordinate (closure U) (frontier U) p) := by
  obtain ⟨P, _, _⟩ := coordinate_pair hU hp ha
  exact ⟨P⟩

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Changing coordinates on the two sides -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {f : ℂ → ℂ} {x z p : ℂ} {C U : Set ℂ} {h u : ℂ → ℂ}

theorem AnalyticBoundary.image (ha : AnalyticBoundary C p) (hf : Regular f p) (hi : Injective f) :
    AnalyticBoundary (f '' C) (f p) := by
  obtain ⟨d, hd, he⟩ := ha
  obtain ⟨u, hu, hl, hr⟩ := hf.inverse
  have h₀ : u (f p) = p := hl.self_of_nhds
  have ht : Tendsto u (𝓝 (f p)) (𝓝 p) :=
    by simpa only [h₀] using! hu.continuous.tendsto
  refine ⟨d ∘ u, (show Regular d (u (f p)) from h₀.symm ▸ hd).comp hu, ?_⟩
  filter_upwards [ht.eventually he, hr] with y hy hy'
  rw [comp_apply, ← hy]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [hi hy'], fun h => ⟨_, h, hy'⟩⟩

theorem transfer_boundary (hf : Regular f p) (hi : Injective f)
    (ha : ∀ᶠ x in 𝓝 p, x ∈ C → x ≠ p → AnalyticBoundary C x) :
    ∀ᶠ x in 𝓝 (f p), x ∈ f '' C → x ≠ f p → AnalyticBoundary (f '' C) x := by
  obtain ⟨u, hu, hl, hr⟩ := hf.inverse
  have h₀ : u (f p) = p := hl.self_of_nhds
  have ht : Tendsto u (𝓝 (f p)) (𝓝 p) := by simpa only [h₀] using! hu.continuous.tendsto
  filter_upwards [ht.eventually (ha.and hf.nearby), hr] with y hy hy' hm hn
  obtain ⟨x, hx, rfl⟩ := hm
  rw [hi hy'] at hy
  exact (hy.1 hx (fun e => hn (congrArg _ e))).image hy.2 hi

theorem Coordinate.pull {D : Set ℂ} (P : Coordinate D (f '' C) (f p))
    (hf : Regular f p) (hi : Injective f) (hm : MapsTo f U D) :
    Nonempty (Coordinate U C p) := by
  obtain ⟨W, hw, hin⟩ := P.inj
  refine ⟨⟨P.coord ∘ f, P.zero, P.continuous.comp hf.continuous.continuousWithinAt hm,
    ⟨f ⁻¹' W, hf.continuous.preimage_mem_nhds hw, ?_⟩, ?_, ?_⟩⟩
  · exact fun _ h₁ _ h₂ e => hi (hin ⟨hm h₁.1, h₁.2⟩ ⟨hm h₂.1, h₂.2⟩ e)
  · filter_upwards [hf.continuous.eventually P.real] with y hy h
    exact hy (mem_image_of_mem _ h)
  filter_upwards [hf.nearby, hf.continuous.eventually P.regular] with y hy h h₁ h₂
  obtain ⟨u, hu, he⟩ := h (hm h₁) (hi.ne h₂)
  exact ⟨u ∘ f, hu.comp hy, (hy.continuous.continuousWithinAt.tendsto_nhdsWithin hm).eventually he⟩

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing

/-! ## Conformal coordinates on both sides of the arc -/

namespace ExoticS4.Movie.BranchEnd.Smoothing

open Set Function Filter Metric
open scoped ContDiff Topology

namespace Arc

open TauCeti

variable {g : ℝ → ℂ} {f : ℂ → ℂ} {R b : ℝ} {x p : ℂ} {C : Set ℂ} {h : ℂ → ℂ}

/-- Closed sides with their coordinates, meeting exactly at the chosen curve
(F l.587–601). -/
structure Sides (C : Set ℂ) (p : ℂ) where
  /-- The bounded side. -/
  first : Set ℂ
  /-- The unbounded side. -/
  second : Set ℂ
  closed_first : IsClosed first
  closed_second : IsClosed second
  cover : ∀ x, x ∈ first ∨ x ∈ second
  meet : ∀ x, x ∈ first ∧ x ∈ second ↔ x ∈ C
  /-- Normalized coordinate on the first side. -/
  left : Coordinate first C p
  /-- Normalized coordinate on the second side. -/
  right : Coordinate second C p

theorem both_sides (hC : IsJordanCurve C) (hp : p ∈ C)
    (ha : ∀ᶠ x in 𝓝 p, x ∈ C → x ≠ p → AnalyticBoundary C x) :
    Nonempty (Sides C p) := by
  have h₁ : Nonempty (Coordinate (filledHull C) C p) := by
    have h := coordinate hC.isJordanDomain_filledHull_sdiff
      (show p ∈ frontier (filledHull C \ C) by rwa [hC.frontier_filledHull_sdiff])
      (by rwa [hC.frontier_filledHull_sdiff])
    rwa [hC.closure_filledHull_sdiff, hC.frontier_filledHull_sdiff] at h
  obtain ⟨q, hq⟩ := hC.isJordanDomain_filledHull_sdiff.nonempty
  let f : ℂ → ℂ := fun x => (x - q)⁻¹
  let W := insert 0 (f '' (filledHull C)ᶜ)
  have hW : IsJordanDomain W := hC.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull hq
  have he : frontier W = f '' C := hC.frontier_insert_zero_image_inv_sub_compl_filledHull hq
  have hi : Injective f := inv_injective.comp (sub_left_injective (b := q))
  have hf : Regular f p :=
    ⟨(analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr fun h => hq.2
      ((show p = q from h) ▸ hp)),
      univ, univ_mem, hi.injOn⟩
  obtain ⟨P⟩ := coordinate hW (p := f p) (by rw [he]; exact mem_image_of_mem _ hp)
    (by rw [he]; exact transfer_boundary hf hi ha)
  rw [he] at P
  have hm : MapsTo f (filledHull C \ C)ᶜ (closure W) := by
    intro y hy
    by_cases h : y ∈ C
    · exact frontier_subset_closure (he.symm ▸ mem_image_of_mem f h)
    exact subset_closure (Or.inr ⟨y, fun h' => hy ⟨h', h⟩, rfl⟩)
  obtain ⟨Q⟩ := P.pull hf hi hm
  refine ⟨⟨_, _, hC.isClosed.isClosed_filledHull,
    hC.isJordanDomain_filledHull_sdiff.isOpen.isClosed_compl,
    fun x => ?_, fun x => ?_, h₁.some, Q⟩⟩
  · exact or_iff_not_imp_left.mpr (fun hn hx => hn hx.1)
  exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1, hn⟩,
    fun h => ⟨subset_filledHull h, fun hn => hn.2 h⟩⟩

theorem Line.sides (d : Line g R) :
    ∃ C, IsJordanCurve C ∧ (∀ᶠ y in 𝓝 (g 0), y ∈ C ↔ y ∈ g '' Icc (-R) R) ∧
      Nonempty (Sides C (g 0)) := by
  obtain ⟨C, hC, hm⟩ := d.jordan
  have hp : g 0 ∈ C := hm.self_of_nhds.mpr
    (mem_image_of_mem _ (Ioo_subset_Icc_self d.zero_mem))
  exact ⟨C, hC, hm, both_sides hC hp (d.analytic_boundary hm)⟩

end Arc

end ExoticS4.Movie.BranchEnd.Smoothing
