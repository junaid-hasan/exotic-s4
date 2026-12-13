module

public import ExoticS4.Lib.Movie.Completeness.Limits.DoubleExchanges
public import ExoticS4.Lib.Movie.FlagQuadrupleCuts

/-! # Triple points in distant exchanges (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {j p : M} {m : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Excluding accumulation of quadruple points -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet}

theorem Triple.active_of_extra (h : Triple a b d) (hs : Separate a b d)
    (hp : p ∈ B.core) (hn : p ∉ ({a.center, b.center, d.center} : Set M))
    (he : B.projection A.t a.center = B.projection A.t p) : G.active A.t a.center := by
  by_contra hm
  have hi := (h.distinct hs).1
  let x : Fin 3 → M := ![a.center, b.center, d.center]
  have hr : range x = {a.center, b.center, d.center} := triple_range x
  have hx : Injective x := hi
  let y := Fin.cons (α := fun _ : Fin 4 => M) p x
  have hy : Injective y := by
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      exact (hn (hr ▸ (show p ∈ range x from ⟨j, e.symm⟩))).elim
    · rename_i i
      exact (hn (hr ▸ (show p ∈ range x from ⟨i, e⟩))).elim
    · exact congrArg Fin.succ (hx e)
  have hc (i) : y i ∈ B.core := by
    cases i using Fin.cases
    · exact hp
    · rename_i i
      fin_cases i
      · exact a.core
      · exact b.core
      · exact d.core
  have hv (i) : B.projection A.t a.center = B.projection A.t (y i) := by
    cases i using Fin.cases
    · exact he
    · rename_i i
      exact h.site.projected (x i) (hr ▸ mem_range_self i)
  let q : B.multiple 4 := ⟨(A.t, y), hy, fun i j => (hv i).symm.trans (hv j)⟩
  have hm' : ¬G.active A.t p := by
    unfold Setup.active
    rwa [← show B.height A.t a.center = B.height A.t p from congrArg ht he]
  obtain ⟨m, z, hc, hi, he, _⟩ := frozen_tangents (q := q) (A := A) rfl hc hm'
  exact m.generic.no_quadruple ⟨(0, z), hi, he⟩ rfl hc

theorem Triple.fourth (h : Triple a b d) (he : Same a e) :
    e.center ∈ ({a.center, b.center, d.center} : Set M) := by
  by_cases hs : Separate a b d
  · by_contra hn
    exact hn ((h.fits hs (h.active_of_extra hs e.core hn he.limit)).full he)
  exact h.saturated hs he.limit

theorem Triple.no_at_first (h : Triple a b d) (ha : Cross a e)
    (hb : Different b e) (hd : Different d e) (he : e.center = a.center) : False := by
  rcases h.branch (ha.branch he) with hi | hi
  · exact h.ab.only hi he (ha.member.mono fun _ h => subset_closure h) hb
  · exact h.ad.only hi he (ha.member.mono fun _ h => subset_closure h) hd

theorem Triple.no_fourth (h : Triple a b d) (ha : Cross a e)
    (hb : Different b e) (hd : Different d e) : False := by
  rcases h.fourth ha.same with he | he | he
  · exact h.no_at_first ha hb hd he
  · exact h.swap.no_at_first ⟨hb, h.ab.same.symm.trans ha.same⟩ ha.different hd he
  · exact h.flip.swap.no_at_first ⟨hd, h.ad.same.symm.trans ha.same⟩ ha.different hb he

end Approach

end

/-! ## The time and height of a limiting triple -/

section

namespace Approach

variable {A : Approach G} {U : Set M}

open Chart

variable {q : B.multiple 3}

theorem inj_line {H : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ H 0) (hv : deriv H 0 ≠ 0) :
    ∃ U ∈ 𝓝 (0 : ℝ), InjOn H U := by
  apply near_inj hs
  rw [← toSpanSingleton_deriv]
  exact (isInvertible_toSpanSingleton_iff.mpr hv).injective

theorem triple_stationary (hs : q.val.1 = A.t) (hc : ∀ i, q.val.2 i ∈ B.core)
    (δ : FlagStratumChart (B.multiple 3) q ℝ) (hz : deriv δ.time 0 = 0) :
    iteratedDeriv 2 δ.time 0 ≠ 0 ∧ deriv (δ.height B 0) 0 ≠ 0 := by
  have ha : G.active q.val.1 (q.val.2 0) := by
    by_contra hn
    have hf := frozen_tangents (A := A) hs hc (by rwa [← hs])
    exact triple_time_regular (hf.fixed_rank (by decide)) δ hz
  obtain ⟨ht, h₁, hi, h₂⟩ := A.controls.triple q (all_active ha)
  have hr := G.tests.multiples.2.2.1 2 (by decide) (by decide) q (hs.symm ▸ A.interval) hc
  exact ⟨triple_time_morse δ hr ht hz h₂, triple_height_ne δ (fun i => (hi i).1) h₁ hz⟩

theorem triple_isolated (hs : q.val.1 = A.t) (hc : ∀ i, q.val.2 i ∈ B.core)
    (δ : FlagStratumChart (B.multiple 3) q ℝ) :
    ∀ᶠ z in 𝓝 0, deriv δ.time z = 0 → z = 0 := by
  have h : ContDiffAt ℝ ∞ δ.time 0 := δ.smooth.fst
  have hh : ContDiffAt ℝ ∞ (deriv δ.time) 0 :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  by_cases hz : deriv δ.time 0 = 0
  · have he := (triple_stationary hs hc δ hz).1
    have ht : deriv (deriv δ.time) 0 ≠ 0 := by simpa [iteratedDeriv_succ] using he
    obtain ⟨U, hU, hi⟩ := inj_line hh ht
    filter_upwards [hU] with z hu h
    exact hi hu (mem_of_mem_nhds hU) (h.trans hz.symm)
  filter_upwards [hh.continuousAt.eventually_ne hz] with z hi h
  exact (hi h).elim

theorem triple_unique (hs : q.val.1 = A.t) (hc : ∀ i, q.val.2 i ∈ B.core)
    (δ : FlagStratumChart (B.multiple 3) q ℝ) :
    ∃ U ∈ 𝓝 (0 : ℝ), InjOn (fun z => (δ.time z, δ.height B 0 z)) U := by
  by_cases hz : deriv δ.time 0 = 0
  · obtain ⟨U, hU, hi⟩ := δ.injOn_triple_height (triple_stationary hs hc δ hz).2
    exact ⟨U, hU, fun _ hu _ hv he => hi hu hv (by have h := congrArg Prod.snd he; exact h)⟩
  · obtain ⟨U, hU, hi⟩ := inj_line (show ContDiffAt ℝ ∞ δ.time 0 from δ.smooth.fst) hz
    exact ⟨U, hU, fun _ hu _ hv he => hi hu hv (by have h := congrArg Prod.fst he; exact h)⟩

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {r : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℕ}

open FlagConfiguration Confluence EventEquations

variable {G : Setup B}

/-! ## Excluding triple confluences at three distinct limiting sources -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet}

open Chart

/-- A critical incidence time in an actual chart at each triple (F l.587–601). -/
def TripleFold (a b d : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, ∃ q : B.multiple 3,
    q.val = (A.time n, ![a.point n, b.point n, d.point n]) ∧
    ∃ δ : FlagStratumChart (B.multiple 3) q ℝ, deriv δ.time 0 = 0

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_change {q r : B.multiple 3} {z : ℝ}
    {δ : FlagStratumChart (B.multiple 3) q ℝ} {ε : FlagStratumChart (B.multiple 3) r ℝ}
    (h : Transition δ z ε) (hs : DifferentiableAt ℝ δ.time z)
    (hz : deriv ε.time 0 = 0) : deriv δ.time z = 0 := by
  have he : ε.time =ᶠ[𝓝 0] δ.time ∘ h.map :=
    h.agrees.mono fun _ e => congrArg Prod.fst e.symm
  have hn : deriv h.map 0 ≠ 0 := fun he =>
    one_ne_zero (h.immersion ((show fderiv ℝ h.map 0 1 = 0 from he).trans (map_zero _).symm))
  rw [← h.center] at hs
  rw [he.deriv_eq, deriv_comp _ hs (h.smooth.differentiableAt (by decide)), h.center] at hz
  exact (mul_eq_zero.mp hz).resolve_right hn

theorem TripleFold.no_distinct (hf : TripleFold a b d)
    (h : Triple a b d) (hs : Separate a b d) : False := by
  let q : B.multiple 3 := ⟨_, h.distinct hs⟩
  have hc := triple_core (a := a) (b := b) (d := d) (q := q) rfl
  obtain ⟨δ⟩ := G.tests.multiples.2.1 q A.interval hc
  have h₁ := triple_isolated (A := A) (q := q) rfl hc δ
  have h₂ := Mixed.differentiable_near (show ContDiffAt ℝ ∞ δ.time 0 from δ.smooth.fst)
  obtain ⟨z, hz, he⟩ := Chart.parametrize δ (triple_tends a b d) h.member
  obtain ⟨n, hn, hu, hd, ht, ⟨_, he⟩, r, hr, ε, hε⟩ :=
    (A.avoids.and ((hz.eventually h₁).and ((hz.eventually h₂).and
      ((hz.eventually (transitions (Y := ℝ) δ)).and (he.and hf))))).exists
  obtain ⟨u⟩ := ht _ r ε Subset.rfl (hr.trans he.symm)
  have eq := hu (time_change u hd hε)
  rw [eq, δ.centered] at he
  exact hn (congrArg Prod.fst he).symm

theorem TripleFold.no_mixed (hf : TripleFold a b d) (h : Triple a b d)
    (he : b.center = a.center) : False := by
  obtain ⟨β, hβ, _⟩ := (h.mixed he).2.2.2.1
  have ht := triple_tends a b d
  rw [he] at ht
  obtain ⟨_, hn, q, hq, δ, hδ⟩ := ((ht.eventually (Mixed.mixed_regular hβ)).and hf).exists
  rw [← hq] at hn
  exact hn q.property δ hδ

end Approach

end

/-! ## Triple folds cannot accumulate even when sources coalesce -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M} {f g : A.Sheet}
local notation "Tr" => (ℝ × (Fin 3 → M))

open Chart

theorem TripleFold.perm (h : TripleFold a b d) (σ : Equiv.Perm (Fin 3))
    (he : ∀ n, ![a.point n, b.point n, d.point n] ∘ σ =
      ![e.point n, f.point n, g.point n]) : TripleFold e f g := by
  unfold TripleFold at *
  filter_upwards [h] with n hn
  obtain ⟨q, hq, δ, hδ⟩ := hn
  refine ⟨reorder B σ q, ?_, permute σ δ, hδ⟩
  change (q.val.1, q.val.2 ∘ σ) = _
  rw [hq, he]

theorem TripleFold.no_limit (hf : TripleFold a b d) (h : Triple a b d) : False := by
  by_cases he : b.center = a.center
  · exact hf.no_mixed h he
  by_cases ha : d.center = a.center
  · have h' : TripleFold a d b := hf.perm (Equiv.swap 1 2) (fun n =>
      funext fun i => by fin_cases i <;> simp [Equiv.swap_apply_def])
    exact h'.no_mixed h.flip ha
  by_cases hb : d.center = b.center
  · have h' : TripleFold b d a := hf.perm ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
      (fun n => funext fun i => by fin_cases i <;> simp [Equiv.swap_apply_def])
    exact h'.no_mixed h.rotate hb
  exact hf.no_distinct h ⟨he, ha, hb⟩

theorem Triple.no_equal (h : Triple a b d) (hs : Separate a b d) (k : Triple e f g)
    (he : e.center = a.center) (hf : f.center = b.center) (hg : g.center = d.center)
    (ht : Tie a e) (hn : Different a e) : False := by
  let q : B.multiple 3 := ⟨_, h.distinct hs⟩
  have hc := triple_core (a := a) (b := b) (d := d) (q := q) rfl
  obtain ⟨δ⟩ := G.tests.multiples.2.1 q A.interval hc
  obtain ⟨U, hU, hi⟩ := triple_unique (A := A) (q := q) rfl hc δ
  obtain ⟨z, hz, hu⟩ := Chart.parametrize δ (triple_tends a b d) h.member
  have hv := triple_tends e f g
  rw [he, hf, hg] at hv
  obtain ⟨w, hw, hv⟩ := Chart.parametrize δ hv k.member
  obtain ⟨n, hu, hv, hz, hw, ht, hn⟩ := (hu.and (hv.and ((hz.eventually_mem hU).and
    ((hw.eventually_mem hU).and (ht.and hn))))).exists
  have eq : z n = w n := by
    apply hi hz hw
    unfold FlagStratumChart.height FlagStratumChart.time
    dsimp only
    rw [hu.2, hv.2]
    exact Prod.ext rfl ht
  have he := hu.2
  rw [eq, hv.2] at he
  exact hn (congrArg (fun u : Tr => u.2 0) he.symm)

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {p : M}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration Confluence EventEquations

variable {G : Setup B}

/-! ## Tied triples at a limiting branch and a transverse sheet -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M} {f g : A.Sheet}

/-- The two sets of sources are disjoint along the approaching events (F l.587–601). -/
def Apart (X Y : Set A.Sheet) : Prop := ∀ x ∈ X, ∀ y ∈ Y, Different x y

theorem Apart.symm {X Y : Set A.Sheet} (h : Apart X Y) : Apart Y X :=
  fun y hy x hx => (h x hx y hy).symm

theorem Triple.no_mixed_pair (h : Triple a b d) (k : Triple e f g)
    (he : b.center = a.center) (hc : g.center = d.center)
    (hn : Different d g) : False := by
  have hm := h.mixed he
  have hr (x : A.Sheet) (hx : Cross g x) : x.center = a.center := by
    have hp := hx.same.limit
    rw [hc] at hp
    rcases h.saturated (fun hs => hs.1 he) (h.ad.same.limit.trans hp) with eq | eq | eq
    · exact eq
    · exact eq.trans he
    · exact (hm.1 (hc ▸ hx.branch (eq.trans hc.symm))).elim
  obtain ⟨β, hβ, _⟩ := hm.2.2.2.1
  obtain ⟨U, hU, hi⟩ := Mixed.same_third hβ
  have hx := triple_tends a b d
  have hy := triple_tends e f g
  rw [he] at hx
  rw [hr e k.ad.symm, hr f k.bd.symm, hc] at hy
  obtain ⟨n, hx, hy, h₁, h₂, hn⟩ := ((hx.eventually_mem hU).and
    ((hy.eventually_mem hU).and (h.member.and (k.member.and hn)))).exists
  exact hn (hi _ hx _ hy h₁ h₂ rfl)

theorem Triple.no_mixed_apart (h : Triple a b d) (k : Triple e f g)
    (he : b.center = a.center)
    (hp : B.projection A.t a.center = B.projection A.t e.center)
    (hn : Apart {a, b, d} {e, f, g}) : False := by
  have hs {x : M} (hx : B.projection A.t a.center = B.projection A.t x) :
      x = a.center ∨ x = d.center := by
    have hu := h.saturated (fun hs => hs.1 he) hx
    rwa [he, Set.insert_idem, mem_insert_iff, mem_singleton_iff] at hu
  have hm := hn d (by simp)
  rcases hs hp with ha | ha
  · rcases hs (hp.trans k.ab.same.limit) with hb | hb
    · rcases hs (hp.trans k.ad.same.limit) with hd | hd
      · exact k.separate (hb.trans ha.symm) (hd.trans ha.symm)
      · exact h.no_mixed_pair k he hd (hm g (by simp))
    · exact h.no_mixed_pair k.flip he hb (hm f (by simp))
  · exact h.no_mixed_pair k.rotate he ha (hm e (by simp))

theorem Triple.of_apart (h : Triple a b d) (k : Triple e f g) (hc : e.center = a.center)
    (hn : Apart {a, b, d} {e, f, g}) : Separate a b d := by
  have hp : B.projection A.t a.center = B.projection A.t e.center := by rw [hc]
  refine ⟨fun he => h.no_mixed_apart k he hp hn, fun he =>
    h.flip.no_mixed_apart k he hp ?_, fun he =>
      h.rotate.no_mixed_apart k he (h.ab.same.limit.symm.trans hp) ?_⟩
  · rwa [pair_comm d b]
  · rwa [pair_comm d a, insert_comm b a]

end Approach

end

/-! ## The limiting pairs of a quadruple are transverse still pairs -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {U : Set M} {f : A.Sheet}

theorem Triple.four_extra (h : Triple a b d) (hs : Separate a b d)
    (hp : p ∈ B.core) (hn : p ∉ ({a.center, b.center, d.center} : Set M))
    (he : B.projection A.t a.center = B.projection A.t p) :
    B.IsTransverseStillPair A.t ![a.center, b.center] ∧
    ∀ y, B.projection A.t a.center = B.projection A.t y →
      y ∈ ({p, a.center, b.center, d.center} : Set M) := by
  have ha := h.active_of_extra hs hp hn he
  have hm : G.active A.t p := (congrArg (G.moving A.t) (congrArg ht he)).mp ha
  constructor
  · by_contra h₀
    let q : B.multiple 2 := ⟨_, pair_mem hs.1.symm h.ab.same.limit⟩
    let z : B.multiple 3 := ⟨_, h.distinct hs⟩
    have hr := (A.controls.triple z (all_active ha)).2.2.2 firstTwo
    have eq : z.val.2 ∘ firstTwo = q.val.2 := funext fun i => by fin_cases i <;> rfl
    rw [eq] at hr
    have hi : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i) := by
      intro i
      fin_cases i
      · exact h.no_critical
      · exact h.swap.no_critical
    have ho : G.OrdinarySite A.t {a.center, b.center} := by
      have hx := G.mark_nonstill (q := q) (all_active ha) hi hr h₀
      rw [pair_range] at hx
      exact ⟨.double, hx⟩
    have hl := G.extra ho (h.ad.same.tie.moving ha) (by simp [hs.2.1, hs.2.2])
      (by rintro _ (rfl | rfl)
          · exact h.ad.same.limit.symm
          · exact h.bd.same.limit.symm)
    rw [insert_comm, Set.pair_comm d.center] at hl
    exact hn (local_member hl h.site ha he)
  · have hl := G.extra (h.fits hs ha).site hm hn (fun y hy => he.symm.trans (h.site.projected y hy))
    intro y hy
    refine full_local hl ((congrArg (G.moving A.t) (congrArg ht hy)).mp ha) ?_
    rintro _ (rfl | hz)
    · exact hy.symm.trans he
    · exact hy.symm.trans (h.site.projected _ hz)

theorem Cross.no_still_tie (h : Cross a b) (k : Cross e f) (he : e.center = a.center)
    (hf : f.center = b.center) (ht : Tie a e) (hn : Different a e) :
    ¬B.IsTransverseStillPair A.t ![a.center, b.center] := by
  intro hs
  obtain ⟨U, hU, hi⟩ := B.exists_stillPair_neighborhood A.t _ hs
  have hx := pair_tends e f
  rw [he, hf] at hx
  obtain ⟨n, h₁, h₂, hb, hf, ht, hn⟩ := (((pair_tends a b).eventually_mem hU).and
    ((hx.eventually_mem hU).and (h.same.and (k.same.and (ht.and hn))))).exists
  have hu := hi h₁ h₂ (by simp [← hb, ← hf]) ht
  exact hn (congrFun hu 0)

end Approach

end

/-! ## Exclusion of accumulating exchanges between triple points -/

section

namespace Approach

variable {A : Approach G} {a b d e : A.Sheet} {f g : A.Sheet}

theorem Triple.no_shared_pair (h : Triple a b d) (hs : Separate a b d)
    (k : Triple e f g) (hu : Separate e f g) (he : e.center = a.center)
    (hf : f.center = b.center) (ht : Tie a e) (hn : Different a e) : False := by
  by_cases hg : g.center = d.center
  · exact h.no_equal hs k he hf hg ht hn
  have hx := k.ad.same.limit
  rw [he] at hx
  refine h.ab.no_still_tie k.ab he hf ht hn (h.four_extra hs g.core ?_ hx).1
  rw [← he, ← hf]
  simp [hu.2.1, hu.2.2, hg]

theorem Triple.no_tie (h : Triple a b d) (k : Triple e f g) (he : e.center = a.center)
    (ht : Tie a e) (hn : Apart {a, b, d} {e, f, g}) : False := by
  have hs := h.of_apart k he hn
  have hu := k.of_apart h he.symm hn.symm
  have hd := hn a (by simp) e (by simp)
  by_cases hf : f.center = b.center
  · exact h.no_shared_pair hs k hu he hf ht hd
  by_cases hf' : f.center = d.center
  · exact h.flip.no_shared_pair hs.flip k hu he hf' ht hd
  have hx := k.ab.same.limit
  have hy := k.ad.same.limit
  rw [he] at hx hy
  have hm : f.center ∉ ({a.center, b.center, d.center} : Set M) := by
    rw [← he]
    simp [hu.1, hf, hf']
  rcases (h.four_extra hs f.core hm hx).2 _ hy with hg | hg | hg | hg
  · exact hu.2.2 hg
  · exact hu.2.1 (hg.trans he.symm)
  · exact h.no_shared_pair hs k.flip hu.flip he hg ht hd
  · exact h.flip.no_shared_pair hs.flip k.flip hu.flip he hg ht hd

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily BranchJet

variable {B : FlagFamily M} {l : ℕ}

open FlagConfiguration Confluence EventEquations

variable {G : Setup B}

/-! ## Supports of the four ordinary sites in a distant exchange -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet}

/-- An approaching ordinary site, pointed at one of its participating
sheets. At a branch we retain the signed chart condition (F l.587–601). -/
inductive Pattern : A.Sheet → Set A.Sheet → Prop where
  | critical {x : A.Sheet} : Critical x → Pattern x {x}
  | branch {x : A.Sheet} :
      Branch x → CriticalPair x x (closure (B.multiple 2)) → Pattern x {x}
  | double {x y : A.Sheet} : Double x y → Pattern x {x, y}
  | triple {x y z : A.Sheet} : Triple x y z → Pattern x {x, y, z}

variable {I₁ : Set A.Sheet}

theorem Pattern.site (h : Pattern a I₁) : LevelSite a (Sheet.center '' I₁) := by
  cases h with
  | critical hx => simpa only [image_singleton] using hx.site
  | branch hx _ => simpa only [image_singleton] using hx.site
  | double hx => simpa only [image_insert_eq, image_singleton] using hx.site
  | triple hx => simpa only [image_insert_eq, image_singleton] using hx.site

theorem Pattern.member (h : Pattern a I₁) : a ∈ I₁ := by
  cases h <;> simp

theorem Pattern.pointed (h : Pattern a I₁) (hx : b ∈ I₁) : Pattern b I₁ ∧ Tie a b := by
  have hr : Tie a a := Eventually.of_forall fun _ => rfl
  cases h with
  | critical ha =>
    obtain rfl : b = a := hx
    exact ⟨.critical ha, hr⟩
  | branch ha hp =>
    obtain rfl : b = a := hx
    exact ⟨.branch ha hp, hr⟩
  | double ha =>
    rcases hx with rfl | rfl
    · exact ⟨.double ha, hr⟩
    · exact ⟨by rw [pair_comm]; exact .double ha.swap, ha.cross.same.tie⟩
  | triple ha =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨.triple ha, hr⟩
    · exact ⟨by rw [insert_comm]; exact .triple ha.swap, ha.ab.same.tie⟩
    · exact ⟨by rw [pair_comm _ _, insert_comm]; exact .triple ha.flip.swap, ha.ad.same.tie⟩

end Approach

end

/-! ## Two disjoint ordinary events cannot approach a common height repeatedly -/

section

namespace Approach

variable {A : Approach G} {a b : A.Sheet} {I₁ I₂ : Set A.Sheet}

theorem Pattern.no_common (ha : Pattern a I₁) (hb : Pattern b I₂)
    (he : b.center = a.center) (ht : Tie a b) (hn : Apart I₁ I₂) : False := by
  have h₁ := hn a ha.member
  have h₂ := hn.symm b hb.member
  have hd := h₁ b hb.member
  cases ha with
  | critical h =>
    cases hb with
    | critical k =>
      obtain ⟨n, hx, hy⟩ := ((critical_tie h k he ht).and hd).exists
      exact hy hx
    | branch k _ => exact h.no_branch_tie k he hd ht
    | double k => exact h.no_double_tie k he hd ht
    | triple k => exact k.no_critical (he.symm ▸ h.limit)
  | branch h hp =>
    cases hb with
    | critical k => exact k.no_branch_tie h he.symm hd.symm ht.symm
    | branch k hq =>
      exact no_signed_tie hp hq Subset.rfl Subset.rfl h.limit rfl he he ht hd hd
    | double k => exact h.no_double_tie hp k he ht hd (h₁ _ (by simp))
    | triple k => exact h.no_triple_tie hp k he ht
  | double h =>
    cases hb with
    | critical k => exact k.no_double_tie h he.symm hd.symm ht.symm
    | branch k hq => exact k.no_double_tie hq h he.symm ht.symm hd.symm (h₂ _ (by simp))
    | double k => exact h.no_tie k he ht hd (h₁ _ (by simp))
    | triple k => exact h.no_triple_tie k he ht hd
  | triple h =>
    cases hb with
    | critical k => exact h.no_critical (he ▸ k.limit)
    | branch k hq => exact k.no_triple_tie hq h he.symm ht.symm
    | double k => exact k.no_triple_tie h he.symm ht.symm hd.symm
    | triple k => exact h.no_tie k he ht hn

theorem Pattern.no_exchange (ha : Pattern a I₁) (hb : Pattern b I₂)
    (ht : Tie a b) (hn : Apart I₁ I₂) : False := by
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩ := not_disjoint_iff.mp (ha.site.meets hb.site ht)
  obtain ⟨hf, hu⟩ := ha.pointed hx
  obtain ⟨hg, hv⟩ := hb.pointed hy
  exact hf.no_common hg he (hu.symm.trans (ht.trans hv)) hn

end Approach

end

end ExoticS4.Movie.EventLimits
