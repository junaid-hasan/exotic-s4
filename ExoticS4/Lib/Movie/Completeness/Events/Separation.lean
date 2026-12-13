module

public import ExoticS4.Lib.Movie.Completeness.Events.Support

/-! # Uniqueness of an exceptional event at its parameter (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ} {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Incidence counts for simultaneous events -/

section

/-- A local event or a level exchange of two ordinary sites (F l.587–601). -/
abbrev Event := LocalKind ⊕ (Kind × Kind)

namespace Event

/-- A single excess-one system for the entire support, including
the equality of heights in an exchange (F l.587–601). -/
def test : Event → Test
  | .inl e => e.test
  | .inr (i, j) => i.test.tie j.test

theorem count (e : Event) : e.test.Count 1 := by
  rcases e with i | ⟨i, j⟩
  · exact i.count
  · exact i.count.tie j.count

theorem size_le (e : Event) : e.test.size ≤ 6 := by
  rcases e with i | ⟨i, j⟩
  · exact i.size_le.trans (by decide)
  · change (i.test.tie j.test).size ≤ 6
    rw [show (i.test.tie j.test).size = i.test.size + j.test.size from Test.size_pair _ _ _ _]
    exact add_le_add i.size_le j.size_le

end Event

namespace Setup

variable (G : Setup B) {D : Test}
local notation "Nil" => (Fin 0 → ℝ)

/-- Incidences which have two more independent conditions than
spatial variables. Their solutions are excluded in a one-parameter family
(F l.587–601). -/
structure Separated (G : Setup B) : Prop where
  sheet : ∀ i : LocalKind, G.Regular i.test.more
  height : ∀ i : Event, ∀ j : Kind, G.Regular (i.test.tie j.test)
  time : ∀ i j : Event, G.Regular (i.test.append j.test)

variable {U U' : Set M} {h : ℝ}

/-- A solution to a full set of event equations (F l.587–601). -/
def Hit (s : ℝ) (U : Set M) : Prop := ∃ i : Event, G.Marked i.test s U

theorem simultaneous (hr : G.Separated) (ha : G.Hit s U) (hb : G.Hit s U') :
    ¬Disjoint U U' := by
  rintro hd
  obtain ⟨i, a, rfl⟩ := ha
  obtain ⟨j, b, rfl⟩ := hb
  let v : G.At (i.test.append j.test) s :=
    a.combine b (0 : ℝ →L[ℝ] Nil) (fun _ => ⟨0, Subsingleton.elim _ _⟩) hd rfl
  exact (by decide : ¬ (1 + 1 ≤ 1)) (v.bound (hr.time i j) (i.count.append j.count))

theorem common_level (ha : G.Marked D s U) {L : Test} (hb : G.Marked L s U')
    (he : ∀ p ∈ U, B.height s p = h) (he' : ∀ p ∈ U', B.height s p = h)
    (hd : Disjoint U U') : G.Marked (D.tie L) s (U ∪ U') := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  have hv : a.value - b.value = 0 :=
    sub_eq_zero.mpr ((he _ (mem_range_self D.base)).trans (he' _ (mem_range_self L.base)).symm)
  exact ⟨a.combine b (ContinuousLinearMap.id ℝ ℝ) surjective_id hd hv, Set.Sum.elim_range _ _⟩

theorem meets_at_height (hr : G.Separated) (ha : G.Hit s U) (hb : G.OrdinarySite s U')
    (he : ∀ p ∈ U, B.height s p = h) (he' : ∀ p ∈ U', B.height s p = h) :
    ¬Disjoint U U' := by
  intro hd
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨a, _⟩ := G.common_level hi hj he he' hd
  exact (by decide : ¬ (1 + 0 + 1 ≤ 1)) (a.bound (hr.height i j) (i.count.tie j.count))

end Setup

end

/-! ## Projection fibres in the support of an exceptional event -/

section

namespace Setup

variable (G : Setup B) {U U' : Set M} {h : ℝ}

/-- All participating sheets have a single projection (F l.587–601). -/
def Together (B : FlagFamily M) (s : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, B.projection s p = B.projection s q

/-- For every projected point in the support, the entire active fibre participates
in the event (F l.587–601). -/
def Full (s : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, ∀ q, G.active s q → B.projection s p = B.projection s q → q ∈ U

/-- Either a local event or a distant exchange. In the second case, every
sheet belongs to an ordinary event on its own fibre (F l.587–601). -/
structure Support (s h : ℝ) (U : Set M) : Prop where
  hit : G.Hit s U
  level : ∀ p ∈ U, B.height s p = h
  full : G.Full s U
  pieces : Together B s U ∨ ∀ p ∈ U, ∃ V' ⊆ U, p ∈ V' ∧ Together B s V' ∧ G.OrdinarySite s V'

theorem local_support (hr : G.Separated) (ha : G.Local s U)
    (he : ∀ p ∈ U, B.height s p = h) (hp : Together B s U) : G.Support s h U := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨⟨.inl i, hi⟩, he, ?_, .inl hp⟩
  intro p h₁ q hq h₂
  exact G.full_support hi i.count (hr.sheet i) hq
    (fun r h₃ => h₂.symm.trans (hp p h₁ r h₃))

theorem full_piece (hr : G.Separated) (ha : G.OrdinarySite s U)
    (hb : G.OrdinarySite s U') (he : ∀ p ∈ U, B.height s p = h)
    (he' : ∀ p ∈ U', B.height s p = h)
    (hp : Together B s U) (hd : ∀ p ∈ U, ∀ q ∈ U', B.projection s p ≠ B.projection s q) :
    G.Full s U := by
  intro p h₁ q hq h₂
  by_contra hn
  have hv (r) (h₃ : r ∈ U) := h₂.symm.trans (hp p h₁ r h₃)
  obtain ⟨i, hi⟩ := G.extra ha hq hn hv
  have hh : G.Hit s (insert q U) := ⟨.inl i, hi⟩
  have ht : ∀ r ∈ insert q U, B.height s r = h := by
    rintro r (rfl | hm)
    · exact (congrArg ht h₂.symm).trans (he p h₁)
    · exact he r hm
  apply G.meets_at_height hr hh hb ht he'
  apply disjoint_left.mpr
  rintro r (rfl | hm) hr'
  · exact hd p h₁ r hr' h₂
  · exact hd r hm r hr' rfl

theorem exchange_support (hr : G.Separated) (ha : G.OrdinarySite s U)
    (hb : G.OrdinarySite s U') (he : ∀ p ∈ U ∪ U', B.height s p = h)
    (hp : Together B s U) (hp' : Together B s U')
    (hd : ∀ p ∈ U, ∀ q ∈ U', B.projection s p ≠ B.projection s q) :
    G.Support s h (U ∪ U') := by
  have h₁ : ∀ p ∈ U, B.height s p = h := fun p h => he p (.inl h)
  have h₂ : ∀ p ∈ U', B.height s p = h := fun p h => he p (.inr h)
  refine ⟨?_, he, ?_, .inr ?_⟩
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hj' : Disjoint U U' := disjoint_left.mpr fun p h k => hd p h p k rfl
    exact ⟨.inr (i, j), G.common_level hi hj h₁ h₂ hj'⟩
  · rintro p (h | h) q hq h'
    · exact .inl (G.full_piece hr ha hb h₁ h₂ hp hd p h q hq h')
    · exact .inr (G.full_piece hr hb ha h₂ h₁ hp'
        (fun p k q l => (hd q l p k).symm) p h q hq h')
  · rintro p (h | h)
    · exact ⟨U, subset_union_left, h, hp, ha⟩
    · exact ⟨U', subset_union_right, h, hp', hb⟩

end Setup

end

/-! ## Uniqueness of exceptional supports at a given parameter -/

section

namespace Setup

variable (G : Setup B) {U U' : Set M} {h h' : ℝ} {a : FlagConfiguration B}

theorem support_subset (hr : G.Separated) (ha : G.Support s h U) (hb : G.Support s h' U') :
    U ⊆ U' := by
  obtain ⟨q, hq, hq'⟩ := Set.not_disjoint_iff.mp (G.simultaneous hr ha.hit hb.hit)
  have eq : h' = h := (hb.level _ hq').symm.trans (ha.level _ hq)
  subst h'
  intro p hp
  have hm : G.active s p := by
    obtain ⟨i, v, hv⟩ := ha.hit
    obtain ⟨j, rfl⟩ := hv.symm.subset hp
    exact v.moving j
  rcases ha.pieces with h₁ | h₂
  · exact hb.full q hq' p hm (h₁ q hq p hp)
  · obtain ⟨A, hA, hp', hT, hO⟩ := h₂ p hp
    obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp
      (G.meets_at_height hr hb.hit hO hb.level (fun z k => ha.level z (hA k)))
    exact hb.full z hz p hm (hT z hz' p hp')

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem same_height {d : FlagConfiguration B} (hd : d.parameter = a.parameter)
    (h : (d.sources : Set M) ⊆ a.sources) : d.height = a.height := by
  obtain ⟨p, hp⟩ := d.support_nonempty
  rw [← d.height_eq p hp, hd, a.height_eq _ (h hp)]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem apart (h : a.IsExceptional .distantExchange) :
    ¬Together B a.parameter a.sources := by
  obtain ⟨f, g, _, _, hx, hd, _⟩ := h
  obtain ⟨p, hp⟩ := (f a.parameter).support_nonempty
  obtain ⟨q, hq⟩ := (g a.parameter).support_nonempty
  intro ht
  exact hd p hp q hq (ht p (hx.symm.subset (.inl hp)) q (hx.symm.subset (.inr hq)))

theorem distant_support (hr : G.Separated) (hs : a.parameter ∈ Ioo (0 : ℝ) 1)
    (h : a.IsExceptional .distantExchange) : G.Support a.parameter a.height a.sources := by
  obtain ⟨f, g, he, hD, hx, hd, _⟩ := h
  obtain ⟨hf, hg, ho, ho'⟩ := he.self_of_nhds
  have e₁ := same_height (a := a) hf (subset_union_left.trans hx.symm.subset)
  have e₂ := same_height (a := a) hg (subset_union_right.trans hx.symm.subset)
  have hm : G.moving a.parameter a.height := by
    by_contra hn
    have hv := G.frozen _ (Ioo_subset_Icc_self hs) _ hn
    rw [← e₁] at hv
    have ht := Fixed.distinct hv hf hg ho ho' (e₁.trans e₂.symm)
    rw [ht] at hD
    obtain ⟨p, hp⟩ := (g a.parameter).support_nonempty
    exact disjoint_left.mp hD hp hp
  rw [hx]
  exact G.exchange_support hr (G.mark_ordinary hf (e₁.symm ▸ hm) ho)
    (G.mark_ordinary hg (e₂.symm ▸ hm) ho') (fun p hp => a.height_eq p (hx.symm.subset hp))
    (fun _ hp _ hq => projected hf ho hp hq) (fun _ hp _ hq => projected hg ho' hp hq) hd

theorem support_at (hr : G.Separated) (hp : ProtectedBranches B G.moving)
    (x : ExceptionalPoint B) (ht : x.parameter = s) : G.Support s x.height x.sources := by
  subst s
  by_cases hd : x.kind = .distantExchange
  · exact G.distant_support hr x.active (hd ▸ x.incidence)
  · obtain ⟨_, hl, ht⟩ := G.placed hp x.active x.incidence hd
    exact G.local_support hr hl x.height_eq ht

theorem sources_eq (hr : G.Separated) (hp : ProtectedBranches B G.moving)
    (x y : ExceptionalPoint B) (ht : x.parameter = y.parameter) : x.sources = y.sources := by
  have hx := G.support_at hr hp x ht
  have hy := G.support_at hr hp y rfl
  exact Finset.coe_injective (Subset.antisymm (G.support_subset hr hx hy)
    (G.support_subset hr hy hx))

end Setup

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CerfTest FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m : ℕ}

open FlagConfiguration

/-! ## Forgetting and reordering sheets in the actual incidence charts -/

section

namespace Setup

variable (G : Setup B) {q : B.multiple k} {z : B.multiple m} [FiniteDimensional ℝ X]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_factor (d : FlagStratumChart (B.multiple k) q X)
    (e : FlagStratumChart (B.multiple m) z Y)
    (ht : q.val.1 = z.val.1) (hx : range q.val.2 ⊆ range z.val.2) :
    ∃ f : Y → X, f 0 = 0 ∧ ContDiffAt ℝ ∞ f 0 ∧ e.time =ᶠ[𝓝 0] d.time ∘ f := by
  choose σ hσ using fun i => hx (mem_range_self i)
  have inj : Injective σ := fun i j h =>
    q.property.1 ((hσ i).symm.trans ((congrArg z.val.2 h).trans (hσ j)))
  let forget (u : B.multiple m) : B.multiple k :=
    ⟨(u.val.1, u.val.2 ∘ σ), u.property.1.comp inj, fun i j => u.property.2 (σ i) (σ j)⟩
  have hc : Continuous forget := by unfold forget; fun_prop
  let g := forget ∘ e.chart
  have g₀ : g 0 = d.chart 0 := by
    rw [show g 0 = forget (e.chart 0) from rfl, e.centered, d.centered]
    exact Subtype.ext (Prod.ext ht.symm (funext hσ))
  have cg : ContinuousAt g 0 := hc.continuousAt.comp (e.chart.continuousAt e.zero_mem)
  let f := d.chart.symm ∘ g
  have h₀ : f 0 = 0 :=
    (congrArg d.chart.symm g₀).trans (d.chart.left_inv d.zero_mem)
  have hy : g 0 ∈ d.chart.target := g₀.symm ▸ d.chart.map_source d.zero_mem
  have hfg : ∀ᶠ u in 𝓝 0, d.chart (f u) = g u :=
    cg.tendsto.eventually (d.chart.eventually_right_inverse hy)
  have hft : Tendsto f (𝓝 0) (𝓝 0) := by
    have ct : ContinuousAt f 0 := (d.chart.symm.continuousAt hy).comp cg
    simpa only [h₀] using ct.tendsto
  refine ⟨f, h₀, ?_, hfg.mono fun _ h => congrArg (fun w => w.val.1) h.symm⟩
  let F (w : B.multiple k) := (w.val.1, fun i => c (q.val.2 i) (w.val.2 i))
  have hs : ContDiffAt ℝ ∞ (F ∘ g) 0 := by
    refine e.smooth.fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
    change ContDiffAt ℝ ∞ (fun y => c (q.val.2 i) ((e.chart y).val.2 (σ i))) 0
    rw [← hσ]
    exact contDiffAt_pi.mp e.smooth.snd (σ i)
  obtain ⟨ρ, hρ, ret⟩ := exists_smooth_local_leftInverse d.smooth d.immersion
  have eq : f =ᶠ[𝓝 0] ρ ∘ (F ∘ g) := by
    filter_upwards [hft.eventually ret, hfg] with u hu he
    exact hu.symm.trans (congrArg (ρ ∘ F) he)
  have hρ' : ContDiffAt ℝ ∞ ρ ((F ∘ g) 0) := by rw [comp_apply, g₀]; exact hρ
  exact (hρ'.comp _ hs).congr_of_eventuallyEq eq

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_critical (d : FlagStratumChart (B.multiple k) q X)
    (e : FlagStratumChart (B.multiple m) z Y)
    (ht : q.val.1 = z.val.1) (hx : range q.val.2 ⊆ range z.val.2)
    (hd : fderiv ℝ d.time 0 = 0) : fderiv ℝ e.time 0 = 0 := by
  obtain ⟨f, h₀, hf, he⟩ := time_factor d e ht hx
  have h : ContDiffAt ℝ ∞ d.time (f 0) := by rw [h₀]; exact d.smooth.fst
  rw [he.fderiv_eq, fderiv_comp _ (h.differentiableAt (by simp))
    (hf.differentiableAt (by simp)), h₀, hd, zero_comp]

end Setup

end

/-! ## Chart invariance of the elliptic and hyperbolic alternatives -/

section

namespace Setup

variable (G : Setup B) {a : FlagConfiguration B}

theorem excludes_indefinite {f g : V → ℝ} {x y : V}
    (hf : FlagDefinite f x) (hg : FlagIndefinite g y)
    (he : ∀ v, ∃ w, flagHessian g y v = flagHessian f x w) : False := by
  obtain ⟨⟨u, hu⟩, v, hv⟩ := hg
  rcases hf with hp | hn
  · obtain ⟨w, hw⟩ := he u
    rw [hw] at hu
    by_cases hz : w = 0
    · simp [hz, flagHessian, iteratedFDeriv_two_apply] at hu
    exact (hp w hz).not_ge hu.le
  · obtain ⟨w, hw⟩ := he v
    rw [hw] at hv
    by_cases hz : w = 0
    · simp [hz, flagHessian, iteratedFDeriv_two_apply] at hv
    exact (hn w hz).not_ge hv.le

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem double_sign (h : a.IsExceptional .doubleConfluenceElliptic)
    (h' : a.IsExceptional .doubleConfluenceHyperbolic) : False := by
  obtain ⟨q, ht, hx, _, _, d, hd, _, hp, _⟩ := h
  obtain ⟨r, ht', hx', _, _, e, _, _, hn, _⟩ := h'
  obtain ⟨f, h₀, hf, he⟩ := time_factor d e (ht.trans ht'.symm) (hx.1.symm.trans hx'.1).subset
  apply excludes_indefinite hp hn
  intro v
  have hs : ContDiffAt ℝ ∞ d.time (f 0) := by rw [h₀]; exact d.smooth.fst
  refine ⟨fderiv ℝ f 0 v, ?_⟩
  have hv := (acc_congr he v 0).trans (acc_comp hf hs v 0)
  rw [h₀] at hv
  simpa [acc, hd, flagHessian, iteratedFDeriv_two_apply] using hv

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_cusp {cond : (V → ℝ) → Prop} (h : a.doubleConfluence cond)
    (hc : a.IsExceptional .doubleHeightCusp) : False := by
  obtain ⟨q, ht, hx, _, _, d, hd, _⟩ := h
  obtain ⟨r, ht', hx', _, e, _⟩ := hc
  have hz := time_critical d e.chart (ht.trans ht'.symm) (hx.1.symm.trans hx'.1).subset hd
  have he : e.chart.time =ᶠ[𝓝 0] fun z => r.val.1 + z.1 := e.time_eq
  rw [he.fderiv_eq, (hasFDerivAt_fst.const_add _).fderiv] at hz
  exact one_ne_zero (DFunLike.congr_fun hz east)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_triple_fold (h : a.IsExceptional .tripleAtDoubleExtremum)
    (h' : a.IsExceptional .tripleConfluence) : False := by
  obtain ⟨r, ht', hx', hr⟩ := h
  obtain ⟨q, ht, hx, _, _, d, hd, _⟩ := h'
  obtain ⟨_, _, _, _, e, _, _, _, hp, _⟩ := hr
  have hz : fderiv ℝ d.time 0 = 0 := by rw [← toSpanSingleton_deriv, hd]; simp
  have he := time_critical d e (ht.trans ht'.symm) (hx.1.symm.trans hx'.1).subset hz
  have hv : e.time =ᶠ[𝓝 0] fun u => r.val.1 + u := hp.mono fun _ h => h.1
  have hd₁ : deriv e.time 0 = 1 :=
    hv.deriv_eq.trans (((hasDerivAt_id' (0 : ℝ)).const_add _).deriv)
  exact one_ne_zero (hd₁.symm.trans (by rw [deriv, he]; rfl))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem branch_sign {α β : FlagBranchChart B s p} (h : α.reduced.IsBranchFold)
    (hp : 0 < deriv (fun u => fderiv ℝ α.reduced.time (u, 0) east) 0 *
      fderiv ℝ α.reduced.time 0 north)
    (hn : deriv (fun u => fderiv ℝ β.reduced.time (u, 0) east) 0 *
      fderiv ℝ β.reduced.time 0 north < 0) : False := by
  obtain ⟨d⟩ := change β α
  obtain ⟨a, u, ha, hu, e, n⟩ := d.diagonal
  have he := d.east_second β.reduced.smooth_time α.reduced.smooth_time d.time_relates e h.1
  have hi := d.north_derivative β.reduced.smooth_time α.reduced.smooth_time d.time_relates n
  rw [east_acc β.reduced.smooth_time, he, ← east_acc α.reduced.smooth_time,
    hi, h.1, mul_zero, zero_add, mul_mul_mul_comm] at hn
  exact hn.not_ge (mul_pos (mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hu)) hp).le

end Setup

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Recovering the local move from its support and germs -/

section

namespace Setup

variable (G : Setup B) {a : FlagConfiguration B}

open Classical in
/-- The single-source alternatives, determined by criticality, branching
and the signs of the Hessian and boundary fold (F l.587–601). -/
def singleKind (B : FlagFamily M) (s : ℝ) (p : M) : ExceptionalKind :=
  if B.IsHeightCritical s p then
    if B.IsBranch s p then
      if FlagDefinite (B.heightInChart p s) (c p p) then .branchAtHeightExtremum
      else .branchAtHeightSaddle
    else .heightBirthDeath
  else if ∃ β : FlagBranchChart B s p, β.reduced.IsHorizontal then .horizontalBranch
  else if ∃ α : FlagBranchChart B s p, α.reduced.IsBranchFold ∧
      0 < deriv (fun u => fderiv ℝ α.reduced.time (u, 0) east) 0 *
        fderiv ℝ α.reduced.time 0 north then .branchConfluenceElliptic
  else .branchConfluenceHyperbolic

open Classical in
/-- A branch takes priority on two sheets. Among the unbranched
possibilities, a source Morse point distinguishes the sheet passages
from the singularities of the double surface (F l.587–601). -/
def pairKind (a : FlagConfiguration B) : ExceptionalKind :=
  if ∃ p ∈ a.sources, B.IsBranch a.parameter p then .branchThroughSheet
  else if ∃ p ∈ a.sources, B.IsHeightCritical a.parameter p then
    if ∃ p ∈ a.sources, B.IsHeightCritical a.parameter p ∧
        FlagDefinite (B.heightInChart p a.parameter) (c p p) then .sheetAtHeightExtremum
    else .sheetAtHeightSaddle
  else if a.IsExceptional .doubleHeightCusp then .doubleHeightCusp
  else if a.IsExceptional .doubleConfluenceElliptic then .doubleConfluenceElliptic
  else .doubleConfluenceHyperbolic

open Classical in
/-- Within one fibre the number of marked sources selects the
applicable list of singularities (F l.587–601). -/
def localKind (a : FlagConfiguration B) : ExceptionalKind :=
  match (a.sources : Set M).ncard with
  | 1 => singleKind B a.parameter a.support_nonempty.choose
  | 2 => pairKind a
  | 3 => if a.IsExceptional .tripleConfluence then .tripleConfluence
      else .tripleAtDoubleExtremum
  | _ => .quadruple

omit [IsManifold 𝓘(ℝ, V) ∞ M]

theorem kind_single (he : (a.sources : Set M) = {p}) :
    localKind a = singleKind B a.parameter p := by
  have hp : a.support_nonempty.choose = p := he.subset a.support_nonempty.choose_spec
  rw [localKind, he, ncard_singleton, hp]
  rfl

theorem kind_pair {y : M} (he : (a.sources : Set M) = {p, y}) (hn : p ≠ y) :
    localKind a = pairKind a := by
  rw [localKind, he, ncard_pair hn]
  rfl

theorem cardinality {x : Fin k → M} (h : a.lists x) :
    (a.sources : Set M).ncard = k := by
  rw [h.1, ncard_range_of_injective h.2, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem not_horizontal {α : FlagBranchChart B s p} (h : α.reduced.IsBranchFold) :
    ¬∃ β : FlagBranchChart B s p, β.reduced.IsHorizontal := by
  rintro ⟨β, hβ⟩
  obtain ⟨e⟩ := change α β
  exact (e.horizontal hβ).1 h.1

open Classical in
theorem kind_double {x : Fin 2 → M} (hx : a.lists x)
    (hi : ∀ i, ¬B.IsBranch a.parameter (x i) ∧ ¬B.IsHeightCritical a.parameter (x i)) :
    localKind a =
      if a.IsExceptional .doubleHeightCusp then .doubleHeightCusp
      else if a.IsExceptional .doubleConfluenceElliptic then .doubleConfluenceElliptic
      else .doubleConfluenceHyperbolic := by
  have h₀ (p) (hp : p ∈ a.sources) :
      ¬B.IsBranch a.parameter p ∧ ¬B.IsHeightCritical a.parameter p := by
    obtain ⟨i, rfl⟩ := hx.1.subset hp
    exact hi i
  have hb : ¬∃ p ∈ a.sources, B.IsBranch a.parameter p := by
    rintro ⟨p, hp, h⟩
    exact (h₀ p hp).1 h
  have hc : ¬∃ p ∈ a.sources, B.IsHeightCritical a.parameter p := by
    rintro ⟨p, hp, h⟩
    exact (h₀ p hp).2 h
  rw [localKind, cardinality hx]
  change pairKind a = _
  rw [pairKind, ite_eq_right hb, ite_eq_right hc]

end Setup

end

/-! ## Uniqueness of the exceptional kind in a projection fibre -/

section

namespace Setup

variable (G : Setup B) {a : FlagConfiguration B}

omit [IsManifold 𝓘(ℝ, V) ∞ M]

open Classical in
theorem kind_sheet {y : M} (hx : (a.sources : Set M) = {p, y}) (hn : p ≠ y)
    (hb : ¬B.IsBranch a.parameter p) (hy : ¬B.IsBranch a.parameter y)
    (hc : B.IsHeightCritical a.parameter p) (hz : ¬B.IsHeightCritical a.parameter y) :
    localKind a = if FlagDefinite (B.heightInChart p a.parameter) (c p p) then
      .sheetAtHeightExtremum else .sheetAtHeightSaddle := by
  have he (q) : q ∈ a.sources ↔ q = p ∨ q = y := by
    change q ∈ (a.sources : Set M) ↔ _
    rw [hx, mem_insert_iff, mem_singleton_iff]
  rw [kind_pair hx hn, pairKind]
  simp only [he]
  simp [or_and_right, exists_or, hb, hy, hc, hz]

theorem decode {i : ExceptionalKind} (h : a.IsExceptional i) (hi : i ≠ .distantExchange) :
    localKind a = i := by
  classical
  cases i with
  | branchConfluenceElliptic =>
    obtain ⟨p, hx, _, hc, _, α, hf, hp⟩ := h
    rw [kind_single hx, singleKind, ite_eq_right hc, ite_eq_right (not_horizontal hf),
      ite_eq_left ⟨α, hf, hp⟩]
  | branchConfluenceHyperbolic =>
    obtain ⟨p, hx, _, hc, _, β, hf, hn⟩ := h
    rw [kind_single hx, singleKind, ite_eq_right hc, ite_eq_right (not_horizontal hf)]
    apply ite_eq_right
    rintro ⟨α, hα, hp⟩
    exact branch_sign hα hp hn
  | horizontalBranch =>
    obtain ⟨⟨p, hx, _, hc, he⟩, _⟩ := h
    rw [kind_single hx, singleKind, ite_eq_right hc, ite_eq_left he]
  | heightBirthDeath =>
    obtain ⟨p, hx, hc, hb⟩ := h
    rw [kind_single hx, singleKind, ite_eq_left hc.1, ite_eq_right hb]
  | branchAtHeightExtremum =>
    obtain ⟨p, hc, hf, h⟩ := h
    rw [ite_eq_left rfl] at h
    rw [kind_single h.1, singleKind, ite_eq_left hc, ite_eq_left h.2.1, ite_eq_left hf]
  | branchAtHeightSaddle =>
    obtain ⟨p, hc, hf, h⟩ := h
    rw [ite_eq_left rfl] at h
    rw [kind_single h.1, singleKind, ite_eq_left hc, ite_eq_left h.2.1]
    exact ite_eq_right fun hd => excludes_indefinite hd hf fun v => ⟨v, rfl⟩
  | sheetAtHeightExtremum =>
    obtain ⟨p, hc, hf, h⟩ := h
    rw [ite_eq_right (by decide : ¬false = true)] at h
    obtain ⟨y, hx, hn, _, hb, hy, hz, _⟩ := h
    rw [kind_sheet hx hn hb hy hc hz, ite_eq_left hf]
  | sheetAtHeightSaddle =>
    obtain ⟨p, hc, hf, h⟩ := h
    rw [ite_eq_right (by decide : ¬false = true)] at h
    obtain ⟨y, hx, hn, _, hb, hy, hz, _⟩ := h
    rw [kind_sheet hx hn hb hy hc hz]
    exact ite_eq_right fun hd => excludes_indefinite hd hf fun v => ⟨v, rfl⟩
  | branchThroughSheet =>
    obtain ⟨p, y, hx, hn, _, hb, _⟩ := h
    rw [kind_pair hx hn, pairKind]
    exact ite_eq_left ⟨p, hx.symm.subset (mem_insert _ _), hb⟩
  | doubleHeightCusp =>
    obtain ⟨q, _, hx, hp, _⟩ := id h
    rw [kind_double hx hp, ite_eq_left h]
  | doubleConfluenceElliptic =>
    have hn := no_cusp (a := a) (cond := fun t => FlagDefinite t 0) h
    obtain ⟨q, _, hx, _, hp, _⟩ := id h
    rw [kind_double hx hp, ite_eq_right hn, ite_eq_left h]
  | doubleConfluenceHyperbolic =>
    have hn := no_cusp (a := a) (cond := fun t => FlagIndefinite t 0) h
    obtain ⟨q, _, hx, _, hp, _⟩ := id h
    rw [kind_double hx hp, ite_eq_right hn, ite_eq_right (fun hv => double_sign hv h)]
  | tripleConfluence =>
    obtain ⟨q, _, hx, _⟩ := id h
    rw [localKind, cardinality hx]
    exact ite_eq_left h
  | tripleAtDoubleExtremum =>
    obtain ⟨q, _, hx, _⟩ := id h
    rw [localKind, cardinality hx]
    exact ite_eq_right (no_triple_fold h)
  | quadruple =>
    obtain ⟨q, _, hx, _⟩ := h
    rw [localKind, cardinality hx]
    rfl
  | distantExchange => exact (hi rfl).elim

end Setup

end

/-! ## At most one exceptional point at each outer time -/

section

namespace Setup

variable (G : Setup B)

theorem same_kind (hp : ProtectedBranches B G.moving)
    {a : FlagConfiguration B} (hs : a.parameter ∈ Ioo (0 : ℝ) 1)
    {i j : ExceptionalKind} (hi : a.IsExceptional i) (hj : a.IsExceptional j) : i = j := by
  by_cases h : i = .distantExchange
  · subst i
    by_contra hn
    exact apart hi (G.placed hp hs hj (Ne.symm hn)).2.2
  by_cases h' : j = .distantExchange
  · subst j
    exact (apart hj (G.placed hp hs hi h).2.2).elim
  exact (decode hi h).symm.trans (decode hj h')

theorem parameter_injective (hr : G.Separated) (hp : ProtectedBranches B G.moving) :
    Injective (fun x : ExceptionalPoint B => x.parameter) := by
  intro x y ht
  change x.parameter = y.parameter at ht
  have hx := G.sources_eq hr hp x y ht
  have hh := same_height (a := y.toFlagConfiguration) (d := x.toFlagConfiguration)
    ht (show (x.sources : Set M) ⊆ y.sources by rw [hx])
  have he : x.toFlagConfiguration = y.toFlagConfiguration := by
    cases x with
    | mk a =>
      cases y with
      | mk d =>
        cases a
        cases d
        simp only at ht hx hh ⊢
        congr
  cases x with
  | mk a hs i hi =>
    cases y with
    | mk d _ j hj =>
      change a = d at he
      subst d
      cases G.same_kind hp hs hi hj
      rfl

/-- Regularity of the event systems on disjoint sheets and avoidance of
the simultaneous exceptional incidences (F l.587–601). -/
structure Transverse (G : Setup B) : Prop where
  regular : ∀ i : Event, G.Regular i.test
  separated : G.Separated

theorem transverse_generic (hr : G.Transverse) (hp : ProtectedBranches B G.moving)
    (hf : (univ : Set (ExceptionalPoint B)).Finite) : FlagGeneric B :=
  G.generic (fun i j => hr.regular (.inr (i, j))) hp hf (G.parameter_injective hr.separated hp)

end Setup

end

end ExoticS4.Movie.EventEquations

/-! ## Separation in a single relative perturbation -/

namespace ExoticS4.Movie.SmoothDiagramMovie.Motion

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open scoped unitInterval
open TauCeti

variable {m n : SmoothDiagramMovie M}

open MeasureTheory SpatialJets

local notation "V" => FlagAmbientSpace
variable {Φ : Diffeotopy 𝓘(ℝ, V) ∞ V} {h : m.surface.RealizesIsotopyRelEnds n.surface Φ}
  (w : (ofIsotopy Φ h).Window)

open EventEquations

theorem Window.ae_transverse {ι : Type*} [Fintype ι] {d : ℕ} (hd : 71 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        ∃ G : Setup ((ofIsotopy Φ h).perturb hu).family,
          G.moving = w.Moving ∧ G.atlas = SpatialJets.cover (ofIsotopy Φ h).family ∧
            G.Transverse := by
  let A (i : LocalKind) := i.test.more
  let L (p : Event × Kind) := p.1.test.tie p.2.test
  let H (p : Event × Event) := p.1.test.append p.2.test
  have he (i : Event) : 6 * i.test.size ≤ d + 1 := by have := i.size_le; omega
  have ha (i) : 6 * (A i).size ≤ d + 1 := by
    unfold A
    rw [Test.size_more]
    have := i.size_le
    omega
  have hl (p) : 6 * (L p).size ≤ d + 1 := by
    rw [show (L p).size = p.1.test.size + p.2.test.size from Test.size_pair _ _ _ _]
    have := p.1.size_le
    have := p.2.size_le
    omega
  have ht (p) : 6 * (H p).size ≤ d + 1 := by
    rw [show (H p).size = p.1.test.size + p.2.test.size from Test.size_pair _ _ _ _]
    have := p.1.size_le
    have := p.2.size_le
    omega
  filter_upwards [w.ae_setup (d := d) (by omega) e hb hs, w.ae_tests Event.test he e hb hs,
    w.ae_tests A ha e hb hs, w.ae_tests L hl e hb hs, w.ae_tests H ht e hb hs]
    with a h₀ h₁ h₂ h₃ h₄
  intro hu hf
  obtain ⟨G, hm, hc⟩ := h₀ hu hf
  exact ⟨G, hm, hc, h₁ hu hf G hm hc, h₂ hu hf G hm hc,
    fun i j => h₃ hu hf G hm hc (i, j), fun i j => h₄ hu hf G hm hc (i, j)⟩

end ExoticS4.Movie.SmoothDiagramMovie.Motion
