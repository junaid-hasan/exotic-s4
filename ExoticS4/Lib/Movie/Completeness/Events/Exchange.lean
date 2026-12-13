module

public import ExoticS4.Lib.Movie.Completeness.Events.Ordinary

/-! # Double extrema and distant exchange of levels (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "north" => ((0, 1) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Double extrema and their normal equations -/

section

namespace Setup

variable (G : Setup B) {D : Test}

open FrozenSheets

local notation "U" => (Fin 2 → V)
variable {q : B.multiple 2} {x : Cov}

theorem fibre_zero (D : FlagDoubleTimeChart B q)
    (hx : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) :
    fibre (D.chart.height B 0) 0 = 0 := by
  rw [fibre_center]
  let v := velocity D.chart north
  change ht (B.projectedTangent q.val.1 (q.val.2 0) (v 0)) = 0
  rw [← sum_heightNormals x, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : B.projectedTangent q.val.1 (q.val.2 i) (v i) =
      B.projectedTangent q.val.1 (q.val.2 0) (v 0) := fixedD_ker (vertical_kernel D) i
  rw [← h]
  exact DFunLike.congr_fun (hx i) (v i)

/-- The actual double point underlying a solution (F l.587–601). -/
def doublePoint (a : G.At extremum s) : B.multiple 2 :=
  ⟨(s, a.x), a.injective, (zero_iff (k := 1) (j := a.j) (x := a.x) a.source).mp
    (congrArg Prod.fst a.zero)⟩

theorem conormals (a : G.At extremum s) (i : Fin 2) :
    (heightNormals a.u i).comp (B.projectedTangent s (a.x i)) = 0 := by
  have h : (heightNormals a.u i).comp
      (atChart B.projection (a.j i) s (c (a.j i) (a.x i))).2.1 = 0 :=
    congrArg (fun z : (Fin 1 → Q) × (Fin 2 → Dual) => z.2 i) a.zero
  refine ContinuousLinearMap.ext fun v => ?_
  exact (congrArg (heightNormals a.u i) (first_change B s (a.source i) v)).trans
    (DFunLike.congr_fun h _)

theorem double_ordinary (a : G.At extremum s) (ho : B.IsNonexceptional s) :
    B.IsRegularMultipleAtTime (k := 1) s a.x ∧ regularDouble (G.doublePoint a) := by
  let q := G.doublePoint a
  have hs := Ioo_subset_Icc_self (G.interior_at a)
  have hc : ∀ i, q.val.2 i ∈ B.core := G.core_at a
  have hr := (G.tests.slice _ hs ho).fixed_rank 1 le_rfl (by decide) q rfl hc
  have hi := G.tests.toRegularContacts.ordinary hs ho q rfl hc
  obtain ⟨d⟩ := double_chart (p := q) hr
  have hz := fibre_zero d (x := a.u) (G.conormals a)
  exact ⟨hr, fun i => ⟨hi i, (G.tests.critical_points s hs ho).double q rfl hc i⟩, d, hz,
    (G.tests.double_curve _ hs ho q rfl hc hi d).resolve_left (not_not.mpr hz)⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem hessian_smul (q : B.multiple 2) (x : Cov) (t : ℝ) (v : U) :
    normalHessian B q x (t • v) = t • t • normalHessian B q x v := by
  simp only [normalHessian, Pi.smul_apply, map_smul, smul_apply, Finset.smul_sum]

end Setup

end

/-! ## Hessian on the fixed-time double curve -/

section

namespace Setup

variable (G : Setup B)

open FrozenSheets

local notation "U" => (Fin 2 → V)
variable {q : B.multiple 2} {x : Cov}
local notation "Vars" => (U × Cov)
variable {l : Fin 2 → M}

theorem normal_in_chart (hm : ∀ i, q.val.2 i ∈ (c (l i)).source)
    (hx : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0)
    {u v : U} (hv : ∀ i, transitionD (q.val.2 i) (l i) (v i) = u i) :
    normalHessian B q x v = ∑ i, heightNormals x i
      ((sample B l (center l q.val.2 q.val.1) i).2.2 (u i) (u i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hv i]
  exact (hess (heightNormals x i) B _ q.val.1 (mem_chart_target _ _) (v i) (v i)).symm.trans
    (second_change (hm i) (conormal_change (hm i) (hx i)) (v i) (v i))

theorem normal_zero (hm : ∀ i, q.val.2 i ∈ (c (l i)).source)
    (hx : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0)
    {u : Vars} {v : U} (hv : ∀ i, transitionD (q.val.2 i) (l i) (v i) = u.1 i)
    (hk : B.fixedD q.val.1 q.val.2 v = 0)
    (hu : HeightCusp.speedRows (x, u) (sample B l (center l q.val.2 q.val.1)) = 0) :
    normalHessian B q x v = 0 := by
  let z := sample B l (center l q.val.2 q.val.1)
  let a := B.projectedTangent q.val.1 (q.val.2 0) (v 0)
  have same (i) : (z i).2.1 (u.1 i) = a := by
    rw [← hv]
    exact (first_change B _ (hm i) _).symm.trans (fixedD_ker hk i)
  rw [normal_in_chart hm hx hv]
  have he (i) : heightNormals x i ((z i).2.2 (u.1 i) (u.1 i)) = -HeightCusp.delta u.2 i a := by
    have h : (heightNormals x i).comp ((z i).2.2 (u.1 i)) +
        (HeightCusp.delta u.2 i).comp (z i).2.1 = 0 := congrArg (fun y => y.2 i) hu
    have h' := DFunLike.congr_fun h (u.1 i)
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, same] at h'
    exact eq_neg_of_add_eq_zero_left h'
  refine (Finset.sum_congr rfl fun i _ => he i).trans ?_
  simp [HeightCusp.delta, Fin.sum_univ_two]

theorem speed_injective (hm : ∀ i, q.val.2 i ∈ (c (l i)).source)
    (hx : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0)
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2) (ho : regularDouble q)
    {u : Vars} (hu : HeightCusp.speedRows (x, u) (sample B l (center l q.val.2 q.val.1)) = 0) :
    u = 0 := by
  obtain ⟨_, d, _, hd⟩ := ho
  obtain ⟨v, hv, hk⟩ := fixed_kernel (B := B) (s := q.val.1) (u := u.1)
    (k := 1) hm (congrArg Prod.fst hu)
  have hz := normal_zero hm hx hv hk hu
  have h : v ∈ (B.fixedD q.val.1 q.val.2).ker := hk
  rw [kernel_line («T» := B.fixedD q.val.1 q.val.2) hr (by simp [FlagProjectionSpace,
    FlagSourcePlane, Module.finrank_prod, Module.finrank_pi_fintype]) (vertical_velocity d)
    (vertical_kernel d)] at h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
  rw [← ht, hessian_smul, ← double_second d hx] at hz
  have h₀ : t = 0 := by
    by_contra hn
    exact smul_ne_zero hn (smul_ne_zero hn hd) hz
  rw [h₀, zero_smul] at ht
  have hu₀ (i) : u.1 i = 0 := (hv i).symm.trans (by rw [← ht, Pi.zero_apply, map_zero])
  refine Prod.ext (funext hu₀) (HeightCusp.delta_zero hr hm fun i => ?_)
  let z := sample B l (center l q.val.2 q.val.1)
  have e : (heightNormals x i).comp ((z i).2.2 (u.1 i)) +
      (HeightCusp.delta u.2 i).comp (z i).2.1 = 0 := congrArg (fun r => r.2 i) hu
  rw [hu₀, map_zero, comp_zero, zero_add] at e
  exact e

end Setup

end

/-! ## Persistence of all four ordinary configurations -/

section

namespace Setup

variable (G : Setup B)
local notation "U" => (Fin 2 → V)
variable {q : B.multiple 2} {x : Cov}

theorem simple_double (a : G.At extremum s) (ho : B.IsNonexceptional s) :
    a.Simple := by
  obtain ⟨hr, hq⟩ := G.double_ordinary a ho
  apply G.simple_of_line
  intro v hv
  let u : U × Cov := v
  let x : Cov := a.u
  let z : ℝ × U := center (k := 1) a.j a.x s
  have hl : HasDerivAt (fun t : ℝ =>
      HeightCusp.critical B a.j ((z, x) + t • HeightCusp.vertical u))
      (HeightCusp.speedRows (a.u, v) (sample B a.j z)) 0 :=
    HeightCusp.speed_line B a.j (p := (z, x)) (fun i => (c _).map_source (a.source i)) v
  apply speed_injective (q := G.doublePoint a) (x := a.u) (l := a.j) a.source
    (G.conormals a) hr hq
  apply hl.unique
  refine hv.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have he : (z, x) + t • HeightCusp.vertical u =
      ((s, z.2 + t • u.1), x + t • u.2) := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact show s + t • (0 : ℝ) = _ by rw [smul_zero, add_zero]
  exact congrArg (HeightCusp.critical B a.j) he

theorem simple {l : Kind} (a : G.At l.test s) (ho : B.IsNonexceptional s) : a.Simple := by
  cases l
  · exact G.simple_morse a ho
  · exact G.simple_branch a ho
  · exact G.simple_double a ho
  · exact G.simple_triple a ho

omit [IsManifold 𝓘(ℝ, V) ∞ M] [TopologicalSpace M] [ChartedSpace V M] in
theorem range_one (x : Fin 1 → M) : {x 0} = range x := by
  ext p
  exact ⟨fun h => ⟨0, Eq.symm (mem_singleton_iff.mp h)⟩, by
    rintro ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    rfl⟩

theorem ordinary {l : Kind} (a : G.At l.test s) (ho : B.IsNonexceptional s) :
    ∃ e : FlagConfiguration B, e.parameter = s ∧ e.IsOrdinary ∧
      (e.sources : Set M) = range a.x ∧ e.height = a.value := by
  have hs := Ioo_subset_Icc_self (G.interior_at a)
  cases l with
  | morse =>
    let hp := G.core_at a (0 : Fin 1)
    let e := BirthDeath.onePoint s hp
    have he := BirthDeath.onePoint_sources s hp
    refine ⟨e, rfl, Or.inl ⟨_, he, ((G.tests.critical_points _ hs ho).ordinary hp
      (G.critical_at a)).1⟩, he.trans ?_, rfl⟩
    exact range_one a.x
  | ramification b =>
    let hp := G.core_at a (0 : Fin 1)
    let e := BirthDeath.onePoint s hp
    have he := BirthDeath.onePoint_sources s hp
    obtain ⟨R⟩ := G.resolve_at a
    refine ⟨e, rfl, Or.inl ⟨_, he, G.ordinary_branch (a.moving (0 : Fin 1))
      (actual_branch R.chart) ho⟩, he.trans ?_, rfl⟩
    exact range_one a.x
  | double =>
    let q := G.doublePoint a
    have h := configuration_lists q (G.core_at a)
    exact ⟨configuration q (G.core_at a), rfl,
      .inr (.inl ⟨q, rfl, h, (G.double_ordinary a ho).2⟩), h.1, rfl⟩
  | triple =>
    let q := G.incidence (k := 2) a
    have h := configuration_lists q (G.core_at a)
    exact ⟨configuration q (G.core_at a), rfl,
      .inr (.inr ⟨q, rfl, h, (G.tests.slice s hs ho).triple q rfl (G.core_at a)⟩),
      h.1, rfl⟩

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

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Supports of simultaneous equations -/

section

namespace Setup

variable (G : Setup B) {D : Test}
local notation "Nil" => (Fin 0 → ℝ)

/-- A solution at a specified set of source points (F l.587–601). -/
def Marked (D : Test) (s : ℝ) (S₀ : Set M) : Prop := ∃ v : G.At D s, range v.x = S₀

theorem mark (D : Test) {x : D.I → M} (hi : Injective x) (ha : ∀ i, G.active s (x i))
    (h : ∀ j : D.I → M, (∀ i, j i ∈ G.atlas) → (∀ i, x i ∈ (c (j i)).source) →
      ∃ u ∈ D.domain, D.equation B j (D.atSite j x s u) = 0) :
    G.Marked D s (range x) := by
  choose j hj hm using fun i => G.covers (x i) (G.core s _ (ha i))
  obtain ⟨u, hu, hz⟩ := h j hj hm
  exact ⟨⟨j, x, u, hj, hm, hi, ha, hu, hz⟩, rfl⟩

theorem value_eq (a : FlagConfiguration B) (he : a.parameter = s)
    (v : G.At D s) (hv : range v.x ⊆ (a.sources : Set M)) : v.value = a.height := by
  subst s
  exact a.height_eq _ (hv (mem_range_self D.base))

theorem active_sources {a : FlagConfiguration B} (ha : G.moving s a.height)
    (he : a.parameter = s) {x : M} (hx : x ∈ (a.sources : Set M)) : G.active s x := by
  subst s
  unfold active
  rwa [a.height_eq _ hx]

theorem mark_multiple {q : B.multiple (k + 1)} (ha : ∀ i, G.active q.val.1 (q.val.2 i)) :
    G.Marked (multiple k) q.val.1 (range q.val.2) := by
  apply G.mark (multiple k) q.property.1 ha
  intro j _ hm
  exact ⟨(0 : Nil), mem_univ _, (zero_iff (k := k) (x := q.val.2) (j := j) hm).mpr q.property.2⟩

theorem fixed_double {q : B.multiple 2} (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (d : FlagDoubleTimeChart B q) : B.IsRegularMultipleAtTime q.val.1 q.val.2 := by
  apply fixed_of_regular_time d.chart (G.tests.multiples.2.2.1 1 le_rfl (by decide) _
    (Ioo_subset_Icc_self (G.interior _ _ (ha 0))) (fun i => G.core _ _ (ha i)))
  have he : d.chart.time =ᶠ[𝓝 0] fun z => q.val.1 + z.1 := d.time_eq
  rw [he.fderiv_eq, (hasFDerivAt_fst.const_add _).fderiv]
  exact fun hz => one_ne_zero (DFunLike.congr_fun hz east)

theorem mark_nonstill {q : B.multiple 2} (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (hi : ∀ i, ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hn : ¬B.IsTransverseStillPair q.val.1 q.val.2) :
    G.Marked extremum q.val.1 (range q.val.2) := by
  obtain ⟨x, hx⟩ := height_normals_of_singular hr hn
  apply G.mark extremum q.property.1 ha
  intro j _ hm
  have h₁ := (zero_iff (k := 1) (x := q.val.2) (j := j) hm).mpr q.property.2
  exact ⟨x, height_normals_ne hi hx,
    Prod.ext h₁ (funext fun i => conormal_change (hm i) (hx i))⟩

theorem mark_extremum {q : B.multiple 2} (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (h : regularDouble q) : G.Marked extremum q.val.1 (range q.val.2) := by
  obtain ⟨hi, d, hz, _⟩ := h
  have hr := G.fixed_double ha d
  exact G.mark_nonstill ha (fun i => (hi i).2) hr (fun ht => (still_iff_fibre_ne d hr).mp ht hz)

end Setup

end

/-! ## Coordinates for ordinary configurations -/

section

namespace Setup

variable (G : Setup B)
local notation "Nil" => (Fin 0 → ℝ)

theorem mark_single (hp : G.active s p) (h : regularSingle (A := B) s p) :
    ∃ l : Kind, G.Marked l.test s {p} := by
  obtain ⟨j, hj, hm⟩ := G.covers p (G.core s p hp)
  rcases h with ⟨hc, _⟩ | ⟨hb, _⟩
  · let a : G.At critical s := ⟨fun _ => j, fun _ => p, (0 : Nil), fun _ => hj, fun _ => hm,
      fun (i l : Fin 1) _ => Subsingleton.elim i l, fun _ => hp, mem_univ _,
      SpatialJets.critical hm hc⟩
    exact ⟨.morse, a, (range_one a.x).symm⟩
  · obtain ⟨b, r, hz⟩ := kernel_dir (slope_singular hm hb)
    let a : G.At (branch b) s := ⟨fun _ => j, fun _ => p, r, fun _ => hj, fun _ => hm,
      fun (i l : Fin 1) _ => Subsingleton.elim i l, fun _ => hp, mem_univ _, hz⟩
    exact ⟨.ramification b, a, (range_one a.x).symm⟩

theorem mark_ordinary {a : FlagConfiguration B} (he : a.parameter = s)
    (hm : G.moving s a.height) (h : a.IsOrdinary) :
    ∃ l : Kind, G.Marked l.test s (a.sources : Set M) := by
  subst s
  rcases h with ⟨p, hp, h⟩ | ⟨q, hq, hx, h⟩ | ⟨q, hq, hx, _⟩
  · rw [hp]
    exact G.mark_single (G.active_sources hm rfl (hp.symm ▸ mem_singleton p)) h
  · rw [hx.1, ← hq]
    exact ⟨.double, G.mark_extremum (q := q)
      (fun i => hq.symm ▸ G.sources hm rfl hx i) h⟩
  · rw [hx.1, ← hq]
    exact ⟨.triple, G.mark_multiple (q := q) fun i => hq.symm ▸ G.sources hm rfl hx i⟩

theorem ordinary_paths {a : FlagConfiguration B} (he : a.parameter = s)
    (hm : G.moving s a.height) (h : a.IsOrdinary) (ho : B.IsNonexceptional s) :
    ∃ (l : Kind) (v : G.At l.test s), range v.x = (a.sources : Set M) ∧
      v.value = a.height ∧ Nonempty v.Curve := by
  obtain ⟨l, v, hv⟩ := G.mark_ordinary he hm h
  exact ⟨l, v, hv, G.value_eq a he v hv.subset, v.curve l.count (G.simple v ho)⟩

end Setup

end

/-! ## Ordinary paths through a regular time -/

section

namespace Setup

variable (G : Setup B)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem near_regular (hf : (univ : Set (ExceptionalPoint B)).Finite) (ho : B.IsNonexceptional s) :
    ∀ᶠ t in 𝓝 s, B.IsNonexceptional t := by
  have hc := (hf.image fun q => q.parameter).isClosed
  have hs : s ∉ (fun q : ExceptionalPoint B => q.parameter) '' univ :=
    fun ⟨q, _, he⟩ => ho q he
  exact (hc.isOpen_compl.eventually_mem hs).mono fun _ h q e => h ⟨q, trivial, e⟩

theorem path {l : Kind} {a : G.At l.test s} (f : a.Curve)
    (ho : ∀ᶠ t in 𝓝 s, B.IsNonexceptional t) :
    ∃ e : ℝ → FlagConfiguration B, (∀ᶠ t in 𝓝 s, (e t).parameter = t ∧ (e t).IsOrdinary) ∧
      ((e s).sources : Set M) = range a.x ∧ (fun t => (e t).height) =ᶠ[𝓝 s] f.level := by
  classical
  let H (t : ℝ) (b : FlagConfiguration B) :=
    b.parameter = t ∧ b.IsOrdinary ∧ (b.sources : Set M) = range (f.points t) ∧ b.height = f.level t
  have he : ∀ᶠ t in 𝓝 s, ∃ e, H t e := by
    filter_upwards [ho, f.nearby G.open_active l.isOpen_domain] with t ht hv
    obtain ⟨v, hx, hy⟩ := hv
    obtain ⟨e, h₁, h₂, h₃, h₄⟩ := G.ordinary (l := l) v ht
    exact ⟨e, h₁, h₂, h₃.trans (congrArg range hx), h₄.trans hy⟩
  let e (t : ℝ) := if h : ∃ b, H t b then h.choose else he.self_of_nhds.choose
  have hv : ∀ᶠ t in 𝓝 s, H t (e t) := by
    filter_upwards [he] with t h
    rw [show e t = h.choose by simp [e, h]]
    exact h.choose_spec
  exact ⟨e, hv.mono fun _ h => ⟨h.1, h.2.1⟩, hv.self_of_nhds.2.2.1.trans
    (congrArg range f.points_eq), hv.mono fun _ h => h.2.2.2⟩

/-- The configuration of two simultaneous ordinary events of equal height (F l.587–601). -/
def join (a d : FlagConfiguration B) (ha : a.parameter = s) (hd : d.parameter = s)
    (hh : a.height = d.height) : FlagConfiguration B where
  parameter := s
  height := a.height
  sources := by classical exact a.sources ∪ d.sources
  support_nonempty := by
    classical
    obtain ⟨p, hp⟩ := a.support_nonempty
    exact ⟨p, Finset.mem_union.mpr (.inl hp)⟩
  in_core := by
    classical
    intro p hp
    exact (Finset.mem_union.mp hp).elim (fun h => a.in_core h) (fun h => d.in_core h)
  height_eq := by
    classical
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rw [← ha, a.height_eq p h]
    · rw [← hd, d.height_eq p h, hh]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem join_sources (a d : FlagConfiguration B) (ha : a.parameter = s) (hd : d.parameter = s)
    (hh : a.height = d.height) :
    ((join a d ha hd hh).sources : Set M) = (a.sources : Set M) ∪ (d.sources : Set M) := by
  classical
  exact Finset.coe_union a.sources d.sources

end Setup

end

/-! ## Equal heights at separated ordinary sites -/

section

namespace Setup

variable (G : Setup B)

/-- Independence of the equations and height difference for disjoint
ordinary configurations at equal levels (F l.587–601). -/
def ExchangeRank : Prop := ∀ i j : Kind, G.Regular (i.test.tie j.test)

theorem exchange (hr : G.ExchangeRank) (ho : ∀ᶠ t in 𝓝 s, B.IsNonexceptional t)
    (a d : FlagConfiguration B) (ha : a.parameter = s) (hd : d.parameter = s)
    (h₁ : a.IsOrdinary) (h₂ : d.IsOrdinary) (hh : a.height = d.height)
    (hm : G.moving s a.height) (hp : ∀ p ∈ a.sources, ∀ q ∈ d.sources,
      B.projection s p ≠ B.projection s q) : False := by
  have hn := ho.self_of_nhds
  obtain ⟨i, u, hu, eu, ⟨f⟩⟩ := G.ordinary_paths ha hm h₁ hn
  obtain ⟨j, v, hv, ev, ⟨g⟩⟩ := G.ordinary_paths hd (hh ▸ hm) h₂ hn
  obtain ⟨α, hα, eα, rα⟩ := G.path (l := i) f ho
  obtain ⟨β, hβ, eβ, rβ⟩ := G.path (l := j) g ho
  have hΔ : Disjoint (range u.x) (range v.x) := by
    rw [hu, hv]
    exact disjoint_left.mpr fun p h h' => hp p h p h' rfl
  have hs := f.different g i.count j.count (hr i j) hΔ (eu.trans (hh.trans ev.symm))
  apply no_exception (a := join a d ha hd hh) (G.interior _ _ hm) hn .distantExchange
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hα, hβ] with t h k
    exact ⟨h.1, k.1, h.2, k.2⟩
  · change Disjoint ((α s).sources : Set M) ((β s).sources : Set M)
    rwa [eα, eβ]
  · change _ = ((α s).sources : Set M) ∪ ((β s).sources : Set M)
    rw [eα, eβ, hu, hv]
    exact join_sources _ _ _ _ _
  · intro p h q k
    exact hp p ((eα.trans hu).subset h) q ((eβ.trans hv).subset k)
  · exact (f.smooth_level.differentiableAt (by simp)).congr_of_eventuallyEq rα
  · exact (g.smooth_level.differentiableAt (by simp)).congr_of_eventuallyEq rβ
  · exact fun he => hs (rα.deriv_eq.symm.trans (he.trans rβ.deriv_eq))

end Setup

end

/-! ## Maximality of ordinary configurations on a regular slice -/

section

namespace Setup

variable (G : Setup B)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem projected {a : FlagConfiguration B} {p q : M} (ha : a.parameter = s)
    (h : a.IsOrdinary) (hp : p ∈ a.sources) (hq : q ∈ a.sources) :
    B.projection s p = B.projection s q := by
  subst s
  rcases h with ⟨y, hy, _⟩ | ⟨u, hu, hl, _⟩ | ⟨u, hu, hl, _⟩
  · have h₁ : p = y := hy.subset hp
    have h₂ : q = y := hy.subset hq
    rw [h₁, h₂]
  · obtain ⟨i, rfl⟩ := hl.1.subset hp
    obtain ⟨l, rfl⟩ := hl.1.subset hq
    rw [← hu]
    exact u.property.2 _ _
  · obtain ⟨i, rfl⟩ := hl.1.subset hp
    obtain ⟨l, rfl⟩ := hl.1.subset hq
    rw [← hu]
    exact u.property.2 _ _

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem larger {q : B.multiple k} (hc : ∀ i, q.val.2 i ∈ B.core)
    (hp : p ∈ B.core) (hout : p ∉ range q.val.2)
    (he : ∀ i, B.projection q.val.1 (q.val.2 i) = B.projection q.val.1 p) :
    ∃ r : B.multiple (k + 1), r.val.1 = q.val.1 ∧ (∀ i, r.val.2 i ∈ B.core) ∧
      range q.val.2 ⊆ range r.val.2 := by
  let z : Fin (k + 1) → M := Fin.cons p q.val.2
  have h (i) : B.projection q.val.1 (z i) = B.projection q.val.1 p :=
    Fin.cases rfl (fun j => he j) i
  exact ⟨⟨(q.val.1, z), Fin.cons_injective_of_injective hout q.property.1,
    fun i j => (h i).trans (h j).symm⟩, rfl, Fin.cases hp hc,
    fun _ ⟨i, hi⟩ => ⟨i.succ, hi⟩⟩

include G in
theorem maximal {a : FlagConfiguration B} (hs : s ∈ Icc (0 : ℝ) 1)
    (ho : B.IsNonexceptional s) (ha : a.parameter = s) (h : a.IsOrdinary)
    (hp : p ∈ B.core) (he : ∀ q ∈ a.sources, B.projection s q = B.projection s p) :
    p ∈ a.sources := by
  subst s
  by_contra hn
  rcases h with ⟨y, hy, h⟩ | ⟨q, ht, hx, h⟩ | ⟨q, ht, hx, _⟩
  · have hm : y ∈ a.sources := hy.symm.subset (mem_singleton _)
    have ne : y ≠ p := fun h => hn (h ▸ hm)
    let q : B.multiple 2 := ⟨(a.parameter, ![y, p]), by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [ne, Ne.symm ne] at hij ⊢,
      by
        have eq := he y hm
        intro i j
        fin_cases i <;> fin_cases j <;> simp [eq]⟩
    have hc (i) : q.val.2 i ∈ B.core := by
      fin_cases i
      · exact a.in_core hm
      · exact hp
    rcases h with h | h
    · exact (G.tests.critical_points _ hs ho).double q rfl hc 0 h.1
    · exact G.tests.toRegularContacts.ordinary hs ho q rfl hc 0 h.1
  · obtain ⟨r, hr, hc, hq⟩ := larger (q := q) (p := p)
      (fun i => a.in_core (hx.1.symm.subset (mem_range_self i))) hp
      (fun h => hn (hx.1.symm.subset h)) (fun i => ht.symm ▸
        he _ (hx.1.symm.subset (mem_range_self i)))
    exact (G.tests.slice _ hs ho).no_extremum r (hr.trans ht) hc ⟨q, hr.symm, hq, h⟩
  · obtain ⟨r, hr, hc, _⟩ := larger (q := q) (p := p)
      (fun i => a.in_core (hx.1.symm.subset (mem_range_self i))) hp
      (fun h => hn (hx.1.symm.subset h)) (fun i => ht.symm ▸
        he _ (hx.1.symm.subset (mem_range_self i)))
    exact (G.tests.slice _ hs ho).no_quadruple r (hr.trans ht) hc

end Setup

end

end ExoticS4.Movie.EventEquations
