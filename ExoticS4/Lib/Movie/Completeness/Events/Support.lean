module

public import ExoticS4.Lib.Movie.Completeness.Events.Local

/-! # Support of the fifteen local configurations (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets MixedFlagSites

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "north" => ((0, 1) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## The two height-critical singleton systems -/

section

namespace Setup

variable (G : Setup B)

theorem null_vector (h : B.IsHeightBirthDeath s p) :
    ∃ v ≠ 0, ht.comp (second B s p v) = 0 := by
  obtain ⟨_, v, _, hv, _, _, hu⟩ := h
  refine ⟨v, ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · intro h
    exact hu (by simp [h])
  · have hz := hv w
    rw [iteratedFDeriv_two_apply] at hz
    exact (hess ht B p s (mem_chart_target _ _) v w).symm.trans hz

theorem local_birth (hp : G.active s p) (h : B.IsHeightBirthDeath s p) :
    G.Local s {p} := by
  obtain ⟨j, hj, hm⟩ := G.covers p (G.core s p hp)
  obtain ⟨v, hv, hn⟩ := null_vector h
  obtain ⟨b, r, t, _, he⟩ := normalize_dir (change_nonzero hm hv)
  have hc := (critical_iff B s p).mp h.1
  have hH : ht.comp ((atChart B.projection j s (c j p)).2.2 (dir b r)) = 0 := by
    rw [he, map_smul, comp_smul, null_change hm hc hn, smul_zero]
  let a : G.At (birth b) s := ⟨fun _ => j, fun _ => p, r, fun _ => hj, fun _ => hm,
    fun (i l : Fin 1) _ => Subsingleton.elim i l, fun _ => hp, mem_univ _,
    Prod.ext (conormal_change hm hc) hH⟩
  exact ⟨.birth b, a, (range_one a.x).symm⟩

theorem local_criticalBranch (hp : G.active s p)
    (hc : B.IsHeightCritical s p) (hb : B.IsBranch s p) : G.Local s {p} := by
  obtain ⟨j, hj, hm⟩ := G.covers p (G.core s p hp)
  obtain ⟨b, r, _, he⟩ := choose_pivot hc hb
  let a : G.At (criticalBranch b) s := ⟨fun _ => j, fun _ => p, r, fun _ => hj, fun _ => hm,
    fun (i l : Fin 1) _ => Subsingleton.elim i l, fun _ => hp, mem_univ _, equations_change hm he⟩
  exact ⟨.criticalBranch b, a, (range_one a.x).symm⟩

end Setup

end

/-! ## The two singleton branch systems -/

section

namespace Setup

variable (G : Setup B)

open Resolved Resolved.Timed

theorem resolve_point (hp : G.active s p) (hb : B.IsBranch s p) :
    ∃ j ∈ G.atlas, ∃ b r, Nonempty (Resolved B s p j b r) := by
  obtain ⟨j, hj, hm⟩ := G.covers p (G.core s p hp)
  obtain ⟨b, r, hz⟩ := kernel_dir (slope_singular hm hb)
  exact ⟨j, hj, b, r, resolved hm hz (G.rank _ _ hp _ hj hm _ _ hz)⟩

theorem local_fold (hp : G.active s p) {β : FlagBranchChart B s p}
    (hf : β.reduced.IsBranchFold) : G.Local s {p} := by
  obtain ⟨j, hj, b, r, ⟨R⟩⟩ := G.resolve_point hp (actual_branch β)
  obtain ⟨d⟩ := change R.chart β
  obtain ⟨l, u, hu⟩ := R.speed_rate (d.fold hf).1
  let a : G.At (boundaryFold b l) s := ⟨fun _ => j, fun _ => p, (r, u), fun _ => hj,
    fun _ => R.mem, fun (i k : Fin 1) _ => Subsingleton.elim i k, fun _ => hp, mem_univ _,
    Prod.ext R.zero hu⟩
  exact ⟨.branchFold b l, a, (range_one a.x).symm⟩

theorem horizontal_zero {b : Bool} {R : Resolved B s p j b r} (h : R.Timed)
    (hz : R.chart.reduced.jacobian 0 = 0) :
    LocusLow B j b ((s, c j p), r, R.coefficient 2 0) = 0 := by
  have he : trackPoint R 0 = ((s, c j p), r, R.coefficient 2 0) := by
    unfold trackPoint
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : V) by rfl, midpoint_zero, parameter_zero]
  rw [← he]
  have hh := h.boundary_vector.self_of_nhds
  refine Prod.ext hh.1 (Prod.ext hh.2.1 (hh.2.2.2.trans ?_))
  change 2 * R.chart.reduced.jacobian 0 = 0
  rw [hz, mul_zero]

theorem local_horizontal (hp : G.active s p) {β : FlagBranchChart B s p}
    (hf : β.reduced.IsHorizontal) : G.Local s {p} := by
  obtain ⟨j, hj, b, r, ⟨R⟩⟩ := G.resolve_point hp (actual_branch β)
  obtain ⟨d⟩ := change R.chart β
  obtain ⟨L, hL⟩ := R.timed (d.horizontal hf).1
  obtain ⟨e⟩ := change L.chart β
  have hz := horizontal_zero hL (e.horizontal hf).2.1
  let a : G.At (EventEquations.horizontal b) s := ⟨fun _ => j, fun _ => p, (r, L.coefficient 2 0),
    fun _ => hj, fun _ => R.mem, fun (i k : Fin 1) _ => Subsingleton.elim i k,
    fun _ => hp, mem_univ _, hz⟩
  exact ⟨.horizontal b, a, (range_one a.x).symm⟩

end Setup

end

/-! ## Incidence systems for folds of time -/

section

namespace Setup

variable (G : Setup B)

theorem mark_normal {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {q : B.multiple (k + 1)}
    (ha : ∀ i, G.active q.val.1 (q.val.2 i)) (N : U → J → Cov)
    (hs : ContDiff ℝ ∞ N) (u : U) (hn : ∀ i, N u i ≠ 0)
    (he : ∀ i, (N u i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) :
    G.Marked (EventEquations.normal (Embedding.refl J) N hs) q.val.1 (range q.val.2) := by
  apply G.mark _ q.property.1 ha
  intro j _ hm
  exact ⟨u, hn, Prod.ext ((zero_iff (k := k) (x := q.val.2) (j := j) hm).mpr q.property.2)
    (funext fun i => conormal_change (hm i) (he i))⟩

theorem local_doubleFold {q : B.multiple 2}
    (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (hf : ¬B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hc : ¬B.IsHeightCritical q.val.1 (q.val.2 0)) : G.Local q.val.1 (range q.val.2) := by
  obtain ⟨b, r, he⟩ := exists_common hf hc
  have hs : ContDiff ℝ ∞ (fun x i => Confluence.normal b x : V → Fin 2 → Cov) :=
    contDiff_pi.mpr fun _ => by unfold Confluence.normal transverse; fun_prop
  exact ⟨.doubleFold b, G.mark_normal (q := q) ha _ hs r (fun _ => conormal_ne b r) he⟩

theorem still_regular {x : Fin 2 → M} (h : B.IsTransverseStillPair s x) :
    B.IsRegularMultipleAtTime s x ∧ ht.comp (B.projectedTangent s (x 0)) ≠ 0 := by
  constructor
  · intro w
    obtain ⟨u, hu⟩ := still_iff.mp h (w, 0)
    exact ⟨u, congrArg Prod.fst hu⟩
  · obtain ⟨u, hu⟩ := still_iff.mp h (0, 1)
    have hx : (ht.comp (B.projectedTangent s (x 0))) (u 0) = 1 := congrArg Prod.snd hu
    exact fun hz => one_ne_zero (hx.symm.trans (DFunLike.congr_fun hz (u 0)))

theorem local_tripleFold {q : B.multiple 3}
    (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (hf : ¬B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hp : ∀ f : Fin 2 ↪ Fin 3, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ f)) :
    G.Local q.val.1 (range q.val.2) := by
  obtain ⟨x, hx, hz⟩ := rank_failure (incidenceRows 2) incidenceRows_onto
    (B.fixedD q.val.1 q.val.2) (fun i => B.projectedTangent q.val.1 (q.val.2 i))
    (fun v => funext fun i => B.fixedD_apply _ _ v i) hf
  have hn := triple_weights_ne (B := B) (s := q.val.1) (x := q.val.2)
    (fun f => (still_regular (hp f)).1) hx (weights_zero x) hz
  have hh : ht.comp (B.projectedTangent q.val.1 (q.val.2 0)) ≠ 0 :=
    (still_regular (hp ⟨Fin.castSucc, Fin.castSucc_injective _⟩)).2
  obtain ⟨b, u, t, ht, he⟩ := normalize_triple hn (weights_zero x) (hz 0) hh
  refine ⟨.tripleFold b, G.mark_normal (q := q) ha _ (smooth_tripleNormals b) u ?_ ?_⟩
  · rw [he]
    exact fun i => smul_ne_zero ht (hn i)
  · intro i
    rw [he, Pi.smul_apply, smul_comp, hz, smul_zero]

end Setup

end

/-! ## The jet equations at a double height cusp -/

section

namespace Setup

variable (G : Setup B)

open FrozenSheets

variable {q : B.multiple 2} {x : Cov}

theorem local_cusp (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (d : FlagDoubleTimeChart B q) (h : IsDoubleHeightCusp (d.chart.height B 0)) :
    G.Local q.val.1 (range q.val.2) := by
  choose j hj hm using fun i => G.covers _ (G.core _ _ (ha i))
  let z := sample B j (center j q.val.2 q.val.1)
  have hc (i) := (hi i).2
  have hr := G.fixed_double ha d
  obtain ⟨x, hx⟩ := height_normals_of_singular hr
    (fun hs => (still_iff_fibre_ne d hr).mp hs h.1)
  let v := velocity d.chart north
  have hv (i) : v i ≠ 0 :=
    velocity_ne d.chart (fun k => (hi k).1) (by simp) (vertical_time d).self_of_nhds i
  let u (i) := transitionD (q.val.2 i) (j i) (v i)
  have hu (i) : u i ≠ 0 := change_nonzero (hm i) (hv i)
  obtain ⟨b, r, t, ht, he⟩ := normalize_dir (hu 0)
  let a := (x, r, t • u 1)
  let w := Cusp.tangent b a
  have hw (i) : w i = t • u i := by
    fin_cases i
    · exact he
    · rfl
  have hT (i) : transitionD (q.val.2 i) (j i) ((t • v) i) = w i := by
    rw [Pi.smul_apply, map_smul, hw]
  have hg : Cusp.data b a ∈ HeightCusp.good :=
    ⟨fun i => show w i ≠ 0 from by rw [hw]; exact smul_ne_zero ht (hu i),
      height_normals_ne hc hx, HeightCusp.joint (q := q) hc hx⟩
  have hi' := (zero_iff (B := B) (s := q.val.1) (j := j) (x := q.val.2) hm).mpr q.property.2
  have he₀ (i) : (z i).2.1 (w i) = B.projectedTangent q.val.1 (q.val.2 i) ((t • v) i) :=
    (congrArg (z i).2.1 (hT i).symm).trans (first_change B q.val.1 (hm i) _).symm
  have hk : incidenceRows 1 (fun i => (z i).2.1 (w i)) = 0 := by
    rw [funext he₀]
    have e : B.fixedD q.val.1 q.val.2 (t • v) = 0 := by
      rw [map_smul, show B.fixedD q.val.1 q.val.2 v = 0 from vertical_kernel d, smul_zero]
    exact funext fun i => (B.fixedD_apply _ _ _ i).symm.trans (congrFun e i)
  have hn : Cusp.quadratic x w z = 0 := by
    have e : normalHessian B q x v = 0 := (double_second d hx).symm.trans h.2.1
    exact (normal_in_chart hm hx hT).symm.trans (by rw [hessian_smul, e, smul_zero, smul_zero])
  let L : G.At (Cusp.test b) q.val.1 := ⟨j, q.val.2, a, hj, hm, q.property.1, ha, hg,
    Prod.ext (Prod.ext hi' (funext fun i => conormal_change (hm i) (hx i))) (Prod.ext hk hn)⟩
  exact ⟨.cusp b, L, rfl⟩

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

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ} {m l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## An extra sheet at an ordinary event -/

section

namespace Setup

variable (G : Setup B)

theorem local_extra {q : B.multiple (k + 1)} (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    {x : Fin k → M} (hi : Injective x) (hx : range x ⊆ range q.val.2)
    (h : G.OrdinarySite q.val.1 (range x)) : G.Local q.val.1 (range q.val.2) := by
  have he : (range q.val.2 \ range x).ncard = 1 := by
    rw [ncard_sdiff hx, ncard_range_of_injective q.property.1, ncard_range_of_injective hi]
    simp
  obtain ⟨p, hp⟩ := ncard_eq_one.mp he
  obtain ⟨⟨i, rfl⟩, hn⟩ := hp.symm.subset (mem_singleton p)
  have hq : range q.val.2 = insert (q.val.2 i) (range x) := by
    rw [← singleton_union, ← hp, sdiff_union_of_subset hx]
  have hm (z) (hz : z ∈ range x) : B.projection q.val.1 (q.val.2 i) = B.projection q.val.1 z := by
    obtain ⟨j, rfl⟩ := hx hz
    exact q.property.2 i j
  exact hq.symm ▸ G.extra h (ha i) hn hm

theorem local_mm6 {q : B.multiple 3} (ha : ∀ i, G.active q.val.1 (q.val.2 i))
    (h : containsDoubleExtremum q) : G.Local q.val.1 (range q.val.2) := by
  obtain ⟨d, ht, hx, hd⟩ := h
  have hm (i) : G.active d.val.1 (d.val.2 i) := by
    obtain ⟨j, hj⟩ := hx (mem_range_self i)
    rw [ht, ← hj]
    exact ha j
  refine G.local_extra (q := q) ha d.property.1 hx ⟨.double, ?_⟩
  exact ht ▸ G.mark_extremum hm hd

theorem local_quad {q : B.multiple 4} (ha : ∀ i, G.active q.val.1 (q.val.2 i)) :
    G.Local q.val.1 (range q.val.2) := by
  let e : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  let d : B.multiple 3 := ⟨(q.val.1, q.val.2 ∘ e), q.property.1.comp e.injective,
    fun i j => q.property.2 (e i) (e j)⟩
  exact G.local_extra (q := q) ha d.property.1
    (range_comp_subset_range (e : Fin 3 → Fin 4) q.val.2)
    ⟨.triple, G.mark_multiple (q := d) fun i => ha (e i)⟩

theorem local_mixed {y : M} (hp : G.active s p) (hy : G.active s y)
    (hn : p ≠ y) (he : B.projection s p = B.projection s y)
    (h : regularSingle (A := B) s p) : G.Local s {p, y} := by
  have hz : ∀ z ∈ ({p} : Set M), B.projection s y = B.projection s z := by
    rintro _ rfl
    exact he.symm
  rw [Set.pair_comm]
  exact G.extra (G.mark_single hp h) hy (mt mem_singleton_iff.mp hn.symm) hz

end Setup

end

/-! ## Locating exceptional points in the moving region -/

section

namespace Setup

variable (G : Setup B) {a : FlagConfiguration B}

/-- Every sheet is active, the support satisfies the local equations,
and all its projections coincide (F l.587–601). -/
def Placed (G : Setup B) (a : FlagConfiguration B) : Prop :=
  G.moving a.parameter a.height ∧ G.Local a.parameter a.sources ∧
    ∀ p ∈ a.sources, ∀ y ∈ a.sources, B.projection a.parameter p = B.projection a.parameter y

theorem tangents {q : B.multiple (k + 1)}
    (h : FrozenSheets.Ordinary B q.val.1 (B.height q.val.1 (q.val.2 0)))
    (hc : ∀ i, q.val.2 i ∈ B.core) : B.OrdinaryTangents q.val.1 q.val.2 := by
  obtain ⟨m, r, he, hy, hM⟩ := h.model hc
  refine ⟨m, r.val.2, hy, r.property.1, ?_, ?_⟩
  · rw [← he]
    exact r.property.2
  · rw [← he]
    exact fun i v => ⟨_, DFunLike.congr_fun (hM i).some.tangent v⟩

theorem placed_of_list {q : B.multiple (k + 1)}
    (hs : a.parameter ∈ Ioo (0 : ℝ) 1) (ht : q.val.1 = a.parameter) (hx : a.lists q.val.2)
    (off : (∀ i, q.val.2 i ∈ B.core) →
      FrozenSheets.Ordinary B q.val.1 (B.height q.val.1 (q.val.2 0)) →
      B.OrdinaryTangents q.val.1 q.val.2 → False)
    (live : (∀ i, G.active q.val.1 (q.val.2 i)) → G.Local q.val.1 (range q.val.2)) :
    G.Placed a := by
  have mem (i) : q.val.2 i ∈ (a.sources : Set M) := hx.1.symm ▸ mem_range_self _
  have hm : G.moving a.parameter a.height := by
    by_contra hn
    have hc (i) := a.in_core (mem i)
    have h := G.frozen _ (Ioo_subset_Icc_self hs) _ hn
    have h' : FrozenSheets.Ordinary B q.val.1 (B.height q.val.1 (q.val.2 0)) := by
      rwa [ht, a.height_eq _ (mem 0)]
    exact off hc h' (tangents h' hc)
  refine ⟨hm, ?_, ?_⟩
  · rw [hx.1, ← ht]
    exact live (G.sources (ht.symm ▸ hm) ht.symm hx)
  · intro p hp y hy
    obtain ⟨i, rfl⟩ := hx.1.subset hp
    obtain ⟨j, rfl⟩ := hx.1.subset hy
    rw [← ht]
    exact q.property.2 i j

theorem placed_single (hs : a.parameter ∈ Ioo (0 : ℝ) 1) (hx : (a.sources : Set M) = {p})
    (off : p ∈ B.core → FrozenSheets.Ordinary B a.parameter (B.height a.parameter p) →
      B.OrdinaryTangents a.parameter (fun _ : Fin 1 => p) →
      ¬G.moving a.parameter (B.height a.parameter p) → False)
    (live : G.active a.parameter p → G.Local a.parameter {p}) :
    G.Placed a := by
  have hp : p ∈ (a.sources : Set M) := hx.symm ▸ mem_singleton _
  have hm : G.moving a.parameter (B.height a.parameter p) := by
    by_contra hn
    let q : B.multiple 1 := ⟨(a.parameter, fun _ => p), injective_of_subsingleton _, fun _ _ => rfl⟩
    have h := G.frozen _ (Ioo_subset_Icc_self hs) _ hn
    exact off (a.in_core hp) h (tangents (q := q) h (fun _ => a.in_core hp)) hn
  refine ⟨(a.height_eq _ hp) ▸ hm, hx.symm ▸ live hm, ?_⟩
  intro u hu v hv
  rw [mem_singleton_iff.mp (hx.subset hu), mem_singleton_iff.mp (hx.subset hv)]

theorem placed_pair {y : M} (hs : a.parameter ∈ Ioo (0 : ℝ) 1)
    (hx : (a.sources : Set M) = {p, y}) (hn : p ≠ y)
    (he : B.projection a.parameter p = B.projection a.parameter y)
    (hp : regularSingle (A := B) a.parameter p) : G.Placed a := by
  have hi : Injective ![p, y] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim
  let q : B.multiple 2 := ⟨(a.parameter, ![p, y]), hi, by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | rfl⟩
  have eq : (a.sources : Set M) = range q.val.2 := by
    change _ = range ![p, y]
    rw [hx]
    ext z
    simp [or_comm]
  apply G.placed_of_list (q := q) hs rfl ⟨eq, hi⟩
  · intro _ _ h
    exact hp.elim (fun v => (h.regular_pair 0).2 v.1) (fun v => (h.regular_pair 0).1 v.1)
  · intro hm
    rw [← eq, hx]
    exact G.local_mixed (hm 0) (hm 1) hn he hp

end Setup

end

/-! ## Moving supports for the fifteen local movie changes -/

section

namespace Setup

variable (G : Setup B) {a : FlagConfiguration B}

theorem not_birth (h : BirthDeath.MorseHeight B s p) (hb : B.IsHeightBirthDeath s p) :
    False := by
  obtain ⟨v, hv, hn⟩ := null_vector hb
  apply hv
  obtain ⟨_, _, hi⟩ := h
  apply (isInvertible_iff_separatingLeft.mp hi) v
  intro w
  exact (hess ht B p s (mem_chart_target _ _) v w).trans (DFunLike.congr_fun hn w)

theorem place_fold (hb : ProtectedBranches B G.moving)
    (hs : a.parameter ∈ Ioo (0 : ℝ) 1) {sign : ℝ → Prop} (h : a.branchConfluence sign) :
    G.Placed a := by
  obtain ⟨p, hx, hp, _, _, α, hf, _⟩ := h
  apply G.placed_single hs hx _ (fun hm => G.local_fold hm hf)
  intro hc _ _ hn
  obtain ⟨β, ho⟩ := hb _ (Ioo_subset_Icc_self hs) p hc hp hn
  obtain ⟨e⟩ := change α β
  exact (e.ordinary ho).1 hf.1

theorem place_double (hs : a.parameter ∈ Ioo (0 : ℝ) 1) {cond : (V → ℝ) → Prop}
    (h : a.doubleConfluence cond) : G.Placed a := by
  obtain ⟨q, ht, hx, _, hi, d, hd, _⟩ := h
  apply G.placed_of_list hs ht hx
  · exact fun _ _ h => singular_pair d hd (h.fixed_rank le_rfl)
  · exact fun hm => G.local_doubleFold hm (singular_pair d hd) (ht.symm ▸ (hi 0).2)

theorem place_critical (hs : a.parameter ∈ Ioo (0 : ℝ) 1) {cond : (V → ℝ) → V → Prop}
    (h : a.mixedMorse true cond) : G.Placed a := by
  obtain ⟨p, hp, _, h⟩ := h
  rw [ite_eq_left rfl] at h
  exact G.placed_single hs h.1 (fun _ _ ht _ => ht.no_critical_branch 0 hp h.2.1)
    (fun hm => G.local_criticalBranch hm hp h.2.1)

theorem place_sheet (hs : a.parameter ∈ Ioo (0 : ℝ) 1) {cond : (V → ℝ) → V → Prop}
    (h : a.mixedMorse false cond)
    (hc : ∀ f x, cond f x → FlagDefinite f x ∨ FlagIndefinite f x) : G.Placed a := by
  obtain ⟨p, hp, hf, h⟩ := h
  rw [ite_eq_right (by decide : ¬false = true)] at h
  obtain ⟨y, hx, hn, he, hb, _⟩ := h
  exact G.placed_pair hs hx hn he (.inl ⟨hp, hb, hc _ _ hf⟩)

theorem placed (hb : ProtectedBranches B G.moving) (hs : a.parameter ∈ Ioo (0 : ℝ) 1)
    {i : ExceptionalKind} (h : a.IsExceptional i) (hi : i ≠ .distantExchange) :
    G.Placed a := by
  cases i with
  | branchConfluenceElliptic | branchConfluenceHyperbolic =>
    simp only [IsExceptional] at h
    exact G.place_fold hb hs h
  | doubleConfluenceElliptic | doubleConfluenceHyperbolic =>
    simp only [IsExceptional] at h
    exact G.place_double hs h
  | tripleConfluence =>
    obtain ⟨q, ht, hx, _, hp, d, hd, _⟩ := h
    have hf : ¬B.IsRegularMultipleAtTime q.val.1 q.val.2 :=
      fun hr => triple_time_regular hr d hd
    exact G.placed_of_list hs ht hx (fun _ _ h => hf (h.fixed_rank (by decide)))
      (fun hm => G.local_tripleFold hm hf hp)
  | tripleAtDoubleExtremum =>
    obtain ⟨q, ht, hx, he⟩ := h
    exact G.placed_of_list hs ht hx (fun _ _ h => no_frozen h he.containsDoubleExtremum)
      (fun hm => G.local_mm6 hm he.containsDoubleExtremum)
  | horizontalBranch =>
    obtain ⟨⟨p, hx, hp, _, α, hh⟩, _⟩ := h
    apply G.placed_single hs hx _ (fun hm => G.local_horizontal hm hh)
    intro hc _ _ hn
    obtain ⟨β, ho⟩ := hb _ (Ioo_subset_Icc_self hs) p hc hp hn
    obtain ⟨e⟩ := change α β
    exact (e.ordinary ho).2 hh.2.1
  | branchThroughSheet =>
    obtain ⟨p, y, hx, hn, he, hp, _, ⟨hc, _⟩, _, ⟨β, _, ht, hj⟩, _⟩ := h
    exact G.placed_pair hs hx hn he (.inr ⟨hp, hc, β, ht, hj⟩)
  | doubleHeightCusp =>
    obtain ⟨q, ht, hx, hp, d, hd⟩ := h
    apply G.placed_of_list hs ht hx
    · intro hc ho hh
      exact (ho.double d hc (hh.fixed_rank le_rfl)).elim (· hd.1) (· hd.2.1)
    · exact fun hm => G.local_cusp hm (ht.symm ▸ hp) d hd
  | quadruple =>
    obtain ⟨q, ht, hx, _⟩ := h
    apply G.placed_of_list hs ht hx _ G.local_quad
    intro _ _ h
    obtain ⟨m, y, hy, hinj, he, _⟩ := h
    exact m.generic.no_quadruple ⟨(0, y), hinj, he⟩ rfl hy
  | heightBirthDeath =>
    obtain ⟨p, hx, hp, _⟩ := h
    exact G.placed_single hs hx (fun hc h _ _ => not_birth (h.morse hc hp.1) hp)
      (fun hm => G.local_birth hm hp)
  | branchAtHeightExtremum | branchAtHeightSaddle => exact G.place_critical hs h
  | sheetAtHeightExtremum => exact G.place_sheet hs h (fun _ _ => Or.inl)
  | sheetAtHeightSaddle => exact G.place_sheet hs h (fun _ _ => Or.inr)
  | distantExchange => exact (hi rfl).elim

end Setup

end

end ExoticS4.Movie.EventEquations
