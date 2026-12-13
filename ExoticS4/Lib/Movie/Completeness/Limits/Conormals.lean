module

public import ExoticS4.Lib.Movie.Completeness.Limits.DoubleEvents

/-! # Limits of double extrema and their multipliers (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "W" => (V × ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Excluding horizontal double curves collapsing at critical branches -/

section

namespace Approach

variable {A : Approach G} {D L : Test} {a d e : A.Sheet}

open Chart

theorem nonnull_arc {l : Bool} {w : W} (hm : p ∈ (c j).source)
    (hk : B.MorseBranchKernelRegular s p) (hc : B.IsHeightCritical s p)
    (hz : boundary B j l ((s, c j p), r) = 0)
    (hs : LocusLow B j l ((s, c j p), r, w) = 0) : False := by
  let f := B.projection s ∘ (c j).symm
  let g := arc l (c j p) r w 0
  have h : ht (iteratedDeriv 2 (f ∘ g) 0) = 0 := congrArg (fun a => a.2.2) hs
  have he : g 0 = c j p := arc_zero _ _ _ _ _
  have hg : ContDiffAt ℝ ∞ g 0 := (smooth_arc _ _ _ _ _).contDiffAt
  have hf : ContDiffAt ℝ ∞ f (g 0) := by
    rw [he]
    exact smooth_projection B j s ((c j).map_source hm)
  have hv : fderiv ℝ g 0 1 = dir l r := (arc_velocity l (c j p) r w 0).deriv
  have hu := conormal_change hm ((critical_iff _ _ _).mp hc)
  have ha (u : V) : ht (fderiv ℝ f (c j p) u) = 0 := DFunLike.congr_fun hu u
  rw [deriv_two, acc_comp hg hf, he, hv, acc, map_add, ha] at h
  obtain ⟨v, ev⟩ := (change_bijective hm).2 (dir l r)
  have hn : v ≠ 0 := fun h => dir_ne l r (ev.symm.trans (by rw [h, map_zero]))
  have hd : B.projectedTangent s p v = 0 := by
    rw [first_change B s hm]
    exact (congrArg (atChart B.projection j s (c j p)).2.1 ev).trans hz
  apply kernel_nonnull hk hn hd
  rw [flagHessian, iteratedFDeriv_two_apply]
  apply (second_change hm hu v v).trans
  change ht ((atChart B.projection j s (c j p)).2.2 (transitionD p j v) (transitionD p j v)) = 0
  rw [ev]
  rw [add_zero] at h
  exact h

theorem not_critical_horizontal (hc : B.IsHeightCritical A.t a.center)
    (β : FlagBranchChart B A.t a.center) (hh : β.reduced.IsHorizontal) : False := by
  have hb := actual_branch β
  have hm := (G.tests.critical.2.1 _ A.interval _ a.core hc hb).1
  have ha : G.active A.t a.center := by
    by_contra hn
    obtain ⟨α, h⟩ := A.protected_charts _ A.interval _ a.core hb hn
    obtain ⟨e⟩ := change β α
    exact (e.ordinary h).2 hh.2.1
  obtain ⟨j, _, l, r, ⟨D⟩⟩ := G.resolve_point ha hb
  obtain ⟨d⟩ := change D.chart β
  obtain ⟨L, hL⟩ := D.timed (d.horizontal hh).1
  obtain ⟨e⟩ := change L.chart β
  exact nonnull_arc D.mem hm hc D.zero (Setup.horizontal_zero hL (e.horizontal hh).2.1)

end Approach

end

/-! ## Following actual R2 points in either order -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b d : A.Sheet}

open Chart

variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

/-- Two distinct sheets forming an ordinary R2 in each approaching slice (F l.587–601). -/
def Double (a b : A.Sheet) : Prop :=
  ∀ᶠ n in A.along, ∃ q : B.multiple 2, q.val = (A.time n, ![a.point n, b.point n]) ∧
    q.val.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, q.val.2 i ∈ B.core) ∧ regularDouble q

theorem Double.cross (h : Double a b) : Cross a b := by
  constructor
  · unfold Different
    filter_upwards [h] with n hn
    obtain ⟨q, hq, _⟩ := hn
    have ht := q.property.1.ne Fin.zero_ne_one
    rw [hq] at ht
    exact ht
  · unfold Same
    filter_upwards [h] with n hn
    obtain ⟨q, hq, _⟩ := hn
    have ht := q.property.2 0 1
    rw [hq] at ht
    exact ht

theorem Double.critical (h : Double a b) : CriticalPair a b (B.multiple 2) := by
  unfold CriticalPair Seen
  filter_upwards [h] with n hn
  obtain ⟨q, hq, _, _, _, D, hz, _⟩ := hn
  exact ⟨q, hq, D.chart, (jac_fibre D).eq_of_nhds.trans hz⟩

theorem Double.swap (h : Double a b) : Double b a := by
  unfold Double at *
  filter_upwards [h] with n hn
  obtain ⟨q, hq, hs, hc, hi, D, hz⟩ := hn
  let D' : FlagDoubleTimeChart B (reverse B q) :=
    ⟨permute (Equiv.swap 0 1) D.chart, D.time_eq⟩
  refine ⟨reverse B q, reverse_val hq, hs, fun i => hc (Equiv.swap 0 1 i),
    fun i => hi (Equiv.swap 0 1 i), D', ?_⟩
  exact (congrArg IsMorseDoubleHeight (permute_height (Equiv.swap 0 1) D.chart 0)).mpr hz

theorem fixed {q : B.multiple 2} (hr : B.IsRegularMultiple q) (d : FlagDoubleTimeChart B q) :
    B.IsRegularMultipleAtTime q.val.1 q.val.2 := by
  apply fixed_of_regular_time d.chart hr
  have he : d.chart.time =ᶠ[𝓝 0] fun z => q.val.1 + z.1 := d.time_eq
  rw [he.fderiv_eq, (hasFDerivAt_fst.const_add _).fderiv]
  exact fun hz => one_ne_zero (DFunLike.congr_fun hz east)

theorem Double.not_still (h : Double a b) {q : B.multiple 2}
    (he : q.val = (A.t, ![a.center, b.center]))
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2) :
    ¬B.IsTransverseStillPair q.val.1 q.val.2 := by
  obtain ⟨D⟩ := double_chart (p := q) hr
  have hz := h.critical.limit D.chart he Subset.rfl
  rw [(jac_fibre D).eq_of_nhds] at hz
  exact fun ht => (still_iff_fibre_ne D hr).mp ht hz

theorem Double.multipliers (h : Double a b) :
    ∀ᶠ n in A.along, ∃ x : Cov, ∀ i, (heightNormals x i).comp
      (B.projectedTangent (A.time n) (![a.point n, b.point n] i)) = 0 := by
  filter_upwards [h] with n hn
  obtain ⟨q, hq, hs, hc, _, D, hz, _⟩ := hn
  have hr := fixed (G.tests.multiples.2.2.1 1 le_rfl (by decide) q hs hc) D
  have hi := height_normals_of_singular hr fun ht => (still_iff_fibre_ne D hr).mp ht hz
  rw [hq] at hi
  exact hi

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)

open BranchJet

variable {B : FlagFamily M} {j p : M}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {l : ℕ}

open SmoothDiagramMovie.Motion FlagNormals EventEquations

variable {G : Setup B}

/-! ## Compactness of the conormal multiplier at fixed-time rank -/

section

namespace Approach

variable {A : Approach G} {L : Test} {a b : A.Sheet}

open Chart

variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem eval_limit {f : ℕ → X →L[ℝ] Y} {F : X →L[ℝ] Y} {x : ℕ → X} {y : X}
    (hf : Tendsto f A.along (𝓝 F)) (hx : Tendsto x A.along (𝓝 y)) :
    Tendsto (fun n => f n (x n)) A.along (𝓝 (F y)) := by
  have h : Continuous (fun z : (X →L[ℝ] Y) × X => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (hf.prodMk_nhds hx)

theorem Sheet.conormal_limit (a : A.Sheet) {x : ℕ → Cov} {u : Cov}
    (hx : Tendsto x A.along (𝓝 u))
    (he : ∀ᶠ n in A.along, (x n).comp (B.projectedTangent (A.time n) (a.point n)) = 0) :
    u.comp (B.projectedTangent A.t a.center) = 0 := by
  have hm := mem_chart_source V a.center
  have ht := a.slope_limit hm
  rw [slope_center] at ht
  refine ContinuousLinearMap.ext fun w => ?_
  have h := eval_limit hx (eval_limit ht (tendsto_const_nhds (x := w)))
  refine tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds ?_
  filter_upwards [he, a.source hm] with n hn hm
  exact DFunLike.congr_fun (conormal_change hm hn) w

theorem multiplier_limit {x : ℕ → Cov}
    (hr : B.IsRegularMultipleAtTime A.t ![a.center, b.center])
    (h : ∀ᶠ n in A.along, ∀ i, (heightNormals (x n) i).comp
      (B.projectedTangent (A.time n) (![a.point n, b.point n] i)) = 0) :
    ∃ y, Tendsto x A.along (𝓝 y) := by
  have hn : ∀ᶠ n in A.along, ((1 : ℝ), x n) ≠ 0 :=
    Eventually.of_forall fun _ he => one_ne_zero (congrArg Prod.fst he)
  obtain ⟨u, v, l, hu, hv, hl⟩ := unit_limit hn
  have he : ∀ᶠ n in A.along,
      ((v n).1 • ht - (v n).2).comp (B.projectedTangent (A.time n) (a.point n)) = 0 ∧
      (v n).2.comp (B.projectedTangent (A.time n) (b.point n)) = 0 := by
    filter_upwards [hl, h] with n hh he
    have h₁ : (1 : ℝ) = l n * (v n).1 := congrArg Prod.fst hh.2
    have h₂ : x n = l n • (v n).2 := congrArg Prod.snd hh.2
    have h₀ : (ht - x n).comp (B.projectedTangent (A.time n) (a.point n)) = 0 := he 0
    have h' : (x n).comp (B.projectedTangent (A.time n) (b.point n)) = 0 := he 1
    constructor
    · have eq (y : Dual) (he : l n • y = 0) : y = 0 := (smul_eq_zero.mp he).resolve_left hh.1
      apply eq
      rw [← smul_comp, smul_sub, smul_smul, ← h₁, one_smul, ← h₂, h₀]
    · rw [h₂, smul_comp] at h'
      exact (smul_eq_zero.mp h').resolve_left hh.1
  have ha := a.conormal_limit ((hv.fst_nhds.smul tendsto_const_nhds).sub hv.snd_nhds)
    (he.mono fun _ h => h.1)
  have hb := b.conormal_limit hv.snd_nhds (he.mono fun _ h => h.2)
  have hne : u.1 ≠ 0 := by
    intro hz
    rw [hz, zero_smul, zero_sub] at ha
    have ht := pair_zero hr (n := ![-u.2, u.2]) (by simp [Fin.sum_univ_two]) (by
      intro i
      fin_cases i
      · exact ha
      · exact hb)
    have h₀ : u = 0 := Prod.ext hz (congrFun ht 1)
    simp [h₀] at hu
  refine ⟨u.1⁻¹ • u.2, ((hv.fst_nhds.inv₀ hne).smul hv.snd_nhds).congr' ?_⟩
  filter_upwards [hl] with n hh
  have h₁ : (1 : ℝ) = l n * (v n).1 := congrArg Prod.fst hh.2
  have h₂ : x n = l n • (v n).2 := congrArg Prod.snd hh.2
  exact (congrArg (· • (v n).2) (inv_eq_of_mul_eq_one_left h₁.symm)).trans h₂.symm

end Approach

end

/-! ## Tracking a double extremum at a time-regular limit -/

section

namespace Approach

variable {A : Approach G} {a b e : A.Sheet}

open Chart

variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem Double.fits (h : Double a b) (hne : b.center ≠ a.center)
    (ha : G.active A.t a.center)
    (hr : B.IsRegularMultipleAtTime A.t ![a.center, b.center])
    (hc : ¬B.IsHeightCritical A.t a.center) (hd : ¬B.IsHeightCritical A.t b.center) :
    Fits a {a.center, b.center} := by
  let x : Fin 2 → A.Sheet := ![a, b]
  have hi : Injective fun i => (x i).center := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hne e).elim | exact (hne e.symm).elim
  obtain ⟨u, hu⟩ := choose_near h.multipliers
  obtain ⟨v, hv⟩ := multiplier_limit hr hu
  have ht (i : Fin 2) : Tendsto (fun n => heightNormals (u n) i) A.along
      (𝓝 (heightNormals v i)) :=
    ((continuous_apply i |>.comp smooth_heightNormals.continuous).tendsto v).comp hv
  have hu' : ∀ᶠ n in A.along, ∀ i,
      (heightNormals (u n) i).comp (B.projectedTangent (A.time n) ((x i).point n)) = 0 := by
    filter_upwards [hu] with n hn i
    fin_cases i
    · exact hn 0
    · exact hn 1
  have hm (i) := (x i).conormal_limit (ht i) (hu'.mono fun _ h => h i)
  have hz := height_normals_ne (y := fun i => (x i).center) (by
    intro i
    fin_cases i
    · exact hc
    · exact hd) hm
  choose j hj hs using fun i => G.covers _ (x i).core
  have hact (i) : G.active A.t (x i).center := by
    fin_cases i
    · exact ha
    · exact h.cross.same.tie.moving ha
  refine ⟨.double, ⟨x, j, u, v, hv, hj, hs, hi, hact, hz, ?_⟩, rfl, ?_⟩
  · filter_upwards [hu', h.cross.same, eventually_all.mpr fun i => (x i).source (hs i)]
      with n hu hp hm
    have hh : ∀ i l, B.projection (A.time n) ((x i).point n) =
        B.projection (A.time n) ((x l).point n) := by
      intro i l
      fin_cases i <;> fin_cases l <;> first | rfl | exact hp | exact hp.symm
    have h₁ := (Setup.zero_iff (k := 1) (x := fun i => (x i).point n) (j := j) hm).mpr hh
    exact Prod.ext h₁ (funext fun i => conormal_change (hm i) (hu i))
  · change range (fun i => (x i).center) = _
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

end Approach

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M}
local notation "north" => ((0, 1) : V)
variable {l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence EventEquations

variable {G : Setup B}

/-! ## Limit of the direction along the double curve -/

section

namespace Approach

variable {A : Approach G} {D : Test} {a b : A.Sheet}

open Chart

variable {R : Set (ℝ × (Fin 2 → M))} {x : R}

theorem Double.near_velocity (h : Double a b) :
    ∀ᶠ n in A.along, ∃ u : Fin 2 → V, u ≠ 0 ∧
      slope B b.center (A.time n, c b.center (b.point n)) (u 1) =
        slope B a.center (A.time n, c a.center (a.point n)) (u 0) ∧
      ht (slope B a.center (A.time n, c a.center (a.point n)) (u 0)) = 0 := by
  filter_upwards [h, a.source (mem_chart_source _ _), b.source (mem_chart_source _ _)]
    with n hn ha hb
  obtain ⟨q, hq, _, _, _, D, hz, _⟩ := hn
  let v := velocity D.chart north
  have hv : v ≠ 0 := vertical_velocity D
  have he := fixedD_ker (vertical_kernel D) 1
  have hh : ht (B.projectedTangent q.val.1 (q.val.2 0) (v 0)) = 0 :=
    (fibre_center D).symm.trans hz
  change B.projectedTangent q.val.1 (q.val.2 1) (v 1) =
    B.projectedTangent q.val.1 (q.val.2 0) (v 0) at he
  rw [hq] at he hh
  refine ⟨![transitionD (a.point n) a.center (v 0), transitionD (b.point n) b.center (v 1)],
    ?_, ?_, ?_⟩
  · intro h
    apply hv
    funext i
    fin_cases i
    · exact (change_bijective ha).1 ((congrFun h 0).trans (map_zero _).symm)
    · exact (change_bijective hb).1 ((congrFun h 1).trans (map_zero _).symm)
  · exact (first_change B _ hb (v 1)).symm.trans (he.trans (first_change B _ ha (v 0)))
  · exact (congrArg ht (first_change B _ ha (v 0)).symm).trans hh

theorem Double.tangent (h : Double a b) :
    ∃ (u : Fin 2 → V) (v : ℕ → V), u ≠ 0 ∧ Tendsto v A.along (𝓝 (u 0)) ∧
      B.fixedD A.t ![a.center, b.center] u = 0 ∧
      ∀ᶠ n in A.along, ht (slope B a.center (A.time n, c a.center (a.point n)) (v n)) = 0 := by
  obtain ⟨x, hx⟩ := choose_near h.near_velocity
  obtain ⟨u, v, l, hu, hv, hl⟩ := unit_limit (hx.mono fun _ h => h.1)
  have he : ∀ᶠ n in A.along,
      slope B b.center (A.time n, c b.center (b.point n)) (v n 1) =
        slope B a.center (A.time n, c a.center (a.point n)) (v n 0) ∧
      ht (slope B a.center (A.time n, c a.center (a.point n)) (v n 0)) = 0 := by
    filter_upwards [hx, hl] with n hx hl
    obtain ⟨_, h₁, h₂⟩ := hx
    rw [hl.2, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul] at h₁
    rw [hl.2, Pi.smul_apply, map_smul, map_smul] at h₂
    exact ⟨smul_right_injective Q hl.1 h₁, (smul_eq_zero.mp h₂).resolve_left hl.1⟩
  have ht (i : Fin 2) := ((continuous_apply i).tendsto u).comp hv
  have h₀ := a.slope_limit (mem_chart_source _ _)
  have h₁ := b.slope_limit (mem_chart_source _ _)
  rw [slope_center] at h₀ h₁
  have heq := tendsto_nhds_unique_of_eventuallyEq (eval_limit h₁ (ht 1))
    (eval_limit h₀ (ht 0)) (he.mono fun _ h => h.1)
  refine ⟨u, _, fun h => by simp [h] at hu, ht 0, ?_, he.mono fun _ h => h.2⟩
  funext i
  fin_cases i
  rw [fixedD_apply]
  exact sub_eq_zero.mpr heq

end Approach

end

/-! ## A height-critical point cannot tie with a nearby double extremum -/

section

namespace Approach

variable {A : Approach G} {a b d : A.Sheet}

open Chart

theorem Critical.no_double_tie (h : Critical a) (hd : Double b d) (hc : b.center = a.center)
    (hne : Different a b) (ht : Tie a b) : False := by
  have hb : B.IsHeightCritical A.t b.center := hc.symm ▸ h.limit
  by_cases he : d.center = b.center
  · obtain ⟨β⟩ := (classified (hd.cross.branch he)).charts
    exact not_critical_horizontal hb β (hd.critical.horizontal hd.cross he β)
  have ha := hd.cross.moving he (.inr hb)
  have hm : BirthDeath.MorseHeight B A.t a.center := by
    apply h.classify.resolve_right
    intro h₀
    obtain ⟨i, hi⟩ := G.local_birth ha (show B.IsHeightBirthDeath A.t b.center from hc.symm ▸ h₀)
    exact he (G.full_support hi i.count (A.transverse.separated.sheet i)
      (hd.cross.same.tie.moving ha) (by rintro q rfl; exact hd.cross.same.limit.symm))
  let q : B.multiple 2 := ⟨_, pair_mem (Ne.symm he) hd.cross.same.limit⟩
  have hq := G.tests.critical.2.2 q A.interval (Cross.core (a := b) (b := d) rfl) hb
  obtain ⟨u, v, hu, hv, hz, hv'⟩ := hd.tangent
  have hn : flagHessian (B.heightInChart b.center A.t) (c b.center b.center) (u 0) ≠ 0 :=
    hq.tangent_hessian u hu hz
  rw [hc] at hn hv'
  exact h.gap hm hc hne ht hv hn hv'

theorem Branch.critical (h : ∀ᶠ n in A.along,
    Nonempty (FlagBranchChart B (A.time n) (a.point n))) :
    CriticalPair a a (closure (B.multiple 2)) := by
  unfold CriticalPair Seen
  filter_upwards [h] with n hn
  obtain ⟨β⟩ := hn
  refine ⟨⟨_, β.on_diagonal⟩, Prod.ext rfl (funext fun i => by fin_cases i <;> rfl),
    β.signed, ?_⟩
  rw [(signed_jac β).eq_of_nhds]
  simp

end Approach

end

end ExoticS4.Movie.EventLimits
