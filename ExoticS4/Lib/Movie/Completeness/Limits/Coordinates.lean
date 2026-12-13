module

public import ExoticS4.Lib.Movie.Completeness.Limits.Sheets
public import ExoticS4.Lib.Movie.ConfluenceHeightExclusion
public import ExoticS4.Lib.Movie.MM9HeightExclusion

/-! # Limits of incidence charts and double-height cusps (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily ProjectionRank BranchJet

variable {j : M} {r : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m l : ℕ}

/-! ## Expressing approaching incidences in a single stratum chart -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))} {q : L}
variable {ι' : Type*} {l' : Filter ι'} {F : ι' → ℝ × (Fin k → M)}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem parametrize (d : FlagStratumChart L q X) (ht : Tendsto F l' (𝓝 q.val))
    (hm : ∀ᶠ i in l', F i ∈ L) :
    ∃ z : ι' → X, Tendsto z l' (𝓝 0) ∧
      ∀ᶠ i in l', z i ∈ d.chart.source ∧ (d.chart (z i)).val = F i := by
  classical
  let g (i : ι') : L := if h : F i ∈ L then ⟨F i, h⟩ else q
  have he : ∀ᶠ i in l', (g i).val = F i := hm.mono fun i hi => by simp [g, hi]
  have hg : Tendsto g l' (𝓝 q) :=
    tendsto_subtype_rng.mpr (ht.congr' (he.mono fun _ h => h.symm))
  have hq : q ∈ d.chart.target := by
    simpa only [d.centered] using d.chart.map_source d.zero_mem
  have hv : d.chart.symm q = 0 := by
    simpa only [d.centered] using d.chart.left_inv d.zero_mem
  refine ⟨d.chart.symm ∘ g, ?_, ?_⟩
  · simpa only [hv] using ((d.chart.symm.continuousAt hq).tendsto.comp hg)
  · filter_upwards [he, hg.eventually_mem (d.chart.open_target.mem_nhds hq)] with i hi hw
    exact ⟨d.chart.map_target hw, (congrArg Subtype.val (d.chart.right_inv hw)).trans hi⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem tends (d : FlagStratumChart L q X) :
    Tendsto (fun u => (d.chart u).val) (𝓝 0) (𝓝 q.val) := by
  simpa only [Function.comp_def, d.centered] using
    (continuousAt_subtypeVal.comp (d.chart.continuousAt d.zero_mem)).tendsto

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem in_source (d : FlagStratumChart L q X) {j : Fin k → M}
    (hm : ∀ i, q.val.2 i ∈ (c (j i)).source) :
    ∀ᶠ u in 𝓝 0, ∀ i, (d.chart u).val.2 i ∈ (c (j i)).source :=
  eventually_all.mpr fun i => ((continuous_apply i |>.comp continuous_snd).tendsto _
    |>.comp (tends d)).eventually_mem ((c (j i)).open_source.mem_nhds (hm i))

theorem arbitrary_coordinates (d : FlagStratumChart L q X) {j : Fin k → M}
    (hm : ∀ i, q.val.2 i ∈ (c (j i)).source) :
    ContDiffAt ℝ ∞ (fun u => coords j (d.chart u).val) 0 ∧
    Injective (fderiv ℝ (fun u => coords j (d.chart u).val) 0) := by
  let a := q.val.2
  let F (l : Fin k → M) (u : X) := coords l (d.chart u).val
  have H {i l : Fin k → M} (h : ∀ m, q.val.2 m ∈ (c (i m)).source)
      (h' : ∀ m, q.val.2 m ∈ (c (l m)).source) :
      ContDiffAt ℝ ∞ (coords l ∘ back i) (F i 0) ∧
        (coords l ∘ back i) ∘ F i =ᶠ[𝓝 0] F l := by
    constructor
    · unfold F
      rw [d.centered]
      exact change_smooth h h'
    · filter_upwards [in_source d h] with u hu
      exact congrArg (coords l) (back_coords hu)
  have ha (i) : q.val.2 i ∈ (c (a i)).source := mem_chart_source _ _
  obtain ⟨h₁, h₂⟩ := H ha hm
  have hf : ContDiffAt ℝ ∞ (F j) 0 :=
    (h₁.comp 0 (show ContDiffAt ℝ ∞ (F a) 0 from d.smooth)).congr_of_eventuallyEq h₂.symm
  refine ⟨hf, fun v w hv => d.immersion ?_⟩
  obtain ⟨h₃, h₄⟩ := H hm ha
  change fderiv ℝ (F a) 0 v = fderiv ℝ (F a) 0 w
  rw [← h₄.fderiv_eq, fderiv_comp _ (h₃.differentiableAt (by simp))
    (hf.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hv]

end Chart

end

/-! ## Differentiable changes of coordinates at nearby incidences -/

section

namespace Chart

local notation "Actual" => (ℝ × (Fin k → M))
variable {L R : Set (ℝ × (Fin k → M))} {q : L} {r' : R}

/-- The old coordinates of a chart centred at a nearby incidence.
The underlying subset may be smaller, for example the distinct pairs
inside the signed closure (F l.587–601). -/
structure Transition (d : FlagStratumChart L q X) (z : X)
    (e : FlagStratumChart R r' Y) where
  /-- Change of parameters to the fixed chart at the limit. -/
  map : Y → X
  center : map 0 = z
  smooth : ContDiffAt ℝ 2 map 0
  immersion : Injective (fderiv ℝ map 0)
  agrees : ∀ᶠ u in 𝓝 0, (d.chart (map u)).val = (e.chart u).val

variable [FiniteDimensional ℝ X]

theorem transitions (d : FlagStratumChart L q X) :
    ∀ᶠ z in 𝓝 0, ∀ (R : Set Actual) (r : R) (e : FlagStratumChart R r Y),
      R ⊆ L → r.val = (d.chart z).val → Nonempty (Transition d z e) := by
  let j := q.val.2
  let F u := coords j (d.chart u).val
  have hs : ContDiffAt ℝ ∞ F 0 := d.smooth
  have hi : Injective (fderiv ℝ F 0) := d.immersion
  obtain ⟨ρ, hρ, ret⟩ := exists_smooth_local_leftInverse hs hi
  have h₁ : ContDiffAt ℝ 2 F 0 := hs.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 ρ (F 0) := hρ.of_le (by simp)
  filter_upwards [d.chart.open_source.eventually_mem d.zero_mem,
    in_source d (j := j) (fun _ => mem_chart_source _ _), ret.eventuallyEq_nhds,
    h₁.eventually (by simp), hs.continuousAt.eventually (h₂.eventually (by simp))]
    with z hz hj hr hf hρ'
  intro R r e hl he
  let g u := coords j (e.chart u).val
  have hg : ContDiffAt ℝ ∞ g 0 ∧ Injective (fderiv ℝ g 0) :=
    arbitrary_coordinates e (j := j) (by rw [he]; exact hj)
  have h₀ : g 0 = F z := by unfold g F; rw [e.centered, he]
  let f := ρ ∘ g
  have hf₀ : f 0 = z := (congrArg ρ h₀).trans hr.eq_of_nhds
  have sm : ContDiffAt ℝ 2 f 0 := (h₀.symm ▸ hρ' : ContDiffAt ℝ 2 ρ (g 0)).comp 0
    (hg.1.of_le (by simp))
  let w (u : Y) : L := ⟨(e.chart u).val, hl (e.chart u).property⟩
  have hw : w 0 = d.chart z := Subtype.ext (by unfold w; rw [e.centered]; exact he)
  have hy : w 0 ∈ d.chart.target := hw.symm ▸ d.chart.map_source hz
  have hD : ContinuousAt w 0 := by
    have hh := continuousAt_subtypeVal.comp (e.chart.continuousAt e.zero_mem)
    apply tendsto_subtype_rng.mpr
    exact hh
  have hd : Tendsto (d.chart.symm ∘ w) (𝓝 0) (𝓝 z) := by
    have h := ((d.chart.symm.continuousAt hy).comp hD).tendsto
    simpa only [Function.comp_apply, hw, d.chart.left_inv hz] using h
  have ha : ∀ᶠ u in 𝓝 0, (d.chart (f u)).val = (e.chart u).val := by
    filter_upwards [hd.eventually hr, hD.eventually (d.chart.eventually_right_inverse hy)]
      with u hu he
    have h : f u = d.chart.symm (w u) :=
      (congrArg (fun x : L => ρ (coords j x.val)) he.symm).trans hu
    rw [h, he]
  refine ⟨⟨f, hf₀, sm, ?_, ha⟩⟩
  have eq : F ∘ f =ᶠ[𝓝 0] g := ha.mono fun u h => congrArg (coords j) h
  have ht : DifferentiableAt ℝ F (f 0) := by rw [hf₀]; exact hf.differentiableAt (by decide)
  intro v u h
  apply hg.2
  rw [← eq.fderiv_eq, fderiv_comp _ ht (sm.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

end Chart

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily ProjectionRank BranchJet

variable {B : FlagFamily M} {j : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration EventEquations

/-! ## Critical and degenerate points of a two-dimensional flag -/

section

namespace Chart

variable {L : Set (ℝ × (Fin k → M))}

open BranchJet.Change

variable {F H f : V → V} {z : V}

/-- Jacobian of the time and height map in the current chart (F l.587–601). -/
def jac (F : V → V) (z : V) := Change.det (fderiv ℝ F z)

/-- Criticality on the fixed-time leaf together with loss of regularity
of the time and Jacobian equations. This includes critical time
as well as degenerate critical height (F l.587–601). -/
def Singular (F : V → V) (z : V) : Prop :=
  jac F z = 0 ∧ ∃ v ≠ 0, (fderiv ℝ F z v).1 = 0 ∧ fderiv ℝ (jac F) z v = 0

theorem det_ne {D : V →L[ℝ] V} (hi : Injective D) : Change.det D ≠ 0 := by
  let h := HasLeftInverse.of_injective_of_finiteDimensional hi
  have e : h.leftInverse.comp D = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext h.leftInverse_leftInverse
  have hz := det_comp h.leftInverse D
  rw [e] at hz
  intro h
  rw [h, mul_zero] at hz
  norm_num [Change.det] at hz

theorem jac_differentiable (hs : ContDiffAt ℝ 2 F z) :
    DifferentiableAt ℝ (jac F) z := by
  have h := hs.fderiv_right (m := 1) (by norm_num)
  have a := h.clm_apply (contDiffAt_const («c» := east))
  have b := h.clm_apply (contDiffAt_const («c» := north))
  exact ((a.fst.mul b.snd).sub (b.fst.mul a.snd)).differentiableAt one_ne_zero

theorem stationary {F : V → V} (ht : ∀ v, (fderiv ℝ F z v).1 = 0) :
    Singular F z := by
  refine ⟨by simp [jac, Change.det, ht], ?_⟩
  have hn : ¬Injective (fderiv ℝ (jac F) z) := by
    intro h
    have d := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (jac F) z).toLinearMap) h
    simp [FlagSourcePlane, Module.finrank_prod] at d
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v, hv, hne⟩ := hn
  exact ⟨v, hne, ht v, hv⟩

theorem jac_change (hf : ContDiffAt ℝ 2 f z) (hs : ContDiffAt ℝ 2 F (f z))
    (he : H =ᶠ[𝓝 z] F ∘ f) :
    jac H =ᶠ[𝓝 z] jac F ∘ f * jac f := by
  filter_upwards [he.fderiv (𝕜 := ℝ), hf.eventually (by simp),
    hf.continuousAt.eventually (hs.eventually (by simp))] with x he hg hF
  simp only [jac, Pi.mul_apply, Function.comp_apply]
  rw [he, fderiv_comp _ (hF.differentiableAt (by decide))
    (hg.differentiableAt (by decide)), det_comp]

theorem jac_zero (hf : ContDiffAt ℝ 2 f z) (hi : Injective (fderiv ℝ f z))
    (hs : ContDiffAt ℝ 2 F (f z)) (he : H =ᶠ[𝓝 z] F ∘ f) (hj : jac H z = 0) :
    jac F (f z) = 0 :=
  (mul_eq_zero.mp ((jac_change hf hs he).eq_of_nhds.symm.trans hj)).resolve_right (det_ne hi)

theorem singular_change (hf : ContDiffAt ℝ 2 f z) (hi : Injective (fderiv ℝ f z))
    (hs : ContDiffAt ℝ 2 F (f z)) (he : H =ᶠ[𝓝 z] F ∘ f)
    (h : Singular H z) : Singular F (f z) := by
  obtain ⟨hj, v, hv, ht, hd⟩ := h
  have hz := jac_zero hf hi hs he hj
  refine ⟨hz, fderiv ℝ f z v, fun hh => hv (hi (hh.trans (map_zero _).symm)), ?_, ?_⟩
  · rwa [he.fderiv_eq, fderiv_comp _ (hs.differentiableAt (by decide))
      (hf.differentiableAt (by decide))] at ht
  · have h₁ := (jac_differentiable hs).hasFDerivAt.comp z
      (hf.differentiableAt (by decide)).hasFDerivAt
    have h₂ := h₁.mul (jac_differentiable hf).hasFDerivAt
    rw [(jac_change hf hs he).fderiv_eq, h₂.fderiv] at hd
    simp only [Function.comp_apply, hz, zero_smul, zero_add, smul_apply, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (det_ne hi)

end Chart

end

/-! ## Transfer of singular flags to the chart at the limit -/

section

namespace Chart

variable {L R : Set (ℝ × (Fin k → M))} {q : L}

open BranchJet.Change

variable {F f : V → V} {z : V}

/-- Time and the physical height in a chart on a two-sheet incidence
set or its signed closure (F l.587–601). -/
def flag {L : Set (ℝ × (Fin 2 → M))} {q : L} (B : FlagFamily M)
    (d : FlagStratumChart L q V) (z : V) : V := (d.time z, d.height B 0 z)

variable {L₂ R₂ : Set (ℝ × (Fin 2 → M))} {x : L₂} {y : R₂} {d : FlagStratumChart L₂ x V}
  {e : FlagStratumChart R₂ y V}

theorem smooth_flag (B : FlagFamily M) (d : FlagStratumChart L₂ x V) :
    ContDiffAt ℝ ∞ (flag B d) 0 := by
  refine d.smooth.fst.prodMk ?_
  let a := x.val.2
  let f (u : ℝ × (Fin 2 → V)) := (B.projectionInSourceCharts a u 0).2.2
  have hs : ContDiffAt ℝ ∞ f (coords a (d.chart 0).val) := by
    rw [d.centered]
    exact (B.contDiffAt_projectionInSourceCharts x.val.1 a 0).snd.snd
  refine (hs.comp 0 (show ContDiffAt ℝ ∞ (fun u => coords a (d.chart u).val) 0 from
    d.smooth)).congr_of_eventuallyEq ?_
  filter_upwards [in_source d (j := a) (fun i => mem_chart_source _ _)] with u hu
  exact congrArg (fun y : ℝ × (Fin 2 → M) => B.height y.1 (y.2 0)) (back_coords hu).symm

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem flag_time {z : V} (hs : DifferentiableAt ℝ (flag B d) z) (v : V) :
    (fderiv ℝ (flag B d) z v).1 = fderiv ℝ d.time z v :=
  DFunLike.congr_fun hs.hasFDerivAt.fst.fderiv.symm v

theorem critical_time (B : FlagFamily M) (d : FlagStratumChart L₂ x V)
    (ht : fderiv ℝ d.time 0 = 0) : Singular (flag B d) 0 :=
  stationary fun v => (flag_time ((smooth_flag B d).differentiableAt (by simp)) v).trans
    (DFunLike.congr_fun ht v)

namespace Transition

variable (u : Transition d z e)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem relates (B : FlagFamily M) : flag B e =ᶠ[𝓝 0] flag B d ∘ u.map :=
  u.agrees.mono fun _ h => congrArg (fun q => (q.1, B.height q.1 (q.2 0))) h.symm

include u

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem carries (hs : ContDiffAt ℝ 2 (flag B d) z) (h : Singular (flag B e) 0) :
    Singular (flag B d) z := by
  rw [← u.center] at hs ⊢
  exact singular_change u.smooth u.immersion hs (u.relates B) h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem critical (hs : ContDiffAt ℝ 2 (flag B d) z) (h : jac (flag B e) 0 = 0) :
    jac (flag B d) z = 0 := by
  rw [← u.center] at hs ⊢
  exact jac_zero u.smooth u.immersion hs (u.relates B) h

end Transition

theorem isolated_flag (B : FlagFamily M) (d : FlagStratumChart L₂ x V)
    (hs : ∀ᶠ z in 𝓝 0, Singular (flag B d) z → z = 0) :
    ∀ᶠ z in 𝓝 0, ∀ (R : Set (ℝ × (Fin 2 → M))) (r : R) (e : FlagStratumChart R r V),
      R ⊆ L₂ → r.val = (d.chart z).val → Singular (flag B e) 0 → z = 0 := by
  have hf : ContDiffAt ℝ 2 (flag B d) 0 := (smooth_flag _ _).of_le (by simp)
  filter_upwards [hs, hf.eventually (by simp), transitions (Y := V) d] with z hz hf ht
  intro R r e hR he h
  obtain ⟨u⟩ := ht R r e hR he
  exact hz (u.carries hf h)

end Chart

end

end ExoticS4.Movie.EventLimits

namespace ExoticS4.Movie.EventLimits

open Set Function Filter
open scoped Manifold ContDiff Topology
open TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets CriticalProjection FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

open FlagConfiguration FlagNormals EventEquations

/-! ## Singularity equations in fixed-time coordinates -/

section

namespace Chart

open BranchJet.Change

variable {H f : V → V} {z : V} {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

theorem near_inj [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {f : X → Y} {x : X}
    (hs : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨ρ, _, hr⟩ := exists_smooth_local_leftInverse hs hi
  exact ⟨_, hr, fun u hu v hv he => (show ρ (f u) = u from hu).symm.trans
    ((congrArg ρ he).trans hv)⟩

theorem pair_inj {g h : V → ℝ} {x : V}
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x)
    (hi : ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ h x v = 0 → v = 0) :
    ∃ U ∈ 𝓝 x, InjOn (fun z => (g z, h z)) U := by
  apply near_inj (hg.prodMk hh)
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [((hg.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hh.differentiableAt (by simp)).hasFDerivAt).fderiv] at hv
  exact hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv)

theorem normalized (D : FlagDoubleTimeChart B q₂) :
    ∀ᶠ z in 𝓝 0, ∀ v, fderiv ℝ (flag B D.chart) z v =
      (v.1, fderiv ℝ (D.chart.height B 0) z v) := by
  have he : D.chart.time =ᶠ[𝓝 0] fun z => q₂.val.1 + z.1 := D.time_eq
  filter_upwards [eventually_eventually_nhds.mpr he, (D.contDiffAt_height.of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz hs
  have ht : HasFDerivAt D.chart.time (fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst.const_add q₂.val.1).congr_of_eventuallyEq hz
  intro v
  unfold flag
  rw [(ht.prodMk (hs.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem jac_fibre (D : FlagDoubleTimeChart B q₂) :
    jac (flag B D.chart) =ᶠ[𝓝 0] fibre (D.chart.height B 0) := by
  filter_upwards [normalized D, fibre_eq D.contDiffAt_height] with z hz hs
  simp [jac, Change.det, hz, hs]

theorem singular_iff (D : FlagDoubleTimeChart B q₂) :
    ∀ᶠ z in 𝓝 0, Singular (flag B D.chart) z ↔
      fibre (D.chart.height B 0) z = 0 ∧ fibre (fibre (D.chart.height B 0)) z = 0 := by
  filter_upwards [normalized D, jac_fibre D, (jac_fibre D).fderiv (𝕜 := ℝ),
    fibre_eq (smooth_fibre D.contDiffAt_height)] with z hh hz hd he
  unfold Singular
  rw [hz, hd, he]
  simp only [hh, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨v, hv, h₁, h₂⟩
    rw [compose_row _ v, h₁, zero_mul, zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left fun h => hv (Prod.ext h₁ h)
  · exact fun h => ⟨north, by simp, rfl, h⟩

theorem second_fibre (H : V → ℝ) :
    fibre (fibre H) 0 = iteratedDeriv 2 (fun r => H (0, r)) 0 := by
  simp [fibre, iteratedDeriv_succ]

end Chart

end

/-! ## Isolation of cusps on ordinary double curves -/

section

namespace Chart

open BranchJet.Change

variable {H : V → V} {z : V} {q₂ : B.multiple 2} {D : FlagDoubleTimeChart B q₂}

theorem cusp_local {H : V → ℝ} (hs : ContDiffAt ℝ ∞ H 0) (hc : IsDoubleHeightCusp H) :
    ∀ᶠ z in 𝓝 0, fibre H z = 0 → fibre (fibre H) z = 0 → z = 0 := by
  have h₁ := smooth_fibre hs
  have h₂ := smooth_fibre h₁
  have he : fderiv ℝ (fibre H) 0 east ≠ 0 := by
    intro h
    exact hc.2.2.2 ((DFunLike.congr_fun
      (fderiv_slice_left (h₁.differentiableAt (by simp))) 1).trans h)
  have hn : fderiv ℝ (fibre H) 0 north = 0 := by
    rw [← (fibre_eq h₁).eq_of_nhds, second_fibre]
    exact hc.2.1
  have h₃ : fderiv ℝ (fibre (fibre H)) 0 north ≠ 0 := by
    rw [← (fibre_eq h₂).eq_of_nhds]
    simpa [fibre, iteratedDeriv_succ] using hc.2.2.1
  obtain ⟨U, hU, hi⟩ := pair_inj h₁ h₂ fun v hv hw => by
    rw [compose_row _ v, hn, mul_zero, add_zero] at hv
    have h := (mul_eq_zero.mp hv).resolve_right he
    rw [compose_row _ v, h, zero_mul, zero_add] at hw
    exact Prod.ext h ((mul_eq_zero.mp hw).resolve_right h₃)
  filter_upwards [hU] with z hz h k
  exact hi hz (mem_of_mem_nhds hU) (Prod.ext (h.trans hc.1.symm)
    (k.trans ((second_fibre H).trans hc.2.1).symm))

theorem cusp_singular (hc : IsDoubleHeightCusp (D.chart.height B 0)) :
    Singular (flag B D.chart) 0 :=
  (singular_iff D).self_of_nhds.mpr ⟨hc.1, (second_fibre _).trans hc.2.1⟩

theorem fixed_isolated (h : FrozenSheets.GoodHeight D ∨
    IsDoubleHeightCusp (D.chart.height B 0)) :
    ∀ᶠ z in 𝓝 0, Singular (flag B D.chart) z → z = 0 := by
  have hs := D.contDiffAt_height
  rcases h with (h | h)|h
  · have hn : fibre (D.chart.height B 0) 0 ≠ 0 := h
    filter_upwards [singular_iff D, (smooth_fibre hs).continuousAt.eventually_ne hn]
      with z hz he h
    exact (he (hz.mp h).1).elim
  · rw [← second_fibre] at h
    filter_upwards [singular_iff D, (smooth_fibre (smooth_fibre hs)).continuousAt.eventually_ne h]
      with z hz he h
    exact (he (hz.mp h).2).elim
  · filter_upwards [singular_iff D, cusp_local hs h] with z hz hc h
    exact hc (hz.mp h).1 (hz.mp h).2

theorem fixed_unique (h : FrozenSheets.GoodHeight D ∨
    IsDoubleHeightCusp (D.chart.height B 0)) :
    ∃ U ∈ 𝓝 (0 : V), InjOn (flag B D.chart) {z ∈ U | jac (flag B D.chart) z = 0} := by
  let H := D.chart.height B 0
  have hs : ContDiffAt ℝ ∞ H 0 := D.contDiffAt_height
  suffices ∃ U ∈ 𝓝 (0 : V), InjOn (fun z => (z.1, H z)) {z ∈ U | fibre H z = 0} by
    obtain ⟨U, hU, hi⟩ := this
    have hf := (jac_fibre D).and D.time_eq
    refine ⟨{z | z ∈ U ∧ jac (flag B D.chart) z = fibre H z ∧
      D.chart.time z = q₂.val.1 + z.1}, (eventually_mem_set.mpr hU).and hf, ?_⟩
    rintro x ⟨⟨hx, hjx, htx⟩, hzx⟩ y ⟨⟨hy, hjy, hty⟩, hzy⟩ he
    have ht : D.chart.time x = D.chart.time y := (by have h := congrArg Prod.fst he; exact h)
    rw [htx, hty] at ht
    exact hi ⟨hx, hjx.symm.trans hzx⟩ ⟨hy, hjy.symm.trans hzy⟩
      (Prod.ext (add_left_cancel ht) (by have h := congrArg Prod.snd he; exact h))
  rcases h with (h | h)|h
  · have hn : fibre H 0 ≠ 0 := h
    exact ⟨{z | fibre H z ≠ 0}, (smooth_fibre hs).continuousAt.eventually_ne hn,
      fun _ h => (h.1 h.2).elim⟩
  · rw [← second_fibre, (fibre_eq (smooth_fibre hs)).eq_of_nhds] at h
    obtain ⟨U, hU, hi⟩ := pair_inj (contDiffAt_fst (𝕜 := ℝ)) (smooth_fibre hs) fun v hv hw => by
      rw [hasFDerivAt_fst.fderiv] at hv
      change v.1 = 0 at hv
      rw [compose_row _ v, hv, zero_mul, zero_add] at hw
      exact Prod.ext hv ((mul_eq_zero.mp hw).resolve_right h)
    exact ⟨U, hU, fun _ hx _ hy he => hi hx.1 hy.1
      (Prod.ext (by have h := congrArg Prod.fst he; exact h) (hx.2.trans hy.2.symm))⟩
  · obtain ⟨U, hU, hu⟩ := D.eventually_injOn_critical_height h
    have h₁ : Tendsto Prod.fst (𝓝 (0 : V)) (𝓝 (0 : ℝ)) := continuousAt_fst
    have h₂ : Tendsto Prod.snd (𝓝 (0 : V)) (𝓝 (0 : ℝ)) := continuousAt_snd
    refine ⟨_, (h₁.eventually hu).and (h₂.eventually_mem hU), ?_⟩
    rintro ⟨s, x⟩ ⟨⟨hi, hx⟩, hfx⟩ ⟨t, y⟩ ⟨⟨_, hy⟩, hfy⟩ he
    have ht : s = t := (by have h := congrArg Prod.fst he; exact h)
    subst t
    exact Prod.ext rfl (hi ⟨hx, hfx⟩ ⟨hy, hfy⟩ (by have h := congrArg Prod.snd he; exact h))

end Chart

end

end ExoticS4.Movie.EventLimits
