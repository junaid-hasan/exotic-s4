module

public import ExoticS4.Lib.Movie.Completeness.Branches.Transition
public import ExoticS4.Lib.Movie.FlagReducedJets

/-! # Time and the signed source curve at the boundary (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
local notation "Locus" => (ℝ × (Fin 2 → V))
variable {f : S → Q} {b : Bool} {x : T} {n : Cov}
local notation "tuple" => (fun a : M => tupleCharts (fun _ : Fin 2 => a))
variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)

/-! ## The boundary derivative and the fixed-time branch equation -/

section

theorem fixed_derivative (B : FlagFamily M) (j : M) (b : Bool) (s r : ℝ)
    {z : V} (hm : z ∈ (c j).target) :
    fderiv ℝ (fixed B j b s) (z, r) =
      (fderiv ℝ (boundary B j b) ((s, z), r)).comp vertical := by
  let g (w : W) := ((s, w.1), w.2)
  have d : HasFDerivAt g vertical (z, r) := by
    have ev : vertical = ((0 : W →L[ℝ] ℝ).prod (fst ℝ V ℝ)).prod (snd ℝ V ℝ) := by
      exact ContinuousLinearMap.ext fun v => rfl
    rw [ev]
    exact ((hasFDerivAt_const s _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  exact (((smooth_boundary B j b (x := g (z, r)) hm).differentiableAt (by simp)).hasFDerivAt.comp
    (f := g) (z, r) d).fderiv

theorem fixed_iff {z : V} (hm : z ∈ (c j).target)
    (hr : Surjective (fderiv ℝ (boundary B j b) ((s, z), r)))
    {v : T} (hv : v ≠ 0) (hz : fderiv ℝ (boundary B j b) ((s, z), r) v = 0) :
    Surjective (fderiv ℝ (fixed B j b s) (z, r)) ↔ time v ≠ 0 := by
  rw [fixed_derivative _ _ _ _ _ hm]
  let L := fderiv ℝ (boundary B j b) ((s, z), r)
  have e (w : T) (h : time w = 0) : vertical (w.1.2, w.2) = w :=
    Prod.ext (Prod.ext (Eq.symm h) rfl) rfl
  constructor
  · intro h he
    have hi : Injective (L.comp vertical) :=
      ((isInvertible_iff_surjective_of_finrank_eq
        (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr h).injective
    have h₀ : (v.1.2, v.2) = (0 : W) := hi (by
      rw [map_zero, ContinuousLinearMap.comp_apply, e v he]; exact hz)
    exact hv ((e v he).symm.trans ((congrArg vertical h₀).trans (map_zero _)))
  · intro ht y
    obtain ⟨u, hu⟩ := hr y
    let w := u - (time u / time v) • v
    have h : time w = 0 := by
      unfold w
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
    refine ⟨(w.1.2, w.2), ?_⟩
    rw [ContinuousLinearMap.comp_apply, e w h]
    unfold w
    rw [map_sub, map_smul, hz, smul_zero, sub_zero, hu]

theorem actual_branch (α : FlagBranchChart B s p) : B.IsBranch s p :=
  B.isBranch_of_mem_closure_multiple_of_collision α.on_diagonal Fin.zero_ne_one rfl

end

/-! ## The immersed boundary curve in projective coordinates -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

/-- The boundary of the resolved double locus in midpoint and slope coordinates (F l.587–601). -/
def curve (σ : ℝ) : T := R.graph.g (σ, 0)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem curve_zero : R.curve 0 = ((s, c j p), r) := R.graph.center

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem curve_smooth : ContDiffAt ℝ ∞ R.curve 0 :=
  R.graph.smooth.self_of_nhds.comp 0 (f := fun t : ℝ => (t, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem curve_tendsto : Tendsto R.curve (𝓝 0) (𝓝 ((s, c j p), r)) := by
  simpa only [R.curve_zero] using R.curve_smooth.continuousAt.tendsto

theorem curve_level : boundary B j b ∘ R.curve =ᶠ[𝓝 0] fun _ => 0 := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually R.graph.level, R.curve_tendsto.eventually
    (diagonal_eq R.mem R.germ b r)] with t h he
  exact he.symm.trans h.2

/-- Velocity along the boundary of the resolved locus (F l.587–601). -/
def speed : T := fderiv ℝ R.curve 0 1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem speed_ne : R.speed ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun t => R.graph.κ (R.curve t - ((s, c j p), r))) =ᶠ[𝓝 0] id :=
    (ht.eventually R.graph.level).mono fun _ h => congrArg Prod.fst h.1
  have h := he.fderiv_eq (𝕜 := ℝ)
  have d := (R.curve_smooth.differentiableAt (by simp)).hasFDerivAt.sub_const
    ((s, c j p), r)
  have eq : R.graph.κ R.speed = 1 :=
    DFunLike.congr_fun ((R.graph.κ.hasFDerivAt.comp _ d).fderiv.symm.trans
      (h.trans (fderiv_id (𝕜 := ℝ)))) 1
  exact fun hz => zero_ne_one ((map_zero _).symm.trans ((congrArg R.graph.κ hz.symm).trans eq))

theorem speed_kernel : fderiv ℝ (boundary B j b) ((s, c j p), r) R.speed = 0 := by
  have hs : ContDiffAt ℝ ∞ (boundary B j b) (R.curve 0) := by
    rw [curve_zero]
    exact smooth_boundary _ _ _ ((c j).map_source R.mem)
  have he := R.curve_level.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) (R.curve_smooth.differentiableAt (by simp)),
    curve_zero, fderiv_fun_const] at he
  exact DFunLike.congr_fun he 1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem curve_time :
    (fun σ => R.chart.reduced.time (σ, 0)) =ᶠ[𝓝 0] time ∘ R.curve := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually R.chart.realizes, ht.eventually R.formula] with t h e
  exact (show R.chart.reduced.time (t, 0) = R.chart.signed.time (t, 0) by
    simpa using h.1.symm).trans (congrArg Prod.fst e)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_derivative : fderiv ℝ R.chart.reduced.time 0 east = time R.speed := by
  have he := R.curve_time.fderiv_eq (𝕜 := ℝ)
  rw [time.fderiv_comp_left (R.curve_smooth.differentiableAt (by simp))] at he
  have h := fderiv_slice_left (R.chart.reduced.smooth_time.differentiableAt (by simp))
  exact DFunLike.congr_fun (h.symm.trans he) 1

theorem fixed_rank : Surjective (fderiv ℝ (fixed B j b s) (c j p, r)) ↔
    fderiv ℝ R.chart.reduced.time 0 east ≠ 0 := by
  rw [R.time_derivative]
  exact fixed_iff ((c j).map_source R.mem) R.rank.regular R.speed_ne R.speed_kernel

end Resolved

end

/-! ## Nondegenerate critical points of time on the branch curve -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

theorem fold_time (hz : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    deriv (fun σ => fderiv ℝ R.chart.reduced.time (σ, 0) east) 0 ≠ 0 := by
  have ht := R.time_derivative.symm.trans hz
  have hs : ContDiffAt ℝ ∞ (boundary B j b) (R.curve 0) := by
    rw [curve_zero]
    exact smooth_boundary _ _ _ ((c j).map_source R.mem)
  have ha := acc_congr R.curve_level 1 0
  rw [acc_const, acc_comp R.curve_smooth hs, curve_zero] at ha
  have hn : time (acc R.curve 0 1 0) ≠ 0 :=
    fun e => R.rank.fold _ R.speed_ne ht R.speed_kernel _ e ha
  have h : acc (fun σ => R.chart.reduced.time (σ, 0)) 0 1 0 ≠ 0 := by
    rw [acc_congr R.curve_time, acc_proj time R.curve_smooth]
    exact hn
  rw [east_acc R.chart.reduced.smooth_time]
  let L := inl ℝ ℝ ℝ
  have sm : ContDiffAt ℝ ∞ R.chart.reduced.time (L 0) := by
    rw [map_zero]
    exact R.chart.reduced.smooth_time
  have he := acc_comp L.contDiff.contDiffAt sm 1 0
  rw [L.fderiv, map_zero, acc_linear, map_zero] at he
  exact he ▸ h

theorem transverse_height (hc : ¬B.IsHeightCritical s p) (α : FlagBranchChart B s p)
    (ht : fderiv ℝ α.reduced.time 0 east ≠ 0) (R : Resolved B s p j b r) :
    B.IsTransverseHeightBranch s p := by
  obtain ⟨h⟩ := change α R.chart
  obtain ⟨a, _, _, _, ha, _⟩ := h.diagonal
  have e := h.east_derivative α.reduced.smooth_time R.chart.reduced.smooth_time h.time_relates ha
  exact fixed_minors R.mem (actual_branch α) hc R.zero (R.fixed_rank.mpr
    fun hz => ht (e.trans (by rw [hz, mul_zero])))

end Resolved

end

/-! ## The physical tangent to the diagonal of a signed chart -/

section

variable (β : FlagBranchChart B s p)

/-- Time and position of a branch in the chosen source coordinates (F l.587–601). -/
def branchPath (t : ℝ) : S :=
  (β.signed.time (t, 0), c p ((β.signed.chart (t, 0)).val.2 0))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
@[simp] theorem branchPath_zero : branchPath β 0 = (s, c p p) := by
  unfold branchPath FlagStratumChart.time
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : V) from rfl, β.signed.centered]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem branchPath_smooth : ContDiffAt ℝ ∞ (branchPath β) 0 := by
  have h := β.signed.smooth.comp 0 (f := fun t : ℝ => (t, 0))
    (contDiffAt_id.prodMk contDiffAt_const)
  exact h.fst.prodMk (contDiffAt_pi.mp h.snd 0)

theorem branchPath_branch : ∀ᶠ t in 𝓝 0, ¬Injective (slope B p (branchPath β t)) := by
  have h : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht := ((β.signed.chart.continuousAt β.signed.zero_mem).tendsto.comp h)
  have hp : (β.signed.chart 0).val.2 0 ∈ (c p).source := by
    rw [β.signed.centered]
    exact mem_chart_source _ _
  filter_upwards [h.eventually β.boundary, (tendsto_pi_nhds.mp
    (((continuous_snd.comp continuous_subtypeVal).tendsto _).comp ht) 0).eventually
    ((c p).open_source.eventually_mem hp)] with t hb hm
  exact slope_singular hm (B.isBranch_of_mem_closure_multiple_of_collision
    (β.signed.chart (t, 0)).property Fin.zero_ne_one (hb.mpr rfl))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem branchPath_time :
    (fderiv ℝ (branchPath β) 0 1).1 = fderiv ℝ β.reduced.time 0 east := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fst ℝ ℝ V) ∘ branchPath β =ᶠ[𝓝 0] fun t => β.reduced.time (t, 0) := by
    filter_upwards [ht.eventually β.realizes] with t h
    simpa [branchPath] using h.1
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [(fst ℝ ℝ V).fderiv_comp_left ((branchPath_smooth β).differentiableAt (by simp)),
    fderiv_slice_left (β.reduced.smooth_time.differentiableAt (by simp))] at hd
  exact DFunLike.congr_fun hd 1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem branchPath_ne : fderiv ℝ (branchPath β) 0 1 ≠ 0 := by
  let L : S →L[ℝ] Locus := (fst ℝ ℝ V).prod (pi fun _ : Fin 2 => snd ℝ ℝ V)
  let G (z : V) := tuple p (β.signed.chart z).val
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : L ∘ branchPath β =ᶠ[𝓝 0] fun t => G (t, 0) := by
    filter_upwards [ht.eventually β.boundary] with t h
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact congrArg (c p) (h.mpr rfl)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hs : ContDiffAt ℝ ∞ G 0 := β.signed.smooth
  rw [L.fderiv_comp_left ((branchPath_smooth β).differentiableAt (by simp)),
    fderiv_slice_left (hs.differentiableAt (by simp))] at hd
  have hi : Injective (fderiv ℝ G 0) := β.signed.immersion
  intro hz
  have e : fderiv ℝ G 0 east = L (fderiv ℝ (branchPath β) 0 1) :=
    DFunLike.congr_fun hd.symm 1
  rw [hz, map_zero] at e
  exact one_ne_zero (congrArg Prod.fst (hi (e.trans (map_zero _).symm)))

end

/-! ## Morse branch passages have regular boundary time -/

section

/-- The horizontal projection determinant and the two height derivatives (F l.587–601). -/
def morseRows (y : Bool) (D : DMap) : V :=
  let a := D east
  let w := D north
  (a.1 * w.2.1 - w.1 * a.2.1,
    (if y then a.2.1 else a.1) * w.2.2 - (if y then w.2.1 else w.1) * a.2.2)

theorem smooth_morseRows (y : Bool) : ContDiff ℝ ∞ (morseRows y) := by
  unfold morseRows
  cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem morseRows_zero {D : DMap} (y : Bool) (h : ¬Injective D) : morseRows y D = 0 := by
  obtain ⟨b, r, hr⟩ := kernel_dir h
  obtain ⟨a, ha⟩ := axis_range hr east
  obtain ⟨u, hu⟩ := axis_range hr north
  unfold morseRows
  rw [ha, hu]
  cases y <;> ext <;> simp <;> ring

theorem morse_time (β : FlagBranchChart B s p) (h : B.MorseBranchRegular s p) :
    fderiv ℝ β.reduced.time 0 east ≠ 0 := by
  obtain ⟨_, y, hy, _⟩ := h
  let g := morseRows y ∘ slope B p
  have hs : ContDiffAt ℝ ∞ g (s, c p p) :=
    (smooth_morseRows y).contDiffAt.comp _ (smooth_slope _ _ (mem_chart_target _ _))
  have hi : Injective (fderiv ℝ (fun w => g (s, w)) (c p p)) :=
    ((isInvertible_iff_surjective_of_finrank_eq rfl).mpr hy).injective
  let v := fderiv ℝ (branchPath β) 0 1
  have he : g ∘ branchPath β =ᶠ[𝓝 0] fun _ => 0 :=
    (branchPath_branch β).mono fun _ h => morseRows_zero y h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have h₀ : ContDiffAt ℝ ∞ g (branchPath β 0) := by rw [branchPath_zero]; exact hs
  rw [fderiv_comp _ (h₀.differentiableAt (by simp))
    ((branchPath_smooth β).differentiableAt (by simp)), branchPath_zero, fderiv_fun_const] at hd
  intro hz
  have hv : v.1 = 0 := (branchPath_time β).trans hz
  apply branchPath_ne β
  refine Prod.ext hv (hi ?_)
  change fderiv ℝ (fun w => g (s, w)) (c p p) v.2 = fderiv ℝ (fun w => g (s, w)) (c p p) 0
  rw [map_zero, fderiv_slice_right (hs.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    show inr ℝ ℝ V v.2 = v from Prod.ext hv.symm rfl]
  exact DFunLike.congr_fun hd 1

theorem fold_rank (h : B.IsHeightCritical s p → B.MorseBranchRegular s p)
    (β : FlagBranchChart B s p) (hf : β.reduced.IsBranchFold) (R : Resolved B s p j b r) :
    B.IsRegularFamilyBranch s p :=
  family_minors R.mem (actual_branch β) (fun hc => morse_time β (h hc) hf.1) R.zero R.rank.regular

end

/-! ## Fixing outer time in the resolution of a regular branch -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

/-- Resolution with outer time as the first coordinate (F l.587–601). -/
def Timed (R : Resolved B s p j b r) : Prop :=
  R.graph.κ = time ∧ (R.chart.reduced.time = fun z => s + z.1) ∧
    R.chart.reduced.height = ht ∘ R.γ

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem graph_time (d : Resolution f b ((s, c j p), r)) (h : d.κ = time) :
    ∀ᶠ z in 𝓝 0, (d.g z).1.1 = s + z.1 := by
  filter_upwards [d.level] with z hz
  have e : d.κ (d.g z - ((s, c j p), r)) = z.1 := congrArg Prod.fst hz.1
  rw [h, map_sub] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem timed (R : Resolved B s p j b r) (htime : fderiv ℝ R.chart.reduced.time 0 east ≠ 0) :
    ∃ D : Resolved B s p j b r, D.Timed := by
  have h := R.fixed_rank.mpr htime
  have hi := ((isInvertible_iff_surjective_of_finrank_eq
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr h).injective
  have e := diagonal_eq R.mem R.germ b r
  have inv :
      (time.prod (fderiv ℝ (fun z => divided R.f b (z, 0)) ((s, c j p), r))).IsInvertible := by
    rw [e.fderiv_eq]
    apply (isInvertible_iff_injective_of_finrank_eq
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod])).mpr
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h₀ : time v = 0 := congrArg Prod.fst hv
    have ev : vertical (v.1.2, v.2) = v := Prod.ext (Prod.ext h₀.symm rfl) rfl
    have hz : (v.1.2, v.2) = (0 : W) := hi (by
      rw [map_zero, fixed_derivative _ _ _ _ _ ((c j).map_source R.mem),
        ContinuousLinearMap.comp_apply, ev]
      exact congrArg Prod.snd hv)
    exact ev.symm.trans ((congrArg vertical hz).trans (map_zero _))
  obtain ⟨d, hd⟩ := resolve_with R.smooth (e.eq_of_nhds.trans R.zero) inv
  have hn : secant R.f (s, c j p) 0 (basis (!b)) ≠ 0 := by
    rw [secant_at R.germ R.smooth]
    exact other_ne (slope_ne B s R.mem) R.zero
  obtain ⟨n, _, hne⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
  obtain ⟨β, ⟨γ, hγ⟩, hb⟩ := realized d R.mem R.germ R.smooth (n := n)
    (hne.symm ▸ norm_ne_zero_iff.mpr hn)
  let L : ReducedBranchFlag :=
    ⟨fun z => s + z.1, ht ∘ γ, contDiffAt_const.add contDiffAt_fst,
      (ht.contDiff.comp hγ.1).contDiffAt⟩
  have he : ∀ᶠ z in 𝓝 0, β.signed.time z = L.time (z.1, z.2 ^ 2) ∧
      β.signed.height B 0 z = L.height (z.1, z.2 ^ 2) := by
    filter_upwards [hγ.2, hb, graph_time d hd] with z h₁ h₂ h₃
    exact ⟨(congrArg Prod.fst h₂).trans h₃, congrArg ht h₁.symm⟩
  let α : FlagBranchChart B s p := {β with reduced := L, realizes := he}
  exact ⟨⟨R.mem, R.f, R.smooth, R.germ, R.zero, R.rank, d, α, γ, hγ, hb⟩, hd, rfl, rfl⟩

end Resolved

end

end ExoticS4.Movie.BranchJet

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
variable {f : S → Q} {b : Bool} {x : T} {n : Cov} {j p : M} {r : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {m l : ℕ}

/-! ## Jets of even curves and their Taylor polynomials -/

section

theorem curve_jets {g h : ℝ → X} :
    SameJetAt ℝ m 0 g h ↔ ∀ l ≤ m, iteratedDeriv l g 0 = iteratedDeriv l h 0 := by
  simp only [sameJetAt_iff, iteratedDeriv_eq_iteratedFDeriv, ContinuousMultilinearMap.ext_ring_iff]

theorem even_jet {g : ℝ → X} (he : (fun t => g (-t)) =ᶠ[𝓝 0] g) (hm : Odd m) :
    iteratedDeriv m g 0 = 0 := by
  have h := he.iteratedDeriv_eq m
  rw [iteratedDeriv_comp_neg, hm.neg_one_pow, neg_zero, neg_smul, one_smul] at h
  have hz : (2 : ℝ) • iteratedDeriv m g 0 = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-- The degree `m` Taylor term with prescribed derivative (F l.587–601). -/
def term (m : ℕ) (x : X) (t : ℝ) := t ^ m • ((m.factorial : ℝ)⁻¹ • x)

theorem smooth_term (m : ℕ) (x : X) : ContDiff ℝ ∞ (term m x) :=
  (contDiff_id.pow m).smul contDiff_const

theorem jet_term (m l : ℕ) (x : X) :
    iteratedDeriv l (term m x) 0 = if l = m then x else 0 := by
  unfold term
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow m), iteratedDeriv_fun_pow_zero]
  split
  · exact smul_inv_smul₀ (by positivity) x
  · simp

/-- An even path with prescribed second and fourth derivatives (F l.587–601). -/
def evenArc (x w a : X) : ℝ → X := (fun _ => x) + term 2 w + term 4 a

theorem smooth_evenArc (x w a : X) : ContDiff ℝ ∞ (evenArc x w a) :=
  (contDiff_const.add (smooth_term _ _)).add (smooth_term _ _)

theorem evenArc_jet (x w a : X) (m : ℕ) :
    iteratedDeriv m (evenArc x w a) 0 =
      (if m = 0 then x else 0) + (if m = 2 then w else 0) + (if m = 4 then a else 0) := by
  unfold evenArc
  rw [iteratedDeriv_add (f := (fun _ : ℝ => x) + term 2 w) (contDiffAt_const.add
    ((smooth_term 2 w).of_le (by simp)).contDiffAt)
    ((smooth_term 4 a).of_le (by simp)).contDiffAt,
    iteratedDeriv_add contDiffAt_const ((smooth_term 2 w).of_le (by simp)).contDiffAt,
    iteratedDeriv_const, jet_term, jet_term]

theorem same_evenArc {g : ℝ → X} {x w a : X} (he : (fun t => g (-t)) =ᶠ[𝓝 0] g)
    (h₀ : g 0 = x) (h₂ : iteratedDeriv 2 g 0 = w) (h₄ : 4 ≤ m → iteratedDeriv 4 g 0 = a)
    (hm : m ≤ 5) : SameJetAt ℝ m 0 g (evenArc x w a) := by
  refine curve_jets.mpr fun i hi => ?_
  rw [evenArc_jet]
  have : i ≤ 5 := hi.trans hm
  interval_cases i
  · simpa
  · simpa using even_jet he (by decide : Odd 1)
  · simpa
  · simpa using even_jet he (by decide : Odd 3)
  · simpa using h₄ hi
  · simpa using even_jet he (by decide : Odd 5)

end

/-! ## Signed source jets of a branch in direction coordinates -/

section

/-- From midpoint, slope and signed separation to one of the two sources (F l.587–601). -/
def shift (b : Bool) (p : W × ℝ) : V := p.1.1 + p.2 • dir b p.1.2

theorem smooth_shift (b : Bool) : ContDiff ℝ ∞ (shift b) :=
  contDiff_fst.fst.add (contDiff_snd.smul ((smooth_dir b).comp contDiff_fst.snd))

/-- A signed arc with prescribed even midpoint and direction derivatives (F l.587–601). -/
def arc (b : Bool) (z : V) (r : ℝ) (w a : W) (t : ℝ) : V :=
  shift b (evenArc (z, r) w a t, t)

theorem smooth_arc (b : Bool) (z : V) (r : ℝ) (w a : W) :
    ContDiff ℝ ∞ (arc b z r w a) :=
  (smooth_shift b).comp ((smooth_evenArc _ _ _).prodMk contDiff_id)

@[simp] theorem arc_zero (b : Bool) (z : V) (r : ℝ) (w a : W) : arc b z r w a 0 = z := by
  simp [arc, evenArc, term, shift]

theorem arc_velocity (b : Bool) (z : V) (r : ℝ) (w a : W) :
    HasDerivAt (arc b z r w a) (dir b r) 0 := by
  let g := evenArc (z, r) w a
  have hg : ContDiff ℝ ∞ g := smooth_evenArc _ _ _
  have hd : HasDerivAt g 0 0 := by
    have h := evenArc_jet (z, r) w a 1
    rw [iteratedDeriv_one] at h
    simpa only [g, show deriv g 0 = 0 by simpa using h] using
      (hg.differentiable (by simp) 0).hasDerivAt
  have h₁ : HasDerivAt (fun x => (g x).1) ((0 : W).1) 0 :=
    (fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h := h₁.add ((hasDerivAt_id' (0 : ℝ)).smul
    (((smooth_dir b).comp hg.snd).differentiable (by simp) 0).hasDerivAt)
  have hz : g 0 = (z, r) := by simp [g, evenArc, term]
  simp only [Function.comp_apply, hz, Prod.fst_zero, zero_add, zero_smul, one_smul] at h
  exact h

/-- The derivative of order `m` along the signed arc at the diagonal (F l.587–601). -/
def coeff (m : ℕ) (b : Bool) (r : ℝ) (w a : W) (z : V) (g : V → Q) : Q :=
  iteratedDeriv m (g ∘ arc b z r w a) 0

end

/-! ## Smooth dependence of signed jets on auxiliary variables -/

section

theorem smooth_partial {g : X × ℝ → Y} {p : X × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q : X × ℝ => iteratedDeriv m (fun t => g (q.1, t)) q.2) p := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero, Prod.mk.eta] using hg
  | succ m ih =>
    let G (q : X × ℝ) := iteratedDeriv m (fun t => g (q.1, t)) q.2
    have hG : ContDiffAt ℝ ∞ G p := ih
    refine ((hG.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const («c» := ((0, 1) : X × ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [(hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz
    rw [iteratedDeriv_succ]
    exact DFunLike.congr_fun (fderiv_slice_right (hz.differentiableAt (by simp))) 1

theorem smooth_partial_zero {g : X × ℝ → Y} {x : X}
    (hg : ContDiffAt ℝ ∞ g (x, 0)) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q => iteratedDeriv m (fun t => g (q, t)) 0) x :=
  (smooth_partial hg m).comp x (f := fun q => (q, 0)) (contDiffAt_id.prodMk contDiffAt_const)

theorem smooth_coeff {x : X} {g : X × V → Q} {z : X → V} {u : X → ℝ} {w a : X → W}
    (hg : ContDiffAt ℝ ∞ g (x, z x)) (hz : ContDiffAt ℝ ∞ z x) (hu : ContDiffAt ℝ ∞ u x)
    (hw : ContDiffAt ℝ ∞ w x) (ha : ContDiffAt ℝ ∞ a x) (b : Bool) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q => coeff m b (u q) (w q) (a q) (z q) (fun v => g (q, v))) x := by
  let G (q : X × ℝ) := arc b (z q.1) (u q.1) (w q.1) (a q.1) q.2
  have h : ContDiffAt ℝ ∞ G (x, 0) := by
    have h₁ := (hz.prodMk hu).comp (x, (0 : ℝ)) (f := Prod.fst) contDiffAt_fst
    have h₂ := hw.comp (x, (0 : ℝ)) (f := Prod.fst) contDiffAt_fst
    have h₃ := ha.comp (x, (0 : ℝ)) (f := Prod.fst) contDiffAt_fst
    refine (smooth_shift b).contDiffAt.comp (x, 0) (f := fun q : X × ℝ =>
      (evenArc (z q.1, u q.1) (w q.1) (a q.1) q.2, q.2)) ?_
    have e₂ := (contDiffAt_const («c» := (Nat.factorial 2 : ℝ)⁻¹)).smul h₂
    have e₄ := (contDiffAt_const («c» := (Nat.factorial 4 : ℝ)⁻¹)).smul h₃
    exact ((h₁.add ((contDiffAt_snd.pow 2).smul e₂)).add
      ((contDiffAt_snd.pow 4).smul e₄)).prodMk contDiffAt_snd
  have hg' : ContDiffAt ℝ ∞ g (x, G (x, 0)) := by simpa [G] using hg
  exact smooth_partial_zero (g := fun q => g (q.1, G q))
    (hg'.comp (x, 0) (f := fun q : X × ℝ => (q.1, G q)) (contDiffAt_fst.prodMk h)) m

end

/-! ## Spatial two-jets and signed fifth jets at one site -/

section

local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-- The two-jet and the derivatives of orders zero through five along a signed arc (F l.587–601).
-/
def observe (b : Bool) (u : Data) (z : V) (g : V → Q) : Info :=
  (jet g z, fun i => coeff i b u.1 u.2.1 u.2.2 z g)

/-- Data realized by a smooth germ at the chosen point (F l.587–601). -/
def Available (b : Bool) (u : Data) (z : V) (y : Info) : Prop :=
  ∃ g : V → Q, ContDiffAt ℝ ∞ g z ∧ observe b u z g = y

theorem observe_eq {g h : V → Q} {z : V} (hg : ContDiffAt ℝ ∞ g z)
    (hh : ContDiffAt ℝ ∞ h z) (he : SameJetAt ℝ 5 z g h) (b : Bool) (u : Data) :
    observe b u z g = observe b u z h := by
  let γ := arc b z u.1 u.2.1 u.2.2
  have hz : γ 0 = z := arc_zero _ _ _ _ _
  have hs : ContDiffAt ℝ 5 γ 0 := ((smooth_arc b z u.1 u.2.1 u.2.2).of_le (by simp)).contDiffAt
  have ht := (SameJetAt.refl (𝕜 := ℝ) γ 0).comp (n := 5) (g := g) (g' := h)
    (by rw [hz]; exact he) hs hs (by rw [hz]; exact hg.of_le (by simp))
    (by rw [hz]; exact hh.of_le (by simp))
  exact Prod.ext (jet_eq (he.of_le (by decide))) (funext fun i =>
    curve_jets.mp ht i (Nat.le_of_lt_succ i.isLt))

theorem observe_affine {g h : V → Q} {z : V} (hg : ContDiffAt ℝ ∞ g z)
    (hh : ContDiffAt ℝ ∞ h z) (b : Bool) (u : Data) (t : ℝ) :
    observe b u z (g + t • h) = observe b u z g + t • observe b u z h := by
  let γ := arc b z u.1 u.2.1 u.2.2
  have hz : γ 0 = z := arc_zero _ _ _ _ _
  have hs : ContDiffAt ℝ ∞ γ 0 := (smooth_arc _ _ _ _ _).contDiffAt
  refine Prod.ext (jet_add_smul hg hh t) (funext fun i => ?_)
  have h₁ : ContDiffAt ℝ (i.val : ℕ∞ω) (g ∘ γ) 0 :=
    ((show ContDiffAt ℝ ∞ g (γ 0) by rwa [hz]).comp 0 hs).of_le (by simp)
  have h₂ : ContDiffAt ℝ (i.val : ℕ∞ω) (h ∘ γ) 0 :=
    ((show ContDiffAt ℝ ∞ h (γ 0) by rwa [hz]).comp 0 hs).of_le (by simp)
  change iteratedDeriv i (g ∘ γ + t • (h ∘ γ)) 0 =
    iteratedDeriv i (g ∘ γ) 0 + t • iteratedDeriv i (h ∘ γ) 0
  rw [iteratedDeriv_add (g := t • (h ∘ γ)) h₁ (contDiffAt_const.smul h₂),
    iteratedDeriv_const_smul h₂]

theorem smooth_observe {x : X} {g : X × V → Q} {z : X → V} {u : X → Data}
    (hg : ContDiffAt ℝ ∞ g (x, z x)) (hz : ContDiffAt ℝ ∞ z x)
    (hu : ContDiffAt ℝ ∞ u x) (b : Bool) :
    ContDiffAt ℝ ∞ (fun q => observe b (u q) (z q) (fun v => g (q, v))) x :=
  (smooth_jet (g := fun q v => g (q, v)) hg hz).prodMk (contDiffAt_pi.mpr fun i =>
    smooth_coeff hg hz hu.fst hu.snd.fst hu.snd.snd b i)

end

/-! ## Independent signed jets along an immersed source arc -/

section

local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

theorem arc_inverse (b : Bool) (u : Data) (z : V) :
    ∃ ρ : V → ℝ, ContDiffAt ℝ ∞ ρ z ∧ ρ z = 0 ∧
      ρ ∘ arc b z u.1 u.2.1 u.2.2 =ᶠ[𝓝 0] id := by
  let γ := arc b z u.1 u.2.1 u.2.2
  have hz : γ 0 = z := arc_zero _ _ _ _ _
  have hs : ContDiffAt ℝ ∞ γ 0 := (smooth_arc _ _ _ _ _).contDiffAt
  have hi : Injective (fderiv ℝ γ 0) := by
    rw [(arc_velocity b z u.1 u.2.1 u.2.2).hasFDerivAt.fderiv]
    exact (injective_iff_map_eq_zero _).mpr fun v hv =>
      (smul_eq_zero.mp hv).resolve_right (dir_ne b u.1)
  obtain ⟨ρ, hρ, he⟩ := exists_smooth_local_leftInverse hs hi
  rw [hz] at hρ
  exact ⟨ρ, hρ, by rw [← hz]; exact he.self_of_nhds, he⟩

theorem available_values (b : Bool) (u : Data) (z : V) (y : Values) :
    ∃ v : Info, Available b u z v ∧ v.2 = y := by
  obtain ⟨ρ, hρ, _, he⟩ := arc_inverse b u z
  let g := ∑ i : Fin 6, term i (y i)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    change ContDiff ℝ ∞ fun x => (∑ i : Fin 6, term i (y i)) x
    simp only [Finset.sum_apply]
    exact ContDiff.sum fun i _ => smooth_term _ _
  refine ⟨_, ⟨g ∘ ρ, hg.contDiffAt.comp z hρ, rfl⟩, funext fun i => ?_⟩
  have h : (g ∘ ρ) ∘ arc b z u.1 u.2.1 u.2.2 =ᶠ[𝓝 0] g := he.fun_comp g
  change iteratedDeriv i ((g ∘ ρ) ∘ arc b z u.1 u.2.1 u.2.2) 0 = y i
  rw [h.iteratedDeriv_eq]
  unfold g
  rw [iteratedDeriv_sum (f := fun j : Fin 6 => term j (y j))
    (fun _ _ => ((smooth_term _ _).of_le (by simp)).contDiffAt)]
  simp [jet_term, Fin.val_inj]

theorem available_third (b : Bool) (u : Data) (z : V) (j : Jet) (hj : Symmetric j) (y : Q) :
    ∃ v : Info, Available b u z v ∧ v.1 = j ∧ v.2 3 = y := by
  obtain ⟨ρ, hρ, h₀, he⟩ := arc_inverse b u z
  obtain ⟨g, hg, hj⟩ := realize j hj z
  let w := y - (observe b u z g).2 3
  let h := term 3 w ∘ ρ
  have hs : ContDiffAt ℝ ∞ h z := (smooth_term _ _).contDiffAt.comp _ hρ
  have hjet : jet h z = 0 := by
    have e : SameJetAt ℝ 2 0 (term 3 w) (fun _ => 0) := by
      refine curve_jets.mpr fun i hi => ?_
      rw [jet_term, iteratedDeriv_const]
      simp [show i ≠ 3 by omega]
    have hd := hρ.of_le (show ((2 : ℕ) : ℕ∞ω) ≤ ∞ by simp)
    have h₁ : SameJetAt ℝ 2 z h (fun _ => 0) :=
      (SameJetAt.refl ρ z).comp (g := term 3 w) (g' := fun _ => 0)
        (by rw [h₀]; exact e) hd hd (((smooth_term _ _).of_le (by simp)).contDiffAt)
        contDiffAt_const
    rw [jet_eq h₁]
    simp [jet]
  refine ⟨_, ⟨g + (1 : ℝ) • h, hg.contDiffAt.add (contDiffAt_const.smul hs), rfl⟩, ?_⟩
  rw [observe_affine hg.contDiffAt hs, one_smul]
  have hv : (observe b u z h).2 3 = w :=
    ((he.fun_comp (term 3 w)).iteratedDeriv_eq 3).trans ((jet_term 3 3 w).trans (ite_eq_left rfl))
  exact ⟨show jet g z + jet h z = j by rw [hj, hjet, add_zero],
    show (observe b u z g).2 3 + (observe b u z h).2 3 = _ by rw [hv]; exact add_sub_cancel _ _⟩

end

end ExoticS4.Movie.BranchJet
