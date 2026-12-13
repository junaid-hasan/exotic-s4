module

public import ExoticS4.Lib.Movie.Completeness.Branches.Differential
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
public import ExoticS4.Lib.Movie.Completeness.Transversality.Height

/-! # Folds and horizontal branches (F l.587–601). -/

@[expose] public noncomputable section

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

open CriticalProjection CerfTest FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)
variable {f : S → Q} {b : Bool} {x : T} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)

/-! ## A putative zero time differential along every bent path -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem along_diagonal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : T →L[ℝ] X} :
    fderiv ℝ (g ∘ R.graph.g) 0 east = g R.speed := by
  have hd := R.graph.smooth.self_of_nhds.differentiableAt (by simp)
  have he := DFunLike.congr_fun (fderiv_slice_left hd) 1
  rw [g.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  exact congrArg g he.symm

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_acc :
    acc R.parameter 0 north 0 = 2 * fderiv ℝ R.chart.reduced.time 0 north := by
  have hs : ContDiffAt ℝ ∞ R.chart.reduced.time (squareSep 0) := by
    rw [squareSep_zero]
    exact R.chart.reduced.smooth_time
  rw [acc_congr R.signed_time, acc_comp smooth_squareSep.contDiffAt hs, squareSep_zero,
    derivative_square, acceleration_square]
  have h : ((0, 2) : V) = (2 : ℝ) • north := by ext <;> simp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, one_pow, mul_one,
    Prod.mk_zero_zero, acc, map_zero, zero_add, h, map_smul, smul_eq_mul]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem flat_time (he : fderiv ℝ R.chart.reduced.time 0 east = 0)
    (hn : fderiv ℝ R.chart.reduced.time 0 north = 0) (a : ℝ) :
    SameJetAt ℝ 3 0 (R.parameter ∘ bend a) (fun _ => R.parameter (bend a 0)) := by
  have h : (fun t => (R.parameter ∘ bend a) (-t)) =ᶠ[𝓝 0] R.parameter ∘ bend a := by
    have ht : Tendsto (bend a) (𝓝 0) (𝓝 0) := by
      simpa only [bend_zero] using ((smooth_bend a).continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually (R.graph.even R.smooth)] with t he
    exact (congrArg R.parameter (bend_even a t)).trans (congrArg time he)
  have h₁ : fderiv ℝ R.parameter 0 east = 0 :=
    (R.along_diagonal (g := time)).trans (R.time_derivative.symm.trans he)
  refine curve_jets.mpr fun i hi => ?_
  rw [iteratedDeriv_const]
  interval_cases i
  · simp
  · simpa using even_jet h (by decide : Odd 1)
  · rw [bend_acc R.smooth_parameter.self_of_nhds, R.time_acc, hn, h₁]
    simp
  · simpa using even_jet h (by decide : Odd 3)

end Resolved

end

/-! ## A fixed-time tangent to the rank-one locus -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem vertical_speed (he : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    vertical (forgetTime R.speed) = R.speed :=
  Prod.ext (Prod.ext (he.symm.trans R.time_derivative) rfl) rfl

theorem spatial_speed (he : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    (forgetTime R.speed).1 ≠ 0 := by
  intro hz
  have h := R.speed_kernel
  rw [← R.vertical_speed he, boundary_rate _ _ _ ((c j).map_source R.mem)] at h
  unfold rate at h
  rw [hz, map_zero, zero_apply, zero_add] at h
  have hr : (forgetTime R.speed).2 = 0 :=
    (smul_eq_zero.mp h).resolve_right (other_ne (slope_ne B s R.mem) R.zero)
  exact R.speed_ne ((R.vertical_speed he).symm.trans
    ((congrArg vertical (show forgetTime R.speed = 0 from Prod.ext hz hr)).trans (map_zero _)))

theorem speed_rate (he : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    ∃ l u, rate b r (tangentDir l u) (atChart B.projection j s (c j p)) = 0 := by
  let v := forgetTime R.speed
  obtain ⟨l, hl⟩ : ∃ l, axis l v.1 ≠ 0 := by
    by_contra! h
    exact R.spatial_speed he (Prod.ext (h true) (h false))
  let a := axis l v.1
  let u : V := (axis (!l) v.1 / a, v.2 / a)
  have e : v = a • tangentDir l u := by
    have h := expand l u.1 v.1
    rw [show u.1 = axis (!l) v.1 / axis l v.1 from rfl, mul_div_cancel₀ _ hl,
      sub_self, zero_smul, add_zero] at h
    exact Prod.ext h (mul_div_cancel₀ _ hl).symm
  have h := R.speed_kernel
  rw [← R.vertical_speed he, show forgetTime R.speed = _ from e, map_smul, map_smul] at h
  refine ⟨l, u, ?_⟩
  exact (boundary_rate B j b (x := ((s, c j p), r)) ((c j).map_source R.mem) _).symm.trans
    ((smul_eq_zero.mp h).resolve_left hl)

end Resolved

end

/-! ## Time has nonzero inward derivative at each boundary fold -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

theorem time_inward (h : FoldTest B j (s, c j p))
    (he : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    fderiv ℝ R.chart.reduced.time 0 north ≠ 0 := by
  intro hn
  obtain ⟨l, u, hu⟩ := R.speed_rate he
  let w := acc R.midpoint 0 north 0
  let v := forgetTime R.speed
  let q (a : ℝ) : S × Dir × V := ((s, c j p), (r, w + a • v), u)
  have eq (a : ℝ) : wallMap B j b l (q a) = 0 := by
    have h₂ : iteratedDeriv 2 (R.midpoint ∘ bend a) 0 = w + a • v := by
      rw [bend_acc R.smooth_midpoint.self_of_nhds]
      exact congrArg (fun t : W => w + a • t) (R.along_diagonal (g := forgetTime))
    have hg : R.Ready (bend a 0) := by rw [bend_zero]; exact R.ready.self_of_nhds
    have hv := path_jets hg (smooth_bend a).contDiffAt (bend_even a) (fun _ => rfl)
      (R.flat_time he hn a) h₂ (a := 0) (by omega) (by decide) 3 (by decide)
    have hz := hv.trans (path_odd (R := R) (bend_even a) (by decide : Odd 3))
    rw [bend_zero, vector, midpoint_zero, parameter_zero] at hz
    exact Prod.ext R.zero (Prod.ext hu hz)
  have hd : HasDerivAt q ((0, (0, v), 0) : S × Dir × V) 0 :=
    (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w)).prodMk
        (hasDerivAt_const _ _))
  have hi := h b l (q 0).2 (eq 0)
  have ht : fderiv ℝ q 0 1 = 0 := still (f := wallMap B j b l) hi hd.differentiableAt
    (Eventually.of_forall eq)
  have hv : v = 0 := congrArg (fun x => x.2.1.2) (hd.deriv.symm.trans ht)
  exact R.spatial_speed he (congrArg Prod.fst hv)

end Resolved

end

/-! ## The height along the boundary of the branch resolution -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

theorem height_velocity (he : fderiv ℝ R.chart.reduced.time 0 east = 0) :
    fderiv ℝ R.chart.reduced.height 0 east =
      ht (slope B j (s, c j p) (forgetTime R.speed).1) := by
  let g := Prod.fst ∘ R.curve
  let H := ht ∘ Confluence.position B j
  have ht₀ : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have heq : (fun t => R.chart.reduced.height (t, 0)) =ᶠ[𝓝 0] H ∘ g := by
    filter_upwards [ht₀.eventually R.signed_height, ht₀.eventually R.signed_projection]
      with t hh hp
    have e : R.located (t, 0) = g t := by
      simp only [located, shift, zero_smul, add_zero]
      rfl
    have hh' : R.chart.reduced.height (t, 0) = ht (R.γ (squareSep (t, 0))) := by
      simpa [squareSep] using hh
    exact hh'.trans (congrArg ht (hp.symm.trans (congrArg (Confluence.position B j) e)))
  have h₀ : g 0 = (s, c j p) := by simp [g]
  have hH : ContDiffAt ℝ ∞ H (s, c j p) :=
    ht.contDiff.contDiffAt.comp _ (g := ht) (f := Confluence.position B j)
      ((contDiffOn_family_chart B.smooth j).fst.contDiffAt
        ((isOpen_univ.prod (c j).open_target).mem_nhds ⟨trivial, (c j).map_source R.mem⟩))
  have hd := R.curve_smooth.differentiableAt (by simp)
  have hg : HasFDerivAt g ((fst ℝ S ℝ).comp (fderiv ℝ R.curve 0)) 0 :=
    hasFDerivAt_fst.comp 0 hd.hasFDerivAt
  have hh := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_slice_left (R.chart.reduced.smooth_height.differentiableAt (by simp)),
    fderiv_comp _ (show DifferentiableAt ℝ H (g 0) by
      rw [h₀]; exact hH.differentiableAt (by simp)) hg.differentiableAt, h₀, hg.fderiv] at hh
  have he' : fderiv ℝ R.chart.reduced.height 0 east =
      fderiv ℝ H (s, c j p) R.speed.1 := DFunLike.congr_fun hh 1
  rw [he', show R.speed.1 = (0, (forgetTime R.speed).1) from
    Prod.ext (R.time_derivative.symm.trans he) rfl]
  exact (DFunLike.congr_fun (fderiv_slice_right (hH.differentiableAt (by simp))) _).symm.trans
    (DFunLike.congr_fun (grad B j s ((c j).map_source R.mem)) _)

theorem height_east (he : fderiv ℝ R.chart.reduced.time 0 east = 0)
    (hc : ¬B.IsHeightCritical s p) : fderiv ℝ R.chart.reduced.height 0 east ≠ 0 := by
  let D := slope B j (s, c j p)
  let v := forgetTime R.speed
  have h : ht (D (basis (!b))) ≠ 0 := by
    intro hz
    apply hc
    rw [← (c j).left_inv R.mem, ← B.heightInChart_fderiv_eq_zero_iff _ _
      ((c j).map_source R.mem), grad _ _ _ ((c j).map_source R.mem)]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, ha⟩ := axis_range (D := D) R.zero w
    change ht (D w) = 0
    rw [ha, map_smul, hz, smul_zero]
  rw [R.height_velocity he]
  intro hz
  have hv : D v.1 = 0 := by
    obtain ⟨a, ha⟩ := axis_range (D := D) R.zero v.1
    change ht (D v.1) = 0 at hz
    rw [ha, map_smul] at hz
    rw [ha, (smul_eq_zero.mp hz).resolve_right h, zero_smul]
  have ha := linear_kernel (slope_ne B s R.mem) (b := b) (r := r) R.zero hv
  let a := axis b v.1
  have han : a ≠ 0 := fun h₀ => R.spatial_speed he (ha.trans (by rw [show axis b v.1 = _ from h₀,
    zero_smul]))
  have e : v = a • (dir b r, v.2 / a) := Prod.ext ha (mul_div_cancel₀ _ han).symm
  have hk := R.speed_kernel
  rw [← R.vertical_speed he, show forgetTime R.speed = _ from e, map_smul, map_smul] at hk
  exact R.rank.curved _ ((smul_eq_zero.mp hk).resolve_left han)

theorem fold (h : FoldTest B j (s, c j p)) (he : fderiv ℝ R.chart.reduced.time 0 east = 0)
    (hc : ¬B.IsHeightCritical s p) : R.chart.reduced.IsBranchFold := by
  refine ⟨he, R.fold_time he, ?_⟩
  rw [ReducedBranchFlag.jacobian, he, zero_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (R.time_inward h he) (R.height_east he hc))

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
local notation "Ambient" => FlagAmbientSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)
variable {f : S → Q} {b : Bool} {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
local notation "east" => ((1, 0) : V)
local notation "north" => ((0, 1) : V)

/-! ## The signed jets at fixed time on the whole nearby boundary -/

section

namespace Resolved

variable (R : Resolved B s p j b r)

/-- Signed derivatives of the midpoint and slope at a branch (F l.587–601). -/
def coefficient (m : ℕ) (t : ℝ) :=
  iteratedDeriv m (fun u => R.midpoint (t, u)) 0

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_coefficient (m : ℕ) : ContDiffAt ℝ ∞ (R.coefficient m) 0 :=
  smooth_partial_zero R.smooth_midpoint.self_of_nhds m

variable {R}

namespace Timed

variable (h : R.Timed)

include h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem parameter : ∀ᶠ z in 𝓝 0, R.parameter z = s + z.1 := graph_time R.graph h.1

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem time_derivative : fderiv ℝ R.chart.reduced.time 0 = fst ℝ ℝ ℝ := by
  rw [h.2.1]
  exact (hasFDerivAt_fst.const_add s).fderiv

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem jacobian :
    R.chart.reduced.jacobian = fun z => fderiv ℝ R.chart.reduced.height z north := by
  funext z
  rw [ReducedBranchFlag.jacobian, h.2.1, (hasFDerivAt_fst.const_add s).fderiv]
  simp

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_height : ContDiff ℝ ∞ R.chart.reduced.height := by
  rw [h.2.2]
  exact ht.contDiff.comp R.projects.1

theorem fixed_jets (m : ℕ) (hm : m ≤ 5) : ∀ᶠ t in 𝓝 (0 : ℝ),
    ∀ a : W, (4 ≤ m → R.coefficient 4 t = a) → ∀ i : Fin 6, i.val ≤ m →
    R.vector (t, 0) (R.coefficient 2 t) a i =
      iteratedDeriv i (fun u => R.γ (t, u ^ 2)) 0 := by
  have ht : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually R.ready, ht.eventually h.parameter.eventually_nhds]
    with t hr hp
  let η (u : ℝ) : V := (t, u)
  have hη : ContDiffAt ℝ ∞ η 0 := contDiffAt_const.prodMk contDiffAt_id
  have he : R.parameter ∘ η =ᶠ[𝓝 0] fun _ => R.parameter (η 0) := by
    filter_upwards [hη.continuousAt.tendsto.eventually hp] with u hu
    exact hu.trans hp.self_of_nhds.symm
  intro a ha
  exact path_jets (η := η) hr hη (fun _ => rfl) (fun _ => rfl) he.sameJetAt rfl ha hm

end Timed
end Resolved

end

/-! ## Recovering the inward derivative from the signed second jet -/

section

namespace Resolved

variable {R : Resolved B s p j b r}

namespace Timed

variable (h : R.Timed)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem even_projection (R : Resolved B s p j b r) (t : ℝ) {m : ℕ} (hm : Odd m) :
    iteratedDeriv m (fun u => R.γ (t, u ^ 2)) 0 = 0 :=
  even_jet (Eventually.of_forall fun u => by simp) hm

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem second_projection (R : Resolved B s p j b r) (t : ℝ) :
    iteratedDeriv 2 (fun u => R.γ (t, u ^ 2)) 0 =
      (2 : ℝ) • fderiv ℝ R.γ (t, 0) north := by
  let g (u : ℝ) := (t, u ^ 2)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk (contDiff_id.pow 2)
  have hz : g 0 = (t, 0) := by simp [g]
  have hd : fderiv ℝ g 0 1 = 0 := by
    have hh : (fun u => g (-u)) =ᶠ[𝓝 0] g := Eventually.of_forall fun u => by simp [g]
    have he := even_jet hh (by decide : Odd 1)
    rw [iteratedDeriv_one] at he
    exact he
  have ha : acc g 0 1 0 = (2 : ℝ) • north := by
    have hp : acc (fun u : ℝ => u ^ 2) 0 1 0 = 2 := by
      rw [← deriv_two, iteratedDeriv_fun_pow_zero]
      norm_num
    unfold g
    rw [acc_prod (h := fun u : ℝ => u ^ 2) contDiffAt_const (contDiffAt_id.pow 2), acc_const, hp]
    ext <;> simp
  change iteratedDeriv 2 (R.γ ∘ g) 0 = _
  rw [deriv_two, acc_comp hg.contDiffAt R.projects.1.contDiffAt, hd, hz, ha]
  simp only [acc, map_zero, zero_add, map_smul]

include h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem project_height (t : ℝ) :
    ht ((2 : ℝ) • fderiv ℝ R.γ (t, 0) north) = 2 * R.chart.reduced.jacobian (t, 0) := by
  simp only [h.jacobian, h.2.2]
  rw [ht.fderiv_comp_left (R.projects.1.differentiable (by simp) _),
    map_smul, smul_eq_mul]
  rfl

theorem boundary_vector :
    ∀ᶠ t in 𝓝 (0 : ℝ), let v := R.vector (t, 0) (R.coefficient 2 t) 0
    v 1 = 0 ∧ v 3 = 0 ∧ v 2 = (2 : ℝ) • fderiv ℝ R.γ (t, 0) north ∧
      ht (v 2) = 2 * R.chart.reduced.jacobian (t, 0) := by
  filter_upwards [h.fixed_jets 3 (by decide)] with t he
  have e := he 0 (by omega)
  have h₂ := (e 2 (by decide)).trans (second_projection R t)
  exact ⟨(e 1 (by decide)).trans (even_projection R t (by decide : Odd 1)),
    (e 3 (by decide)).trans (even_projection R t (by decide : Odd 3)), h₂,
    (congrArg ht h₂).trans (h.project_height t)⟩

end Timed
end Resolved

end

/-! ## Transverse crossing of the horizontal branch condition -/

section

namespace Resolved

variable {R : Resolved B s p j b r}

namespace Timed

variable (h : R.Timed)

/-- The branch, direction and second derivative along the boundary (F l.587–601). -/
def trackPoint (R : Resolved B s p j b r) (t : ℝ) : S × Dir :=
  ((R.parameter (t, 0), (R.midpoint (t, 0)).1), (R.midpoint (t, 0)).2, R.coefficient 2 t)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_trackPoint (R : Resolved B s p j b r) :
    ContDiffAt ℝ ∞ (trackPoint R) 0 := by
  have hh : ContDiffAt ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have ht := R.smooth_parameter.self_of_nhds.comp 0 (f := fun t : ℝ => (t, 0)) hh
  have hm := R.smooth_midpoint.self_of_nhds.comp 0 (f := fun t : ℝ => (t, 0)) hh
  exact (ht.prodMk hm.fst).prodMk (hm.snd.prodMk (R.smooth_coefficient 2))

include h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_jacobian : ContDiff ℝ ∞ R.chart.reduced.jacobian := by
  rw [h.jacobian]
  exact (h.smooth_height.fderiv_right (by simp)).clm_apply contDiff_const

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem track_ne : fderiv ℝ (trackPoint R) 0 1 ≠ 0 := by
  have hh : (fun t => (trackPoint R t).1.1) =ᶠ[𝓝 0] fun t => s + t :=
    (show Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 0) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.parameter
  let l := (fst ℝ ℝ V).comp (fst ℝ S Dir)
  have he : l ∘ trackPoint R =ᶠ[𝓝 0] fun t => s + t := hh
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [l.fderiv_comp_left ((smooth_trackPoint R).differentiableAt (by simp)),
    (show HasFDerivAt (fun t : ℝ => s + t) (ContinuousLinearMap.id ℝ ℝ) 0 from
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add s).fderiv] at hd
  have e : l (fderiv ℝ (trackPoint R) 0 1) = 1 := DFunLike.congr_fun hd 1
  exact fun hz => zero_ne_one ((map_zero _).symm.trans ((congrArg l hz.symm).trans e))

theorem simple (H : HorizontalTest B j (s, c j p)) (hz : R.chart.reduced.jacobian 0 = 0) :
    fderiv ℝ R.chart.reduced.jacobian 0 east ≠ 0 := by
  let f := LocusLow B j b
  let ι₀ : ℝ → Q × Q × ℝ := fun t => (0, 0, 2 * t)
  have he : f ∘ trackPoint R =ᶠ[𝓝 0] ι₀ ∘ (fun t => R.chart.reduced.jacobian (t, 0)) :=
    h.boundary_vector.mono fun _ hp => Prod.ext hp.1 (Prod.ext hp.2.1 hp.2.2.2)
  have hf : f (trackPoint R 0) = 0 := he.eq_of_nhds.trans (by
    change ι₀ (R.chart.reduced.jacobian 0) = _
    simp [hz, ι₀, Prod.mk_zero_zero])
  have hi : Injective (fderiv ℝ f (trackPoint R 0)) := by
    have heq : trackPoint R 0 = ((s, c j p), r, R.coefficient 2 0) := by
      unfold trackPoint
      rw [show ((0 : ℝ), (0 : ℝ)) = (0 : V) by rfl, midpoint_zero, parameter_zero]
    rw [heq] at hf ⊢
    exact H.simple b (r, R.coefficient 2 0) hf
  intro h₀
  apply h.track_ne
  apply hi
  rw [map_zero]
  by_cases hd : DifferentiableAt ℝ f (trackPoint R 0)
  · have d := he.fderiv_eq (𝕜 := ℝ)
    have hg : DifferentiableAt ℝ (fun t => R.chart.reduced.jacobian (t, 0)) 0 :=
      (h.smooth_jacobian.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    rw [fderiv_comp _ hd ((smooth_trackPoint R).differentiableAt (by simp)),
      fderiv_comp _ (show DifferentiableAt ℝ ι₀ _ by unfold ι₀; fun_prop) hg,
      fderiv_slice_left (h.smooth_jacobian.differentiable (by simp) 0)] at d
    refine (DFunLike.congr_fun d 1).trans ?_
    change fderiv ℝ ι₀ _ (fderiv ℝ R.chart.reduced.jacobian 0 east) = 0
    rw [h₀, map_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

end Timed
end Resolved

end

/-! ## The fourth signed derivative and the MM7 inward test -/

section

namespace Resolved

variable {R : Resolved B s p j b r}

namespace Timed

variable (h : R.Timed)

include h

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem inward_jacobian :
    fderiv ℝ R.chart.reduced.jacobian 0 north =
      iteratedDeriv 4 (fun t : ℝ => R.chart.reduced.height (0, t ^ 2)) 0 / 12 := by
  let g (t : ℝ) := R.chart.reduced.height (0, t)
  have hg : ContDiff ℝ ∞ g := h.smooth_height.comp (contDiff_const.prodMk contDiff_id)
  have hd : deriv g = fun t => R.chart.reduced.jacobian (0, t) := by
    rw [h.jacobian]
    exact funext fun t => DFunLike.congr_fun
      (fderiv_slice_right (h.smooth_height.differentiable (by simp) (0, t))) 1
  rw [← iteratedDeriv_two_eq_four_comp_sq_div_twelve hg.contDiffAt,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hd]
  exact (DFunLike.congr_fun (fderiv_slice_right
    (h.smooth_jacobian.differentiable (by simp) 0)) 1).symm

theorem inward (H : HorizontalTest B j (s, c j p)) (hz : R.chart.reduced.jacobian 0 = 0) :
    fderiv ℝ R.chart.reduced.jacobian 0 north ≠ 0 := by
  intro hn
  have he := (h.fixed_jets 5 le_rfl).self_of_nhds (R.coefficient 4 0) (fun _ => rfl)
  let v := R.vector 0 (R.coefficient 2 0) (R.coefficient 4 0)
  have ho (i : Fin 6) (hi : Odd i.val) : v i = 0 :=
    (he i (Nat.le_of_lt_succ i.isLt)).trans (even_projection R 0 hi)
  have h₂ : ht (v 2) = 0 := by
    have ha : v 2 = _ := (he 2 (by decide)).trans (second_projection R 0)
    rw [ha, h.project_height]
    change 2 * R.chart.reduced.jacobian 0 = 0
    rw [hz, mul_zero]
  have hv : ht (v 4) = 0 := by
    rw [h.inward_jacobian, h.2.2] at hn
    have h₄ : v 4 = _ := he 4 (by decide)
    have hg : ContDiff ℝ ∞ (fun t : ℝ => R.γ (0, t ^ 2)) :=
      R.projects.1.comp (contDiff_const.prodMk (contDiff_id.pow 2))
    rw [h₄, show (4 : Fin 6).val = (4 : ℕ) from rfl,
      ← ht.iteratedDeriv_comp_left (i := 4) hg.contDiffAt (by simp)]
    exact (div_eq_zero_iff.mp hn).resolve_right (by norm_num)
  apply H.inward b (r, R.coefficient 2 0, R.coefficient 4 0)
  have h₀ : (v 1, v 3, ht (v 2)) = 0 := Prod.ext (ho 1 (by decide)) (Prod.ext (ho 3 (by decide)) h₂)
  have hall : ((v 1, v 3, ht (v 2)), v 5, ht (v 4)) = 0 :=
    Prod.ext h₀ (Prod.ext (ho 5 (by decide)) hv)
  simp only [v, vector, midpoint_zero, parameter_zero] at hall
  exact hall

theorem typical (H : HorizontalTest B j (s, c j p)) : Change.Typical R.chart.reduced := by
  have he : fderiv ℝ R.chart.reduced.time 0 east = 1 := DFunLike.congr_fun h.time_derivative _
  have hn : fderiv ℝ R.chart.reduced.time 0 north = 0 := DFunLike.congr_fun h.time_derivative _
  have ht₀ : fderiv ℝ R.chart.reduced.time 0 east ≠ 0 := he.symm ▸ one_ne_zero
  by_cases hz : R.chart.reduced.jacobian 0 = 0
  · refine .inr (.inr ⟨ht₀, hz, h.simple H hz, ?_⟩)
    rw [hn, he, neg_zero]
    exact h.inward H hz
  · exact .inl ⟨ht₀, hz⟩

end Timed
end Resolved

end

/-! ## The generic branch tests in the active region -/

section

/-- The three possible reduced flags and the required rank conditions (F l.587–601). -/
structure Classified (B : FlagFamily M) (s : ℝ) (p : M) : Prop where
  charts : Nonempty (FlagBranchChart B s p)
  typical : ∀ β : FlagBranchChart B s p, Change.Typical β.reduced
  fold : ∀ β : FlagBranchChart B s p, β.reduced.IsBranchFold → B.IsRegularFamilyBranch s p
  horizontal : ¬B.IsHeightCritical s p → ∀ β : FlagBranchChart B s p, β.reduced.IsHorizontal →
    B.IsTransverseHeightBranch s p

theorem Resolved.classified (R : Resolved B s p j b r) (h : FoldTest B j (s, c j p))
    (H : HorizontalTest B j (s, c j p))
    (hc : B.IsHeightCritical s p → B.MorseBranchRegular s p) : Classified B s p := by
  refine ⟨⟨R.chart⟩, ?_, fun β hf => fold_rank hc β hf R,
    fun hn β hh => R.transverse_height hn β hh.1⟩
  intro β
  by_cases ht : fderiv ℝ R.chart.reduced.time 0 east = 0
  · obtain ⟨e⟩ := change β R.chart
    exact Or.inr (Or.inl (e.fold (R.fold h ht fun h₀ => morse_time R.chart (hc h₀) ht)))
  · obtain ⟨D, hd⟩ := R.timed ht
    obtain ⟨e⟩ := change β D.chart
    exact e.typical (hd.typical H)

theorem ae_classified (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e cut a fun B s p => B.IsBranch s p →
      (B.IsHeightCritical s p → B.MorseBranchRegular s p) → Classified B s p := by
  filter_upwards [ae_resolved F e hb (d := d) (by omega), ae_fold F e hb hd,
    ae_horizontal F e hb hd] with a hr hf hh
  intro hu B s p hp act hb hc
  obtain ⟨j, hj, hm⟩ := covers F hp
  obtain ⟨b, r, ⟨R⟩⟩ := hr hu s p hp act hb j hj hm
  exact R.classified (hf hu s p hp act j hj hm) (hh hu s p hp act j hj hm) hc

open BirthDeath FlagNormals

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem Classified.ordinary (h : Classified B s p) (hs : s ∈ Ioo (0 : ℝ) 1) (hp : p ∈ B.core)
    (hb : B.IsBranch s p) (hc : ¬B.IsHeightCritical s p) (ho : B.IsNonexceptional s) :
    FlagConfiguration.regularSingle (A := B) s p := by
  obtain ⟨β⟩ := h.charts
  rcases h.typical β with ht | hf | hh
  · exact Or.inr ⟨hb, hc, β, ht⟩
  · have hi : fderiv ℝ β.reduced.time 0 north ≠ 0 := by
      intro he
      exact hf.2.2 (by rw [ReducedBranchFlag.jacobian, hf.1, he, zero_mul, zero_mul, sub_zero])
    rcases lt_or_gt_of_ne (mul_ne_zero hf.2.1 hi) with hn | hn
    · exact (no_exception (a := onePoint s hp) hs ho .branchConfluenceHyperbolic
        ⟨p, onePoint_sources _ _, hb, hc, h.fold β hf, β, hf, hn⟩).elim
    · exact (no_exception (a := onePoint s hp) hs ho .branchConfluenceElliptic
        ⟨p, onePoint_sources _ _, hb, hc, h.fold β hf, β, hf, hn⟩).elim
  · apply (no_exception (a := onePoint s hp) hs ho .horizontalBranch ?_).elim
    refine ⟨⟨p, onePoint_sources _ _, hb, hc, β, hh⟩, fun q hq => ?_⟩
    have e : q = p := Finset.mem_singleton.mp hq
    exact e.symm ▸ h.horizontal hc β hh

end

end ExoticS4.Movie.BranchJet
