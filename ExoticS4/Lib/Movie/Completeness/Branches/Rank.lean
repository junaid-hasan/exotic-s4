module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Cusp

/-! # Equations for the kernel direction at a branch (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BranchJet

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ}

/-! ## The two charts of a kernel direction in the source plane -/

section

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)

open CriticalProjection FlagFamily

/-- A coordinate functional on the source plane (F l.587–601). -/
def axis (b : Bool) : Dual := if b then fst ℝ ℝ ℝ else snd ℝ ℝ ℝ

/-- The corresponding coordinate vector (F l.587–601). -/
def basis (b : Bool) : V := if b then (1, 0) else (0, 1)

/-- A projective direction normalized in one of two coordinate charts (F l.587–601). -/
def dir (b : Bool) (r : ℝ) : V := basis b + r • basis (!b)

theorem smooth_dir (b : Bool) : ContDiff ℝ ∞ (dir b) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

@[simp] theorem axis_basis (b : Bool) : axis b (basis b) = 1 := by cases b <;> rfl

@[simp] theorem axis_other (b : Bool) : axis b (basis (!b)) = 0 := by cases b <;> rfl

@[simp] theorem axis_dir (b : Bool) (r : ℝ) : axis b (dir b r) = 1 := by simp [dir]

@[simp] theorem other_dir (b : Bool) (r : ℝ) : axis (!b) (dir b r) = r := by
  have h := axis_other (!b)
  rw [Bool.not_not] at h
  simp [dir, h]

theorem dir_ne (b : Bool) (r : ℝ) : dir b r ≠ 0 :=
  fun h => one_ne_zero ((axis_dir b r).symm.trans (h.symm ▸ map_zero _))

theorem expand (b : Bool) (r : ℝ) (v : V) :
    v = axis b v • dir b r + (axis (!b) v - axis b v * r) • basis (!b) := by
  cases b <;> ext <;> simp [axis, dir, basis]

theorem kernel_dir {D : DMap} (hi : ¬Injective D) :
    ∃ (b : Bool) (r : ℝ), D (dir b r) = 0 := by
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨w, hw, hn⟩ := hi
  obtain ⟨b, hb⟩ : ∃ b, axis b w ≠ 0 := by
    by_contra! h
    exact hn (Prod.ext (h true) (h false))
  refine ⟨b, axis (!b) w / axis b w, ?_⟩
  have h := expand b (axis (!b) w / axis b w) w
  rw [mul_div_cancel₀ _ hb, sub_self, zero_smul, add_zero] at h
  rw [h, map_smul] at hw
  exact (smul_eq_zero.mp hw).resolve_left hb

theorem other_ne {D : DMap} {b : Bool} {r : ℝ} (hn : D ≠ 0) (hd : D (dir b r) = 0) :
    D (basis (!b)) ≠ 0 := by
  intro h
  apply hn
  refine ContinuousLinearMap.ext fun w => ?_
  rw [expand b r w, map_add, map_smul, map_smul, hd, h, smul_zero, smul_zero, add_zero, zero_apply]

theorem linear_kernel {D : DMap} {b : Bool} {r : ℝ} (hn : D ≠ 0) (hd : D (dir b r) = 0)
    {w : V} (hw : D w = 0) : w = axis b w • dir b r := by
  have he := expand b r w
  rw [he, map_add, map_smul, map_smul, hd, smul_zero, zero_add] at hw
  rw [(smul_eq_zero.mp hw).resolve_right (other_ne hn hd), zero_smul, add_zero] at he
  exact he

theorem axis_range {D : DMap} {b : Bool} {r : ℝ} (hd : D (dir b r) = 0)
    (w : V) : ∃ a : ℝ, D w = a • D (basis (!b)) := by
  refine ⟨axis (!b) w - axis b w * r, ?_⟩
  nth_rw 1 [expand b r w]
  rw [map_add, map_smul, map_smul, hd, smul_zero, zero_add]

end

/-! ## First and second derivatives along the kernel of a branch -/

section

open SpatialJets CriticalProjection

local notation "Site" => (Fin 1 → Jet)

open FlagFamily

local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)

/-- The derivative of the projection in the chosen direction (F l.587–601). -/
def raw (b : Bool) (r : ℝ) (z : Jet) : Q := z.2.1 (dir b r)

/-- Derivative of the kernel equation with respect to position and slope (F l.587–601). -/
def rate (b : Bool) (r : ℝ) (u : W) (z : Jet) : Q :=
  z.2.2 u.1 (dir b r) + u.2 • z.2.1 (basis (!b))

/-- The kernel equation and its variation at fixed time (F l.587–601). -/
def extended (b : Bool) (x : Dir) (z : Site) : Q × Q :=
  (raw b x.1 (z 0), rate b x.1 x.2 (z 0))

/-- The extended equations with spatial velocity in the kernel direction (F l.587–601). -/
def tangent (b : Bool) (x : V) (z : Site) : Q × Q :=
  extended b (x.1, dir b x.1, x.2) z

theorem smooth_extended (b : Bool) : ContDiff ℝ ∞ (uncurry (extended b)) := by
  unfold uncurry extended raw rate dir
  fun_prop

theorem smooth_tangent (b : Bool) : ContDiff ℝ ∞ (uncurry (tangent b)) :=
  (smooth_extended b).comp ((contDiff_fst.fst.prodMk
    (((smooth_dir b).comp contDiff_fst.fst).prodMk contDiff_fst.snd)).prodMk contDiff_snd)

theorem lift_rate (b : Bool) (r : ℝ) (u : W) (hu : u.1 ≠ 0) (y : Q × Q) :
    ∃ z : Jet, Symmetric z ∧ raw b r z = y.1 ∧ rate b r u z = y.2 := by
  obtain ⟨H, hH, h⟩ := lift_hessian hu ((axis b).smulRight y.2)
  refine ⟨(0, (axis b).smulRight y.1, H), hH, ?_, ?_⟩
  · simp [raw]
  · simp [rate, h]

theorem full_extended (b : Bool) :
    FullRows {x : Dir | x.2.1 ≠ 0} (extended b) := by
  intro x hx z hz y
  obtain ⟨v, hv, h₁, h₂⟩ := lift_rate b x.1 x.2 hx y
  refine ⟨fun _ => v, fun _ => hv, fun t => Prod.ext ?_ ?_⟩
  · change ((z 0).2.1 + t • v.2.1) (dir b x.1) = t • y.1
    rw [add_apply, smul_apply, show (z 0).2.1 (dir b x.1) = 0 from congrArg Prod.fst hz,
      show v.2.1 (dir b x.1) = _ from h₁, zero_add]
  · have hz' : rate b x.1 x.2 (z 0) = 0 := congrArg Prod.snd hz
    change rate b x.1 x.2 (z 0 + t • v) = t • y.2
    rw [← h₂]
    unfold rate at hz' ⊢
    change ((z 0).2.2 + t • v.2.2) x.2.1 (dir b x.1) +
      x.2.2 • ((z 0).2.1 + t • v.2.1) (basis (!b)) = _
    rw [add_apply, add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_add,
      smul_comm x.2.2 t, add_add_add_comm, hz', zero_add, smul_add]

theorem full_tangent (b : Bool) : FullRows univ (tangent b) := by
  intro x _ z hz
  exact full_extended b (x.1, dir b x.1, x.2) (dir_ne _ _) z hz

end

/-! ## Tests at a single active point in a fixed finite atlas -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest

local notation "Site" => (Fin 1 → Jet)

open FlagFamily

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A local condition in every chosen chart at an active source (F l.587–601). -/
def InAtlas (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E) (b : E → ℝ) (a : P)
    (test : FlagFamily M → M → S → Prop) : Prop :=
  ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
    let B := F.displace _ hu.smooth hu.spatial
    ∀ s (p : M), p ∈ F.core → b (e (s, F.embed s p)) ≠ 0 →
      ∀ j ∈ SpatialJets.cover F, p ∈ (c j).source → test B j (s, c j p)

/-- The single-site jet equations written in source coordinates (F l.587–601). -/
def single (R : X → Site → Y) (B : FlagFamily M) (j : M) (q : S × X) :=
  R q.2 (fun _ => atChart B.projection j q.1.1 q.1.2)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem smooth_single {R : X → Site → Y} (h : ContDiff ℝ ∞ (uncurry R))
    (B : FlagFamily M) (j : M) {x : S × X} (hx : x.1.2 ∈ (c j).target) :
    ContDiffAt ℝ ∞ (single R B j) x := by
  have h₁ := (contDiffOn_family_chart B.smooth j).contDiffAt
    ((isOpen_univ.prod (c j).open_target).mem_nhds (x := x.1) ⟨trivial, hx⟩)
  have h₂ : ContDiffAt ℝ ∞ (fun q : S × X => atChart B.projection j q.1.1 q.1.2) x :=
    smooth_jet (g := fun z : S × X => B.projection z.1.1 ∘ (c j).symm)
      (w := fun z => z.1.2)
      (h₁.fst.comp (g := fun z : S => B.projection z.1 ((c j).symm z.2))
        (f := fun z : (S × X) × V => (z.1.1.1, z.2)) (x, x.1.2)
        (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd)) contDiffAt_fst.snd
  exact h.contDiffAt.comp (f := fun q : S × X =>
    (q.2, fun _ : Fin 1 => atChart B.projection j q.1.1 q.1.2)) x
    (contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun _ => h₂))

theorem ae_single (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 ≤ d)
    {G : Set X} {R : X → Site → Y} (smooth : ContDiff ℝ ∞ (uncurry R))
    (full : FullRows G R) :
    ∀ᵐ a : P ∂Measure.addHaar, InAtlas F e cut a fun B j z =>
      ∀ u ∈ G, single R B j (z, u) = 0 → Surjective (fderiv ℝ (single R B j) (z, u)) := by
  filter_upwards [ae_rank_cover F e hb (k := 0) hd G R smooth full.lift] with a h
  intro hu B s p hp act j hj mem u hg hz
  let Z := ((ℝ × (Fin 1 → V)) × X)
  let π₀ (q : Z) := ((q.1.1, q.1.2 0), q.2)
  let x : Z := ((s, fun _ => c j p), u)
  have hπ : ContDiff ℝ ∞ π₀ := by unfold π₀; fun_prop
  apply descend (g := π₀) (x := x) (hπ.differentiable (by simp) _)
    ((smooth_single smooth B j ((c j).map_source mem)).differentiableAt (by simp))
  have hr := h hu s (fun _ => p) (fun _ _ _ => by omega) (fun _ => hp) (fun _ => act)
    (fun _ => j) (fun _ => hj) (fun _ => mem) u hg hz
  have he : single R B j ∘ π₀ =
      fun q : Z => R q.2 (sample B (fun _ => j) q.1) :=
    funext fun q => congrArg (R q.2) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  rw [he]
  exact hr

end

/-! ## The derivative of the projective branch equation -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)

/-- Inclusion of midpoint and slope variations at fixed time (F l.587–601). -/
def vertical : W →L[ℝ] T :=
  ((inr ℝ ℝ V).comp (fst ℝ V ℝ)).prod (snd ℝ V ℝ)

/-- Projection of the branch variables to outer time (F l.587–601). -/
def time : T →L[ℝ] ℝ := (fst ℝ ℝ V).comp (fst ℝ S ℝ)

/-- The projection kernel equation at the diagonal (F l.587–601). -/
def boundary (B : FlagFamily M) (j : M) (b : Bool) (x : T) : Q :=
  slope B j x.1 (dir b x.2)

variable (B : FlagFamily M) (j : M) (b : Bool) {x : T}

theorem smooth_boundary (h : x.1.2 ∈ (c j).target) :
    ContDiffAt ℝ ∞ (boundary B j b) x :=
  ((smooth_slope B j (x := x.1) h).comp x (f := Prod.fst) contDiffAt_fst).clm_apply
    ((smooth_dir b).comp contDiff_snd).contDiffAt

theorem boundary_rate (h : x.1.2 ∈ (c j).target) (u : W) :
    fderiv ℝ (boundary B j b) x (vertical u) =
      rate b x.2 u (atChart B.projection j x.1.1 x.1.2) := by
  have hd := (smooth_slope B j (x := x.1) h).differentiableAt (by simp)
  have d := hd.hasFDerivAt.comp (f := Prod.fst) x hasFDerivAt_fst
  have dd : HasFDerivAt (fun z : T => dir b z.2)
      ((snd ℝ S ℝ).smulRight (basis (!b))) x :=
    (hasFDerivAt_snd.smul_const (basis (!b))).const_add (basis b)
  have he := DFunLike.congr_fun (d.clm_apply dd).fderiv (vertical u)
  have hs := DFunLike.congr_fun (fderiv_slice_right hd) u.1
  change (fderiv ℝ (boundary B j b) x (vertical u)) =
    slope B j x.1 (u.2 • basis (!b)) +
      fderiv ℝ (slope B j) x.1 (0, u.1) (dir b x.2) at he
  rw [he, map_smul, add_comm]
  exact congrArg (fun D : DMap => D (dir b x.2) + u.2 • slope B j x.1 (basis (!b))) hs.symm

theorem boundary_prolong (h : x.1.2 ∈ (c j).target) (u : W) :
    single (extended b) B j =ᶠ[𝓝 (x.1, x.2, u)]
      prolong (boundary B j b) vertical ∘ (fun z : S × Dir => ((z.1, z.2.1), z.2.2)) := by
  have hc : ContinuousAt (fun z : S × Dir => z.1.2) (x.1, x.2, u) :=
    continuousAt_fst.snd
  filter_upwards [hc.eventually_mem ((c j).open_target.mem_nhds h)] with z hz
  exact Prod.ext rfl (boundary_rate B j b (x := (z.1, z.2.1)) hz z.2.2).symm

end

/-! ## The spatial fold test on the diagonal -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)

/-- Regularity of the branch locus, the fold test and the curvature condition (F l.587–601). -/
structure BoundaryRank (B : FlagFamily M) (j : M) (b : Bool) (x : T) : Prop where
  regular : Surjective (fderiv ℝ (boundary B j b) x)
  fold : Fold (boundary B j b) time x
  curved : ∀ a, fderiv ℝ (boundary B j b) x (vertical (dir b x.2, a)) ≠ 0

variable {B : FlagFamily M} {j p : M} {b : Bool} {s : ℝ}

theorem slope_ne (B : FlagFamily M) (s : ℝ) (hm : p ∈ (c j).source) :
    slope B j (s, c j p) ≠ 0 := by
  intro h
  apply nonzero_projection B s p
  refine ContinuousLinearMap.ext fun u => (first_change B s hm u).trans ?_
  exact DFunLike.congr_fun h _

theorem boundary_rank {x : T} (hm : x.1.2 ∈ (c j).target)
    (hd : slope B j x.1 ≠ 0) (hz : boundary B j b x = 0)
    (he : ∀ u : Dir, u.2.1 ≠ 0 → single (extended b) B j (x.1, u) = 0 →
      Surjective (fderiv ℝ (single (extended b) B j) (x.1, u)))
    (ht : ∀ u : V, single (tangent b) B j (x.1, u) = 0 →
      Surjective (fderiv ℝ (single (tangent b) B j) (x.1, u))) :
    BoundaryRank B j b x := by
  have hs := smooth_boundary B j b hm
  have h (u : W) (hv : vertical u ≠ 0)
      (hk : fderiv ℝ (boundary B j b) x (vertical u) = 0) :
      Surjective (fderiv ℝ (prolong (boundary B j b) vertical) (x, u)) := by
    have h₀ : u.1 ≠ 0 := by
      intro e
      rw [boundary_rate _ _ _ hm] at hk
      unfold rate at hk
      rw [e, map_zero, zero_apply, zero_add] at hk
      have n : u.2 = 0 := (smul_eq_zero.mp hk).resolve_right (other_ne hd hz)
      exact hv ((congrArg vertical (show u = 0 from Prod.ext e n)).trans (map_zero _))
    let π₀ (z : S × Dir) : T × W := ((z.1, z.2.1), z.2.2)
    have hp : ContDiff ℝ ∞ π₀ := by unfold π₀; fun_prop
    have eq := boundary_prolong B j b hm u
    apply descend (g := π₀) (x := (x.1, x.2, u)) (hp.differentiable (by simp) _)
      ((smooth_prolong hs vertical u).differentiableAt (by simp))
    rw [← eq.fderiv_eq]
    exact he _ h₀ (eq.eq_of_nhds.trans (Prod.ext hz hk))
  refine ⟨rank_of_prolong (L := vertical) hs (fun _ _ e => Prod.ext
    (congrArg (fun z => z.1.2) e) (congrArg (fun z => z.2) e))
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod]) h,
    fold_of_prolong (L := vertical) hs (fun w hw => ⟨(w.1.2, w.2), Prod.ext
      (Prod.ext (Eq.symm hw) rfl) rfl⟩)
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod]) h, ?_⟩
  intro a ha
  have hr := ht (x.2, a) (Prod.ext hz ((boundary_rate B j b hm _).symm.trans ha))
  have bound := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (single (tangent b) B j) (x.1, (x.2, a))).toLinearMap) hr
  simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod] at bound

theorem ae_boundaryRank (F : FlagFamily M) (e : (ℝ × Ambient) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, InAtlas F e cut a fun B j z =>
      ∀ (b : Bool) (r : ℝ), boundary B j b (z, r) = 0 → BoundaryRank B j b (z, r) := by
  filter_upwards [ae_all_iff.mpr fun b => ae_single F e hb hd (smooth_extended b)
      (full_extended b), ae_all_iff.mpr fun b =>
      ae_single F e hb hd (smooth_tangent b) (full_tangent b)] with a he ht
  intro hu B s p hp act j hj hm b r hz
  exact boundary_rank ((c j).map_source hm) (slope_ne B s hm) hz (he b hu s p hp act j hj hm)
    (fun u => ht b hu s p hp act j hj hm u trivial)

end

/-! ## From a kernel direction to the physical minors -/

section

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)

open CriticalProjection CerfTest FlagFamily

/-- Projection to the two planar coordinates (F l.587–601). -/
def planar : Q →L[ℝ] V :=
  (fst ℝ ℝ V).prod ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ V))

/-- The two alternating components involving the height coordinate (F l.587–601). -/
def wedge (x : Q) : Q →L[ℝ] V :=
  ht x • planar - ht.smulRight (planar x)

/-- Two minors detecting rank loss in the chosen projection coordinates (F l.587–601). -/
def minors (D : DMap) : V := wedge (D (1, 0)) (D (0, 1))

theorem smooth_minors : ContDiff ℝ ∞ minors := by
  change ContDiff ℝ ∞ (fun D : DMap =>
    ht (D (1, 0)) • planar (D (0, 1)) - ht (D (0, 1)) • planar (D (1, 0)))
  fun_prop

theorem exterior (D : DMap) (w v : V) :
    wedge (D w) (D v) = (w.1 * v.2 - w.2 * v.1) • minors D := by
  have e (u : V) : D u = u.1 • D (1, 0) + u.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg D (by ext <;> simp)
  rw [e w, e v]
  simp only [minors, wedge, sub_apply, smul_apply, smulRight_apply, map_add, map_smul, smul_eq_mul]
  module

theorem minors_zero {D : DMap} (h : ¬Injective D) : minors D = 0 := by
  obtain ⟨b, r, hr⟩ := kernel_dir h
  have e := exterior D (basis (!b)) (dir b r)
  rw [hr, map_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by cases b <;> simp [basis, dir])

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem rank_wedge {f g : X → Q} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (hz : f x = 0) (hg₁ : ht (g x) = 1)
    (hr : Surjective (fderiv ℝ f x)) :
    Surjective (fderiv ℝ (fun z => wedge (g z) (f z)) x) := by
  let R (z : X) (w : Q) := wedge (g z) w
  have hs : ContDiffAt ℝ ∞ (uncurry R) (x, 0) := by
    have h : ContDiffAt ℝ ∞ (fun z : X × Q => g z.1) (x, 0) :=
      hg.comp (f := Prod.fst) (x, 0) contDiffAt_fst
    exact ((ht.contDiff.contDiffAt.comp _ h).smul
      (planar.contDiff.comp contDiff_snd).contDiffAt).sub
      ((ht.contDiff.comp contDiff_snd).contDiffAt.smul
        (planar.contDiff.contDiffAt.comp _ h))
  have e : action R x = wedge (g x) := by
    have d := fderiv_slice_right (hs.differentiableAt (by simp))
    exact d.symm.trans (wedge (g x)).hasFDerivAt.fderiv
  intro y
  let w : Q := (y.1, y.2, 0)
  obtain ⟨v, hv⟩ := hr w
  refine ⟨v, ?_⟩
  rw [action_velocity hf hz hs (fun _ => map_zero _) EventuallyEq.rfl, e, hv]
  change ht (g x) • planar w - ht w • planar (g x) = y
  rw [hg₁, show ht w = 0 from rfl, zero_smul, one_smul, sub_zero]
  rfl

end

/-! ## Transversality of the physical branch minors in the preferred chart -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "DMap" => (V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "T" => (S × ℝ)
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

theorem rank_minors {g : X → Z} {D : Z → DMap} {v : X → V} {f : X → Q}
    {x : X} (hg : ContDiffAt ℝ ∞ g x) (hD : ContDiffAt ℝ ∞ D (g x))
    (hv : ContDiffAt ℝ ∞ v x) (hd : ¬Injective (D (g x))) (hh : ht.comp (D (g x)) ≠ 0)
    (he : f =ᶠ[𝓝 x] fun z => D (g z) (v z)) (hz : f x = 0)
    (hr : Surjective (fderiv ℝ f x)) :
    Surjective (fderiv ℝ (minors ∘ D) (g x)) := by
  obtain ⟨w, hw⟩ := unit_vector hh
  let G (z : X) := D (g z) w
  have hs : ContDiffAt ℝ ∞ G x := (hD.comp _ hg).clm_apply contDiffAt_const
  have hf : ContDiffAt ℝ ∞ f x := ((hD.comp _ hg).clm_apply hv).congr_of_eventuallyEq he
  have rank := rank_wedge hf hs hz hw hr
  let R (z : X) (a : V) := (w.1 * (v z).2 - w.2 * (v z).1) • a
  have sm : ContDiffAt ℝ ∞ (uncurry R) (x, 0) := by
    have s := hv.comp (x, (0 : V)) (f := Prod.fst) contDiffAt_fst
    exact ((contDiffAt_const.mul s.snd).sub (contDiffAt_const.mul s.fst)).smul contDiffAt_snd
  refine rank_of_change (hg.differentiableAt (by simp))
    ((smooth_minors.contDiffAt.comp _ hD).differentiableAt (by simp))
    (minors_zero hd) (sm.differentiableAt (by simp)) (fun _ => smul_zero _) ?_ rank
  filter_upwards [he] with z hz
  exact (congrArg (wedge (G z)) hz).trans (exterior _ _ _)

variable {B : FlagFamily M} {s : ℝ} {j p : M} {b : Bool} {r : ℝ}

theorem transition (B : FlagFamily M) (b : Bool) (s r : ℝ)
    (hm : p ∈ (c j).source) :
    let φ := c p ∘ (c j).symm
    boundary B j b =ᶠ[𝓝 ((s, c j p), r)] fun z =>
      slope B p (z.1.1, φ z.1.2) (fderiv ℝ φ z.1.2 (dir b z.2)) := by
  let a := ((s, c j p), r)
  have h : ContinuousAt (fun z : T => z.1.2) a := continuousAt_fst.snd
  have h₁ := (c j).map_source hm
  have h₂ : (c j).symm (c j p) ∈ (c p).source := by
    rw [(c j).left_inv hm]
    exact mem_chart_source _ _
  filter_upwards [h.eventually_mem ((c j).open_target.mem_nhds h₁),
    (((c j).symm.continuousAt h₁).comp (f := fun z : T => z.1.2) h).eventually_mem
      ((c p).open_source.mem_nhds h₂)] with z hj hp
  exact DFunLike.congr_fun (slope_change B z.1.1 hj hp) _

end

/-! ## The family and fixed-time Whitney tests at a projection branch -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "T" => (S × ℝ)
local notation "W" => (V × ℝ)
variable {B : FlagFamily M} {s : ℝ} {j p : M} {b : Bool} {r : ℝ}

theorem slope_singular (hm : p ∈ (c j).source) (hb : B.IsBranch s p) :
    ¬Injective (slope B j (s, c j p)) := by
  intro h
  apply hb
  apply injective_mvfderiv_iff.mp
  intro v w e
  exact (change_bijective hm).1 (h
    ((first_change B s hm v).symm.trans (e.trans (first_change B s hm w))))

theorem family_minors (hm : p ∈ (c j).source) (hb : B.IsBranch s p)
    (hc : ¬B.IsHeightCritical s p) (hz : boundary B j b ((s, c j p), r) = 0)
    (hr : Surjective (fderiv ℝ (boundary B j b) ((s, c j p), r))) :
    B.IsRegularFamilyBranch s p := by
  let φ := c p ∘ (c j).symm
  let a := ((s, c j p), r)
  let g (z : T) := (z.1.1, φ z.1.2)
  have e : g a = (s, c p p) := Prod.ext rfl (congrArg (c p) ((c j).left_inv hm))
  have hφ := EndpointWhitney.smooth_reading_transition hm (mem_chart_source V p)
  have hg : ContDiffAt ℝ ∞ g a := contDiffAt_fst.fst.prodMk
    (hφ.comp (f := fun z : T => z.1.2) a contDiffAt_fst.snd)
  have hd : ContDiffAt ℝ ∞ (slope B p) (g a) := by
    rw [e]
    exact smooth_slope B p (mem_chart_target _ _)
  have hv : ContDiffAt ℝ ∞ (fun z : T => fderiv ℝ φ z.1.2 (dir b z.2)) a :=
    ((hφ.fderiv_right (m := ∞) (by simp)).comp (f := fun z : T => z.1.2) a
      contDiffAt_fst.snd).clm_apply ((smooth_dir b).comp contDiff_snd).contDiffAt
  have hn : ¬Injective (slope B p (g a)) := by
    rw [e]
    exact slope_singular (mem_chart_source _ _) hb
  have hh : ht.comp (slope B p (g a)) ≠ 0 := by
    rw [e, slope_center]
    exact mt (critical_iff _ _ _).mpr hc
  have h := rank_minors hg hd hv hn hh (transition B b s r hm) hz hr
  rw [e] at h
  exact h

/-- The projection kernel equation on a fixed time slice (F l.587–601). -/
def fixed (B : FlagFamily M) (j : M) (b : Bool) (s : ℝ) (w : W) :=
  boundary B j b ((s, w.1), w.2)

theorem fixed_minors (hm : p ∈ (c j).source) (hb : B.IsBranch s p)
    (hc : ¬B.IsHeightCritical s p) (hz : boundary B j b ((s, c j p), r) = 0)
    (hr : Surjective (fderiv ℝ (fixed B j b s) (c j p, r))) :
    B.IsTransverseHeightBranch s p := by
  let φ := c p ∘ (c j).symm
  let a := (c j p, r)
  let g (w : W) := φ w.1
  let D (w : V) := slope B p (s, w)
  let f (w : W) := ((s, w.1), w.2)
  have e : g a = c p p := congrArg (c p) ((c j).left_inv hm)
  have hφ := EndpointWhitney.smooth_reading_transition hm (mem_chart_source V p)
  have hg : ContDiffAt ℝ ∞ g a := hφ.comp a (f := Prod.fst) contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ D (g a) := by
    rw [e]
    exact (smooth_slope B p (x := (s, c p p)) (mem_chart_target _ _)).comp (c p p)
      (f := fun w => (s, w)) (contDiffAt_const.prodMk contDiffAt_id)
  have hv : ContDiffAt ℝ ∞ (fun w : W => fderiv ℝ φ w.1 (dir b w.2)) a :=
    ((hφ.fderiv_right (m := ∞) (by simp)).comp (f := Prod.fst) a contDiffAt_fst).clm_apply
      ((smooth_dir b).comp contDiff_snd).contDiffAt
  have hn : ¬Injective (D (g a)) := by
    rw [e]
    exact slope_singular (mem_chart_source _ _) hb
  have hh : ht.comp (D (g a)) ≠ 0 := by
    unfold D
    rw [e, slope_center]
    exact mt (critical_iff _ _ _).mpr hc
  have hf : ContinuousAt f a := (continuousAt_const.prodMk_nhds continuousAt_fst).prodMk_nhds
    continuousAt_snd
  have h := rank_minors hg hd hv hn hh
    ((transition B b s r hm).comp_tendsto hf.tendsto) hz hr
  rw [e] at h
  exact h

end

end ExoticS4.Movie.BranchJet
