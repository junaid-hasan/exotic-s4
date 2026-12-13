module

public import ExoticS4.Lib.Movie.Completeness.Transversality.MorseSheet

/-! # Critical heights and the kernel of the projection (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.CriticalProjection

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}

/-! ## A nonzero still coordinate at a critical projection branch -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)

/-- Choose one of the two planar coordinates as pivot (F l.599–601). -/
def pivot (b : Bool) : Q →L[ℝ] ℝ := if b then flagCoordinate 1 else flagCoordinate 0

/-- The planar coordinate complementary to the chosen pivot (F l.587–601). -/
def other (b : Bool) : Q →L[ℝ] ℝ := if b then flagCoordinate 0 else flagCoordinate 1

/-- The planar covector annihilating the chosen slope (F l.587–601). -/
def transverse (b : Bool) (a : ℝ) := other b - a • pivot b

/-- The transverse planar and height differentials (F l.587–601). -/
def equations (b : Bool) (a : ℝ) (D : DMap) : Dual × Dual :=
  ((transverse b a).comp D, ht.comp D)

theorem pivot_coordinates (b : Bool) {p q : Q} (hp : pivot b p = pivot b q)
    (ho : other b p = other b q) (hh : ht p = ht q) : p = q := by
  cases b
  · exact Prod.ext hp (Prod.ext ho hh)
  · exact Prod.ext ho (Prod.ext hp hh)

theorem unit_vector {L : Dual} (h : L ≠ 0) : ∃ v, L v = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h₀
    exact h (ContinuousLinearMap.ext h₀)
  exact ⟨(L u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩

/-- Dependence of two covectors on the source plane (F l.599–601). -/
theorem dependent {L R : Dual} (hL : L ≠ 0) (h : ¬ Injective (L.prod R)) :
    ∃ a : ℝ, R = a • L := by
  obtain ⟨v, hv⟩ := unit_vector hL
  refine ⟨R v, ContinuousLinearMap.ext fun w => ?_⟩
  by_contra hn
  let u := w - L w • v
  have hu : L u = 0 := by simp [u, hv]
  have hu' : R u ≠ 0 := by
    change R w ≠ R v • L w at hn
    simpa [u, sub_eq_zero, mul_comm] using hn
  apply h
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod R).toLinearMap) rfl).mpr
  rintro ⟨x, y⟩
  refine ⟨x • v + ((y - x * R v) / R u) • u, Prod.ext ?_ ?_⟩
  · change L _ = x
    simp [hv, hu]
  · change R _ = y
    simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu']
    ring

theorem nonzero_projection (B : FlagFamily M) (s : ℝ) (p : M) :
    B.projectedTangent s p ≠ 0 := by
  intro hz
  let T := B.tangentMap s p
  let D : Dual := (snd ℝ Q ℝ).comp T
  have hit : Injective T := by
    unfold T FlagFamily.tangentMap FlagFamily.sheetAt
    rw [fderiv_comp_chartAt_symm]
    exact B.immersion s p
  have z (v : V) : (T v).1 = 0 :=
    (B.projectedTangent_apply s p v).symm.trans (DFunLike.congr_fun hz v)
  have hi : Injective D := fun v w h => hit (Prod.ext ((z v).trans (z w).symm) h)
  have dim := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap) hi
  simp [FlagSourcePlane, Module.finrank_prod] at dim

/-- At a critical branch the two planar rows are proportional and at least
one is nonzero. The full four-dimensional lift is an immersion (F l.599–601). -/
theorem choose_pivot {B : FlagFamily M} {s : ℝ} {p : M}
    (hc : B.IsHeightCritical s p) (hb : B.IsBranch s p) :
    let D := B.projectedTangent s p
    ∃ b a, (pivot b).comp D ≠ 0 ∧ equations b a D = 0 := by
  let D := B.projectedTangent s p
  have hh : ht.comp D = 0 := (critical_iff B s p).mp hc
  have ex : ∃ b, (pivot b).comp D ≠ 0 := by
    by_contra! h
    apply nonzero_projection B s p
    exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun (h false) v)
      (Prod.ext (DFunLike.congr_fun (h true) v) (DFunLike.congr_fun hh v))
  obtain ⟨b, hp⟩ := ex
  have hi : ¬Injective (((pivot b).comp D).prod ((other b).comp D)) := by
    intro h
    apply hb
    apply injective_mvfderiv_iff.mp
    intro v w he
    exact h (Prod.ext (congrArg (pivot b) he) (congrArg (other b) he))
  obtain ⟨a, ha⟩ := dependent hp hi
  refine ⟨b, a, hp, Prod.ext (ContinuousLinearMap.ext fun v => ?_) hh⟩
  exact sub_eq_zero.mpr (DFunLike.congr_fun ha v)

end

/-! ## The height Hessian along the physical depth direction -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites

local notation "c" => chartAt V (M := M)

open CriticalBranchJet

/-- Tests on one active source of the supported family (F l.587–601). -/
def Active (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) (b : E → ℝ) (a : P)
    (test : FlagFamily M → ℝ → M → Prop) : Prop :=
  ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
    let B := F.displace _ hu.smooth hu.spatial
    ∀ s (p : M), p ∈ F.core → b (e (s, F.embed s p)) ≠ 0 → test B s p

theorem kernel_of_coordinates (B : FlagFamily M) (s : ℝ) (p : M)
    (h : KernelRegular (fun i (z : S) =>
      flagCoordinate i (B.projection z.1 ((c p).symm z.2))) (s, c p p))
    (hc : B.IsHeightCritical s p) : B.MorseBranchKernelRegular s p := by
  let f (z : S) := B.projection z.1 ((c p).symm z.2)
  let x := (s, c p p)
  have sm : ContDiffAt ℝ ∞ f x := ((contDiffOn_family_chart B.smooth p).contDiffAt
    ((isOpen_univ.prod (c p).open_target).mem_nhds (x := x)
      ⟨trivial, mem_chart_target _ _⟩)).fst
  have crit : fderiv ℝ (B.heightInChart p s) (c p p) = 0 :=
    (grad B p s (mem_chart_target _ _)).trans (critical (mem_chart_source V p) hc)
  have cg (v : V) : fderiv ℝ (flagCoordinate 2 ∘ f) x (0, v) = 0 :=
    (DFunLike.congr_fun (fderiv_slice_right ((sm.snd.snd).differentiableAt
      (by simp))).symm v).trans (DFunLike.congr_fun crit v)
  intro v hv ker
  refine h cg v (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)) ?_
  intro i
  change fderiv ℝ (flagCoordinate i ∘ f) x (0, v) = 0
  rw [(flagCoordinate i).fderiv_comp_left (sm.differentiableAt (by simp))]
  exact (congrArg (flagCoordinate i) ker).trans (map_zero _)

theorem ae_kernel (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e b a fun B s p =>
      B.IsHeightCritical s p → B.MorseBranchKernelRegular s p := by
  filter_upwards [ae_preferred_kernel F e hb hd] with a h
  intro hu B s p hp act
  have eqn (i : Fin 3) (t : ℝ) (q : M) :
      coordinates F e b a i t q = flagCoordinate i (B.projection t q) := by
    change _ = flagCoordinate i (displaced F e b a t q)
    fin_cases i <;> simp [coordinates, displaced, projectedPolynomialMotion,
      flagCoordinate, FlagFamily.projection, Fin.sum_univ_three]
  apply kernel_of_coordinates
  simpa only [eqn] using h s p hp act

end

/-! ## Independent variations of the critical branch equations -/

section

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)
local notation "Site" => (Fin 1 → Jet)
local notation "Rows" => (Dual × Dual)

/-- Prescribe the pivot derivative and the two residual rows (F l.599–601). -/
theorem lift_slope (b : Bool) (a : ℝ) (L : Dual) (y : Rows) :
    ∃ D : DMap, (pivot b).comp D = L ∧ equations b a D = y := by
  let R := y.1 + a • L
  obtain ⟨D, hp, hr, hh⟩ : ∃ D : DMap, (pivot b).comp D = L ∧
      (other b).comp D = R ∧ ht.comp D = y.2 := by
    cases b
    · exact ⟨L.prod (R.prod y.2), rfl, rfl, rfl⟩
    · exact ⟨R.prod (L.prod y.2), rfl, rfl, rfl⟩
  refine ⟨D, hp, Prod.ext (ContinuousLinearMap.ext fun v => ?_) hh⟩
  change (other b).comp D v - a • (pivot b).comp D v = y.1 v
  rw [hp, hr]
  exact add_sub_cancel_right (y.1 v) (a • L v)

theorem equations_linear (b : Bool) (a : ℝ) (D T : DMap) (t : ℝ) :
    equations b a (D + t • T) = equations b a D + t • equations b a T := by
  simp only [equations, comp_add, comp_smul, Prod.smul_mk, Prod.mk_add_mk]

/-- A symmetric bilinear map can be prescribed on a full row through
any nonzero direction (F l.599–601). -/
theorem lift_hessian {v : V} (h : v ≠ 0) (D : DMap) :
    ∃ H : Bilin, (∀ w u, H w u = H u w) ∧ H v = D := by
  obtain ⟨L, hL⟩ := unit_form h
  let T := L.smulRight D
  refine ⟨T + T.flip - square L (D v), fun w u => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · simp only [sub_apply, add_apply, flip_apply]
    rw [add_comm (T w u), square_symm]
  · simp [T, square, hL]

/-- Critical branch equations on the first spatial jet (F l.587–601). -/
def slopeRows (b : Bool) (a : ℝ) (z : Site) := equations b a (z 0).2.1

theorem smooth_slopeRows (b : Bool) : ContDiff ℝ ∞ (uncurry (slopeRows b)) := by
  unfold uncurry slopeRows equations transverse
  fun_prop

theorem full_slopeRows (b : Bool) : FullRows univ (slopeRows b) := by
  intro a _ z hz y
  obtain ⟨D, _, hD⟩ := lift_slope b a 0 y
  refine ⟨fun _ => (0, D, 0), fun _ _ _ => rfl, fun t => ?_⟩
  change equations b a (z 0).2.1 = 0 at hz
  change equations b a ((z 0).2.1 + t • D) = t • y
  rw [equations_linear, hz, hD, zero_add]

end

/-! ## Singular height Hessians and deficient spatial Whitney rank -/

section

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Site" => (Fin 1 → Jet)
local notation "Rows" => (Dual × Dual)

/-- Critical branch equations with a Hessian null vector (F l.587–601). -/
def degenerate (b : Bool) (x : ℝ × V) (z : Site) : Rows × Dual :=
  (slopeRows b x.1 z, ht.comp ((z 0).2.2 x.2))

/-- The additional equations for failure of the mixed rank condition (F l.587–601). -/
def deficient (b : Bool) (x : ℝ × ℝ × V) (z : Site) : Rows × ℝ × Dual :=
  (slopeRows b x.1 z, pivot b ((z 0).2.1 x.2.2),
    (transverse b x.1 - x.2.1 • ht).comp ((z 0).2.2 x.2.2))

theorem smooth_degenerate (b : Bool) : ContDiff ℝ ∞ (uncurry (degenerate b)) := by
  unfold uncurry degenerate slopeRows equations transverse
  fun_prop

theorem smooth_deficient (b : Bool) : ContDiff ℝ ∞ (uncurry (deficient b)) := by
  unfold uncurry deficient slopeRows equations transverse
  fun_prop

theorem full_degenerate (b : Bool) :
    FullRows {x : ℝ × V | x.2 ≠ 0} (degenerate b) := by
  rintro ⟨a, v⟩ hv z hz ⟨y, g⟩
  obtain ⟨D, _, hD⟩ := lift_slope b a 0 y
  obtain ⟨H, hH, hv'⟩ := lift_hessian hv ((0 : Dual).prod ((0 : Dual).prod g))
  have h₁ : equations b a (z 0).2.1 = 0 := congrArg Prod.fst hz
  have h₂ : ht.comp ((z 0).2.2 v) = 0 := congrArg Prod.snd hz
  refine ⟨fun _ => (0, D, H), fun _ => hH, fun t => Prod.ext ?_ ?_⟩
  · change equations b a ((z 0).2.1 + t • D) = t • y
    rw [equations_linear, h₁, hD, zero_add]
  · change ht.comp (((z 0).2.2 + t • H) v) = t • g
    have e : ht.comp (H v) = g := by rw [hv']; rfl
    rw [add_apply, smul_apply, comp_add, comp_smul, h₂, e, zero_add]

theorem full_deficient (b : Bool) :
    FullRows {x : ℝ × ℝ × V | x.2.2 ≠ 0} (deficient b) := by
  rintro ⟨a, t, v⟩ hv z hz ⟨y, r, g⟩
  obtain ⟨L, hL⟩ := unit_form hv
  obtain ⟨D, hp, hD⟩ := lift_slope b a (r • L) y
  obtain ⟨T, _, hT⟩ := lift_slope b a 0 (g, 0)
  obtain ⟨H, hH, hv'⟩ := lift_hessian hv T
  let R := transverse b a - t • ht
  have h₁ : equations b a (z 0).2.1 = 0 := congrArg Prod.fst hz
  have h₂ : pivot b ((z 0).2.1 v) = 0 := congrArg (fun u => u.2.1) hz
  have h₃ : R.comp ((z 0).2.2 v) = 0 := congrArg (fun u => u.2.2) hz
  have ht₁ : (transverse b a).comp T = g := congrArg Prod.fst hT
  have ht₂ : ht.comp T = 0 := congrArg Prod.snd hT
  have hr : R.comp (H v) = g := by
    rw [hv']
    simp only [R, sub_comp, smul_comp, ht₁, ht₂, smul_zero, sub_zero]
  refine ⟨fun _ => (0, D, H), fun _ => hH, fun u => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change equations b a ((z 0).2.1 + u • D) = u • y
    rw [equations_linear, h₁, hD, zero_add]
  · change pivot b (((z 0).2.1 + u • D) v) = u • r
    have e : pivot b (D v) = r := (DFunLike.congr_fun hp v).trans (by simp [hL])
    rw [add_apply, smul_apply, map_add, map_smul, e, h₂, zero_add]
  · change R.comp (((z 0).2.2 + u • H) v) = u • g
    rw [add_apply, smul_apply, comp_add, comp_smul, h₃, hr, zero_add]

theorem scale_degenerate (b : Bool) (x : ℝ × V) (hx : x ∈ {x : ℝ × V | x.2 ≠ 0})
    (z : Site) (h : degenerate b x z = 0) :
    ∃ w : ℝ × V, w ≠ 0 ∧ ∀ t : ℝ, degenerate b (x + t • w) z = 0 := by
  refine ⟨(0, x.2), fun h => hx (congrArg Prod.snd h), fun t => ?_⟩
  have h₁ : slopeRows b x.1 z = 0 := congrArg Prod.fst h
  have h₂ : ht.comp ((z 0).2.2 x.2) = 0 := congrArg Prod.snd h
  simp [degenerate, h₁, comp_add, h₂]

theorem scale_deficient (b : Bool) (x : ℝ × ℝ × V)
    (hx : x ∈ {x : ℝ × ℝ × V | x.2.2 ≠ 0}) (z : Site) (h : deficient b x z = 0) :
    ∃ w : ℝ × ℝ × V, w ≠ 0 ∧ ∀ t : ℝ, deficient b (x + t • w) z = 0 := by
  refine ⟨(0, 0, x.2.2), fun h => hx (congrArg (fun u => u.2.2) h), fun t => ?_⟩
  have h₁ : slopeRows b x.1 z = 0 := congrArg Prod.fst h
  have h₂ : pivot b ((z 0).2.1 x.2.2) = 0 := congrArg (fun u => u.2.1) h
  have h₃ : (transverse b x.1 - x.2.1 • ht).comp ((z 0).2.2 x.2.2) = 0 :=
    congrArg (fun u => u.2.2) h
  simp [deficient, h₁, comp_add, h₂, h₃]

end

/-! ## The Hessian in a conormal direction under reparametrization -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)

/-- Physical second derivative of the projection in the source chart at
the point in question (F l.599–601). -/
def second (B : FlagFamily M) (s : ℝ) (p : M) : Bilin :=
  (atChart B.projection p s (c p p)).2.2

/-- Derivative of a transition from the chosen chart to the preferred chart (F l.587–601). -/
def transitionD (p j : M) : V →L[ℝ] V :=
  fderiv ℝ (c j ∘ (c p).symm) (c p p)

variable {B : FlagFamily M} {s : ℝ} {j p : M} {v : V} {ℓ : Q →L[ℝ] ℝ}

theorem change_bijective (hj : p ∈ (c j).source) : Bijective (transitionD p j) :=
  CriticalBranchJet.transition_bijective (mem_chart_source V p) hj

theorem change_nonzero (hj : p ∈ (c j).source) (hv : v ≠ 0) : transitionD p j v ≠ 0 :=
  fun h => hv ((change_bijective hj).1 (h.trans (map_zero _).symm))

theorem conormal_change (hj : p ∈ (c j).source) (h : ℓ.comp (B.projectedTangent s p) = 0) :
    ℓ.comp (atChart B.projection j s (c j p)).2.1 = 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨w, rfl⟩ := (change_bijective hj).2 u
  exact (congrArg ℓ (first_change B s hj w).symm).trans (DFunLike.congr_fun h w)

theorem null_change (hj : p ∈ (c j).source) (h : ℓ.comp (B.projectedTangent s p) = 0)
    (hv : ℓ.comp (second B s p v) = 0) :
    ℓ.comp ((atChart B.projection j s (c j p)).2.2 (transitionD p j v)) = 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨w, rfl⟩ := (change_bijective hj).2 u
  exact (second_change hj (conormal_change hj h) v w).symm.trans
    ((hess ℓ B p s (mem_chart_target _ _) v w).trans (DFunLike.congr_fun hv w))

theorem equations_change (hj : p ∈ (c j).source) {b : Bool} {a : ℝ}
    (h : equations b a (B.projectedTangent s p) = 0) :
    equations b a (atChart B.projection j s (c j p)).2.1 = 0 := by
  have h₁ : (transverse b a).comp (B.projectedTangent s p) = 0 := congrArg Prod.fst h
  have h₂ : ht.comp (B.projectedTangent s p) = 0 := congrArg Prod.snd h
  exact Prod.ext (conormal_change hj h₁) (conormal_change hj h₂)

theorem symm_second (B : FlagFamily M) (s : ℝ) (p : M) (v w : V) :
    second B s p v w = second B s p w v :=
  (smooth_projection B p s (mem_chart_target _ _)).isSymmSndFDerivAt (by simp) v w

end

/-! ## Exclusion of bad Hessians at height-critical branches -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)
local notation "c" => chartAt V (M := M)
local notation "Rows" => (Dual × Dual)

/-- The spatial height Hessian is nonsingular. For a nonzero vector in the
kernel of the pivot, its two transverse second derivatives are independent
as linear forms in the other argument (F l.599–601). -/
def GoodHessian (b : Bool) (a : ℝ) (D : DMap) (H : Bilin) : Prop :=
  (∀ v ≠ 0, ht.comp (H v) ≠ 0) ∧
  ∀ t : ℝ, ∀ v ≠ 0, pivot b (D v) = 0 → (transverse b a - t • ht).comp (H v) ≠ 0

theorem ae_goodHessian (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hd : 2 ≤ d) (sw : Bool) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e b a fun B s p =>
      ∀ t, equations sw t (B.projectedTangent s p) = 0 →
        GoodHessian sw t (B.projectedTangent s p) (second B s p) := by
  have dim : 1 + (0+1)*2 + Module.finrank ℝ (ℝ × V) ≤ Module.finrank ℝ (Rows × Dual) := by
    simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane]
  have dim' : 1 + (0+1)*2 + Module.finrank ℝ (ℝ × ℝ × V) ≤
      Module.finrank ℝ (Rows × ℝ × Dual) := by
    simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane]
  filter_upwards [ae_avoid F e hb (k := 0) hd _ _ (smooth_degenerate sw)
    (full_degenerate sw) (scale_degenerate sw) dim,
    ae_avoid F e hb (k := 0) hd _ _ (smooth_deficient sw) (full_deficient sw)
      (scale_deficient sw) dim'] with a h₁ h₂
  intro hu B s p hp act t he
  let x : Fin 1 → M := fun _ => p
  have hi : Injective x := fun _ _ _ => Subsingleton.elim _ _
  have hz : (transverse sw t).comp (B.projectedTangent s p) = 0 := congrArg Prod.fst he
  have hh : ht.comp (B.projectedTangent s p) = 0 := congrArg Prod.snd he
  constructor
  · intro v hv h
    obtain ⟨j, hj, avoid⟩ := h₁ hu s x hi (fun _ => hp) (fun _ => act)
    have hm : p ∈ (c (j 0)).source := hj 0
    apply avoid (t, transitionD p (j 0) v) (change_nonzero hm hv)
    exact Prod.ext (equations_change hm he) (null_change hm hh h)
  · intro r v hv he₀ h
    obtain ⟨j, hj, avoid⟩ := h₂ hu s x hi (fun _ => hp) (fun _ => act)
    have hm : p ∈ (c (j 0)).source := hj 0
    have hn : (transverse sw t - r • ht).comp (B.projectedTangent s p) = 0 := by
      rw [sub_comp, smul_comp, hz, hh, smul_zero, sub_zero]
    apply avoid (t, r, transitionD p (j 0) v) (change_nonzero hm hv)
    exact Prod.ext (equations_change hm he)
      (Prod.ext ((congrArg (pivot sw) (first_change B s hm v).symm).trans he₀)
        (null_change hm hn h))

end

end ExoticS4.Movie.CriticalProjection
