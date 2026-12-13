module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Height
public import ExoticS4.Lib.Movie.Completeness.Transversality.Cusp

/-! # Height on the double curve at ordinary times (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FrozenSheets

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest FlagFamily

variable {B C : FlagFamily M} {s t : ℝ} {p y : M}

open FlagNormals Confluence

local notation "U" => (Fin 2 → V)
local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "vert" => ((0, 1) : V)
variable {q : B.multiple 2} {r : C.multiple 2}

/-! ## Second variation of the double height in slice coordinates -/

section

/-- The sum of the sheet Hessians paired with their height conormals (F l.587–601). -/
def normalHessian (B : FlagFamily M) (q : B.multiple 2) (x : Cov) (v : U) :=
  ∑ i, heightNormals x i (second B q.val.1 (q.val.2 i) (v i) (v i))

/-- On a regular time fibre, the normal curvature terms give the
restricted height Hessian. The tangential accelerations drop out. -/
theorem double_second (D : FlagDoubleTimeChart B q) {x : Cov}
    (hx : ∀ i, (heightNormals x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) :
    iteratedDeriv 2 (fun r => D.chart.height B 0 (0, r)) 0 =
      normalHessian B q x (velocity D.chart vert) := by
  let H := D.chart.height B 0
  have hs := smooth_chart_height D.chart 0
  have h₁ : iteratedDeriv 2 (fun r => H (0, r)) 0 = acc H 0 vert 0 := by
    have e := acc_slice (t := 0) (x := 0) hs 1 0
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply]
    refine Eq.trans ?_ e.symm
    rw [acc, map_zero, add_zero]
  have ht₀ := (vertical_time D).self_of_nhds
  have ha : fderiv ℝ (fderiv ℝ D.chart.time) 0 vert vert = 0 := by
    have d : fderiv ℝ D.chart.time =ᶠ[𝓝 0] fun _ => fst ℝ ℝ ℝ := by
      have he : D.chart.time =ᶠ[𝓝 0] fun z => q.val.1 + z.1 := D.time_eq
      filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
      exact hz.trans (hasFDerivAt_fst.const_add _).fderiv
    rw [d.fderiv_eq, (hasFDerivAt_const _ _).fderiv, zero_apply, zero_apply]
  have hp : ContDiffAt ℝ ∞ (projected D.chart 0) 0 :=
    (smooth_projected_base _ _).comp 0 (smooth_node D.chart 0)
  have he : ht ∘ projected D.chart 0 =ᶠ[𝓝 0] H :=
    (projection_germ D.chart 0).fun_comp ht
  have hh (i) : heightNormals x i (acc (projected D.chart 0) 0 vert 0) =
      heightNormals x i (second B q.val.1 (q.val.2 i) (velocity D.chart vert i)
        (velocity D.chart vert i)) := by
    rw [acc_congr (projected_eq D.chart 0 i), acc, map_zero, add_zero]
    exact normal_acceleration D.chart i (hx i) ht₀ ht₀ ha
  rw [h₁, ← acc_congr he, acc_proj ht hp, ← sum_heightNormals x, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hh i

end

/-! ## Tangents and normal curvature under a change of source coordinates -/

section

namespace Model

variable (a : Model B s p C t y)

/-- Linear change of source coordinates at a fixed sheet (F l.587–601). -/
def linear : V →L[ℝ] V := fderiv ℝ a.change (c y y)

theorem projected_jets (n : ℕ) :
    SameJetAt ℝ n (c y y) ((B.projection s ∘ (c p).symm) ∘ a.change)
      (C.projection t ∘ (c y).symm) := by
  have sm : ContDiffAt ℝ ∞ (B.sheetAt s p) (a.change (c y y)) := by
    rw [a.center]
    exact smooth_sheetAt _ _ _
  exact (a.jets n).fst ((sm.comp _ a.smooth).of_le (by simp))
    ((C.smooth_sheetAt t y).of_le (by simp))

theorem projected_linear (v : V) :
    B.projectedTangent s p (a.linear v) = C.projectedTangent t y v := by
  have h := (a.projected_jets 1).fderiv_eq le_rfl
  have sm : ContDiffAt ℝ ∞ (B.projection s ∘ (c p).symm) (a.change (c y y)) := by
    rw [a.center]
    exact (B.smooth_sheetAt s p).fst
  rw [fderiv_comp _ (sm.differentiableAt (by simp)) (a.smooth.differentiableAt (by simp)),
    a.center, fderiv_comp_chartAt_symm, fderiv_comp_chartAt_symm] at h
  exact DFunLike.congr_fun h v

theorem normal_second {n : Cov} (hz : n.comp (B.projectedTangent s p) = 0) (v : V) :
    n (second B s p (a.linear v) (a.linear v)) = n (second C t y v v) := by
  have sm : ContDiffAt ℝ ∞ (B.projection s ∘ (c p).symm) (a.change (c y y)) := by
    rw [a.center]
    exact (B.smooth_sheetAt s p).fst
  have h := TauCeti.fderiv_fderiv_comp_apply (sm.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))
    (a.smooth.of_le (by simp)) v v
  rw [a.center, (a.projected_jets 2).fderiv.fderiv_eq le_rfl,
    fderiv_comp_chartAt_symm] at h
  let w := fderiv ℝ (fderiv ℝ a.change) (c y y) v v
  have e : second C t y v v =
      second B s p (a.linear v) (a.linear v) + B.projectedTangent s p w := h
  rw [e, map_add, show n (B.projectedTangent s p w) = 0 from DFunLike.congr_fun hz w, add_zero]

end Model

end

/-! ## Ordinary double curves at protected levels -/

section

/-- The double height is regular or has a nondegenerate critical point (F l.587–601). -/
def GoodHeight (D : FlagDoubleTimeChart B q) : Prop :=
  deriv (fun r => D.chart.height B 0 (0, r)) 0 ≠ 0 ∨
    iteratedDeriv 2 (fun r => D.chart.height B 0 (0, r)) 0 ≠ 0

theorem goodHeight (D : FlagDoubleTimeChart B q) (D' : FlagDoubleTimeChart C r)
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (a : ∀ i, Model B q.val.1 (q.val.2 i) C r.val.1 (r.val.2 i)) (hg : GoodHeight D') :
    GoodHeight D := by
  by_cases hz : fibre (D.chart.height B 0) 0 = 0
  · right
    let v := velocity D.chart vert
    let w := velocity D'.chart vert
    let u (i) := (a i).linear (w i)
    have hu : u ∈ (B.fixedD q.val.1 q.val.2).ker := by
      change B.fixedD _ _ _ = 0
      funext i
      rw [fixedD_apply]
      unfold u
      rw [Model.projected_linear, Model.projected_linear]
      exact sub_eq_zero.mpr (same_velocity D'.chart i.succ 0 (vertical_time D').self_of_nhds)
    rw [kernel_line (T := B.fixedD q.val.1 q.val.2) hr (by simp [FlagProjectionSpace,
      FlagSourcePlane, Module.finrank_prod, Module.finrank_pi_fintype]) (vertical_velocity D)
      (vertical_kernel D)] at hu
    obtain ⟨t, he⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨x, hx⟩ := height_normals_of_singular hr
      (fun h => (still_iff_fibre_ne D hr).mp h hz)
    have hx' (i) : (heightNormals x i).comp (C.projectedTangent r.val.1 (r.val.2 i)) = 0 := by
      refine ContinuousLinearMap.ext fun z => ?_
      exact (congrArg (heightNormals x i) ((a i).projected_linear z).symm).trans
        (DFunLike.congr_fun (hx i) _)
    have hz' : fibre (D'.chart.height C 0) 0 = 0 := by
      rw [fibre_center] at hz ⊢
      have h : B.heightD q.val.1 q.val.2 u = 0 := by rw [← he, map_smul, hz, smul_zero]
      exact (congrArg ht ((a 0).projected_linear (w 0)).symm).trans h
    have hm := Or.resolve_left hg fun h => h hz'
    rw [double_second D' hx'] at hm
    rw [double_second D hx]
    intro h
    apply hm
    have eq : normalHessian C r x w = normalHessian B q x u :=
      Finset.sum_congr rfl fun i _ => ((a i).normal_second (hx i) (w i)).symm
    change normalHessian C r x w = 0
    rw [eq, ← he]
    have scale : normalHessian B q x (t • v) = t • t • normalHessian B q x v := by
      simp only [normalHessian, Pi.smul_apply, map_smul, smul_apply, Finset.smul_sum]
    exact scale.trans (by rw [show normalHessian B q x v = 0 from h, smul_zero, smul_zero])
  · left
    exact hz

end

/-! ## Protected pairs in one stationary movie -/

section

theorem Ordinary.model {z : B.multiple (k + 1)}
    (h : Ordinary B z.val.1 (B.height z.val.1 (z.val.2 0)))
    (hc : ∀ i, z.val.2 i ∈ B.core) :
    ∃ (m : SmoothDiagramMovie M) (r : m.surface.stationary.multiple (k + 1)),
      r.val.1 = 0 ∧ (∀ i, r.val.2 i ∈ m.surface.band) ∧
      ∀ i, Nonempty (Model B z.val.1 (z.val.2 i) m.surface.stationary r.val.1 (r.val.2 i)) := by
  obtain ⟨m, hm⟩ := h
  choose y hy a using fun i => hm _ (hc i) (congrArg ht (z.property.2 i 0))
  have he (i) : B.embed z.val.1 (z.val.2 i) = m.surface.stationary.embed 0 (y i) :=
    (a i).some.value
  have inj : Injective y := by
    intro i j hij
    apply z.property.1
    apply (B.embedding z.val.1).injective
    rw [he, he, hij]
  have eq (i j) : m.surface.stationary.projection 0 (y i) =
      m.surface.stationary.projection 0 (y j) := by
    unfold projection
    rw [← he, ← he]
    exact z.property.2 _ _
  exact ⟨m, ⟨(0, y), inj, eq⟩, rfl, hy, a⟩

theorem Ordinary.double (D : FlagDoubleTimeChart B q)
    (h : Ordinary B q.val.1 (B.height q.val.1 (q.val.2 0)))
    (hc : ∀ i, q.val.2 i ∈ B.core)
    (hr : B.IsRegularMultipleAtTime q.val.1 q.val.2) : GoodHeight D := by
  obtain ⟨m, r, he, hy, a⟩ := h.model hc
  obtain ⟨_, D', hd⟩ := m.generic.double r he hy
  exact goodHeight D D' hr (fun i => (a i).some) hd

end

end ExoticS4.Movie.FrozenSheets

/-! ## The double-curve cusp alternative in the supported family -/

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

open FlagNormals HeightCusp FrozenSheets

/-- Regular or Morse height on each immersed double curve in the slice (F l.587–601). -/
def DoubleSlice (B : FlagFamily M) (s : ℝ) : Prop :=
  ∀ q : B.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ B.core) →
    (∀ i, ¬B.IsBranch s (q.val.2 i)) → ∀ D : FlagDoubleTimeChart B q, GoodHeight D

theorem Window.ae_doubleSlice {ι : Type*} [Fintype ι] {d : ℕ} (hd : 8 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → DoubleSlice B s := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [w.ae_criticalSlice (d := d) (by omega) e hb hs,
    w.ae_projectionSlice hd e hb hs, ae_folds F e hb (d := d) (by omega),
    ae_extremumRank F e hb (d := d) (k := 1) (by omega)] with a hc hp hfold hn
  intro hu hf B s ht ho q he hcore hi D
  subst s
  have hr := (hp hu hf _ ht ho).fixed_rank 1 (by decide) (by decide) q rfl hcore
  by_cases hm : w.Moving q.val.1 (B.height q.val.1 (q.val.2 0))
  · have active (i) := (w.moving_iff hu hf ht (hcore i)).mp
      (show w.Moving q.val.1 (B.height q.val.1 (q.val.2 i)) by
        rw [show B.height _ _ = _ from congrArg SpatialJets.ht (q.property.2 i 0)]
        exact hm)
    have act (i) : (q.val.1, F.embed q.val.1 (q.val.2 i)) ∈ support (b ∘ e) :=
      hs.symm ▸ active i
    exact HeightCusp.ordinary D hcore (w.time_interior (active 0)) ho hr hi
      ((hc hu hf _ ht ho).double q rfl hcore) (hn hu q hcore act _) (hfold hu q hcore act)
  · exact (w.ordinary hu hf ht hm).double D hcore hr

end ExoticS4.Movie.SmoothDiagramMovie.Motion
