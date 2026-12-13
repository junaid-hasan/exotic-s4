module

public import ExoticS4.Lib.Movie.DistantProjectionSites
public import ExoticS4.Lib.Movie.SmoothMovieDisplacement
public import ExoticS4.Lib.Movie.MixedFlagSites

/-! # Rank and dimension on the active set (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Common rank on the moving projection incidences -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti MeasureTheory

variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d
local notation "V" => FlagAmbientSpace

/-- Subtract the position of the first projected sheet from all the others. -/
def incidenceRows (k : ℕ) :
    (Fin (k + 1) → FlagProjectionSpace) →L[ℝ] (Fin k → FlagProjectionSpace) :=
  let eval (i : Fin (k + 1)) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => FlagProjectionSpace) i
  ContinuousLinearMap.pi fun i => eval i.succ - eval 0

/-- At every incidence in the active region the *actual* projection difference
has full rank in the standard source charts. The parameter is common to all
configurations and all multiplicities within the degree budget (F l.599–601). -/
theorem ae_active_multiple (A : FlagFamily M) (e : (ℝ × V) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {W : Set (ℝ × V)} (hs : support (b ∘ e) = W) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := A.displace _ hu.smooth hu.spatial
      ∀ k : ℕ, k ≤ d → ∀ q : B.multiple (k + 1), (∀ i, q.val.2 i ∈ A.core) →
        (∀ i, (q.val.1, A.embed q.val.1 (q.val.2 i)) ∈ W) → B.IsRegularMultiple q := by
  have allK := ae_all_iff.mpr fun k : Fin (d + 1) =>
    A.ae_rank_projected_values_with_tangents e hb (d := d)
      (by simp only [Fintype.card_fin]; omega) (incidenceRows k)
  filter_upwards [allK] with a ha
  intro hu B k hk q hcore hw
  have lift (y : Fin k → FlagProjectionSpace) :
      ∃ w, incidenceRows k w = y ∧ ∀ i, b (e (q.val.1, A.embed q.val.1 (q.val.2 i))) = 0 →
        w i ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (B.projection q.val.1) (q.val.2 i)).range := by
    refine ⟨Fin.cons 0 y, funext fun i => ?_, fun i hi => ?_⟩
    · simp [incidenceRows]
    · rw [← hs] at hw
      exact (hw i hi).elim
  apply (ha ⟨k, by omega⟩ q.val.1 q.val.2 q.property.1 hcore lift).2
  exact funext fun i => sub_eq_zero.mpr (q.property.2 i.succ 0)

end ExoticS4.Movie.FlagFamily

/-! ## Dimension bound for homogeneous tangent equations -/

namespace ExoticS4.Movie.MixedFlagSites

open Set Function Filter
open scoped Manifold ContDiff Topology

open TauCeti

/-- A regular equation whose zero set contains an affine line has
positive-dimensional kernel. This permits the use of homogeneous tangent
vectors without a choice of projective coordinates (F l.587–601). -/
theorem dim_of_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x v : X} (hr : Surjective (fderiv ℝ f x))
    (hv : v ≠ 0) (he : ∀ t : ℝ, f (x + t • v) = 0) :
    Module.finrank ℝ Y < Module.finrank ℝ X := by
  let L := fderiv ℝ f x
  have hzero : L v = 0 := by
    by_cases hd : DifferentiableAt ℝ f x
    · have hg : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
      have hh : HasFDerivAt f L (x + (0 : ℝ) • v) := by
        simpa using hd.hasFDerivAt
      have h := hh.comp_hasDerivAt (0 : ℝ) hg
      have hz : f ∘ (fun t : ℝ => x + t • v) = fun _ => (0 : Y) := funext he
      rw [hz] at h
      exact h.unique (hasDerivAt_const _ _)
    · exact DFunLike.congr_fun (fderiv_zero_of_not_differentiableAt hd) v
  have hker : 1 ≤ Module.finrank ℝ L.ker :=
    Submodule.one_le_finrank_iff.mpr fun h => hv ((LinearMap.ker_eq_bot.mp h)
      (hzero.trans (map_zero _).symm))
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h
  change Module.finrank ℝ Y + Module.finrank ℝ L.ker = Module.finrank ℝ X at h
  omega

end ExoticS4.Movie.MixedFlagSites

/-! ## Avoiding homogeneous equations on active first jets -/

namespace ExoticS4.Movie.MixedFlagSites

open Set Function Filter
open scoped Manifold ContDiff Topology

open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
local notation "Sheet" => ExtraSheetCollision.SheetJet

variable {k : ℕ}
local notation "J" => Fin (k + 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "Conf" => (ℝ × (J → V) × U)

/-- The first spatial jet of a projection at a point in the chosen source chart. -/
def inChart (B : FlagFamily M) (j : M) (z : S) : Sheet :=
  let g (y : S) := B.projection y.1 ((chartAt V j).symm y.2)
  (g z, fderiv ℝ g z (0,1,0), fderiv ℝ g z (0,0,1))

theorem inChart_eq (B : FlagFamily M) (j : M) (s : ℝ) (p : M)
    (hp : p ∈ (chartAt V j).source) :
    let D := fderiv ℝ (B.projection s ∘ (chartAt V j).symm) (chartAt V j p)
    inChart B j (s, chartAt V j p) = (B.projection s p, D (1,0), D (0,1)) := by
  let g (y : S) := B.projection y.1 ((chartAt V j).symm y.2)
  let z := (s, chartAt V j p)
  have hd : DifferentiableAt ℝ g z :=
    (((contDiffOn_family_chart B.smooth j).contDiffAt
      ((isOpen_univ.prod (chartAt V j).open_target).mem_nhds (x := z)
        ⟨trivial, (chartAt V j).map_source hp⟩)).fst.differentiableAt (by simp))
  have h := fderiv_slice_right hd
  exact Prod.ext (congrArg (B.projection s) ((chartAt V j).left_inv hp))
    (Prod.ext (DFunLike.congr_fun h.symm (1,0)) (DFunLike.congr_fun h.symm (0,1)))

/-- A homogeneous auxiliary variable represents a tangent direction or
a normal covector. At equality of dimensions, a nonzero solution would
give a whole line in a zero-dimensional regular level (F l.587–601).
The returned spatial derivatives have the intrinsic tangent images. -/
theorem ae_avoid_rows (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
    (G : Set U) (L : U → (J → Sheet) →L[ℝ] Y)
    (smooth : ContDiff ℝ ∞ (fun z : U × (J → Sheet) => L z.1 z.2))
    (onto : ∀ u ∈ G, Surjective (L u))
    (scale : ∀ u ∈ G, ∀ v, L u v = 0 → ∀ t : ℝ, L (t • u) v = 0)
    (dim : 1 + (k + 1) * 2 + Module.finrank ℝ U ≤ Module.finrank ℝ Y) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        ∃ D : J → V →L[ℝ] Q,
          (∀ i, (D i).range = (mvfderiv 𝓘(ℝ, V) (B.projection s) (x i)).range) ∧
          ∀ u ∈ G, u ≠ 0 →
            L u (fun i => (B.projection s (x i), D i (1,0), D i (0,1))) ≠ 0 := by
  classical
  let c := chartAt V (M := M)
  obtain ⟨T, _, cover⟩ := F.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let node (q : Conf) (i : J) : S := (q.1, q.2.1 i)
  let src (j : J → T) (q : Conf) (i : J) := (c (j i)).symm (q.2.1 i)
  let W (j : J → T) := {q : Conf | (∀ i, q.2.1 i ∈ (c (j i)).target) ∧
    Injective (src j q) ∧ (∀ i, b (e (q.1, F.embed q.1 (src j q i))) ≠ 0) ∧ q.2.2 ∈ G}
  have hn (i : J) : ContDiff ℝ ∞ (node · i) :=
    contDiff_fst.prodMk ((proj (R := ℝ) (φ := fun _ : J => V) i).contDiff.comp contDiff_snd.fst)
  have ha := ae_all_iff.mpr fun j : J → T =>
    ae_spatial_jet_rows F e hb budget (fun i => j i) node hn (W j)
      (fun _ h => h.1) (fun _ h _ _ he => h.2.1 (congrArg Prod.snd he))
      (fun _ h => h.2.2.1) (fun q => L q.2.2)
      (fun _ _ _ => (smooth.comp (contDiff_fst.snd.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ h => onto _ h.2.2.2)
  filter_upwards [ha] with a h
  intro hu B s x inj core act
  let pick i := mem_iUnion₂.mp (cover (core i))
  let j : J → T := fun i => ⟨(pick i).choose, (pick i).choose_spec.choose⟩
  have mem (i) : x i ∈ (c (j i)).source := (pick i).choose_spec.choose_spec
  let v (i) := c (j i) (x i)
  let D (i) := fderiv ℝ (B.projection s ∘ (c (j i)).symm) (v i)
  refine ⟨D, fun i => (readingChart_derivative_range _ _ _ (mem i)).symm, ?_⟩
  intro u hG hne zero
  let q : Conf := (s,v,u)
  have back : src j q = x := funext fun i => (c (j i)).left_inv (mem i)
  have hq : q ∈ W j := ⟨fun i => (c (j i)).map_source (mem i), back.symm ▸ inj,
    by rw [back]; exact act, hG⟩
  let row (r : Conf) := L r.2.2 (fun i => inChart B (j i) (node r i))
  have heq : (fun i => inChart B (j i) (node q i)) =
      (fun i => (B.projection s (x i), D i (1,0), D i (0,1))) :=
    funext fun i => inChart_eq B _ _ _ (mem i)
  have hr : Surjective (fderiv ℝ row q) :=
    h j q hq (show row q = 0 by unfold row; rw [heq]; exact zero)
  have hv : (0,0,u) ≠ (0 : Conf) := fun h => hne (congrArg (fun r : Conf => r.2.2) h)
  have lin (t : ℝ) : row (q + t • (0,0,u)) = 0 := by
    have eq : q + t • (0,0,u) = (s, v, (1 + t) • u) := by
      simp [q, Prod.smul_mk, add_smul]
    rw [eq]
    change L ((1 + t) • u) (fun i => inChart B (j i) (node q i)) = 0
    rw [heq]
    exact scale u hG _ zero _
  have bound := dim_of_line hr hv lin
  simp only [FlagSourcePlane, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at bound
  omega

end ExoticS4.Movie.MixedFlagSites
