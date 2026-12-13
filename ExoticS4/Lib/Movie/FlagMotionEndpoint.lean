module

public import ExoticS4.Lib.Movie.FlagJetPullback
public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import ExoticS4.Lib.Movie.SmoothMovieDisplacement

/-! # Tangent planes at fixed ends and on fixed collars (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Source changes at an identified embedded endpoint -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "c" => chartAt S (M := M)

variable {A B : FlagFamily M} {s t : ℝ}

/-- Local coordinates of a single embedded sheet, retaining depth. -/
def sheetAt (A : FlagFamily M) (s : ℝ) (p : M) : S → V :=
  A.embed s ∘ (c p).symm

theorem smooth_sheetAt (A : FlagFamily M) (s : ℝ) (p : M) :
    ContDiffAt ℝ ∞ (A.sheetAt s p) (c p p) :=
  ((contDiffOn_family_chart A.smooth p).contDiffAt
    ((isOpen_univ.prod (c p).open_target).mem_nhds
      (show (s, c p p) ∈ univ ×ˢ (c p).target from ⟨trivial, mem_chart_target _ _⟩))).comp
    (c p p) (contDiffAt_const.prodMk contDiffAt_id)

omit [IsManifold 𝓘(ℝ, S) ∞ M] in
theorem sheetAt_center (A : FlagFamily M) (s : ℝ) (p : M) :
    A.sheetAt s p (c p p) = A.embed s p :=
  congrArg (A.embed s) ((c p).left_inv (mem_chart_source _ _))

/-- Near a point of an embedded sheet, its source coordinates extend to
a smooth function of the ambient point (F l.587–601). -/
theorem exists_sheetInverse (A : FlagFamily M) (s : ℝ) (p : M) :
    ∃ r : V → S, ContDiffAt ℝ ∞ r (A.embed s p) ∧ r (A.embed s p) = c p p ∧
      ∀ᶠ y in 𝓝 (A.embed s p), y ∈ range (A.embed s) → A.sheetAt s p (r y) = y := by
  have hi : Injective (fderiv ℝ (A.sheetAt s p) (c p p)) := by
    rw [sheetAt, fderiv_comp_chartAt_symm]
    exact A.immersion s p
  obtain ⟨r, hr, he⟩ := exists_smooth_local_leftInverse (A.smooth_sheetAt s p) hi
  rw [sheetAt_center] at hr
  have hinv : ∀ᶠ q in 𝓝 p, r (A.embed s q) = c p q ∧ A.sheetAt s p (r (A.embed s q)) =
      A.embed s q := by
    filter_upwards [((c p).continuousAt (mem_chart_source _ _)).eventually he,
      (c p).eventually_left_inverse (mem_chart_source _ _)] with q hq h
    have eq : A.sheetAt s p (c p q) = A.embed s q := congrArg (A.embed s) h
    have eq' : r (A.embed s q) = c p q := (congrArg r eq).symm.trans hq
    exact ⟨eq', (congrArg (A.sheetAt s p) eq').trans eq⟩
  refine ⟨r, hr, hinv.self_of_nhds.1, ?_⟩
  rw [(A.embedding s).isInducing.nhds_eq_comap p, eventually_comap] at hinv
  filter_upwards [hinv] with y hy
  rintro ⟨q, rfl⟩
  exact (hy q rfl).2

/-- The compact carriers can agree at the parameter end without the two
embeddings having the same parametrization. In the interior of the height
band this gives a genuine smooth change of source (F l.587–601). -/
theorem exists_sheetChange {x y : M} (he : A.embed s x = B.embed t y)
    (hr : ∀ᶠ z in 𝓝 (c y y), B.sheetAt t y z ∈ range (A.embed s)) :
    ∃ f : S → S, ContDiffAt ℝ ∞ f (c y y) ∧ f (c y y) = c x x ∧
      A.sheetAt s x ∘ f =ᶠ[𝓝 (c y y)] B.sheetAt t y := by
  obtain ⟨r, hs, hc, h⟩ := A.exists_sheetInverse s x
  have hh := B.smooth_sheetAt t y
  have e := (B.sheetAt_center t y).trans he.symm
  rw [← e] at hs hc h
  exact ⟨_, hs.comp _ hh, hc, ((hh.continuousAt.eventually h).and hr).mono
    fun _ hu => hu.1 hu.2⟩

end ExoticS4.Movie.FlagFamily

/-! ## Projection rank under endpoint reparametrization and flat perturbation -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "c" => chartAt S (M := M)

variable {A B : FlagFamily M} {s t : ℝ}

/-- The full ambient tangent map in source coordinates. -/
def tangentMap (A : FlagFamily M) (s : ℝ) (p : M) : S →L[ℝ] V :=
  fderiv ℝ (A.sheetAt s p) (c p p)

theorem fixed_row {k : ℕ} (A : FlagFamily M) (s : ℝ) (x : Fin (k + 1) → M)
    (v : Fin (k + 1) → S) (i : Fin k) :
    fderiv ℝ (fun z => A.multipleDifference x (s, z)) (sourceChartCenter x) v i =
      (A.tangentMap s (x i.succ) (v i.succ)).1 - (A.tangentMap s (x 0) (v 0)).1 := by
  let L (j : Fin (k + 1)) : (Fin (k + 1) → S) →L[ℝ] S := ContinuousLinearMap.proj j
  have part (j : Fin (k + 1)) :=
    (((A.smooth_sheetAt s (x j)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := ⇑(L j)) (sourceChartCenter x) (L j).hasFDerivAt).fst
  have hd := hasFDerivAt_pi.mpr (fun i : Fin k => (part i.succ).sub (part 0))
  exact congrFun (DFunLike.congr_fun hd.fderiv v) i

theorem IsRegularMultipleAtTime.of_tangents {k : ℕ} {x y : Fin (k + 1) → M}
    (h : B.IsRegularMultipleAtTime t y)
    (ht : ∀ i v, ∃ u, A.tangentMap s (x i) u = B.tangentMap t (y i) v) :
    A.IsRegularMultipleAtTime s x := by
  intro z
  obtain ⟨v, hv⟩ := h z
  choose u hu using fun i => ht i (v i)
  refine ⟨u, funext fun i => ?_⟩
  rw [← hv]
  exact (A.fixed_row s x u i).trans ((by rw [hu, hu] : _ =
    (B.tangentMap t (y i.succ) (v i.succ)).1 - (B.tangentMap t (y 0) (v 0)).1).trans
    (B.fixed_row t y v i).symm)

theorem tangentMap_of_sheetChange {x y : M} (he : A.embed s x = B.embed t y)
    (hr : ∀ᶠ z in 𝓝 (c y y), B.sheetAt t y z ∈ range (A.embed s)) (v : S) :
    ∃ u, A.tangentMap s x u = B.tangentMap t y v := by
  obtain ⟨f, hf, hc, heq⟩ := exists_sheetChange he hr
  have h : ContDiffAt ℝ ∞ (A.sheetAt s x) (f (c y y)) := hc.symm ▸ A.smooth_sheetAt s x
  have chain := ((h.differentiableAt (by simp)).hasFDerivAt.comp (c y y)
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hc] at chain
  exact ⟨fderiv ℝ f (c y y) v, DFunLike.congr_fun (chain.symm.trans heq.fderiv_eq) v⟩

theorem tangentMap_flat {u : ℝ × V → V} (hu : RelativeDisplacement u)
    {p : M} (h : SameJetAt ℝ 1 (s, A.embed s p) u (fun _ => 0)) :
    (A.displace u hu.smooth hu.spatial).tangentMap s p = A.tangentMap s p := by
  have hd := ((A.smooth_sheetAt s p).differentiableAt (by simp)).hasFDerivAt
  have hz : fderiv ℝ u (s, A.sheetAt s p (c p p)) = 0 := by
    rw [sheetAt_center, h.fderiv_eq le_rfl]
    simp
  have hm := (((hu.smooth.differentiable (by simp)) _).hasFDerivAt.comp (c p p)
    ((hasFDerivAt_const s _).prodMk hd))
  rw [hz, ContinuousLinearMap.zero_comp] at hm
  exact (hd.add hm).fderiv.trans (add_zero _)

end ExoticS4.Movie.FlagFamily

/-! ## Transversality at fixed ordinary ends without a chosen source identification -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "c" => chartAt S (M := M)

variable {A B : FlagFamily M} {s t : ℝ}

variable {k : ℕ} {x : Fin (k + 1) → M}

theorem fixed_rank_of_movie (m : SmoothDiagramMovie M) (hk : 1 ≤ k)
    (hx : Injective x) (hp : ∀ i j, A.projection s (x i) = A.projection s (x j))
    {y : Fin (k + 1) → M} (hy : ∀ i, y i ∈ m.surface.band)
    (he : ∀ i, A.embed s (x i) = m.surface.embed (y i))
    (ht : ∀ i v, ∃ u, A.tangentMap s (x i) u =
      m.surface.stationary.tangentMap 0 (y i) v) :
    A.IsRegularMultipleAtTime s x := by
  have hinj : Injective y := fun i j h =>
    hx ((A.embedding s).injective ((he i).trans
      ((congrArg m.surface.embed h).trans (he j).symm)))
  have eq (i j) : m.surface.stationary.projection 0 (y i) =
      m.surface.stationary.projection 0 (y j) :=
    (congrArg Prod.fst (he i)).symm.trans ((hp i j).trans (congrArg Prod.fst (he j)))
  by_cases hk' : k ≤ 2
  · let q : m.surface.stationary.multiple (k + 1) := ⟨(0, y), hinj, eq⟩
    exact (m.generic.regular_multiple_at_time k hk hk' q rfl hy).of_tangents ht
  · let ι : Fin 4 ↪ Fin (k + 1) := Fin.castLEEmb (by omega)
    let q : m.surface.stationary.multiple 4 :=
      ⟨(0, y ∘ ι), hinj.comp ι.injective, fun i j => eq (ι i) (ι j)⟩
    exact (m.generic.no_quadruple q rfl (fun i => hy (ι i))).elim

/-- Points in the interior of the band may be reparametrized. Equality of
the compact carriers suffices there to recover the projected tangent planes
of the ordinary endpoint (F l.587–601). -/
theorem fixed_rank_of_carrier (m : SmoothDiagramMovie M) (hk : 1 ≤ k)
    (hx : Injective x) (hp : ∀ i j, A.projection s (x i) = A.projection s (x j))
    (hcore : ∀ i, x i ∈ A.core) (h : A.embed s '' A.core = m.surface.carrier)
    (hint : ∀ i, A.height s (x i) ∈ Ioo (0 : ℝ) 1) :
    A.IsRegularMultipleAtTime s x := by
  have mem (i) : A.embed s (x i) ∈ m.surface.carrier := h ▸ mem_image_of_mem _ (hcore i)
  choose y hy he using fun i => show ∃ p ∈ m.surface.band, m.surface.embed p = A.embed s (x i)
    from mem i
  apply fixed_rank_of_movie m hk hx hp hy fun i => (he i).symm
  intro i
  let B := m.surface.stationary
  apply tangentMap_of_sheetChange (A := A) (B := B) (s := s) (t := 0) (he i).symm
  have hi : (B.sheetAt 0 (y i) (c (y i) (y i))).1.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [sheetAt_center, show B.embed 0 (y i) = _ from he i]
    exact hint i
  filter_upwards [((B.smooth_sheetAt 0 (y i)).continuousAt.fst.snd.snd.eventually
    (isOpen_Ioo.eventually_mem hi))] with z hz
  have hm : B.sheetAt 0 (y i) z ∈ m.surface.carrier :=
    ⟨(c (y i)).symm z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
  rw [← h] at hm
  exact image_subset_range _ _ hm

/-- A fixed collar gives equality on a neighborhood in the continuation,
including at the boundary levels themselves (F l.587–601). -/
theorem fixed_rank_of_germs (m : SmoothDiagramMovie M) (hk : 1 ≤ k)
    (hx : Injective x) (hp : ∀ i j, A.projection s (x i) = A.projection s (x j))
    (hcore : ∀ i, x i ∈ m.surface.band) (he : ∀ i, A.embed s =ᶠ[𝓝 (x i)] m.surface.embed) :
    A.IsRegularMultipleAtTime s x := by
  apply fixed_rank_of_movie m hk hx hp hcore fun i => (he i).self_of_nhds
  intro i v
  have ht : Tendsto (c (x i)).symm (𝓝 (c (x i) (x i))) (𝓝 (x i)) :=
    ((c (x i)).symm.continuousAt (mem_chart_target _ _)).tendsto.trans
      (le_of_eq (congrArg _ ((c (x i)).left_inv (mem_chart_source _ _))))
  exact ⟨v, DFunLike.congr_fun ((he i).comp_tendsto ht).fderiv_eq v⟩

end ExoticS4.Movie.FlagFamily
