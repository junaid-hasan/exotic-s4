module

public import ExoticS4.Lib.Movie.Completeness.Events.Equations

/-! # Persistence of ordinary critical points (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets MixedFlagSites

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection

local notation "Site" => (Fin 1 → Jet)

open FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "W" => (V × ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {r : ℝ}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m l : ℕ}
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Translation-invariant equations on spatial jets -/

section

variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- An identical change of value on every sheet (F l.587–601). -/
def shiftJets (v : Q) : J → Jet := fun _ => (v, 0, 0)

/-- Translation of the common image preserves the equations (F l.587–601). -/
def Invariant (R : U → (J → Jet) → A) : Prop :=
  ∀ u z v, R u (z + shiftJets v) = R u z

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ A] in
theorem height_variation {G : Set U} {R : U → (J → Jet) → A}
    (h : FullRows G R) (hi : Invariant R)
    {u : U} (hu : u ∈ G) {z : J → Jet} (hz : R u z = 0) (y : A) (a : ℝ) :
    ∃ w : J → Jet, (∀ i, Symmetric (w i)) ∧ ht (w 0).1 = a ∧
      ∀ t : ℝ, R u (z + t • w) = t • y := by
  obtain ⟨v, hv, he⟩ := h u hu z hz y
  let b : Q := (0, 0, a - ht (v 0).1)
  refine ⟨v + shiftJets b, ?_, ?_, fun t => ?_⟩
  · intro i x y
    change ((v i).2.2 + 0) x y = ((v i).2.2 + 0) y x
    rw [add_zero, hv i x y]
  · change ht ((v 0).1 + b) = _
    rw [map_add, show ht b = a - ht (v 0).1 from rfl]
    abel
  · have hs : t • (shiftJets b : J → Jet) = shiftJets (t • b) := by
      funext i
      simp [shiftJets]
    rw [smul_add, hs, ← add_assoc, hi, he]

/-- The event equations from spatial jets alone (F l.587–601). -/
def ofRows (G : Set U) (R : U → (J → Jet) → A) (hs : ContDiff ℝ ∞ (uncurry R))
    (h : FullRows G R) (hi : Invariant R) : Test where
  I := J
  base := 0
  U := U
  Y := A
  axis _ := true
  arc _ _ := 0
  domain := G
  rows u v := R u (fun i => (v i).1)
  smooth_arc _ := contDiff_const
  smooth_rows := by
    have ht : ContDiff ℝ ∞ (fun z : U × (J → Info) => fun i => (z.2 i).1) :=
      contDiff_pi.mpr fun i => ((contDiff_apply ℝ _ i).comp contDiff_snd).fst
    exact hs.comp (contDiff_fst.prodMk ht)
  lift := by
    intro u hu v z y a hz
    obtain ⟨w, hw, he, hf⟩ := height_variation h hi hu (z := fun i => (v i).1) hz y a
    choose l hl h₁ _ using fun i => available_third true 0 (z i) (w i) (hw i) 0
    refine ⟨l, hl, by rwa [h₁], fun t => ?_⟩
    have H : (fun i => ((v + t • l) i).1) = (fun i => (v i).1) + t • w := by
      funext i
      simp [h₁]
    rw [H, hz, zero_add, hf]

end

/-! ## Spatial equations for Morse and branch points -/

section

local notation "Nil" => (Fin 0 → ℝ)

/-- Height gradient at one marked source (F l.587–601). -/
def grad (_ : Nil) (v : Site) := ht.comp (v 0).2.1

theorem smooth_grad : ContDiff ℝ ∞ (uncurry grad) :=
  contDiff_const.clm_comp (((contDiff_apply ℝ _ 0).comp contDiff_snd).snd.fst)

theorem full_grad : FullRows univ grad := by
  intro x _ z hz y
  let v : Jet := (0, y.smulRight (0, 0, 1), 0)
  refine ⟨fun _ => v, fun _ _ _ => rfl, fun t => ?_⟩
  have e : ht.comp v.2.1 = y := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [v, ht]
  change ht.comp ((z 0).2.1 + t • v.2.1) = _
  rw [comp_add, comp_smul, show ht.comp (z 0).2.1 = 0 from hz, e, zero_add]

/-- The critical point test (F l.587–601). -/
def critical : Test :=
  ofRows univ grad smooth_grad full_grad (by
    intro x z v
    change ht.comp ((z 0).2.1 + 0) = _
    rw [add_zero]
    rfl)

/-- The branch equation with a normalized kernel direction (F l.587–601). -/
def kernelRow (b : Bool) (r : ℝ) (z : Site) := raw b r (z 0)

theorem smooth_kernelRow (b : Bool) : ContDiff ℝ ∞ (uncurry (kernelRow b)) :=
  ((smooth_extended b).comp ((contDiff_fst.prodMk
    (contDiff_const («c» := (0 : W)))).prodMk contDiff_snd)).fst

theorem full_kernelRow (b : Bool) : FullRows univ (kernelRow b) := by
  intro r _ z hz y
  let v : Jet := (0, (axis b).smulRight y, 0)
  refine ⟨fun _ => v, fun _ _ _ => rfl, fun t => ?_⟩
  change ((z 0).2.1 + t • v.2.1) (dir b r) = t • y
  have e : v.2.1 (dir b r) = y := by simp [v]
  rw [add_apply, smul_apply, show (z 0).2.1 (dir b r) = 0 from hz, e, zero_add]

/-- The one-sheet branch test in one of the two direction charts (F l.587–601). -/
def branch (b : Bool) : Test :=
  ofRows univ (kernelRow b) (smooth_kernelRow b) (full_kernelRow b) (by
    intro r z v
    change ((z 0).2.1 + 0) (dir b r) = _
    rw [add_zero]
    rfl)

theorem count_critical : critical.Count 0 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ Dual = 1 * 2 + Module.finrank ℝ Nil + 0
  simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane]

theorem count_branch (b : Bool) : (branch b).Count 0 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ Q = 1 * 2 + Module.finrank ℝ ℝ + 0
  simp [Module.finrank_prod, FlagProjectionSpace]

end

/-! ## Incidence and double height equations -/

section

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
local notation "Nil" => (Fin 0 → ℝ)

open FlagNormals

/-- Coincidence of the projections of all marked points (F l.587–601). -/
def coincident (k : ℕ) (_ : Nil) (z : Fin (k + 1) → Jet) :=
  incidenceRows k fun i => (z i).1

theorem smooth_coincident : ContDiff ℝ ∞ (uncurry (coincident k)) :=
  (incidenceRows k).contDiff.comp
    (contDiff_pi.mpr fun i => ((contDiff_apply ℝ _ i).comp contDiff_snd).fst)

theorem full_coincident : FullRows univ (coincident k) := by
  intro x _ z hz y
  obtain ⟨p, hp⟩ := incidenceRows_onto y
  refine ⟨fun i => (p i, 0, 0), fun _ _ _ => rfl, fun t => ?_⟩
  change incidenceRows k ((fun i => (z i).1) + t • p) = _
  rw [map_add, map_smul, show incidenceRows k (fun i => (z i).1) = 0 from hz, hp, zero_add]

theorem invariant_incidence (z : J → Jet) (a : Q) :
    incidenceRows k (fun i => ((z + shiftJets (k := k) a) i).1)
      = incidenceRows k (fun i => (z i).1) := by
  funext i
  change ((z i.succ).1 + a) - ((z 0).1 + a) = _
  rw [add_sub_add_right_eq_sub]
  rfl

/-- The test for a multiple point (F l.587–601). -/
def multiple (k : ℕ) : Test :=
  ofRows univ (coincident k) smooth_coincident full_coincident (fun _ => invariant_incidence)

/-- Incidence of a set of sheets with prescribed conormals on a subset (F l.587–601). -/
def normal (pick : Fin m ↪ J) (N : U → Fin m → Cov) (hN : ContDiff ℝ ∞ N) : Test :=
  ofRows _ (rows pick N) (smooth_rows pick N hN) (full_rows pick N) (by
    intro u z v
    refine Prod.ext (invariant_incidence z v) (funext fun i => ?_)
    change (N u i).comp ((z (pick i)).2.1 + 0) = _
    rw [add_zero]
    rfl)

/-- The test for a stationary height of the double curve (F l.587–601). -/
def extremum := normal (k := 1) (Embedding.refl (Fin 2)) heightNormals smooth_heightNormals

theorem count_triple : (multiple 2).Count 0 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ (Fin 2 → Q) = 3 * 2 + Module.finrank ℝ Nil + 0
  simp [Module.finrank_pi_fintype, Module.finrank_prod, FlagProjectionSpace]

theorem count_extremum : extremum.Count 0 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ ((Fin 1 → Q) × (Fin 2 → Dual)) =
    2 * 2 + Module.finrank ℝ Cov + 0
  simp [Module.finrank_pi_fintype, dual_finrank_eq, Module.finrank_prod,
    FlagProjectionSpace, FlagSourcePlane]

end

/-! ## The four ordinary configurations -/

section

open FlagNormals

/-- The possible ordinary events, using two charts for a branch direction (F l.587–601). -/
inductive Kind
  | morse
  | ramification (b : Bool)
  | double
  | triple
  deriving Fintype

namespace Kind

/-- The jet test for an ordinary event (F l.587–601). -/
def test : Kind → Test
  | .morse => critical
  | .ramification b => branch b
  | .double => extremum
  | .triple => multiple 2

theorem count (l : Kind) : l.test.Count 0 := by
  cases l
  · exact count_critical
  · exact count_branch _
  · exact count_extremum
  · exact count_triple

theorem size_le (l : Kind) : l.test.size ≤ 3 := by
  cases l
  · exact show 1 ≤ 3 by decide
  · exact show 1 ≤ 3 by decide
  · exact show 2 ≤ 3 by decide
  · exact le_rfl

theorem isOpen_domain (l : Kind) : IsOpen l.test.domain := by
  cases l
  · exact isOpen_univ
  · exact isOpen_univ
  · change IsOpen {x : Cov | ∀ i, heightNormals x i ≠ 0}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (contDiff_pi.mp smooth_heightNormals i).continuous continuous_const
  · exact isOpen_univ

end Kind

end

/-! ## Active configurations in a finite atlas -/

section

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-- A family with the local rank tests, a finite atlas and the open range
of moving heights. These data are used for comparing separated events
(F l.587–601). -/
structure Setup (B : FlagFamily M) where
  /-- The chart centers used for the simultaneous equations. -/
  atlas : Finset M
  /-- Open set of outer times and physical heights that may move. -/
  moving : ℝ → ℝ → Prop
  open_set : IsOpen {q : ℝ × ℝ | moving q.1 q.2}
  interior : ∀ t h, moving t h → t ∈ Ioo (0 : ℝ) 1
  core : ∀ t p, moving t (B.height t p) → p ∈ B.core
  covers : ∀ p ∈ B.core, ∃ j ∈ atlas, p ∈ (chartAt V j).source
  tests : LocalTests B moving
  rank : ∀ t p, moving t (B.height t p) → ∀ j ∈ atlas, p ∈ (chartAt V j).source →
    ∀ b r, boundary B j b ((t, chartAt V j p), r) = 0 →
      BoundaryRank B j b ((t, chartAt V j p), r)
  frozen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, ¬moving t h → FrozenSheets.Ordinary B t h

namespace Setup

variable (G : Setup B) {D : Test}

/-- A marked site in the moving range (F l.587–601). -/
def active (s : ℝ) (p : M) := G.moving s (B.height s p)

/-- A solution at an active configuration (F l.587–601). -/
abbrev At (D : Test) (s : ℝ) := D.Witness B G.atlas G.active s

/-- The transversality test restricted to active configurations (F l.587–601). -/
def Regular (D : Test) := D.Regular B G.atlas G.active

theorem open_active : IsOpen {x : ℝ × M | G.active x.1 x.2} :=
  G.open_set.preimage (continuous_fst.prodMk B.smooth.continuous.fst.snd.snd)

theorem interior_at (a : G.At D s) : s ∈ Ioo (0 : ℝ) 1 := G.interior s _ (a.moving D.base)

theorem core_at (a : G.At D s) (i : D.I) : a.x i ∈ B.core := G.core s _ (a.moving i)

theorem sources {a : FlagConfiguration B} (ha : G.moving s a.height)
    (he : a.parameter = s) {x : Fin k → M} (hx : a.lists x) (i : Fin k) :
    G.active s (x i) := by
  subst s
  have hm : x i ∈ (a.sources : Set M) := hx.1.symm ▸ mem_range_self i
  unfold active
  rwa [a.height_eq _ hm]

end Setup

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection FlagFamily

local notation "W" => (V × ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M} {m l : ℕ}

open SmoothDiagramMovie.Motion FlagConfiguration FlagNormals Confluence

/-! ## Persistence of an ordinary Morse point -/

section

namespace Setup

variable (G : Setup B) {D : Test}

theorem simple_of_line (a : G.At D s)
    (h : ∀ u : D.Space, HasDerivAt
      (fun t : ℝ => D.equation B a.j (s, a.point.2 + t • u)) 0 0 → u = 0) :
    a.Simple := by
  intro u hu
  have hd : HasDerivAt (fun t : ℝ => a.point.2 + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add a.point.2
  have he : DifferentiableAt ℝ (D.equation B a.j) (s, a.point.2 + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact a.smooth.differentiableAt (by simp)
  apply h
  have hh := he.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk hd)
  rw [zero_smul, add_zero] at hh
  exact hu ▸ hh

local notation "ι₀" => (0 : Fin 1)

theorem critical_at (a : G.At critical s) : B.IsHeightCritical s (a.x ι₀) := by
  have hm := (c _).map_source (a.source ι₀)
  have he : fderiv ℝ (B.heightInChart (a.j ι₀) s) (c (a.j ι₀) (a.x ι₀)) = 0 :=
    (SpatialJets.grad B (a.j ι₀) s hm).trans a.zero
  rw [B.heightInChart_fderiv_eq_zero_iff _ _ hm, (c _).left_inv (a.source ι₀)] at he
  exact he

theorem simple_morse (a : G.At critical s) (ho : B.IsNonexceptional s) : a.Simple := by
  have hm := (c _).map_source (a.source ι₀)
  have nd := ((G.tests.critical_points s (Ioo_subset_Icc_self (G.interior_at a)) ho).morse
    _ (G.core_at a ι₀) (G.critical_at a)).1
  obtain ⟨_, _, hn⟩ := nd
  apply G.simple_of_line
  intro v hv
  let u : V := v.1 ι₀
  let j := a.j ι₀
  let p := a.x ι₀
  let z := c j p
  have hu : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hg : (fun t : ℝ => critical.equation B a.j (s, a.point.2 + t • v)) =ᶠ[𝓝 0]
      (fderiv ℝ (B.heightInChart j s)) ∘ (fun t : ℝ => z + t • u) := by
    filter_upwards [hu.continuousAt.eventually_mem ((c j).open_target.mem_nhds
      (show z + (0 : ℝ) • u ∈ _ by rw [zero_smul, add_zero]; exact hm))] with t ht
    exact (SpatialJets.grad B j s ht).symm
  have hs : ContDiffAt ℝ ∞ (B.heightInChart j s) z :=
    ht.contDiff.contDiffAt.comp z (smooth_projection B j s hm)
  have hd : DifferentiableAt ℝ (fderiv ℝ (B.heightInChart j s)) (z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hz := (hd.hasFDerivAt.comp_hasDerivAt 0 hu).unique
    (hv.congr_of_eventuallyEq hg.symm)
  rw [zero_smul, add_zero] at hz
  obtain ⟨w, hw⟩ := (change_bijective (a.source ι₀)).2 u
  have hw₀ : w = 0 := by
    apply hn.injective
    rw [map_zero]
    refine ContinuousLinearMap.ext fun y => ?_
    rw [show fderiv ℝ (fderiv ℝ (B.heightInChart p s)) (c p p) w y = _ from
      second_change (B := B) (s := s) (ℓ := ht) (a.source ι₀) a.zero w y]
    rw [← hess ht B j s hm]
    change fderiv ℝ (fderiv ℝ (B.heightInChart j s)) z (transitionD p j w) _ = _
    rw [hw]
    exact DFunLike.congr_fun (show _ = (0 : Dual) from hz) _
  have h₀ : u = 0 := hw.symm.trans (by rw [hw₀, map_zero])
  refine Prod.ext (funext fun (i : Fin 1) => ?_)
    (funext fun i : Fin 0 => Fin.elim0 i)
  exact (congrArg v.1 (Subsingleton.elim i ι₀)).trans h₀

end Setup

end

/-! ## Persistence of an ordinary branch -/

section

namespace Setup

variable (G : Setup B)
local notation "ι₀" => (0 : Fin 1)

theorem resolve_at {b : Bool} (a : G.At (branch b) s) :
    Nonempty (Resolved B s (a.x ι₀) (a.j ι₀) b a.u) :=
  resolved (a.source ι₀) a.zero
    (G.rank s _ (a.moving ι₀) _ (a.member ι₀) (a.source ι₀) _ _ a.zero)

theorem ordinary_branch (hp : G.active s p) (hb : B.IsBranch s p)
    (ho : B.IsNonexceptional s) : regularSingle (A := B) s p := by
  have hs := G.interior s _ hp
  have hc := G.core s p hp
  have he : ¬B.IsHeightCritical s p := fun h =>
    ((G.tests.critical_points _ (Ioo_subset_Icc_self hs) ho).morse _ hc h).2 hb
  exact (G.tests.branches s (Ioo_subset_Icc_self hs) p hc hb hp).ordinary hs hc hb he ho

theorem simple_branch {b : Bool} (a : G.At (branch b) s) (ho : B.IsNonexceptional s) :
    a.Simple := by
  obtain ⟨R⟩ := G.resolve_at a
  have hb := actual_branch R.chart
  obtain ⟨_, _, β, hβ⟩ := (G.ordinary_branch (a.moving ι₀) hb ho).resolve_left fun h => h.2.1 hb
  obtain ⟨d⟩ := change R.chart β
  have hr := R.fixed_rank.mpr (d.ordinary hβ).1
  have hi := ((isInvertible_iff_surjective_of_finrank_eq
    (by simp [Module.finrank_prod, FlagSourcePlane, FlagProjectionSpace])).mpr hr).injective
  apply G.simple_of_line
  intro v hv
  let u : W := (v.1 ι₀, v.2)
  let z : W := (c (a.j ι₀) (a.x ι₀), a.u)
  have hu : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hs : ContDiffAt ℝ ∞ (fixed B (a.j ι₀) b s) (z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (smooth_boundary B (a.j ι₀) b (x := ((s, z.1), z.2))
      ((c _).map_source (a.source ι₀))).comp z (f := fun w : W => ((s, w.1), w.2))
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => z + t • u) (l := fixed B (a.j ι₀) b s) 0 hu
  have hz := h₁.unique hv
  rw [zero_smul, add_zero] at hz
  have h₀ : u = 0 := hi (hz.trans (map_zero _).symm)
  have e := congrArg Prod.snd h₀
  refine Prod.ext (funext fun (i : Fin 1) => ?_) e
  exact (congrArg v.1 (Subsingleton.elim i ι₀)).trans (congrArg Prod.fst h₀)

end Setup

end

/-! ## Persistence of an ordinary triple point -/

section

namespace Setup

variable (G : Setup B)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem zero_iff {x j : J → M} (hm : ∀ i, x i ∈ (c (j i)).source) :
    B.multipleDifference j (center j x s) = 0 ↔
      ∀ i l, B.projection s (x i) = B.projection s (x l) := by
  rw [B.difference_zero_iff]
  have h (i : J) : ((tupleCharts j).symm (center j x s)).2 i = x i :=
    (c _).left_inv (hm i)
  simp only [h]
  rfl

theorem line_deriv {x j : J → M} (hm : ∀ i, x i ∈ (c (j i)).source) (u : J → V) :
    HasDerivAt (fun t : ℝ =>
      B.multipleDifference j (s, (center j x s).2 + t • u))
        (incidenceRows k (fun i => (atChart B.projection (j i) s (c (j i) (x i))).2.1
          (u i))) 0 := by
  let z := (center j x s).2
  have hv (i) : HasDerivAt (fun t : ℝ => z i + t • u i) (u i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (u i)).const_add (z i)
  have hd (i) : DifferentiableAt ℝ (B.projection s ∘ (c (j i)).symm)
      (z i + (0 : ℝ) • u i) := by
    rw [zero_smul, add_zero]
    exact (smooth_projection B _ _ ((c _).map_source (hm i))).differentiableAt (by simp)
  have h (i) := (hd i).hasFDerivAt.comp_hasDerivAt 0 (hv i)
  simp only [zero_smul, add_zero] at h
  exact (incidenceRows k).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr h)

theorem fixed_kernel {x j : J → M} (hm : ∀ i, x i ∈ (c (j i)).source)
    {u : J → V} (he : incidenceRows k
      (fun i => (atChart B.projection (j i) s (c (j i) (x i))).2.1 (u i)) = 0) :
    ∃ v : J → V, (∀ i, transitionD (x i) (j i) (v i) = u i) ∧ B.fixedD s x v = 0 := by
  choose v hv using fun i => (change_bijective (hm i)).2 (u i)
  refine ⟨v, hv, funext fun i => ?_⟩
  rw [B.fixedD_apply, first_change B s (hm _), first_change B s (hm _)]
  have hv' (l) : fderiv ℝ (c (j l) ∘ (c (x l)).symm) (c (x l) (x l)) (v l) = u l := hv l
  rw [hv', hv']
  exact congrFun he i

/-- A repeated projection gives a point of the actual incidence stratum (F l.587–601). -/
def incidence (a : G.At (multiple k) s) : B.multiple (k + 1) :=
  ⟨(s, a.x), a.injective, (zero_iff (j := a.j) (x := a.x) a.source).mp a.zero⟩

theorem simple_triple (a : G.At (multiple 2) s) (ho : B.IsNonexceptional s) :
    a.Simple := by
  have hr : Surjective (B.fixedD (k := 2) s a.x) :=
    (G.tests.slice s (Ioo_subset_Icc_self (G.interior_at a)) ho).fixed_rank 2
      (by decide) le_rfl (G.incidence a) rfl (G.core_at a)
  have hi := ((isInvertible_iff_surjective_of_finrank_eq (A := B.fixedD (k := 2) s a.x)
    (by simp [Module.finrank_prod, Module.finrank_pi_fintype, FlagSourcePlane, FlagProjectionSpace])
    ).mpr hr).injective
  apply G.simple_of_line
  intro v hv
  have he := (line_deriv (B := B) (s := s) (k := 2) (x := a.x) (j := a.j)
    a.source v.1).unique hv
  obtain ⟨u, hu, hk⟩ := fixed_kernel (B := B) (s := s) (k := 2) (j := a.j) (x := a.x)
    (u := v.1) a.source he
  have hz : u = 0 := hi (hk.trans (map_zero _).symm)
  refine Prod.ext (funext fun (i : Fin 3) => ?_) (funext fun i : Fin 0 => Fin.elim0 i)
  exact (hu i).symm.trans (by rw [hz, Pi.zero_apply, map_zero]; rfl)

end Setup

end

end ExoticS4.Movie.EventEquations
