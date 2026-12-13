module

public import ExoticS4.Lib.Movie.Completeness.Events.Levels

/-! # Local equations for the exceptional configurations (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open FlagFamily BranchJet

variable {B : FlagFamily M} {s : ℝ} {j p : M}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m l : ℕ}
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)

/-! ## Incidence with an additional sheet -/

section

namespace Test

variable (D : Test)

/-- Add one distinct marked source over the distinguished image (F l.587–601). -/
def more : Test where
  I := Option D.I
  base := some D.base
  U := D.U
  Y := D.Y × Q
  axis i := i.elim true D.axis
  arc u i := i.elim 0 (D.arc u)
  domain := D.domain
  rows u v := (D.rows u (v ∘ some), (v none).1.1 - (v (some D.base)).1.1)
  smooth_arc := by
    rintro (_ | i)
    · exact contDiff_const
    · exact D.smooth_arc i
  smooth_rows := by
    have h (i) : ContDiff ℝ ∞ (fun z : D.U × (Option D.I → Info) => z.2 i) :=
      (contDiff_apply ℝ _ i).comp contDiff_snd
    have he : ContDiff ℝ ∞ (fun z : D.U × (Option D.I → Info) => z.2 ∘ some) :=
      contDiff_pi.mpr fun i => h (some i)
    exact (D.smooth_rows.comp (contDiff_fst.prodMk he)).prodMk
      ((h none).fst.fst.sub (h (some D.base)).fst.fst)
  lift := by
    intro u hu v z y a hz
    obtain ⟨w, hw, he, hv⟩ := D.lift u hu (v ∘ some) (z ∘ some) y.1 a (congrArg Prod.fst hz)
    obtain ⟨l, hl, hl', _⟩ := available_third true 0 (z none) (y.2 + (w D.base).1.1, 0, 0)
      (fun _ _ => rfl) 0
    refine ⟨fun i => i.elim l w, ?_, he, fun t => Prod.ext (hv t) ?_⟩
    · rintro (_ | i)
      · exact hl
      · exact hw i
    change (v none).1.1 + t • l.1.1 - ((v (some D.base)).1.1 + t • (w D.base).1.1) =
      ((v none).1.1 - (v (some D.base)).1.1) + t • y.2
    rw [add_sub_add_comm, ← smul_sub, hl']
    simp

theorem size_more : D.more.size = D.size + 1 := by
  change Fintype.card (Option D.I) = Fintype.card D.I + 1
  exact Fintype.card_option

variable {D}

theorem Count.more (h : D.Count m) : D.more.Count (m + 1) := by
  unfold Count at *
  rw [dimension] at h ⊢
  rw [size_more]
  change Module.finrank ℝ (D.Y × Q) = _ + Module.finrank ℝ D.U + _
  rw [Module.finrank_prod, h]
  have e : Module.finrank ℝ Q = 3 := by simp [FlagProjectionSpace, Module.finrank_prod]
  omega

end Test

end

/-! ## Adding a source over an existing projected point -/

section

open SmoothDiagramMovie.Motion FlagNormals

namespace Setup

variable (G : Setup B) {D : Test}

theorem mark_more {S₀ : Set M} (h : G.Marked D s S₀) (hp : G.active s p)
    (hn : p ∉ S₀) (he : ∀ q ∈ S₀, B.projection s p = B.projection s q) :
    G.Marked D.more s (insert p S₀) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨j, hj, hm⟩ := G.covers p (G.core s p hp)
  let x (i : Option D.I) := i.elim p a.x
  let l (i : Option D.I) := i.elim j a.j
  have hi : Injective x := by
    intro i k h
    cases i <;> cases k
    · rfl
    · exact (hn ⟨_, h.symm⟩).elim
    · exact (hn ⟨_, h⟩).elim
    · exact congrArg some (a.injective h)
  have hr : range x = insert p (range a.x) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  refine ⟨⟨l, x, a.u, ?_, ?_, hi, ?_, a.domain, Prod.ext a.zero ?_⟩, hr⟩
  · intro i
    cases i with
    | none => exact hj
    | some i => exact a.member i
  · intro i
    cases i with
    | none => exact hm
    | some i => exact a.source i
  · intro i
    cases i with
    | none => exact hp
    | some i => exact a.moving i
  · change B.projection s ((c j).symm (c j p)) - B.projection s
      ((c (a.j D.base)).symm (c (a.j D.base) (a.x D.base))) = 0
    rw [(c j).left_inv hm, (c _).left_inv (a.source _)]
    exact sub_eq_zero.mpr (he _ (mem_range_self D.base))

theorem full_support {S₀ : Set M} (h : G.Marked D s S₀) (hd : D.Count 1)
    (hr : G.Regular D.more) (hp : G.active s p)
    (he : ∀ q ∈ S₀, B.projection s p = B.projection s q) : p ∈ S₀ := by
  by_contra hn
  obtain ⟨a, _⟩ := G.mark_more h hp hn he
  exact (by decide : ¬ (1 + 1 ≤ 1)) (a.bound hr hd.more)

end Setup

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "DMap" => (V →L[ℝ] Q)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)
local notation "W" => (V × ℝ)
local notation "Dir" => (ℝ × W)

open BranchJet

variable {p : M} {r : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℕ}
local notation "Data" => (ℝ × W × W)
local notation "Values" => (Fin 6 → Q)
local notation "Info" => (Jet × Values)
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-! ## Birth of critical points and a branch at a critical point -/

section

/-- Direction coordinates on a nonzero vector of the source plane (F l.587–601). -/
theorem normalize_dir {v : V} (hv : v ≠ 0) :
    ∃ (b : Bool) (r t : ℝ), t ≠ 0 ∧ dir b r = t • v := by
  obtain ⟨b, hb⟩ : ∃ b, axis b v ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext (h true) (h false))
  refine ⟨b, axis (!b) v / axis b v, (axis b v)⁻¹, inv_ne_zero hb, ?_⟩
  have h := BranchJet.expand b (axis (!b) v / axis b v) v
  rw [mul_div_cancel₀ _ hb, sub_self, zero_smul, add_zero] at h
  exact (inv_smul_smul₀ hb _).symm.trans (congrArg ((axis b v)⁻¹ • ·) h.symm)

/-- The spatial gradient and the height Hessian on a normalized null vector (F l.587–601). -/
def birth (b : Bool) : Test :=
  ofRows univ (fun r => BirthDeath.rows (dir b r))
    (BirthDeath.smooth_rows.comp (((smooth_dir b).comp contDiff_fst).prodMk contDiff_snd))
    (fun r _ => BirthDeath.full_rows _ (dir_ne b r)) (by
      intro r z v
      simp [BirthDeath.rows, shiftJets])

/-- Criticality of the height and the vanishing projected branch minors
in the chart of a nonzero planar component (F l.587–601). -/
def criticalBranch (b : Bool) : Test :=
  ofRows univ (slopeRows b) (smooth_slopeRows b) (full_slopeRows b) (by
    intro r z v
    simp [slopeRows, shiftJets])

theorem count_birth (b : Bool) : (birth b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ (Dual × Dual) = 1 * 2 + Module.finrank ℝ ℝ + 1
  simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane]

theorem count_criticalBranch (b : Bool) : (criticalBranch b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ (Dual × Dual) = 1 * 2 + Module.finrank ℝ ℝ + 1
  simp [dual_finrank_eq, Module.finrank_prod, FlagSourcePlane]

end

/-! ## The boundary fold and horizontal branch equations -/

section

/-- The kernel equation and its fixed-time derivative along a normalized
tangent of the branch locus (F l.587–601). -/
def boundaryFold (b l : Bool) : Test :=
  let f (p : ℝ × V) := (p.1, tangentDir l p.2)
  have hs : ContDiff ℝ ∞ f :=
    contDiff_fst.prodMk (((smooth_dir l).comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  ofRows univ (fun p => extended b (f p))
    ((smooth_extended b).comp ((hs.comp contDiff_fst).prodMk contDiff_snd))
    (fun p _ => full_extended b (f p) (dir_ne l p.2.1)) (by
      intro x z w
      simp [extended, raw, rate, shiftJets])

theorem count_boundaryFold (b l : Bool) : (boundaryFold b l).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ (Q × Q) = 1 * 2 + Module.finrank ℝ (ℝ × V) + 1
  simp [Module.finrank_prod, FlagProjectionSpace, FlagSourcePlane]

theorem base_value {b : Bool} {u : Data} {z : V} {v : Info} (h : Available b u z v) :
    v.1.1 = v.2 0 := by
  obtain ⟨g, _, rfl⟩ := h
  change g z = iteratedDeriv 0 (g ∘ arc b z u.1 u.2.1 u.2.2) 0
  simp

/-- The first and third odd projection derivatives and the second height
derivative in signed coordinates at a horizontal branch (F l.587–601). -/
def horizontal (b : Bool) : Test where
  I := Fin 1
  base := 0
  U := Dir
  Y := Q × Q × ℝ
  axis _ := b
  arc u _ := lower u
  domain := univ
  rows _ v := low (v 0)
  smooth_arc _ := smooth_lower
  smooth_rows := smooth_low.comp ((contDiff_apply ℝ _ 0).comp contDiff_snd)
  lift := by
    intro u _ v z y a _
    let r : Q := (0, 0, a)
    let h : Q := (0, 0, y.2.2)
    obtain ⟨w, hw, he⟩ := available_values b (lower u) (z 0) ![r, y.1, h, y.2.1, 0, 0]
    have e : low w = y := by unfold low; rw [he]; rfl
    refine ⟨fun _ => w, fun i => ?_, ?_, fun t => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact hw
    · rw [base_value hw, he]
      rfl
    · exact (low_affine (v 0) w t).trans (by rw [e])

theorem count_horizontal (b : Bool) : (horizontal b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ (Q × Q × ℝ) = 1 * 2 + Module.finrank ℝ Dir + 1
  simp [Module.finrank_prod, FlagProjectionSpace, FlagSourcePlane]

end

/-! ## Normalized conormals at a critical time of incidence -/

section

/-- One conormal for both tangent planes of a double point (F l.587–601). -/
def common (b : Bool) : Test :=
  normal (k := 1) (Embedding.refl (Fin 2)) (fun r _ => Confluence.normal b r)
    (contDiff_pi.mpr fun _ => by unfold Confluence.normal transverse; fun_prop)

/-- The three conormals at a critical point of time sum to zero (F l.587–601). -/
def tripleNormals (b : Bool) (p : V × Cov) : Fin 3 → Cov :=
  ![Confluence.normal b p.1, p.2, -(Confluence.normal b p.1 + p.2)]

theorem smooth_tripleNormals (b : Bool) : ContDiff ℝ ∞ (tripleNormals b) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ ∞ (Confluence.normal b) := by
    unfold Confluence.normal transverse
    fun_prop
  fin_cases i
  · exact h.comp contDiff_fst
  · exact contDiff_snd
  · exact ((h.comp contDiff_fst).add contDiff_snd).neg

/-- The triple incidence with a normalized conormal dependence (F l.587–601). -/
def tripleFold (b : Bool) : Test :=
  normal (k := 2) (Embedding.refl (Fin 3)) (tripleNormals b) (smooth_tripleNormals b)

theorem count_common (b : Bool) : (common b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ ((Fin 1 → Q) × (Fin 2 → Dual)) = 2 * 2 + Module.finrank ℝ V + 1
  simp [Module.finrank_pi_fintype, dual_finrank_eq, Module.finrank_prod,
    FlagProjectionSpace, FlagSourcePlane]

theorem count_tripleFold (b : Bool) : (tripleFold b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ ((Fin 2 → Q) × (Fin 3 → Dual)) =
    3 * 2 + Module.finrank ℝ (V × Cov) + 1
  simp [Module.finrank_pi_fintype, dual_finrank_eq, Module.finrank_prod,
    FlagProjectionSpace, FlagSourcePlane]

theorem conormal_ne (b : Bool) (r : V) : Confluence.normal b r ≠ 0 := by
  obtain ⟨w, hw⟩ := Confluence.normal_unit b r
  exact fun he => one_ne_zero (hw.symm.trans (DFunLike.congr_fun he w))

theorem normalize_triple {n : Fin 3 → Cov} (hn : ∀ i, n i ≠ 0)
    (hs : ∑ i, n i = 0) {D : DMap} (hz : (n 0).comp D = 0) (hh : ht.comp D ≠ 0) :
    ∃ b u t, t ≠ (0 : ℝ) ∧ tripleNormals b u = t • n := by
  obtain ⟨b, r, t, he⟩ := Confluence.normalize (hn 0) hz hh
  have ht : t ≠ 0 := fun h => conormal_ne b r (by rwa [h, zero_smul] at he)
  refine ⟨b, (r, t • n 1), t, ht, funext fun i => ?_⟩
  fin_cases i
  · exact he
  · rfl
  · change -(Confluence.normal b r + t • n 1) = t • n 2
    rw [he, ← smul_add, ← smul_neg]
    have h : n 0 + n 1 + n 2 = 0 := by simpa [Fin.sum_univ_three] using hs
    rw [neg_eq_of_add_eq_zero_right h]

end

end ExoticS4.Movie.EventEquations

namespace ExoticS4.Movie.EventEquations

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets MixedFlagSites

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] Q)

open CriticalProjection FlagFamily

local notation "Cov" => (Q →L[ℝ] ℝ)

open BranchJet

variable {B : FlagFamily M} {s : ℝ} {p : M} {r : ℝ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {l : ℕ}

/-! ## The vanishing of the restricted double Hessian -/

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

open FlagNormals

namespace Cusp

local notation "Z" => (Fin 2 → Jet)
local notation "Vel" => (Fin 2 → V)
local notation "Params" => (Cov × ℝ × V)
local notation "Aux" => (Cov × Vel × Cov)
local notation "Output" => (((Fin 1 → Q) × (Fin 2 → Dual)) × (Fin 1 → Q) × ℝ)

/-- A double tangent with its first component normalized (F l.587–601). -/
def tangent (b : Bool) (p : Params) : Vel := ![dir b p.2.1, p.2.2]

/-- The velocity equations with constant conormal (F l.587–601). -/
def data (b : Bool) (p : Params) : Aux := (p.1, tangent b p, 0)

/-- The height conormals paired with the second derivatives (F l.587–601). -/
def quadratic (x : Cov) (v : Vel) (z : Z) : ℝ :=
  ∑ i, heightNormals x i ((z i).2.2 (v i) (v i))

/-- Incidence, criticality, tangent incidence and vanishing of the
restricted second derivative (F l.587–601). -/
def rows (b : Bool) (p : Params) (z : Z) : Output :=
  let h := HeightCusp.augmented (data b p) z
  (h.1, h.2.1, quadratic p.1 (tangent b p) z)

theorem smooth_tangent (b : Bool) : ContDiff ℝ ∞ (tangent b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (smooth_dir b).comp contDiff_snd.fst
  · exact contDiff_snd.snd

theorem smooth_rows (b : Bool) : ContDiff ℝ ∞ (uncurry (rows b)) := by
  have h : ContDiff ℝ ∞ (data b) :=
    contDiff_fst.prodMk ((smooth_tangent b).prodMk contDiff_const)
  have ha := HeightCusp.smooth_augmented.comp
    (((h.comp (contDiff_fst (F := Z)))).prodMk contDiff_snd)
  refine ha.fst.prodMk (ha.snd.fst.prodMk (ContDiff.sum fun i _ => ?_))
  have hs := (contDiff_pi.mp (smooth_tangent b) i).comp (contDiff_fst (F := Z))
  exact ((contDiff_pi.mp smooth_heightNormals i).comp contDiff_fst.fst).clm_apply
    (((((contDiff_apply ℝ _ i).comp contDiff_snd).snd.snd).clm_apply hs).clm_apply hs)

theorem linear (b : Bool) (p : Params) (z u : Z) (t : ℝ) :
    rows b p (z + t • u) = rows b p z + t • rows b p u := by
  have e := HeightCusp.augmented_linear (data b p) z u t
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg (fun w => w.2.1) e
  refine Prod.ext e₁ (Prod.ext e₂ ?_)
  change quadratic p.1 (tangent b p) (z + t • u) = quadratic p.1 (tangent b p) z +
    t • quadratic p.1 (tangent b p) u
  simp only [quadratic, Pi.add_apply, Prod.snd_add, Pi.smul_apply, Prod.smul_snd,
    add_apply, smul_apply, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem invariant (b : Bool) : Invariant (rows b) := by
  intro p z a
  refine Prod.ext (Prod.ext (invariant_incidence z a) ?_) (Prod.ext ?_ ?_)
  · simp [HeightCusp.augmented, rows, FlagNormals.rows, shiftJets]
  · simp [HeightCusp.augmented, rows, HeightCusp.speedRows, shiftJets]
  · simp [rows, quadratic, shiftJets]

end Cusp

end

/-! ## Independent variations of the cusp equations -/

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

open FlagNormals

namespace Cusp

local notation "Z" => (Fin 2 → Jet)
local notation "Params" => (Cov × ℝ × V)
local notation "Output" => (((Fin 1 → Q) × (Fin 2 → Dual)) × (Fin 1 → Q) × ℝ)

theorem full (b : Bool) :
    FullRows {p | data b p ∈ HeightCusp.good} (rows b) := by
  rintro p hp z hz ⟨⟨y, a⟩, w, r⟩
  obtain ⟨x, hx⟩ := incidenceRows_onto y
  obtain ⟨D, hD, hw⟩ := HeightCusp.lift_speeds (x := data b p) hp a w
  have hv (i) : tangent b p i ≠ 0 := hp.1 i
  obtain ⟨L, hL⟩ := unit_form (hv 0)
  obtain ⟨e, he⟩ := (surjective_iff_ne_zero.mpr (hp.2.1 0)) r
  obtain ⟨H, hs, hH⟩ := lift_hessian (hv 0) (L.smulRight e)
  let A : Fin 2 → Bilin := ![H, 0]
  let u : Z := fun i => (x i, D i, A i)
  have hu : rows b p u = ((y, a), w, r) := by
    refine Prod.ext (Prod.ext hx (funext hD)) (Prod.ext hw ?_)
    change quadratic p.1 (tangent b p) u = r
    rw [quadratic, Fin.sum_univ_two]
    change heightNormals p.1 0 (H (tangent b p 0) (tangent b p 0)) +
      heightNormals p.1 1 ((0 : Bilin) (tangent b p 1) (tangent b p 1)) = r
    rw [hH, smulRight_apply, hL, one_smul, zero_apply, zero_apply, map_zero, add_zero]
    exact he
  refine ⟨u, ?_, fun t => ?_⟩
  · intro i
    fin_cases i
    · exact hs
    · exact fun _ _ => rfl
  · rw [linear, hz, hu, zero_add]

/-- The necessary second-order equations at a double height cusp (F l.587–601). -/
def test (b : Bool) := ofRows _ (rows b) (smooth_rows b) (full b) (invariant b)

theorem count (b : Bool) : (test b).Count 1 := by
  rw [Test.Count, Test.dimension]
  change Module.finrank ℝ Output = 2 * 2 + Module.finrank ℝ Params + 1
  simp [Module.finrank_pi_fintype, dual_finrank_eq, Module.finrank_prod,
    FlagProjectionSpace, FlagSourcePlane]

end Cusp

end

/-! ## The local exceptional equations -/

section

open FlagNormals Confluence

/-- Incidence systems of excess one. A further sheet on an ordinary
configuration covers a branch on a sheet, a critical sheet, a triple
at a double extremum, and a quadruple point (F l.587–601). -/
inductive LocalKind
  | extra (i : Kind)
  | branchFold (b l : Bool)
  | horizontal (b : Bool)
  | doubleFold (b : Bool)
  | tripleFold (b : Bool)
  | cusp (b : Bool)
  | birth (b : Bool)
  | criticalBranch (b : Bool)
  deriving Fintype

namespace LocalKind

/-- The spatial jet system attached to a local event (F l.587–601). -/
def test : LocalKind → Test
  | .extra i => i.test.more
  | .branchFold b l => boundaryFold b l
  | .horizontal b => EventEquations.horizontal b
  | .doubleFold b => common b
  | .tripleFold b => EventEquations.tripleFold b
  | .cusp b => Cusp.test b
  | .birth b => EventEquations.birth b
  | .criticalBranch b => EventEquations.criticalBranch b

theorem count (e : LocalKind) : e.test.Count 1 := by
  cases e with
  | extra i => exact i.count.more
  | branchFold b l => exact count_boundaryFold b l
  | horizontal b => exact count_horizontal b
  | doubleFold b => exact count_common b
  | tripleFold b => exact count_tripleFold b
  | cusp b => exact Cusp.count b
  | birth b => exact count_birth b
  | criticalBranch b => exact count_criticalBranch b

theorem size_le (e : LocalKind) : e.test.size ≤ 4 := by
  cases e with
  | extra i =>
    change i.test.more.size ≤ 4
    rw [Test.size_more]
    exact Nat.add_le_add_right i.size_le 1
  | tripleFold _ => exact show 3 ≤ 4 by decide
  | doubleFold _ | cusp _ => exact show 2 ≤ 4 by decide
  | _ => exact show 1 ≤ 4 by decide

end LocalKind

namespace Setup

variable (G : Setup B)

/-- Existence of local exceptional equations on the specified support (F l.587–601). -/
def Local (s : ℝ) (S₀ : Set M) := ∃ i : LocalKind, G.Marked i.test s S₀

/-- The equations for an ordinary event at the specified support (F l.587–601). -/
def OrdinarySite (s : ℝ) (S₀ : Set M) := ∃ i : Kind, G.Marked i.test s S₀

theorem extra {S₀ : Set M} (h : G.OrdinarySite s S₀) (hp : G.active s p)
    (hn : p ∉ S₀) (he : ∀ q ∈ S₀, B.projection s p = B.projection s q) :
    G.Local s (insert p S₀) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨.extra i, G.mark_more hi hp hn he⟩

end Setup

end

end ExoticS4.Movie.EventEquations
