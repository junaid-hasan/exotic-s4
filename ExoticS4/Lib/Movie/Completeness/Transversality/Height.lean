module

public import TauCeti.Analysis.Calculus.Morse.Cerf
public import TauCeti.Analysis.Calculus.ContDiff.Prod
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import ExoticS4.Lib.Movie.EndpointMorseHeight
public import ExoticS4.Lib.Movie.Completeness.Transversality.Intersections
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-! # Height on the source and birth–death points (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BirthDeath

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}

/-! ## The two-jet equations of a degenerate height-critical point -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {d : ℕ}

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest

local notation "Site" => (Fin 1 → Jet)

/-- The spatial height gradient and its derivative along a proposed null vector (F l.587–601). -/
def rows (v : V) (z : Site) : Dual × Dual :=
  (ht.comp (z 0).2.1, ht.comp ((z 0).2.2 v))

theorem smooth_rows : ContDiff ℝ ∞ (uncurry rows) := by
  unfold uncurry rows
  fun_prop

theorem full_rows : FullRows {v | v ≠ 0} rows := by
  rintro v hv z hz ⟨a, b⟩
  let p : Q := (0, 0, 1)
  let D := a.smulRight p
  have h (L : Dual) : ht.comp (L.smulRight p) = L := by
    apply ContinuousLinearMap.ext
    intro w
    simp [p, ht]
  obtain ⟨H, hs, hH⟩ := lift_hessian hv (b.smulRight p)
  refine ⟨fun _ => (0, D, H), fun _ => hs, fun t => Prod.ext ?_ ?_⟩
  · change ht.comp ((z 0).2.1 + t • D) = t • a
    rw [comp_add, comp_smul, show ht.comp _ = (0 : Dual) from congrArg Prod.fst hz,
      show ht.comp D = a from h _, zero_add]
  · change ht.comp (((z 0).2.2 + t • H) v) = t • b
    rw [add_apply, smul_apply, hH, comp_add, comp_smul,
      show ht.comp ((z 0).2.2 v) = (0 : Dual) from congrArg Prod.snd hz, h, zero_add]

/-- The spatial differential at a given outer time (F l.587–601). -/
def gradient (f : ℝ → V → ℝ) (z : S) := fderiv ℝ (f z.1) z.2

theorem smooth_gradient {f : ℝ → V → ℝ} {z : S} (hf : ContDiffAt ℝ ∞ (uncurry f) z) :
    ContDiffAt ℝ ∞ (gradient f) z := hf.fderiv_slice (by simp)

theorem smooth_height (B : FlagFamily M) (j : M) {z : S} (h : z.2 ∈ (c j).target) :
    ContDiffAt ℝ ∞ (uncurry (B.heightInChart j)) z :=
  ((contDiffOn_family_chart B.smooth j).fst.snd.snd).contDiffAt
    ((isOpen_univ.prod (c j).open_target).mem_nhds ⟨trivial, h⟩)

theorem rows_eq (B : FlagFamily M) (j : M) {z : S} (h : z.2 ∈ (c j).target) (v : V) :
    rows v (fun _ => atChart B.projection j z.1 z.2) =
      prolong (gradient (B.heightInChart j)) (inr ℝ ℝ V) (z, v) := by
  refine Prod.ext (grad B j z.1 h).symm ?_
  have d := fderiv_slice_right ((smooth_gradient (smooth_height B j h)).differentiableAt
    (by simp))
  refine ContinuousLinearMap.ext fun w => ?_
  exact (hess ht B j z.1 h v w).symm.trans
    (DFunLike.congr_fun (DFunLike.congr_fun d v) w)

end

/-! ## The scalar fold equations in a finite atlas -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection CerfTest

/-- The gradient vanishes transversely and time on its zero set has at most a fold (F l.587–601).
-/
def Tested (f : ℝ → V → ℝ) (z : S) : Prop :=
  Surjective (fderiv ℝ (gradient f) z) ∧ Fold (gradient f) (fst ℝ ℝ V) z

local notation "Domain" => ((ℝ × (Fin 1 → V)) × V)

theorem tested_atlas {B : FlagFamily M} {s : ℝ} {p j : M} (hm : p ∈ (c j).source)
    (hc : B.IsHeightCritical s p)
    (hr : ∀ v : V, v ≠ 0 →
      let row (q : Domain) := rows q.2 (fun _ =>
        atChart B.projection j q.1.1 (q.1.2 0))
      let x : Domain := ((s, fun _ => c j p), v)
      row x = 0 → Surjective (fderiv ℝ row x)) :
    Tested (B.heightInChart j) (s, c j p) := by
  let g := gradient (B.heightInChart j)
  let x := (s, c j p)
  have mem := (c j).map_source hm
  have hg : ContDiffAt ℝ ∞ g x := smooth_gradient (smooth_height B j mem)
  have h₀ : g x = 0 := (grad B j s mem).trans (critical hm hc)
  have h (v : V) (hv : inr ℝ ℝ V v ≠ 0) (hz : fderiv ℝ g x (inr ℝ ℝ V v) = 0) :
      Surjective (fderiv ℝ (prolong g (inr ℝ ℝ V)) (x, v)) := by
    let π₀ (q : Domain) := ((q.1.1, q.1.2 0), q.2)
    let a : Domain := ((s, fun _ => c j p), v)
    let row (q : Domain) := rows q.2 (fun _ => atChart B.projection j q.1.1 (q.1.2 0))
    have hs : ContDiff ℝ ∞ π₀ := by unfold π₀; fun_prop
    have he : row =ᶠ[𝓝 a] prolong g (inr ℝ ℝ V) ∘ π₀ := by
      filter_upwards [(hs.continuous.fst.snd.continuousAt (x := a)).eventually_mem
        ((c j).open_target.mem_nhds mem)] with q hq
      exact rows_eq B j (z := (q.1.1, q.1.2 0)) hq q.2
    have ht : row a = 0 := (he.eq_of_nhds).trans (Prod.ext h₀ hz)
    apply descend (g := π₀) (x := a) (hs.differentiable (by simp) _)
      ((smooth_prolong hg (inr ℝ ℝ V) v).differentiableAt (by simp))
    rw [← he.fderiv_eq]
    exact hr v (fun h => hv (h.symm ▸ map_zero _)) ht
  exact ⟨rank_of_prolong (L := inr ℝ ℝ V) hg (fun _ _ he => congrArg Prod.snd he)
    (by simp [dual_finrank_eq]) h,
    fold_of_prolong (L := inr ℝ ℝ V) hg (fun w hw => ⟨w.2, Prod.ext (Eq.symm hw) rfl⟩)
      (by simp [Module.finrank_prod, dual_finrank_eq]) h⟩

theorem ae_tested_atlas (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e cut a fun B s p =>
      B.IsHeightCritical s p →
      ∃ j, p ∈ (c j).source ∧ Tested (B.heightInChart j) (s, c j p) := by
  filter_upwards [ae_rank_atlas F e hb (k := 0) hd _ _ smooth_rows full_rows.lift] with a h
  intro hu B s p hp act hc
  obtain ⟨j, hm, hr⟩ := h hu s (fun _ => p) (fun _ _ _ => by omega)
    (fun _ => hp) (fun _ => act)
  have hj : j = fun _ => j 0 := funext fun i => congrArg j (by omega)
  rw [hj] at hr
  exact ⟨j 0, hm 0, tested_atlas (hm 0) hc hr⟩

end

/-! ## The scalar fold test in the chart at the physical source -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "Dual" => (V →L[ℝ] ℝ)
local notation "c" => chartAt V (M := M)

open CriticalProjection

theorem tested_change {B : FlagFamily M} {s : ℝ} {p j : M}
    (hj : p ∈ (c j).source) (hc : B.IsHeightCritical s p)
    (h : Tested (B.heightInChart j) (s, c j p)) :
    Tested (B.heightInChart p) (s, c p p) := by
  let x := (s, c j p)
  let y := (s, c p p)
  let φ := c p ∘ (c j).symm
  let g (z : S) := (z.1, φ z.2)
  let r (z : S) := (z.1, c j ((c p).symm z.2))
  let R (z : S) (L : Dual) := L.comp (fderiv ℝ φ z.2)
  let f := gradient (B.heightInChart p)
  have hp := mem_chart_source V p
  have mem := (c j).map_source hj
  have mem' := (c p).map_source hp
  have ex : g x = y := Prod.ext rfl (congrArg (c p) ((c j).left_inv hj))
  have er : r y = x := Prod.ext rfl (congrArg (c j) ((c p).left_inv hp))
  have sm : ContDiffAt ℝ ∞ φ (c j p) := EndpointWhitney.smooth_reading_transition hj hp
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_fst.prodMk (sm.comp (f := Prod.snd) x contDiffAt_snd)
  have hr : ContDiffAt ℝ ∞ r y := contDiffAt_fst.prodMk
    ((EndpointWhitney.smooth_reading_transition hp hj).comp (f := Prod.snd) y contDiffAt_snd)
  have hf : ContDiffAt ℝ ∞ f y := smooth_gradient (smooth_height B p mem')
  have zero : f y = 0 := (grad B p s mem').trans (critical hp hc)
  have smooth : ContDiffAt ℝ ∞ (uncurry R) (x, 0) := contDiffAt_snd.clm_comp
    ((sm.fderiv_right (m := ∞) (by simp)).comp (f := fun z : S × Dual => z.1.2)
      (x, 0) contDiffAt_fst.snd)
  have he : g ∘ r =ᶠ[𝓝 y] id := by
    have hs : Tendsto Prod.snd (𝓝 y) (𝓝 (c p p)) := continuousAt_snd.tendsto
    have ht : Tendsto ((c p).symm ∘ Prod.snd) (𝓝 y) (𝓝 p) := by
      simpa only [(c p).left_inv hp] using ((c p).symm.continuousAt mem').tendsto.comp hs
    filter_upwards [ht.eventually ((c j).eventually_left_inverse hj),
      hs.eventually ((c p).eventually_right_inverse mem')] with z hz hz'
    exact Prod.ext rfl ((congrArg (c p) hz).trans hz')
  have eq : gradient (B.heightInChart j) =ᶠ[𝓝 x] fun z => R z (f (g z)) := by
    have hs : Tendsto Prod.snd (𝓝 x) (𝓝 (c j p)) := continuousAt_snd.tendsto
    have hp' : (c j).symm (c j p) ∈ (c p).source := by rw [(c j).left_inv hj]; exact hp
    filter_upwards [hs.eventually ((c j).open_target.mem_nhds mem),
      (((c j).symm.continuousAt mem).tendsto.comp hs).eventually
        ((c p).open_source.mem_nhds hp')] with z hz hz'
    unfold f R g gradient
    rw [grad B j _ hz]
    exact (congrArg (ht.comp ·) (slope_change B z.1 hz hz')).trans
      (congrArg (fun l : Dual => l.comp (fderiv ℝ φ z.2))
        (grad B p z.1 ((c p).map_source hz')).symm)
  refine ⟨?_, h.2.change hg hr er he (fun _ => rfl) hf zero smooth (fun _ => zero_comp _) eq⟩
  have rank := rank_of_change (hg.differentiableAt (by simp))
    (f := f) (ex.symm ▸ hf.differentiableAt (by simp)) (ex.symm ▸ zero)
    (smooth.differentiableAt (by simp)) (fun _ => zero_comp _) eq h.1
  rwa [ex] at rank

end

/-! ## Cubic and unfolding derivatives of physical height -/

section

open CriticalProjection

variable {f : ℝ → V → ℝ} {t : ℝ} {x v : V}

/-- Any kernel direction at a transverse level gives a nonzero
unfolding. The fold test supplies its nonzero cubic coefficient. -/
theorem cubic (hf : ContDiffAt ℝ ∞ (uncurry f) (t, x)) (h : Tested f (t, x))
    (hv : v ≠ 0) (hz : fderiv ℝ (fderiv ℝ (f t)) x v = 0) :
    iteratedFDeriv ℝ 3 (f t) x ![v, v, v] ≠ 0 ∧
      deriv (fun s => fderiv ℝ (f s) x v) t ≠ 0 := by
  have h₂ := hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hμ : deriv (fun s => fderiv ℝ (f s) x) t v ≠ 0 :=
    fun he => hv ((surjective_fderiv_fderiv_iff h₂).mp h.1 v hz he)
  constructor
  · intro hc
    have h₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v = 0 := by
      simpa [iteratedFDeriv_three_apply] using hc
    obtain ⟨⟨r, w⟩, hr⟩ := h.1 (-fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v)
    unfold gradient at hr
    rw [fderiv_fderiv_apply h₂] at hr
    have hm := DFunLike.congr_fun hr v
    rw [add_apply, smul_apply, smul_eq_mul, fderiv_fderiv_apply_comm_of_uncurry h₂ w v,
      hz, zero_apply, add_zero, neg_apply, h₃, neg_zero] at hm
    have h₀ : r = 0 := (mul_eq_zero.mp hm).resolve_right hμ
    subst r
    simp only [zero_smul, zero_add] at hr
    apply h.2.slice (smooth_gradient hf) hv hz w
    change fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v + fderiv ℝ (fderiv ℝ (f t)) x w = 0
    exact (congrArg (_ + ·) hr).trans (add_neg_cancel _)
  · have hg : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (f s) x) t :=
      (smooth_gradient hf).comp t (f := fun s => (s, x)) (contDiffAt_id.prodMk contDiffAt_const)
    have he := (hg.differentiableAt (by simp)).hasDerivAt.clm_apply (hasDerivAt_const t v)
    rw [he.deriv]
    simpa using hμ

theorem nonzero_diagonal (hf : ContDiffAt ℝ ∞ (uncurry f) (t, x)) (h : Tested f (t, x)) :
    ∃ w, flagHessian (f t) x w ≠ 0 := by
  have h₂ := hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  let H := fderiv ℝ (fderiv ℝ (f t)) x
  by_contra! hz
  have null (u : V) : H u u = 0 := by
    simpa [H, flagHessian, iteratedFDeriv_two_apply] using hz u
  have he : H = 0 := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have h := null (u+v)
    have hs : H v u = H u v := fderiv_fderiv_apply_comm_of_uncurry h₂ v u
    simp only [map_add, add_apply, hs, null] at h
    change H u v = 0
    linarith
  have hker : H.toLinearMap.ker = ⊤ := by simp [he]
  have hd : Module.finrank ℝ H.toLinearMap.ker ≤ 1 :=
    finrank_ker_fderiv_fderiv_le_one h₂ h.1
  rw [hker, finrank_top] at hd
  simp [FlagSourcePlane, Module.finrank_prod] at hd

end

/-! ## Classifying critical source height for the ambient perturbation -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets

local notation "c" => chartAt V (M := M)

open CriticalProjection

/-- A nondegenerate critical point of movie height (F l.587–601). -/
def MorseHeight (B : FlagFamily M) (s : ℝ) (p : M) :=
  IsNondegenerateCriticalPoint (B.heightInChart p s) (c p p)

theorem classify {B : FlagFamily M} {s : ℝ} {p : M}
    (hc : B.IsHeightCritical s p) (h : Tested (B.heightInChart p) (s, c p p)) :
    MorseHeight B s p ∨ B.IsHeightBirthDeath s p := by
  have hf := smooth_height B p (z := (s, c p p)) (mem_chart_target _ _)
  have h₀ : fderiv ℝ (B.heightInChart p s) (c p p) = 0 :=
    (grad B p s (mem_chart_target _ _)).trans (critical (mem_chart_source _ _) hc)
  let H := fderiv ℝ (fderiv ℝ (B.heightInChart p s)) (c p p)
  by_cases hi : Injective H
  · exact Or.inl ⟨(hf.comp _ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp), h₀,
      (isInvertible_iff_injective_of_finrank_eq (by simp [dual_finrank_eq])).mpr hi⟩
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v, hv, hne⟩ := hi
  obtain ⟨h₁, h₂⟩ := cubic hf h hne hv
  obtain ⟨w, hw⟩ := nonzero_diagonal hf h
  refine Or.inr ⟨hc, v, w, fun u => ?_, hw, h₁, h₂⟩
  rw [iteratedFDeriv_two_apply]
  exact DFunLike.congr_fun hv u

theorem ae_classify (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, Active F e cut a fun B s p =>
      B.IsHeightCritical s p → MorseHeight B s p ∨ B.IsHeightBirthDeath s p := by
  filter_upwards [ae_tested_atlas F e hb hd] with a h
  intro hu B s p hp act hc
  obtain ⟨j, hj, ht⟩ := h hu s p hp act hc
  exact classify hc (tested_change hj hc ht)

end

end ExoticS4.Movie.BirthDeath

namespace ExoticS4.Movie.FrozenSheets

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Ambient" => FlagAmbientSpace
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets

local notation "c" => chartAt V (M := M)

open CerfTest FlagFamily BirthDeath

variable {B C : FlagFamily M} {s t : ℝ} {p y : M}

/-! ## Agreement with an ordinary movie over a protected height -/

section

/-- Equality of spatial jets up to a smooth change of source coordinates.
The model may live at a different point of the source manifold. -/
structure Model (B : FlagFamily M) (s : ℝ) (p : M) (C : FlagFamily M) (t : ℝ) (y : M) where
  /-- The change of coordinates matching the two projected sheet germs (F l.587–601). -/
  change : V → V
  smooth : ContDiffAt ℝ ∞ change (c y y)
  center : change (c y y) = c p p
  jets : ∀ n : ℕ, SameJetAt ℝ n (c y y) (B.sheetAt s p ∘ change) (C.sheetAt t y)

/-- A single ordinary movie models all points of the specified height.
In particular this also applies to disjoint configurations. -/
def Ordinary (B : FlagFamily M) (s h : ℝ) : Prop :=
  ∃ m : SmoothDiagramMovie M, ∀ p ∈ B.core, B.height s p = h →
    ∃ y ∈ m.surface.band, Nonempty (Model B s p m.surface.stationary 0 y)

namespace Model

variable (a : Model B s p C t y)

include a

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem value : B.embed s p = C.embed t y := by
  have h := (a.jets 0).apply_eq
  rw [Function.comp_apply, a.center, sheetAt_center, sheetAt_center] at h
  exact h

theorem tangent :
    (B.tangentMap s p).comp (fderiv ℝ a.change (c y y)) = C.tangentMap t y := by
  have h := (a.jets 1).fderiv_eq le_rfl
  have sm : ContDiffAt ℝ ∞ (B.sheetAt s p) (a.change (c y y)) := by
    rw [a.center]
    exact smooth_sheetAt _ _ _
  rw [fderiv_comp _ (sm.differentiableAt (by simp)) (a.smooth.differentiableAt (by simp)),
    a.center] at h
  exact h

theorem invertible : (fderiv ℝ a.change (c y y)).IsInvertible := by
  apply (isInvertible_iff_injective_of_finrank_eq rfl).mpr
  have hi : Injective (C.tangentMap t y) := by
    unfold FlagFamily.tangentMap sheetAt
    rw [fderiv_comp_chartAt_symm]
    exact C.immersion _ _
  rw [← a.tangent] at hi
  exact fun _ _ h => hi (congrArg (B.tangentMap s p) h)

theorem height_jets (n : ℕ) :
    SameJetAt ℝ n (c y y) (B.heightInChart p s ∘ a.change) (C.heightInChart y t) := by
  have sm : ContDiffAt ℝ ∞ (B.sheetAt s p) (a.change (c y y)) := by
    rw [a.center]
    exact smooth_sheetAt _ _ _
  have hf := (sm.comp _ a.smooth).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hg := (C.smooth_sheetAt t y).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  exact (((a.jets n).fst hf hg).snd hf.fst hg.fst).snd hf.fst.snd hg.fst.snd

theorem morse (h : MorseHeight C t y) : MorseHeight B s p := by
  let f := B.heightInChart p s
  have hf : ContDiffAt ℝ 2 f (a.change (c y y)) := by
    rw [a.center]
    exact (B.smooth_sheetAt s p).fst.snd.snd.of_le (by simp)
  have hc := a.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hh := a.height_jets 2
  have hn : IsNondegenerateCriticalPoint (f ∘ a.change) (c y y) :=
    ⟨hf.comp _ hc, (hh.fderiv_eq (by decide)).trans h.fderiv_eq_zero,
      (hh.fderiv.fderiv_eq le_rfl).symm ▸ h.isInvertible⟩
  unfold MorseHeight
  exact a.center ▸ (isNondegenerateCriticalPoint_comp_iff hf hc a.invertible).mp hn

end Model

end

/-! ## Flat displacements preserve the ordinary sheet jets -/

section

theorem displace_jets {u : ℝ × Ambient → Ambient} (hu : RelativeDisplacement u)
    {n : ℕ} (h : SameJetAt ℝ n (s, B.embed s p) u (fun _ => 0)) :
    SameJetAt ℝ n (c p p) ((B.displace u hu.smooth hu.spatial).sheetAt s p) (B.sheetAt s p) := by
  let a (z : V × Ambient) := B.sheetAt s p z.1 + z.2
  let k (v : V) := (s, B.sheetAt s p v)
  have hk : SameJetAt ℝ n (k (c p p)) u (fun _ => 0) := by
    simpa only [k, sheetAt_center] using h
  have hs := (B.smooth_sheetAt s p).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  have ha : ContDiffAt ℝ n a (c p p, u (k (c p p))) :=
    (hs.comp (f := Prod.fst) (c p p, u (k (c p p))) contDiffAt_fst).add contDiffAt_snd
  have sm : ContDiffAt ℝ n k (c p p) := contDiffAt_const.prodMk hs
  exact (hk.coordChange (hu.smooth.contDiffAt.of_le (by simp)) contDiffAt_const sm ha).congr
    EventuallyEq.rfl (Eventually.of_forall fun z => add_zero _)

theorem Model.displace {u : ℝ × Ambient → Ambient} (hu : RelativeDisplacement u)
    (h : ∀ n : ℕ, SameJetAt ℝ n (s, B.embed s p) u (fun _ => 0)) (a : Model B s p C t y) :
    Nonempty (Model (B.displace u hu.smooth hu.spatial) s p C t y) := by
  refine ⟨a.change, a.smooth, a.center, fun n => ?_⟩
  have he : SameJetAt ℝ n (a.change (c y y))
      ((B.displace u hu.smooth hu.spatial).sheetAt s p) (B.sheetAt s p) := by
    rw [a.center]
    exact displace_jets hu (h n)
  have sm := a.smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  apply SameJetAt.trans _ (a.jets n)
  apply (SameJetAt.refl _ _).comp he sm sm <;> rw [a.center]
  · exact (smooth_sheetAt _ _ _).of_le (by simp)
  · exact (smooth_sheetAt _ _ _).of_le (by simp)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem model_of_germ (he : B.embed s =ᶠ[𝓝 p] C.embed t) : Nonempty (Model B s p C t p) := by
  have ht : Tendsto (c p).symm (𝓝 (c p p)) (𝓝 p) := by
    simpa only [(c p).left_inv (mem_chart_source V p)] using
      ((c p).symm.continuousAt (mem_chart_target V p)).tendsto
  exact ⟨id, contDiffAt_id, rfl, fun _ => (he.comp_tendsto ht).sameJetAt⟩

theorem model_of_carrier (m : SmoothDiagramMovie M) (hp : p ∈ B.core)
    (h : B.embed s '' B.core = m.surface.carrier) (hi : B.height s p ∈ Ioo (0 : ℝ) 1) :
    ∃ y ∈ m.surface.band, Nonempty (Model B s p m.surface.stationary 0 y) := by
  have mem : B.embed s p ∈ m.surface.carrier := h ▸ mem_image_of_mem _ hp
  obtain ⟨y, hy, he⟩ := mem
  let C := m.surface.stationary
  have hi' : (C.sheetAt 0 y (c y y)).1.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [sheetAt_center, show C.embed 0 y = _ from he]
    exact hi
  have hr : ∀ᶠ z in 𝓝 (c y y), C.sheetAt 0 y z ∈ range (B.embed s) := by
    filter_upwards [(C.smooth_sheetAt 0 y).continuousAt.fst.snd.snd.eventually
      (isOpen_Ioo.eventually_mem hi')] with z hz
    have hm : C.sheetAt 0 y z ∈ m.surface.carrier :=
      ⟨(c y).symm z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
    rw [← h] at hm
    exact image_subset_range _ _ hm
  obtain ⟨f, hf, h₀, hj⟩ := exists_sheetChange (B := C) (t := 0) he.symm hr
  exact ⟨y, hy, ⟨f, hf, h₀, fun _ => hj.sameJetAt⟩⟩

end

/-! ## Morse critical heights on the protected region -/

section

theorem signature_morse {f : V → ℝ} {x : V} (hs : ContDiffAt ℝ 2 f x)
    (hc : fderiv ℝ f x = 0) (h : FlagDefinite f x ∨ FlagIndefinite f x) :
    IsNondegenerateCriticalPoint f x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have he (v) : flagHessian f x v = H v v := by
    simp [flagHessian, H, iteratedFDeriv_two_apply]
  refine ⟨hs, hc, isInvertible_iff_separatingLeft.mpr ?_⟩
  intro v hv
  by_contra hne
  have h₀ : flagHessian f x v = 0 := (he v).trans (hv v)
  rcases h with (hp | hn) | ⟨⟨a, ha⟩, b, hb⟩
  · exact (hp v hne).ne h₀.symm
  · exact (hn v hne).ne h₀
  rw [he] at ha hb
  have hH : H a ≠ 0 := fun h => ha.ne (DFunLike.congr_fun h a)
  have hsym (w z) : H w z = H z w := hs.isSymmSndFDerivAt (by simp) w z
  have line := kernel_line (surjective_iff_ne_zero.mpr hH)
    (by simp [FlagSourcePlane, Module.finrank_prod]) hne ((hsym a v).trans (hv a))
  let r := H a b / H a a
  have hm : b - r • a ∈ (H a).ker := by
    change H a (b - r • a) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha.ne, sub_self]
  rw [line] at hm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  have e : b = t • v + r • a := (eq_sub_iff_add_eq.mp ht).symm
  have hd : H b b = r ^ 2 * H a a := by
    rw [e, map_add H, map_smul H, map_smul H, show H v = 0 from ContinuousLinearMap.ext hv,
      smul_zero, zero_add, smul_apply, map_add, map_smul, map_smul, hsym a v,
      show H v a = 0 from hv a, smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
    ring
  exact hb.not_ge (hd.le.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha.le))

theorem ordinary_morse (m : SmoothDiagramMovie M) (hy : y ∈ m.surface.band)
    (hc : m.surface.stationary.IsHeightCritical 0 y) : MorseHeight m.surface.stationary 0 y := by
  let C := m.surface.stationary
  rcases m.generic.single y hy (.inr hc) with ⟨_, _, hs⟩ | ⟨_, hne, _⟩
  · exact signature_morse ((C.smooth_sheetAt 0 y).fst.snd.snd.of_le (by simp))
      ((grad C y 0 (mem_chart_target _ _)).trans (critical (mem_chart_source _ _) hc)) hs
  · exact (hne hc).elim

theorem Ordinary.morse (h : Ordinary B s (B.height s p)) (hp : p ∈ B.core)
    (hc : B.IsHeightCritical s p) : MorseHeight B s p := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨y, hy, ⟨a⟩⟩ := hm p hp rfl
  apply a.morse
  apply ordinary_morse m hy
  have ht (v : V) : ∃ u, B.tangentMap s p u = m.surface.stationary.tangentMap 0 y v :=
    ⟨_, DFunLike.congr_fun a.tangent v⟩
  exact (tangent_transfer ht).1 hc

end

end ExoticS4.Movie.FrozenSheets

namespace ExoticS4.Movie.BirthDeath

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagNormals

/-! ## Ordinary critical heights away from exceptional configurations -/

section

variable {B : FlagFamily M} {s : ℝ} {p : M}

/-- The configuration supported on a single source (F l.587–601). -/
def onePoint (s : ℝ) (hp : p ∈ B.core) : FlagConfiguration B where
  parameter := s
  height := B.height s p
  sources := {p}
  support_nonempty := ⟨p, Finset.mem_singleton_self _⟩
  in_core := by simpa using hp
  height_eq := by simp

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem onePoint_sources (s : ℝ) (hp : p ∈ B.core) :
    ((onePoint s hp).sources : Set M) = {p} := Finset.coe_singleton _

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_birth (hs : s ∈ Ioo (0 : ℝ) 1) (hp : p ∈ B.core)
    (hi : B.IsHeightBirthDeath s p → ¬B.IsBranch s p) (ho : B.IsNonexceptional s) :
    ¬B.IsHeightBirthDeath s p := fun h =>
  no_exception (a := onePoint s hp) hs ho .heightBirthDeath ⟨p, onePoint_sources _ _, h, hi h⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_critical_branch (hs : s ∈ Ioo (0 : ℝ) 1) (hp : p ∈ B.core)
    (hc : B.IsHeightCritical s p) (hm : MorseHeight B s p)
    (hr : B.IsBranch s p → B.MorseBranchRegular s p) (ho : B.IsNonexceptional s) :
    ¬B.IsBranch s p := by
  intro hb
  rcases EndpointMorseHeight.signature hm with h | h
  · exact no_exception (a := onePoint s hp) hs ho .branchAtHeightExtremum
      ⟨p, hc, h, onePoint_sources _ _, hb, hr hb⟩
  · exact no_exception (a := onePoint s hp) hs ho .branchAtHeightSaddle
      ⟨p, hc, h, onePoint_sources _ _, hb, hr hb⟩

theorem MorseHeight.isolated (h : MorseHeight B s p) :
    ∀ᶠ q in 𝓝 p, B.IsHeightCritical s q → q = p := by
  have hm : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, V) (B.height s) p := by
    rw [isManifoldNondegenerateCriticalPoint_iff, extChartAt_model_symm_eq_chartAt_symm,
      extChartAt_model_apply_eq_chartAt_apply]
    exact h
  filter_upwards [eventually_nhdsWithin_iff.mp hm.eventually_notMem_criticalPoints]
    with q hq hc
  exact by_contra fun he => hq he (mem_criticalPoints_iff_mfderiv_eq_zero.mpr hc)

end

/-! ## Excluding Morse–sheet passages on an ordinary slice -/

section

variable {B : FlagFamily M} {p : B.multiple 2}

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem pair_sources (hc : ∀ i, p.val.2 i ∈ B.core) :
    ((configuration p hc).sources : Set M) = {p.val.2 0, p.val.2 1} := by
  rw [(configuration_lists p hc).1]
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · exact ⟨1, h.symm⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem pair_ne (p : B.multiple 2) : p.val.2 0 ≠ p.val.2 1 :=
  p.property.1.ne (by decide)

theorem pair_vec {N : Type*} (x : Fin 2 → N) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem no_critical_sheet (hs : p.val.1 ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ i, p.val.2 i ∈ B.core) (hz : B.IsHeightCritical p.val.1 (p.val.2 0))
    (hm : MorseHeight B p.val.1 (p.val.2 0)) (hr : B.MorseSheetRegular p.val.1 p.val.2)
    (hi : ∀ i, ¬B.IsBranch p.val.1 (p.val.2 i)) (he : ¬B.IsHeightCritical p.val.1 (p.val.2 1))
    (ho : B.IsNonexceptional p.val.1) : False := by
  have h : B.MorseSheetRegular p.val.1 ![p.val.2 0, p.val.2 1] := by rwa [pair_vec]
  rcases EndpointMorseHeight.signature hm with h₀ | h₀
  · exact no_exception (a := configuration p hc) hs ho .sheetAtHeightExtremum
      ⟨p.val.2 0, hz, h₀, p.val.2 1, pair_sources hc, pair_ne p,
        p.property.2 0 1, hi 0, hi 1, he, h⟩
  · exact no_exception (a := configuration p hc) hs ho .sheetAtHeightSaddle
      ⟨p.val.2 0, hz, h₀, p.val.2 1, pair_sources hc, pair_ne p,
        p.property.2 0 1, hi 0, hi 1, he, h⟩

end

end ExoticS4.Movie.BirthDeath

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

/-! ## One ordinary model at every protected level -/

section

open FrozenSheets

/-- Moving levels depend only on the two flag coordinates. -/
def Window.Moving (s t : ℝ) : Prop :=
  s ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ t ∈ Ioo w.δ (1 - w.δ)

theorem Window.moving_iff {u : ℝ × V → V} (hu : RelativeDisplacement u) (hf : w.FlatOff u)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : M} (hp : p ∈ (ofIsotopy Φ h).family.core) :
    w.Moving s (((ofIsotopy Φ h).perturb hu).family.height s p) ↔
      (s, (ofIsotopy Φ h).family.embed s p) ∈ w.region :=
  (w.active_iff hu hf (s := ⟨s, hs⟩) hp).symm

theorem Window.fixed_model {s : I} {t : ℝ} (ht : ¬w.Moving s t) :
    Ordinary (ofIsotopy Φ h).family s t := by
  by_cases hi : t ∈ Ioo w.δ (1 - w.δ)
  · have h₀ : s.val ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h => ht ⟨h, hi⟩
    by_cases he : s.val ≤ 1 / 4
    · exact ⟨m, fun p hp _ => ⟨p, hp, model_of_germ
        (EventuallyEq.of_eq (continuedFamily_left he))⟩⟩
    have he' : 3 / 4 ≤ s.val := le_of_not_gt fun hl => h₀ ⟨lt_of_not_ge he, hl⟩
    have eq : (ofIsotopy Φ h).family.embed s '' (ofIsotopy Φ h).family.core =
        n.surface.carrier := by
      change (continuedFamily Φ m).embed s '' m.surface.band = _
      rw [continuedFamily_right he', h.2.2, SmoothMovieSurface.carrier, image_image]
      rfl
    refine ⟨n, fun p hp ht => model_of_carrier n hp eq ?_⟩
    rw [ht]
    exact ⟨w.pos.trans hi.1, hi.2.trans (sub_lt_self _ w.pos)⟩
  · refine ⟨m, fun p hp ht => ⟨p, hp, model_of_germ (w.fixed_germ ?_)⟩⟩
    rwa [ht]

/-- A height outside the moving window is modeled, to every spatial
order, by a single endpoint movie. This includes the boundary of the
support where equality on an open neighborhood need not hold. -/
theorem Window.ordinary {u : ℝ × V → V} (hu : RelativeDisplacement u) (hf : w.FlatOff u)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : ¬w.Moving s t) :
    Ordinary ((ofIsotopy Φ h).perturb hu).family s t := by
  obtain ⟨l, hl⟩ := w.fixed_model (s := ⟨s, hs⟩) ht
  refine ⟨l, fun p hp he => ?_⟩
  have ho : (s, (ofIsotopy Φ h).family.embed s p) ∉ w.region :=
    fun h => ht (he ▸ (w.moving_iff hu hf hs hp).mpr h)
  have eq := w.unchanged hu hf (s := ⟨s, hs⟩) ho
  obtain ⟨y, hy, ⟨a⟩⟩ := hl p hp ((congrArg (fun v : V => v.1.2.2) eq).symm.trans he)
  exact ⟨y, hy, a.displace hu (hf _ ho)⟩

end

/-! ## Critical heights and their mixed coincidences off the exceptional set -/

section

open FlagFamily BirthDeath

/-- All height critical points on an ordinary slice are isolated Morse
points, off the projection branch and double loci. -/
structure CriticalSlice (B : FlagFamily M) (s : ℝ) : Prop where
  morse : ∀ p ∈ B.core, B.IsHeightCritical s p → MorseHeight B s p ∧ ¬B.IsBranch s p
  double : ∀ q : B.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ B.core) →
    ∀ i, ¬B.IsHeightCritical s (q.val.2 i)

theorem CriticalSlice.ordinary {B : FlagFamily M} {s : ℝ} (h : CriticalSlice B s)
    {p : M} (hp : p ∈ B.core) (hc : B.IsHeightCritical s p) :
    FlagConfiguration.regularSingle (A := B) s p ∧
      ∀ᶠ q in 𝓝 p, B.IsHeightCritical s q → q = p := by
  obtain ⟨hm, hi⟩ := h.morse p hp hc
  exact ⟨Or.inl ⟨hc, hi, EndpointMorseHeight.signature hm⟩, hm.isolated⟩

theorem Window.ae_ordinaryCritical {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s →
          ∀ p ∈ B.core, B.IsHeightCritical s p → MorseHeight B s p ∧ ¬B.IsBranch s p := by
  let F := (ofIsotopy Φ h).family
  filter_upwards [ae_classify F e hb hd, w.ae_morseBranchRegular hd e hb hs] with a ha hr
  intro hu hf B s ht ho p hp hc
  let q : B.multiple 1 := ⟨(s, fun _ => p), fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl⟩
  by_cases hm : w.Moving s (B.height s p)
  · have hot := (w.moving_iff hu hf ht hp).mp hm
    have hin := w.time_interior hot
    have h₂ := hr hu hf s ht p hp hc
    have hx := ha hu s p hp (show _ ∈ support (b ∘ e) from hs.symm ▸ hot) hc
    have h₃ := hx.resolve_right (no_birth hin hp (fun h hb => (h₂ hb).2.1 h) ho)
    exact ⟨h₃, no_critical_branch hin hp hc h₃ (fun hb => (h₂ hb).1) ho⟩
  · have frozen := (w.active_or_ordinaryTangents hu hf (k := 0) q ht (fun _ => hp)).resolve_left
      fun ha => hm ((w.moving_iff hu hf ht hp).mpr (ha 0))
    exact ⟨(w.ordinary hu hf ht hm).morse hp hc, frozen.no_critical_branch 0 hc⟩

theorem Window.ae_criticalSlice {ι : Type*} [Fintype ι] {d : ℕ} (hd : 5 ≤ d)
    (e : (ℝ × V) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = w.region) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
        w.FlatOff (projectedPolynomialMotion e b a) →
        let B := ((ofIsotopy Φ h).perturb hu).family
        ∀ s ∈ Icc (0 : ℝ) 1, B.IsNonexceptional s → CriticalSlice B s := by
  filter_upwards [w.ae_ordinaryCritical (d := d) (by omega) e hb hs,
    w.ae_morseSheetRegular hd e hb hs] with a hm hr
  intro hu hf B s ht ho
  have morse := hm hu hf s ht ho
  refine ⟨morse, fun q he hc i hz => ?_⟩
  let ρ := Equiv.swap (0 : Fin 2) i
  let p : B.multiple 2 := ⟨(s, q.val.2 ∘ ρ), q.property.1.comp ρ.injective,
    fun j l => by rw [← he]; exact q.property.2 _ _⟩
  have core (j) : p.val.2 j ∈ B.core := hc (ρ j)
  have crit : B.IsHeightCritical s (p.val.2 0) := by
    change B.IsHeightCritical s (q.val.2 (ρ 0))
    rwa [show ρ 0 = i from Equiv.swap_apply_left _ _]
  have active := (w.active_or_ordinaryTangents hu hf p ht core).resolve_right
    fun h => (h.regular_pair 0).2 crit
  obtain ⟨reg, hi, hh⟩ := hr hu hf p ht core crit
  exact no_critical_sheet (w.time_interior (active 0)) core crit (morse _ (core 0) crit).1
    reg hi hh ho

end

end ExoticS4.Movie.SmoothDiagramMovie.Motion
