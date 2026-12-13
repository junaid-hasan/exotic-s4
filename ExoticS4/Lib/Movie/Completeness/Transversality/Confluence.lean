module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Normals
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.OneDimensional

/-! # Hessians on the double and triple strata (F l.587–601). -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "S" => (ℝ × V)
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open SpatialJets MixedFlagSites CriticalProjection

local notation "DMap" => (V →L[ℝ] Q)
local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U" => (J → V)
local notation "Y" => (Fin k → Q)

/-! ## First variation of the projected common value -/

section

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- The contribution of motion in outer time, with the source held fixed. -/
def drift (i : J) (w : W) : Q :=
  fderiv ℝ (position B (q.val.2 i)) (node δ i w) (1, 0)

theorem smooth_drift (i : J) : ContDiffAt ℝ ∞ (drift δ i) 0 :=
  (((smooth_projected_base δ i).fderiv_right (m := ∞) (by simp)).comp
    (f := node δ i) 0 (smooth_node δ i)).clm_apply contDiffAt_const

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem smooth_speed (v : W) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (sources δ) z v) 0 :=
  ((show ContDiffAt ℝ ∞ (sources δ) 0 from δ.smooth.snd).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem split_velocity (i : J) (v : W) :
    ∀ᶠ z in 𝓝 0, slope B (q.val.2 i) (node δ i z) (fderiv ℝ (sources δ) z v i) =
      fderiv ℝ (projected δ 0) z v - fderiv ℝ δ.time z v • drift δ i z := by
  have h₁ : ContDiffAt ℝ ∞ (sources δ) 0 := δ.smooth.snd
  have h₂ : ContDiffAt ℝ ∞ δ.time 0 := δ.smooth.fst
  have hh := (smooth_node δ i).continuousAt.tendsto.eventually
    (((smooth_projected_base δ i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))
  filter_upwards [hh, (h₁.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (h₂.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
    (projected_eq δ i 0).fderiv (𝕜 := ℝ)] with z hp hs ht he
  have hd := (ht.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hasFDerivAt_apply i _).comp _ (hs.differentiableAt (by simp)).hasFDerivAt)
  have dp := hp.differentiableAt (by simp)
  have e : (fderiv ℝ δ.time z v, fderiv ℝ (sources δ) z v i) =
      (0, fderiv ℝ (sources δ) z v i) + fderiv ℝ δ.time z v • ((1, 0) : S) := by
    simp
  rw [← he, eq_sub_iff_add_eq, Confluence.projected, (dp.hasFDerivAt.comp z hd).fderiv]
  change _ = fderiv ℝ (position B (q.val.2 i)) (node δ i z)
    (fderiv ℝ δ.time z v, fderiv ℝ (sources δ) z v i)
  rw [e, map_add, map_smul]
  exact congrArg (· + _) (DFunLike.congr_fun (fderiv_slice_right dp) _)

end

/-! ## Conormal formula for the time slope -/

section

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- The coefficient of the time differential in the conormal identity (F l.587–601). -/
def coefficient (N : X → J → Cov) (z : W × X) : ℝ :=
  -∑ i, N z.2 i (drift δ i z.1)

theorem smooth_coefficient {N : X → J → Cov} (hN : ContDiff ℝ ∞ N) (x : X) :
    ContDiffAt ℝ ∞ (coefficient δ N) (0, x) := by
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i _
  exact ((contDiff_pi.mp hN i).comp contDiff_snd).contDiffAt.clm_apply
    ((smooth_drift δ i).comp (f := Prod.fst) (0, x) contDiffAt_fst)

omit [NormedSpace ℝ X] in
/-- If the normals sum to zero, the common velocity cancels. This
identity is on a germ, so it can itself be differentiated. -/
theorem time_equation {N : X → J → Cov} (hs : ∀ x, ∑ i, N x i = 0) (x : X) (v : W) :
    (fun z : W × X => ∑ i, pairing B q.val.2 (Embedding.refl J) N (chartMap δ z.1, z.2) i
      (fderiv ℝ (sources δ) z.1 v i)) =ᶠ[𝓝 (0, x)]
      fun z => fderiv ℝ δ.time z.1 v * coefficient δ N z := by
  have h := eventually_all.mpr fun i => split_velocity δ i v
  have hf : ContinuousAt Prod.fst ((0 : W), x) := continuousAt_fst
  filter_upwards [hf.tendsto.eventually h] with z hz
  change (∑ i, N z.2 i (slope B (q.val.2 i) (node δ i z.1)
    (fderiv ℝ (sources δ) z.1 v i))) = _
  simp only [hz, map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, coefficient, mul_neg]
  rw [← _root_.sum_apply, hs, zero_apply, zero_sub]

end

/-! ## Morse outer time from regular conormal equations -/

section

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- The Lagrange multiplier equations force nondegeneracy of the
time Hessian in any chart on the actual multiple locus. -/
theorem morse_time [FiniteDimensional ℝ W] {N : X → J → Cov} (hN : ContDiff ℝ ∞ N)
    (hs : ∀ x, ∑ i, N x i = 0) (hr : B.IsRegularMultiple q)
    (dim : 3 * k + Module.finrank ℝ W = 1 + (k + 1) * 2)
    (h : Regular B q (Embedding.refl J) N) {x : X} (hn : ∀ i, N x i ≠ 0)
    (hz : ∀ i, (N x i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0)
    (ht : fderiv ℝ δ.time 0 = 0) : IsNondegenerateCriticalPoint δ.time 0 := by
  have sm : ContDiffAt ℝ ∞ δ.time 0 := δ.smooth.fst
  refine ⟨sm.of_le (by simp), ht, isInvertible_iff_separatingLeft.mpr ?_⟩
  intro v hv
  by_contra hne
  have h₀ : fderiv ℝ δ.time 0 v = 0 := DFunLike.congr_fun ht v
  obtain ⟨dg, g₀, sg⟩ := pairing_rank δ hN hr dim h hn hz
  have hZ := nonzero_pairing (v := fun z : W × X => fderiv ℝ (sources δ) z.1 v)
    dg g₀ sg (fun i =>
      ((contDiffAt_apply ℝ _ i _).comp _ ((smooth_speed δ v).comp (f := Prod.fst)
        (0, x) contDiffAt_fst)).differentiableAt (by simp)) (velocity_nonzero δ hne h₀)
  apply hZ
  rw [(time_equation δ hs x v).fderiv_eq]
  have hf : HasFDerivAt (𝕜 := ℝ) (fun z : W × X => fderiv ℝ δ.time z.1 v) 0 (0, x) := by
    have ds := (sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have d₁ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (0 : W) ds.hasFDerivAt
    have d₂ := d₁.comp (f := Prod.fst) ((0 : W), x) hasFDerivAt_fst
    convert d₂ using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro w
    exact ((sm.isSymmSndFDerivAt (by simp) w.1 v).trans (hv w.1)).symm
  have dc := (smooth_coefficient δ hN x).differentiableAt (by simp)
  exact (hf.mul dc.hasFDerivAt).fderiv.trans (by simp [h₀])

end

/-! ## Conormals from loss of fixed-time rank -/

section

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Writing a functional on the constraint rows as one covector per sheet. -/
def weights (L : (J → Q) →L[ℝ] R) (x : R →L[ℝ] ℝ) (i : J) : Cov :=
  (x.comp L).comp (single ℝ (fun _ => Q) i)

theorem smooth_weights (L : (J → Q) →L[ℝ] R) : ContDiff ℝ ∞ (weights L) :=
  contDiff_pi.mpr fun _ => (contDiff_id.clm_comp contDiff_const).clm_comp contDiff_const

theorem sum_weights (L : (J → Q) →L[ℝ] R) (x : R →L[ℝ] ℝ) (w : Q) :
    (∑ i, weights L x i) w = x (L fun _ => w) := by
  rw [_root_.sum_apply]
  change _ = (x.comp L) (fun _ => w)
  rw [← sum_comp_single]
  rfl

theorem weights_zero (x : Y →L[ℝ] ℝ) : ∑ i, weights (incidenceRows k) x i = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  rw [sum_weights, show incidenceRows k (fun _ => w) = 0 from
    funext fun _ => sub_self w, map_zero, zero_apply]

theorem rank_failure [FiniteDimensional ℝ R] (L : (J → Q) →L[ℝ] R) (hs : Surjective L)
    (T : U →L[ℝ] R) (D : J → DMap) (eq : ∀ v, T v = L (fun i => D i (v i)))
    (h : ¬Surjective T) :
    ∃ x : R →L[ℝ] ℝ, weights L x ≠ 0 ∧ ∀ i, (weights L x i).comp (D i) = 0 := by
  have hr : T.range ≠ ⊤ := fun h' => h (LinearMap.range_eq_top.mp h')
  obtain ⟨f, hf, hk⟩ := T.range.exists_le_ker_of_lt_top hr.lt_top
  let x := f.toContinuousLinearMap
  have hx (v) : x (T v) = 0 := hk (LinearMap.mem_range_self _ v)
  refine ⟨x, fun hz => hf ?_, fun i => ContinuousLinearMap.ext fun v => ?_⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := hs y
    change (x.comp L) w = 0
    rw [← sum_comp_single]
    change ∑ i, weights L x i (w i) = 0
    simp [hz]
  · have he := hx (Pi.single i v)
    rw [eq] at he
    have hw : (fun j => D j ((Pi.single i v : U) j)) = Pi.single i (D i v) := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [Pi.single_eq_of_ne hj]
    rw [hw] at he
    exact he

end

/-! ## Nonvanishing of the individual multipliers -/

section

variable {B : FlagFamily M} {s : ℝ}

theorem pair_zero {x : Fin 2 → M} (hr : B.IsRegularMultipleAtTime s x)
    {n : Fin 2 → Cov} (hs : ∑ i, n i = 0)
    (hz : ∀ i, (n i).comp (B.projectedTangent s (x i)) = 0) : n = 0 := by
  rw [Fin.sum_univ_two] at hs
  have e := eq_neg_of_add_eq_zero_left hs
  have h₀ (v) : n 1 (B.projectedTangent s (x 0) v) = 0 := by
    have h := hz 0
    rw [e, neg_comp, neg_eq_zero] at h
    exact DFunLike.congr_fun h v
  have h₁ : n 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, hv⟩ := hr (fun _ => y)
    have he := (B.fixedD_apply s x v 0).symm.trans (congrFun hv 0)
    rw [← he, map_sub, h₀, sub_zero]
    exact DFunLike.congr_fun (hz 1) _
  funext i
  fin_cases i
  · exact e.trans (by rw [h₁, neg_zero]; rfl)
  · exact h₁

theorem triple_weights_ne {x : Fin 3 → M}
    (hr : ∀ pick : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime s (x ∘ pick))
    {n : Fin 3 → Cov} (hne : n ≠ 0) (hs : ∑ i, n i = 0)
    (hz : ∀ i, (n i).comp (B.projectedTangent s (x i)) = 0) (i : Fin 3) : n i ≠ 0 := by
  intro h
  rw [Fin.sum_univ_succAbove _ i, h, zero_add] at hs
  have h₀ := pair_zero (n := n ∘ i.succAbove) (hr i.succAboveEmb) hs fun j => hz _
  apply hne
  funext j
  exact Fin.succAboveCases i h (fun l => congrFun h₀ l) j

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem double_weights_ne {n : Fin 2 → Cov} (hne : n ≠ 0)
    (hs : ∑ i, n i = 0) (i : Fin 2) : n i ≠ 0 := by
  intro h
  rw [Fin.sum_univ_succAbove _ i, h, zero_add, Fin.sum_univ_one] at hs
  apply hne
  funext j
  exact Fin.succAboveCases i h (fun l => by rw [Subsingleton.elim l 0]; exact hs) j

end

/-! ## Classifying confluences of double and triple strata -/

section

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- Regularity of the conormal equations for a critical point of time (F l.587–601). -/
def TimeRank (B : FlagFamily M) (q : B.multiple (k + 1)) : Prop :=
  Regular B q (Embedding.refl J) (weights (incidenceRows k))

theorem ae_timeRank (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 + 3 * k ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a k fun B q => TimeRank B q :=
  ae_regular F e hb hd (Embedding.refl J) _ (smooth_weights (incidenceRows k))

theorem time_morse_of_singular [FiniteDimensional ℝ W]
    (dim : 3 * k + Module.finrank ℝ W = 1 + (k + 1) * 2) (hr : B.IsRegularMultiple q)
    (h : TimeRank B q) (ht : fderiv ℝ δ.time 0 = 0)
    (hf : ¬B.IsRegularMultipleAtTime q.val.1 q.val.2)
    (hp : ∀ n : J → Cov, n ≠ 0 → ∑ i, n i = 0 →
      (∀ i, (n i).comp (B.projectedTangent q.val.1 (q.val.2 i)) = 0) → ∀ i, n i ≠ 0) :
    IsNondegenerateCriticalPoint δ.time 0 := by
  obtain ⟨x, hx, hz⟩ := rank_failure (incidenceRows k) incidenceRows_onto
    (B.fixedD q.val.1 q.val.2) (fun i => B.projectedTangent q.val.1 (q.val.2 i))
    (fun v => funext fun i => B.fixedD_apply _ _ v i) hf
  exact morse_time δ (smooth_weights _) weights_zero hr dim h
    (hp _ hx (weights_zero x) hz) hz ht

theorem double_time_morse {q : B.multiple 2} (D : FlagStratumChart (B.multiple 2) q V)
    (hr : B.IsRegularMultiple q) (h : TimeRank B q) (ht : fderiv ℝ D.time 0 = 0) :
    IsNondegenerateCriticalPoint D.time 0 :=
  time_morse_of_singular D (by simp [FlagSourcePlane, Module.finrank_prod]) hr h ht
    (singular_pair D ht) fun _ hn hs _ => double_weights_ne hn hs

theorem triple_time_morse {q : B.multiple 3} (T : FlagStratumChart (B.multiple 3) q ℝ)
    (hr : B.IsRegularMultiple q) (h : TimeRank B q) (ht : deriv T.time 0 = 0)
    (hp : ∀ f : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ f)) :
    iteratedDeriv 2 T.time 0 ≠ 0 := by
  have hd : fderiv ℝ T.time 0 = 0 := by rw [← toSpanSingleton_deriv, ht]; simp
  have hm := time_morse_of_singular T (by simp) hr h hd
    (fun h => triple_time_regular h T ht)
    fun _ => triple_weights_ne hp
  exact ((isNondegenerateCriticalPoint_real_iff hm.contDiffAt).mp hm).2

end

/-! ## Height directions at time confluences -/

section

open Confluence

variable {B : FlagFamily M} {q : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] (δ : FlagStratumChart (B.multiple (k + 1)) q W)

/-- A nonzero vector annihilated by both time and height produces
a common horizontal tangent to all the projected sheets. -/
theorem common_horizontal (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i))
    {v : W} (hv : v ≠ 0) (ht : fderiv ℝ δ.time 0 v = 0)
    (hh : fderiv ℝ (δ.height B 0) 0 v = 0) :
    ∃ w : Q, w ≠ 0 ∧ w.2.2 = 0 ∧ ∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 i)).range := by
  rw [height_velocity δ 0 ht] at hh
  refine ⟨_, ?_, hh, fun i => ⟨velocity δ v i, same_velocity δ i 0 ht⟩⟩
  intro hz
  apply velocity_nonzero δ hv ht
  exact funext fun i => projectedTangent_injective (hi i)
    ((same_velocity δ i 0 ht).trans (hz.trans (map_zero _).symm))

theorem double_height_ne {q : B.multiple 2} (D : FlagStratumChart (B.multiple 2) q V)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i) ∧ ¬B.IsHeightCritical q.val.1 (q.val.2 i))
    (ht : fderiv ℝ D.time 0 = 0) : fderiv ℝ (D.height B 0) 0 ≠ 0 := by
  let L : V →L[ℝ] V := (proj 0).comp (fderiv ℝ (sources D) 0)
  have h (v : V) : fderiv ℝ D.time 0 v = 0 := DFunLike.congr_fun ht v
  have inj : Injective L := (injective_iff_map_eq_zero _).mpr fun v hz =>
    by_contra fun hv => velocity_ne D (fun i => (hi i).1) hv (h v) 0 hz
  have sur := ((isInvertible_iff_injective_of_finrank_eq rfl).mpr inj).surjective
  intro he
  apply (hi 0).2
  apply (critical_iff _ _ _).mpr
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := sur w
  exact (height_velocity D 0 (h v)).symm.trans (DFunLike.congr_fun he v)

theorem triple_height_ne {q : B.multiple 3} (T : FlagStratumChart (B.multiple 3) q ℝ)
    (hi : ∀ i, ¬B.IsBranch q.val.1 (q.val.2 i))
    (hor : ∀ w : Q, w ≠ 0 → w.2.2 = 0 → ¬∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 i)).range)
    (ht : deriv T.time 0 = 0) : deriv (T.height B 0) 0 ≠ 0 := by
  intro hh
  obtain ⟨w, hw, hz, he⟩ := common_horizontal T hi one_ne_zero ht hh
  exact hor w hw hz he

end

end ExoticS4.Movie.FlagNormals

namespace ExoticS4.Movie.FlagNormals

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

/-! ## Height slope along a fixed-time double curve -/

section

local notation "V" => FlagSourcePlane
variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets FlagFamily Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} (D : FlagDoubleTimeChart B p)
local notation "vert" => ((0, 1) : V)

/-- The derivative along the fixed-time coordinate of a double chart (F l.587–601). -/
def fibre (H : V → ℝ) (z : V) := deriv (fun r => H (z.1, r)) z.2

theorem smooth_chart_height {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : B.multiple k} (δ : FlagStratumChart (B.multiple k) u W) (i : Fin k) :
    ContDiffAt ℝ ∞ (δ.height B i) 0 :=
  (ht.contDiff.contDiffAt.comp 0 ((smooth_projected_base δ i).comp 0
    (smooth_node δ i))).congr_of_eventuallyEq
    ((projection_germ δ i).fun_comp ht).symm

theorem fibre_eq {H : V → ℝ} (h : ContDiffAt ℝ ∞ H 0) :
    fibre H =ᶠ[𝓝 0] fun z => fderiv ℝ H z vert := by
  filter_upwards [(h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz
  exact DFunLike.congr_fun (fderiv_slice_right (hz.differentiableAt (by simp))) 1

theorem smooth_fibre {H : V → ℝ} (h : ContDiffAt ℝ ∞ H 0) :
    ContDiffAt ℝ ∞ (fibre H) 0 :=
  ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (fibre_eq h)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem vertical_time : ∀ᶠ z in 𝓝 0, fderiv ℝ D.chart.time z vert = 0 := by
  have h : D.chart.time =ᶠ[𝓝 0] fun z => p.val.1 + z.1 := D.time_eq
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  rw [hz, (hasFDerivAt_fst.const_add _).fderiv]
  rfl

theorem fibre_projected :
    fibre (D.chart.height B 0) =ᶠ[𝓝 0] fun z =>
      ht (fderiv ℝ (projected D.chart 0) z vert) := by
  have h : ht ∘ projected D.chart 0 =ᶠ[𝓝 0] D.chart.height B 0 :=
    (projection_germ D.chart 0).fun_comp ht
  have hp : ContDiffAt ℝ ∞ (projected D.chart 0) 0 :=
    (smooth_projected_base D.chart 0).comp _ (smooth_node D.chart 0)
  filter_upwards [fibre_eq (smooth_chart_height D.chart 0), h.fderiv (𝕜 := ℝ),
    (hp.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z he hh hp
  rw [he, ← hh, ht.fderiv_comp_left (hp.differentiableAt (by simp))]
  rfl

theorem fibre_center :
    fibre (D.chart.height B 0) 0 = B.heightD p.val.1 p.val.2 (velocity D.chart vert) := by
  rw [(fibre_projected D).eq_of_nhds, projection_velocity D.chart 0
    (vertical_time D).self_of_nhds]
  rfl

end

/-! ## Recognizing a still crossing by the double height slope -/

section

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open FlagFamily Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} (D : FlagDoubleTimeChart B p)
local notation "vert" => ((0, 1) : V)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem vertical_velocity : velocity D.chart vert ≠ 0 :=
  velocity_nonzero D.chart (by simp) (vertical_time D).self_of_nhds

theorem vertical_kernel : B.fixedD p.val.1 p.val.2 (velocity D.chart vert) = 0 :=
  funext fun i => (B.fixedD_apply _ _ _ i).trans
    (sub_eq_zero.mpr (same_velocity D.chart i.succ 0 (vertical_time D).self_of_nhds))

theorem still_iff_fibre_ne (hr : B.IsRegularMultipleAtTime p.val.1 p.val.2) :
    B.IsTransverseStillPair p.val.1 p.val.2 ↔ fibre (D.chart.height B 0) 0 ≠ 0 := by
  rw [fibre_center]
  constructor
  · intro hs hz
    have hi := ((isInvertible_iff_surjective_of_finrank_eq
      (A := (B.fixedD p.val.1 p.val.2).prod (B.heightD p.val.1 p.val.2))
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
        Module.finrank_prod])).mpr (still_iff.mp hs)).injective
    exact vertical_velocity D (hi ((Prod.ext (vertical_kernel D) hz).trans (map_zero _).symm))
  · intro h
    exact still_of_nonhorizontal hr
      (B.projectedTangent p.val.1 (p.val.2 0) (velocity D.chart vert 0)) h
      (fun i => ⟨_, fixedD_ker (vertical_kernel D) i⟩)

theorem horizontal_of_fibre (hi : ∀ i, ¬B.IsBranch p.val.1 (p.val.2 i))
    (hh : fibre (D.chart.height B 0) 0 = 0) :
    ∃ w : Q, w ≠ 0 ∧ w.2.2 = 0 ∧ ∀ i, w ∈ (B.projectedTangent p.val.1 (p.val.2 i)).range := by
  rw [(fibre_eq (smooth_chart_height D.chart 0)).eq_of_nhds] at hh
  exact common_horizontal D.chart hi (by simp : vert ≠ 0) (vertical_time D).self_of_nhds hh

end

/-! ## Normalized multipliers for fixed-time extrema -/

section

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open SpatialJets MixedFlagSites

local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} (D : FlagDoubleTimeChart B p)

/-- The two conormals at a critical point of restricted height sum
to the ambient height coordinate. -/
def heightNormals (x : Cov) : Fin 2 → Cov := ![ht - x, x]

theorem smooth_heightNormals : ContDiff ℝ ∞ heightNormals := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

theorem sum_heightNormals (x : Cov) : ∑ i, heightNormals x i = ht := by
  simp [Fin.sum_univ_two, heightNormals]

theorem weight_sum (x : ((Fin 1 → Q) × ℝ) →L[ℝ] ℝ) :
    ∑ i, weights (heightRows 1) x i = x (0, 1) • ht := by
  apply ContinuousLinearMap.ext
  intro w
  rw [sum_weights]
  have e : heightRows 1 (fun _ => w) = ht w • ((0, 1) : (Fin 1 → Q) × ℝ) := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact Prod.ext (funext fun _ => sub_self w) rfl
  rw [e, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem height_normals_of_singular {s : ℝ} {y : Fin 2 → M}
    (hr : B.IsRegularMultipleAtTime s y) (hf : ¬B.IsTransverseStillPair s y) :
    ∃ x : Cov, ∀ i, (heightNormals x i).comp (B.projectedTangent s (y i)) = 0 := by
  obtain ⟨x, hx, hz⟩ := rank_failure (heightRows 1) heightRows_onto
    ((B.fixedD s y).prod (B.heightD s y)) (fun i => B.projectedTangent s (y i))
    (fun v => Prod.ext (funext fun i => B.fixedD_apply _ _ v i) rfl) (mt still_iff.mpr hf)
  have hs := weight_sum x
  have he : x (0, 1) ≠ 0 := by
    intro h
    rw [h, zero_smul] at hs
    exact hx (pair_zero hr hs hz)
  let n := weights (heightRows 1) x
  have hn : heightNormals ((x (0, 1))⁻¹ • n 1) = fun i => (x (0, 1))⁻¹ • n i := by
    funext i
    fin_cases i
    · change ht - (x (0, 1))⁻¹ • n 1 = (x (0, 1))⁻¹ • n 0
      rw [sub_eq_iff_eq_add, ← smul_add]
      rw [Fin.sum_univ_two] at hs
      exact (congrArg ((x (0, 1))⁻¹ • ·) hs).trans (inv_smul_smul₀ he ht) |>.symm
    · rfl
  refine ⟨(x (0, 1))⁻¹ • n 1, fun i => ?_⟩
  rw [hn, smul_comp, show (n i).comp _ = _ from hz i, smul_zero]

theorem height_normals_ne {s : ℝ} {y : Fin 2 → M} {x : Cov}
    (hc : ∀ i, ¬B.IsHeightCritical s (y i))
    (hz : ∀ i, (heightNormals x i).comp (B.projectedTangent s (y i)) = 0)
    (i : Fin 2) : heightNormals x i ≠ 0 := by
  intro h
  have hs := sum_heightNormals x
  rw [Fin.sum_univ_succAbove _ i, h, zero_add, Fin.sum_univ_one] at hs
  apply hc (i.succAbove 0)
  rw [critical_iff, ← hs, hz]

end

/-! ## Pairing a moving conormal with vertical velocity -/

section

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

open CriticalProjection

local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)
local notation "vert" => ((0, 1) : V)

/-- At every nearby point the conormal expression is precisely the
height slope, even when the multiplier is varied independently. -/
theorem fibre_pairing :
    ∀ᶠ z in 𝓝 (0 : V), ∀ x : Cov, (∑ i, heightNormals x i
      (slope B (p.val.2 i) (node D.chart i z) (fderiv ℝ (sources D.chart) z vert i))) =
        fibre (D.chart.height B 0) z := by
  filter_upwards [vertical_time D, fibre_projected D,
    eventually_all.mpr fun i => split_velocity D.chart i vert] with z ht₀ he hi x
  simp only [hi, ht₀, zero_smul, sub_zero]
  rw [← _root_.sum_apply, sum_heightNormals, he]

/-- The pair selected by an injection, with no reordering of its two sources. -/
def selected (pick : Fin 2 ↪ J) (q : B.multiple (k + 1)) :
    B.multiple 2 :=
  ⟨(q.val.1, q.val.2 ∘ pick), q.property.1.comp pick.injective,
    fun i j => q.property.2 (pick i) (pick j)⟩

variable {u : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {pick : Fin 2 ↪ Fin (k + 1)} (δ : FlagStratumChart (B.multiple (k + 1)) u W)
  (d₀ : FlagDoubleTimeChart B (selected pick u))

theorem pairing_along {r : W → V} (hr : ContDiffAt ℝ ∞ r 0) (hr₀ : r 0 = 0)
    (he : ∀ᶠ w in 𝓝 0, ∀ i, node d₀.chart i (r w) = node δ (pick i) w) (x : Cov) :
    (fun z : W × Cov => ∑ i, pairing B u.val.2 pick heightNormals (chartMap δ z.1, z.2) i
      (fderiv ℝ (sources d₀.chart) (r z.1) vert i)) =ᶠ[𝓝 (0, x)]
      fun z => fibre (d₀.chart.height B 0) (r z.1) := by
  have h : Tendsto r (𝓝 0) (𝓝 0) := hr₀ ▸ hr.continuousAt.tendsto
  have hf : ContinuousAt Prod.fst ((0 : W), x) := continuousAt_fst
  filter_upwards [hf.tendsto.eventually he, hf.tendsto.eventually
    (h.eventually (fibre_pairing d₀))] with z hz hp
  rw [← hp z.2]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  rfl

end

/-! ## Regularity of a double extremum on an incident stratum -/

section

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

open MixedFlagSites CriticalProjection

local notation "Cov" => (Q →L[ℝ] ℝ)

open FlagFamily Confluence FlagConfiguration

variable {B : FlagFamily M} {p : B.multiple 2} {q : B.multiple 3} (D : FlagDoubleTimeChart B p)
local notation "vert" => ((0, 1) : V)
variable {u : B.multiple (k + 1)} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {pick : Fin 2 ↪ Fin (k + 1)} (δ : FlagStratumChart (B.multiple (k + 1)) u W)
  (d₀ : FlagDoubleTimeChart B (selected pick u))

/-- Regularity of the incidence and height conormal equations (F l.587–601). -/
def ExtremumRank (B : FlagFamily M) (u : B.multiple (k + 1)) (f : Fin 2 ↪ J) : Prop :=
  Regular B u f heightNormals

theorem ae_extremumRank (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {cut : E → ℝ} (hb : ContDiff ℝ ∞ cut) (hd : 2 + 3 * k ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e cut a k fun B q =>
      ∀ pick : Fin 2 ↪ J, ExtremumRank B q pick := by
  filter_upwards [ae_all_iff.mpr fun f : Fin 2 ↪ J =>
    ae_regular F e hb hd f _ smooth_heightNormals] with a h
  exact fun hu q hc ha f => h f hu q hc ha

/-- Full multiplier rank means that the slope cuts the stratum
transversely. The stratum may be the double itself or a triple through it. -/
theorem fibre_regular (hm : B.IsRegularMultiple u)
    (dim : 3 * k + Module.finrank ℝ W = 1 + (k + 1) * 2)
    (hp : B.IsRegularMultipleAtTime u.val.1 (u.val.2 ∘ pick))
    (hi : ∀ i, ¬B.IsHeightCritical u.val.1 (u.val.2 (pick i)))
    (hn : ExtremumRank B u pick) (hz : fibre (d₀.chart.height B 0) 0 = 0)
    {r : W → V} (hr : ContDiffAt ℝ ∞ r 0) (hr₀ : r 0 = 0)
    (he : ∀ᶠ w in 𝓝 0, ∀ i, node d₀.chart i (r w) = node δ (pick i) w) :
    fderiv ℝ (fibre (d₀.chart.height B 0) ∘ r) 0 ≠ 0 := by
  obtain ⟨x, hx⟩ := height_normals_of_singular hp
    (fun h => (still_iff_fibre_ne d₀ hp).mp h hz)
  obtain ⟨dg, g₀, sg⟩ := pairing_rank δ smooth_heightNormals hm dim hn
    (height_normals_ne hi hx) hx
  have hs : ContDiffAt ℝ ∞ (fun v => fderiv ℝ (sources d₀.chart) v vert) (r 0) :=
    hr₀.symm ▸ smooth_speed d₀.chart vert
  have hv : fderiv ℝ (sources d₀.chart) (r 0) vert ≠ 0 := by
    rw [hr₀]
    exact vertical_velocity d₀
  have hZ := nonzero_pairing
    (v := fun z : W × Cov => fderiv ℝ (sources d₀.chart) (r z.1) vert)
    dg g₀ sg (fun i => ((contDiffAt_apply ℝ _ i _).comp _
      ((hs.comp _ hr).comp (f := Prod.fst) (0, x) contDiffAt_fst)).differentiableAt (by simp)) hv
  rw [(pairing_along δ d₀ hr hr₀ he x).fderiv_eq] at hZ
  have hf : ContDiffAt ℝ ∞ (fibre (d₀.chart.height B 0)) (r 0) := by
    rw [hr₀]
    exact smooth_fibre (smooth_chart_height _ _)
  intro h
  apply hZ
  have hcomp := ((hf.comp _ hr).differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) ((0 : W), x) hasFDerivAt_fst
  exact hcomp.fderiv.trans (by rw [h, zero_comp])

end

end ExoticS4.Movie.FlagNormals
