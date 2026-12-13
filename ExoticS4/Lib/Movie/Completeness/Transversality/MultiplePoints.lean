module

public import ExoticS4.Lib.Movie.Completeness.Transversality.Collars
public import ExoticS4.Lib.Movie.Completeness.Transversality.Incidence

/-! # Triple folds and quadruple points (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Fixed-time incidence kernels and projected tangent planes -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {A : FlagFamily M} {s : ℝ} {k : ℕ}

/-- Tangent map of the projection with isotopy time fixed (F l.587–601). -/
abbrev projectedTangent (A : FlagFamily M) (s : ℝ) (p : M) : S →L[ℝ] Q :=
  mvfderiv 𝓘(ℝ, S) (A.projection s) p

theorem projectedTangent_apply (A : FlagFamily M) (s : ℝ) (p : M) (v : S) :
    A.projectedTangent s p v = (A.tangentMap s p v).1 := by
  unfold projectedTangent
  rw [← fderiv_comp_chartAt_symm]
  exact DFunLike.congr_fun ((A.smooth_sheetAt s p).differentiableAt
    (by simp)).hasFDerivAt.fst.fderiv v

omit [IsManifold 𝓘(ℝ, S) ∞ M] in
theorem projectedTangent_injective {p : M} (h : ¬A.IsBranch s p) :
    Injective (A.projectedTangent s p) :=
  injective_mvfderiv_iff.mpr (not_not.mp h)

/-- Derivative of the tuple of differences with time fixed. -/
def fixedD (A : FlagFamily M) (s : ℝ) (x : Fin (k + 1) → M) :
    (Fin (k + 1) → S) →L[ℝ] (Fin k → Q) :=
  fderiv ℝ (fun z => A.multipleDifference x (s, z)) (sourceChartCenter x)

theorem fixedD_apply (A : FlagFamily M) (s : ℝ) (x : Fin (k + 1) → M)
    (v : Fin (k + 1) → S) (i : Fin k) :
    A.fixedD s x v i =
      A.projectedTangent s (x i.succ) (v i.succ) - A.projectedTangent s (x 0) (v 0) := by
  rw [projectedTangent_apply, projectedTangent_apply]
  exact A.fixed_row s x v i

theorem fixedD_ker {x : Fin (k + 1) → M} {v : Fin (k + 1) → S} (h : A.fixedD s x v = 0)
    (i : Fin (k + 1)) :
    A.projectedTangent s (x i) (v i) = A.projectedTangent s (x 0) (v 0) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact sub_eq_zero.mp ((A.fixedD_apply s x v j).symm.trans (congrFun h j))

theorem nonzero_common_tangent {x : Fin (k + 1) → M} (hi : ∀ i, ¬A.IsBranch s (x i))
    {v : Fin (k + 1) → S} (h : A.fixedD s x v = 0) (hv : v ≠ 0) :
    let w := A.projectedTangent s (x 0) (v 0)
    w ≠ 0 ∧ ∀ i, w ∈ (A.projectedTangent s (x i)).range := by
  refine ⟨fun hw => hv (funext fun i => projectedTangent_injective (hi i) ?_),
    fun i => ⟨v i, fixedD_ker h i⟩⟩
  exact (fixedD_ker h i).trans (hw.trans (map_zero _).symm)

/-- Three immersed planes with no nonzero common tangent meet
transversely when outer time is fixed (F l.599–601). -/
theorem triple_of_no_common_tangent {x : Fin 3 → M} (hi : ∀ i, ¬A.IsBranch s (x i))
    (ht : ∀ w : Q, w ≠ 0 → ¬∀ i, w ∈ (A.projectedTangent s (x i)).range) :
    A.IsRegularTripleAtTime s x := by
  have hh : Injective (A.fixedD s x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun hn => ?_
    obtain ⟨he, hm⟩ := nonzero_common_tangent hi hv hn
    exact ht _ he hm
  exact ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by
    simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod,
      Module.finrank_pi_fintype])).mpr hh).surjective

end ExoticS4.Movie.FlagFamily

/-! ## Still crossings and conormals of incident sheets -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "c" => chartAt S (M := M)
variable {A : FlagFamily M} {s t : ℝ} {x : Fin 2 → M}

/-- Derivative of the common-height constraint on the first sheet. -/
def heightD (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) : (Fin 2 → S) →L[ℝ] ℝ :=
  let axis := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (axis.comp (A.projectedTangent s (x 0))).comp (ContinuousLinearMap.proj 0)

theorem still_iff :
    A.IsTransverseStillPair s x ↔ Surjective ((A.fixedD s x).prod (A.heightD s x)) := by
  let z := sourceChartCenter x
  have hd : HasFDerivAt (fun v => A.multipleDifference x (s, v)) (A.fixedD s x) z :=
    (((A.contDiffAt_multipleDifference s x).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  let pr : (Fin 2 → S) →L[ℝ] S := ContinuousLinearMap.proj 0
  have hp : HasFDerivAt (A.projection s ∘ (c (x 0)).symm)
      (A.projectedTangent s (x 0)) (z 0) := by
    have h := ((A.smooth_sheetAt s (x 0)).fst.differentiableAt (by simp)).hasFDerivAt
    unfold projectedTangent
    rw [← fderiv_comp_chartAt_symm]
    exact h
  have hh : HasFDerivAt (fun v : Fin 2 → S => A.height s ((c (x 0)).symm (v 0)))
      (A.heightD s x) z :=
    (hp.comp (f := ⇑pr) z pr.hasFDerivAt).snd.snd
  exact iff_of_eq (congrArg (fun D : (Fin 2 → S) →L[ℝ] ((Fin 1 → Q) × ℝ) =>
    Surjective D) (hd.prodMk hh).fderiv)

/-- A common horizontal tangent is the kernel obstruction to a transverse
still crossing between two immersed sheets (F l.599–601). -/
theorem still_of_no_horizontal (hi : ∀ i, ¬A.IsBranch s (x i))
    (ht : ∀ w : Q, w ≠ 0 → w.2.2 = 0 → ¬∀ i, w ∈ (A.projectedTangent s (x i)).range) :
    A.IsTransverseStillPair s x := by
  let D := (A.fixedD s x).prod (A.heightD s x)
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun hn => ?_
    obtain ⟨he, hm⟩ := nonzero_common_tangent hi (v := v) (congrArg Prod.fst hv) hn
    exact ht _ he (congrArg Prod.snd hv) hm
  apply still_iff.mpr
  exact ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by
    simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod,
      Module.finrank_pi_fintype])).mpr hinj).surjective

/-- A pair of tangent planes spans projected three-space in the absence
of a common nonzero conormal (F l.599–601). -/
theorem pair_of_no_conormal (ht : ∀ n : Q →L[ℝ] ℝ, n ≠ 0 →
    ¬∀ i, ∀ w ∈ (A.projectedTangent s (x i)).range, n w = 0) :
    A.IsRegularMultipleAtTime s x := by
  let T := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Q) 0).comp (A.fixedD s x)
  have hr : Surjective T := by
    by_contra hn
    obtain ⟨n, hne, h⟩ := MixedFlagSites.exists_conormal T hn
    have eq (v : Fin 2 → S) : n (A.projectedTangent s (x 1) (v 1) -
        A.projectedTangent s (x 0) (v 0)) = 0 :=
      (congrArg n (A.fixedD_apply s x v 0)).symm.trans (h v)
    apply ht n hne
    rintro i _ ⟨v, rfl⟩
    fin_cases i
    · simpa using eq ![v, 0]
    · simpa using eq ![0, v]
  intro y
  obtain ⟨v, hv⟩ := hr (y 0)
  exact ⟨v, funext fun i => by rw [Subsingleton.elim i 0]; exact hv⟩

/-- At a pair of full spatial rank a tangent of nonzero height velocity
provides the remaining row of the fixed-height constraint. -/
theorem still_of_nonhorizontal (hr : A.IsRegularMultipleAtTime s x)
    (w : Q) (hw : w.2.2 ≠ 0) (hm : ∀ i, w ∈ (A.projectedTangent s (x i)).range) :
    A.IsTransverseStillPair s x := by
  choose u hu using fun i => show ∃ u, A.projectedTangent s (x i) u = w from hm i
  have he : A.fixedD s x u = 0 := by
    funext i
    rw [fixedD_apply, hu, hu, sub_self]
    rfl
  have hh : A.heightD s x u = w.2.2 := congrArg (fun y : Q => y.2.2) (hu 0)
  apply still_iff.mpr
  rintro ⟨y, t⟩
  obtain ⟨v, hv⟩ := hr y
  change A.fixedD s x v = y at hv
  let r := (t - A.heightD s x v) / w.2.2
  refine ⟨v + r • u, Prod.ext ?_ ?_⟩
  · change A.fixedD s x (v + r • u) = y
    rw [map_add, map_smul, he, smul_zero, add_zero, hv]
  · change A.heightD s x (v + r • u) = t
    rw [map_add, map_smul, hh, smul_eq_mul, div_mul_cancel₀ _ hw, add_sub_cancel]

end ExoticS4.Movie.FlagFamily

/-! ## The projected tangent along a fold of a multiple locus -/

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

open TauCeti

local notation "S" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {A : FlagFamily M} {k : ℕ}
variable {q : A.multiple (k + 1)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero tangent vector on the stratum killed by outer time gives a
nonzero spatial tangent to the fixed-time incidence. This holds for every
immersed chart on the actual locus (F l.599–601). -/
theorem exists_fixed_kernel (d : FlagStratumChart (A.multiple (k + 1)) q E)
    {v : E} (hv : v ≠ 0) (ht : fderiv ℝ d.time 0 v = 0) :
    ∃ u : Fin (k + 1) → S, u ≠ 0 ∧ A.fixedD q.val.1 q.val.2 u = 0 := by
  let e := tupleCharts q.val.2
  let y (z : E) := e (d.chart z).val
  have hs : ContDiffAt ℝ ∞ y 0 := d.smooth
  have hc : y 0 = e q.val := by simp only [y, d.centered]
  have hy : Tendsto y (𝓝 0) (𝓝 (e q.val)) := hc ▸ hs.continuousAt.tendsto
  have he : q.val ∈ e.source := tupleCharts_center _ _
  have hf : Tendsto (fun z => (d.chart z).val) (𝓝 0) (𝓝 q.val) := by
    simpa only [comp_def, d.centered] using
      (continuousAt_subtypeVal.comp (d.chart.continuousAt d.zero_mem)).tendsto
  let f := A.multipleDifference q.val.2
  have hz : f ∘ y =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hy.eventually (level_iff q), hf.eventually
      (e.eventually_left_inverse he)] with z h heq
    exact h.mpr (show e.symm (e (d.chart z).val) ∈ _ from heq.symm ▸ (d.chart z).property)
  have hd : ContDiffAt ℝ ∞ f (y 0) := by
    rw [hc]
    exact A.contDiffAt_multipleDifference _ _
  have hy' := (hs.differentiableAt (by simp)).hasFDerivAt
  have hf' := ((hd.differentiableAt (by simp)).hasFDerivAt.comp 0 hy').fderiv
  rw [hc] at hf'
  have hzero := DFunLike.congr_fun (hf'.symm.trans (hz.fderiv_eq (𝕜 := ℝ))) v
  rw [fderiv_const_apply] at hzero
  let u := (fderiv ℝ y 0 v).2
  have huy : (0, u) = fderiv ℝ y 0 v :=
    Prod.ext (ht.symm.trans (DFunLike.congr_fun hy'.fst.fderiv v)) rfl
  refine ⟨u, ?_, ?_⟩
  · intro hu
    apply hv
    have hi : Injective (fderiv ℝ y 0) := d.immersion
    exact hi (huy.symm.trans (by rw [hu, map_zero]; rfl))
  · have hrow := DFunLike.congr_fun (A.fderiv_multipleDifference_atTime q.val.1 q.val.2) u
    exact hrow.trans ((congrArg (fderiv ℝ f (e q.val)) huy).trans hzero)

/-- At a fold of the one-dimensional triple locus the three immersed
tangent planes share a nonzero direction (F l.599–601, MM5). -/
theorem triple_fold_common {q : A.multiple 3}
    (hi : ∀ i, ¬ A.IsBranch q.val.1 (q.val.2 i))
    (d : FlagStratumChart (A.multiple 3) q ℝ) (ht : deriv d.time 0 = 0) :
    ∃ w : Q, w ≠ 0 ∧ ∀ i, w ∈ (A.projectedTangent q.val.1 (q.val.2 i)).range := by
  obtain ⟨u, hu, he⟩ := exists_fixed_kernel d one_ne_zero ht
  exact ⟨_, nonzero_common_tangent hi he hu⟩

end ExoticS4.Movie.FlagFamily

/-! ## First-jet conditions at multiple points of a common perturbation -/

namespace ExoticS4.Movie.MixedFlagSites

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

open FlagFamily

/-- Fix equality of all projected positions and a value of the first
sheet's height (F l.587–601). -/
def heightRows (k : ℕ) : (Fin (k + 1) → Q) →L[ℝ] ((Fin k → Q) × ℝ) :=
  (incidenceRows k).prod ((flagCoordinate 2).comp (proj 0))

theorem incidenceRows_onto : Surjective (incidenceRows k) := by
  intro v
  exact ⟨Fin.cons 0 v, funext fun i => by simp [incidenceRows]⟩

theorem heightRows_onto : Surjective (heightRows k) := by
  rintro ⟨v, t⟩
  let p : Q := (0, 0, t)
  let w : J → Q := Fin.cons p (fun i => v i + p)
  refine ⟨w, Prod.ext ?_ ?_⟩
  · funext i
    simp [heightRows, incidenceRows, w]
  · change (w 0).2.2 = t
    simp [w, p]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
theorem incidenceRows_zero {B : FlagFamily M} (q : B.multiple (k + 1)) :
    incidenceRows k (B.projection q.val.1 ∘ q.val.2) = 0 :=
  funext fun i => sub_eq_zero.mpr (q.property.2 i.succ 0)

/-- Test the displaced projection at all its coincidences in the active
part of the compact core, with the coefficient still free (F l.587–601). -/
def AtActive (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) (b : E → ℝ) (a : P)
    (k : ℕ) (test : ∀ B : FlagFamily M, B.multiple (k + 1) → Prop) : Prop :=
  ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
    let B := F.displace _ hu.smooth hu.spatial
    ∀ q : B.multiple (k + 1), (∀ i, q.val.2 i ∈ F.core) →
      (∀ i, b (e (q.val.1, F.embed q.val.1 (q.val.2 i))) ≠ 0) → test B q

variable (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
  (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d) {l : ℕ} (mark : Fin (l + 1) ↪ Fin (k + 1))

include hb budget

/-- At a quadruple there is no common nonzero projected direction on
any selected triple (F l.599–601, MM10). -/
theorem ae_no_common_direction (dim : 5 ≤ k + l) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a k fun B q =>
      ∀ w : Q, w ≠ 0 → ¬∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 (mark i))).range := by
  have h := ae_avoid_tangents (incidenceRows k) mark (incidenceRows l) F e hb budget
    incidenceRows_onto incidenceRows_onto (by
      simp [FlagProjectionSpace, Module.finrank_prod, Module.finrank_pi_fintype]
      omega)
  filter_upwards [h] with a ha
  intro hu B q hc hact w hw ht
  apply ha hu _ _ q.property.1 hc hact (incidenceRows_zero q) (fun _ => w) (fun _ => hw) ht
  exact funext fun i => sub_self w

/-- Exclude common horizontal directions on a pair at a quadruple and
on all three sheets of a triple (F l.599–601, MM5 and MM10). -/
theorem ae_no_horizontal_direction (dim : 4 ≤ k + l) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a k fun B q =>
      ∀ w : Q, w ≠ 0 → w.2.2 = 0 →
        ¬∀ i, w ∈ (B.projectedTangent q.val.1 (q.val.2 (mark i))).range := by
  have h := ae_avoid_tangents (incidenceRows k) mark (heightRows l) F e hb budget
    incidenceRows_onto heightRows_onto (by
      simp [FlagProjectionSpace, Module.finrank_prod, Module.finrank_pi_fintype]
      omega)
  filter_upwards [h] with a ha
  intro hu B q hc hact w hw hz ht
  apply ha hu _ _ q.property.1 hc hact (incidenceRows_zero q) (fun _ => w) (fun _ => hw) ht
  exact Prod.ext (funext fun i => sub_self w) hz

/-- At a triple or quadruple, every pair is transverse as a pair of
surfaces in projected three-space (F l.599–601). -/
theorem ae_pair_rank (hk : 2 ≤ k) (pair : Fin 2 ↪ J) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a k fun B q =>
      B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ pair) := by
  have h := ae_avoid_conormal (incidenceRows k) pair F e hb budget incidenceRows_onto (by
    simp [FlagProjectionSpace, Module.finrank_prod, Module.finrank_pi_fintype]
    omega)
  filter_upwards [h] with a ha
  intro hu B q hc hact
  exact pair_of_no_conormal (ha hu _ _ q.property.1 hc hact (incidenceRows_zero q))

end ExoticS4.Movie.MixedFlagSites

/-! ## Immersive sheets and transverse stills at triple folds -/

namespace ExoticS4.Movie.MixedFlagSites

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
local notation "J" => Fin (k + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

open FlagFamily

variable (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] EuclideanSpace ℝ ι) {b : EuclideanSpace ℝ ι → ℝ}
  (hb : ContDiff ℝ ∞ b)

include hb

/-- A triple or higher coincidence has no branch or source critical
point. The extra two conditions would exceed the source dimension even
with time varying (F l.587–601). -/
theorem ae_regular_sources (budget : 1 + 2 * k ≤ d) (hk : 2 ≤ k) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a k fun B q =>
      ∀ i, ¬ B.IsBranch q.val.1 (q.val.2 i) ∧ ¬ B.IsHeightCritical q.val.1 (q.val.2 i) := by
  let : Subsingleton (Fin 1 ⊕ Fin 0) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
  let : Subsingleton (Fin 0 ⊕ Fin 1) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
  let branch (i : J) : Fin 1 ⊕ Fin 0 ↪ J := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let critical (i : J) : Fin 0 ⊕ Fin 1 ↪ J := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have hm {r t : ℕ} (f : Fin r ⊕ Fin t ↪ J) :=
    ae_mixedSiteBound F e hb budget (incidenceRows k) incidenceRows_onto f
  filter_upwards [ae_all_iff.mpr fun i => hm (branch i),
    ae_all_iff.mpr fun i => hm (critical i)] with a hba hca
  intro hu B q hc hact i
  constructor
  · intro h
    have bound := hba i _ _ q.property.1 hc hact (fun _ => h) (fun j => Fin.elim0 j)
      (incidenceRows_zero q)
    simp [Module.finrank_prod, Module.finrank_pi_fintype, FlagProjectionSpace] at bound
    omega
  · intro h
    have bound := hca i _ _ q.property.1 hc hact (fun j => Fin.elim0 j) (fun _ => h)
      (incidenceRows_zero q)
    simp [Module.finrank_prod, Module.finrank_pi_fintype, FlagProjectionSpace] at bound
    omega

/-- At an MM5 candidate the common tangent has nonzero height velocity.
It supplies the height direction on all three regular pairs, independently
of the triple chart that detects the fold (F l.599–601). -/
theorem ae_triple_fold (budget : 5 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 2 fun B q =>
      (∀ i, ¬ B.IsBranch q.val.1 (q.val.2 i) ∧ ¬ B.IsHeightCritical q.val.1 (q.val.2 i)) ∧
      (∀ pair : Fin 2 ↪ Fin 3, B.IsRegularMultipleAtTime q.val.1 (q.val.2 ∘ pair)) ∧
      ∀ c : FlagStratumChart (B.multiple 3) q ℝ, deriv c.time 0 = 0 →
        ∀ pair : Fin 2 ↪ Fin 3, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ pair) := by
  have hi := ae_regular_sources F e hb (k := 2) budget le_rfl
  have hp := ae_all_iff.mpr fun pair : Fin 2 ↪ Fin 3 =>
    ae_pair_rank F e hb (k := 2) budget le_rfl pair
  have hc := ae_no_horizontal_direction F e hb (k := 2) (l := 2) budget
    (Function.Embedding.refl _) le_rfl
  filter_upwards [hi, hp, hc] with a hi hp hc
  intro hu B q hq ha
  have reg := hi hu q hq ha
  have pairs := fun pair => hp pair hu q hq ha
  refine ⟨reg, pairs, ?_⟩
  intro c ht pair
  obtain ⟨w, hw, hv⟩ := triple_fold_common (fun i => (reg i).1) c ht
  exact still_of_nonhorizontal (pairs pair) w (fun hz => hc hu q hq ha w hw hz hv)
    (fun i => hv (pair i))

end ExoticS4.Movie.MixedFlagSites

/-! ## All fixed-time incidence ranks at a quadruple point -/

namespace ExoticS4.Movie.MixedFlagSites

open Set Function Filter
open scoped Manifold ContDiff Topology
open MeasureTheory TauCeti ContinuousLinearMap

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
variable {k : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {ι : Type*}
  [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d

/-- Every triple at a quadruple point is regular with outer time fixed,
and every pair gives a transverse planar crossing at its height. Both
conclusions hold for the very same polynomial displacement (F l.599–601). -/
theorem ae_quadruple (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 7 ≤ d) :
    ∀ᵐ a : P ∂Measure.addHaar, AtActive F e b a 3 fun B q =>
      (∀ i : Fin 3 ↪ Fin 4, B.IsRegularTripleAtTime q.val.1 (q.val.2 ∘ i)) ∧
      (∀ i : Fin 2 ↪ Fin 4, B.IsTransverseStillPair q.val.1 (q.val.2 ∘ i)) := by
  have hs := ae_regular_sources F e hb (k := 3) budget (by decide)
  have hp := ae_all_iff.mpr fun i : Fin 2 ↪ Fin 4 =>
    ae_no_horizontal_direction F e hb (k := 3) (l := 1) budget i le_rfl
  have ht := ae_all_iff.mpr fun i : Fin 3 ↪ Fin 4 =>
    ae_no_common_direction F e hb (k := 3) (l := 2) budget i le_rfl
  filter_upwards [hs, ht, hp] with a hs ht hp
  intro hu B q hc ha
  have he := hs hu q hc ha
  exact ⟨fun i => FlagFamily.triple_of_no_common_tangent (fun j => (he (i j)).1)
    (ht i hu q hc ha), fun i => FlagFamily.still_of_no_horizontal
      (fun j => (he (i j)).1) (hp i hu q hc ha)⟩

end ExoticS4.Movie.MixedFlagSites

namespace ExoticS4.Movie.FlagFamily

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {B : FlagFamily M}
  {s : ℝ}

/-- At a quadruple, fixed-time rank nine would require nine independent
rows on eight source coordinates (F l.599–601). -/
theorem quadruple_not_regular_at_time (x : Fin 4 → M) :
    ¬B.IsRegularMultipleAtTime s x := by
  intro h
  have hd := LinearMap.finrank_le_finrank_of_surjective (f := (B.fixedD s x).toLinearMap) h
  norm_num [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
    Module.finrank_prod] at hd

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- An immersed triple chart has regular time at every fixed-time
transverse triple, including in the protected region (F l.587–601). -/
theorem triple_time_regular {q : B.multiple 3} (h : B.IsRegularTripleAtTime q.val.1 q.val.2)
    (c : FlagStratumChart (B.multiple 3) q ℝ) : deriv c.time 0 ≠ 0 := by
  intro hc
  obtain ⟨v, hv, he⟩ := exists_fixed_kernel c one_ne_zero hc
  have hi := ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (A := B.fixedD q.val.1 q.val.2) (by simp [FlagSourcePlane, FlagProjectionSpace,
      Module.finrank_pi_fintype, Module.finrank_prod])).mpr h).injective
  exact hv (hi (he.trans (map_zero _).symm))

end ExoticS4.Movie.FlagFamily
