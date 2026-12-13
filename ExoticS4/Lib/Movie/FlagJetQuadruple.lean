module

public import ExoticS4.Lib.Movie.FlagJetTangentRows
public import ExoticS4.Lib.Movie.FlagJetIncidenceKernel

/-! # Triple folds and quadruple points in general position (F l.587–601). -/

@[expose] public noncomputable section

/-! ## First-jet conditions at multiple points of a common perturbation -/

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

open FlagFamily

/-- Fix equality of all projected positions and a value of the first
sheet's height (F l.587–601). -/
def heightRows (k : ℕ) : (Fin (k + 1) → Q) →L[ℝ] ((Fin k → Q) × ℝ) :=
  (incidenceRows k).prod ((flagCoordinate 2).comp (proj 0))

theorem incidenceRows_onto : Surjective (incidenceRows k) := by
  intro v
  exact ⟨Fin.cons 0 v, funext fun i => by simp [incidenceRows]⟩

theorem heightRows_onto : Surjective (heightRows k) := by
  rintro ⟨v,t⟩
  let p : Q := (0,0,t)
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

variable (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] EuclideanSpace ℝ ι)
  {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d)
  {l : ℕ} (mark : Fin (l + 1) ↪ Fin (k + 1))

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

open FlagFamily

variable (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] EuclideanSpace ℝ ι)
  {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b)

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {B : FlagFamily M} {s : ℝ}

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
