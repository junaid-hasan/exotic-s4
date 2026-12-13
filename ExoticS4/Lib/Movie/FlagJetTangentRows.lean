module

public import ExoticS4.Lib.Movie.FlagJetRowsAtlas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Excluding excess tangent and conormal incidences (F l.587–601). -/

@[expose] public noncomputable section

/-! ## Linear tests on selected projected tangent vectors -/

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

variable {I Y Z : Type*} [Fintype I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (L : (Fin (k + 1) → Q) →L[ℝ] Y) (mark : I ↪ Fin (k + 1)) (R : (I → Q) →L[ℝ] Z)

/-- Combine displacement equations on all sheets with linear constraints
on one tangent vector in each selected sheet (F l.587–601). -/
def tangentRows (L : (J → Q) →L[ℝ] Y) (mark : I ↪ J) (R : (I → Q) →L[ℝ] Z)
    (v : I → V) : (J → Sheet) →L[ℝ] (Y × Z) :=
  let val (i : J) := (fst ℝ Q (Q × Q)).comp (proj (R := ℝ) (φ := fun _ : J => Sheet) i)
  let col (i : I) := (snd ℝ Q (Q × Q)).comp (proj (R := ℝ) (φ := fun _ : J => Sheet) (mark i))
  let D (i : I) := (v i).1 • (fst ℝ Q Q).comp (col i) + (v i).2 • (snd ℝ Q Q).comp (col i)
  (L.comp (pi val)).prod (R.comp (pi D))

omit [Fintype I] in
theorem tangentRows_apply (v : I → V) (j : J → Sheet) :
    tangentRows L mark R v j =
      (L (fun i => (j i).1), R (fun i =>
        (v i).1 • (j (mark i)).2.1 + (v i).2 • (j (mark i)).2.2)) := rfl

theorem smooth_tangentRows :
    ContDiff ℝ ∞ (fun z : (I → V) × (J → Sheet) => tangentRows L mark R z.1 z.2) := by
  simp only [tangentRows_apply]
  refine (L.contDiff.comp (contDiff_pi.mpr fun i => ?_)).prodMk
    (R.contDiff.comp (contDiff_pi.mpr fun i => ?_)) <;> fun_prop

omit [Fintype I] in
theorem scale_tangentRows (v : I → V) (j : J → Sheet) (hz : tangentRows L mark R v j = 0)
    (t : ℝ) : tangentRows L mark R (t • v) j = 0 := by
  have eq : tangentRows L mark R (t • v) j =
      ((tangentRows L mark R v j).1, t • (tangentRows L mark R v j).2) := by
    rw [tangentRows_apply, tangentRows_apply]
    apply Prod.ext
    · rfl
    dsimp only
    rw [← map_smul]
    exact congrArg R (funext fun i => by simp [smul_add, smul_smul])
  rw [eq, hz]
  simp

omit [Fintype I] in
theorem onto_tangentRows {L : (J → Q) →L[ℝ] Y} (hL : Surjective L)
    {R : (I → Q) →L[ℝ] Z} (hR : Surjective R)
    {v : I → V} (hv : ∀ i, v i ≠ 0) :
    Surjective (tangentRows L mark R v) := by
  rintro ⟨a,b⟩
  obtain ⟨positions, hp⟩ := hL a
  obtain ⟨vectors, ht⟩ := hR b
  have col (i : I) : ∃ w : Q × Q, (v i).1 • w.1 + (v i).2 • w.2 = vectors i := by
    by_cases h : (v i).1 = 0
    · have h' : (v i).2 ≠ 0 := fun he => hv i (Prod.ext h he)
      exact ⟨(0, (v i).2⁻¹ • vectors i), by simp [smul_inv_smul₀ h']⟩
    · exact ⟨((v i).1⁻¹ • vectors i, 0), by simp [smul_inv_smul₀ h]⟩
  choose w hw using col
  let cols := extend mark w (fun _ => 0)
  have he (i) : cols (mark i) = w i := mark.injective.extend_apply _ _ i
  refine ⟨fun i => (positions i, cols i), Prod.ext hp ?_⟩
  rw [tangentRows_apply]
  exact (congrArg R (show (fun i => (v i).1 • (cols (mark i)).1 +
    (v i).2 • (cols (mark i)).2) = vectors from funext fun i => by rw [he, hw])).trans ht

theorem spatial_columns (D : V →L[ℝ] Q) (v : V) :
    v.1 • D (1,0) + v.2 • D (0,1) = D v := by
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg D (by ext <;> simp)

end ExoticS4.Movie.MixedFlagSites

/-! ## Excess tangent incidences on the active locus -/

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

variable {I Y Z : Type*} [Fintype I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (L : (Fin (k + 1) → Q) →L[ℝ] Y) (mark : I ↪ Fin (k + 1)) (R : (I → Q) →L[ℝ] Z)

/-- There cannot be a nonzero projected tangent vector at every marked
source satisfying the tangent equations at a zero of the position equations,
if the dimension bound holds (F l.587–601). -/
theorem ae_avoid_tangents [Nonempty I] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (budget : 1 + 2 * k ≤ d) (hL : Surjective L) (hR : Surjective R)
    (dim : 1 + (k + 1) * 2 + Fintype.card I * 2 ≤ Module.finrank ℝ Y + Module.finrank ℝ Z) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        L (B.projection s ∘ x) = 0 → ∀ w : I → Q, (∀ i, w i ≠ 0) →
        (∀ i, w i ∈ (mvfderiv 𝓘(ℝ, V) (B.projection s) (x (mark i))).range) →
        R w ≠ 0 := by
  let G := {v : I → V | ∀ i, v i ≠ 0}
  have h := ae_avoid_rows F e hb budget G (tangentRows L mark R)
    (smooth_tangentRows L mark R) (fun _ hv => onto_tangentRows mark hL hR hv)
    (fun v _ => scale_tangentRows L mark R v) (by
      simpa only [Module.finrank_prod, Module.finrank_pi_fintype, FlagSourcePlane,
        Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id] using dim)
  filter_upwards [h] with a ha
  intro hu B s x hx hc hact hpos w hw hmem hr
  obtain ⟨D, hD, avoid⟩ := ha hu s x hx hc hact
  have vel (i : I) : ∃ v : V, D (mark i) v = w i := by
    have h := hmem i
    rw [← hD (mark i)] at h
    exact h
  choose v hv using vel
  have hg : v ∈ G := fun i hi => hw i ((hv i).symm.trans (by rw [hi, map_zero]))
  obtain ⟨i⟩ := ‹Nonempty I›
  apply avoid v hg (fun h => hg i (congrFun h i))
  rw [tangentRows_apply]
  refine Prod.ext hpos ?_
  exact (congrArg R (show (fun i => (v i).1 • D (mark i) (1,0) +
    (v i).2 • D (mark i) (0,1)) = w from funext fun i =>
      (spatial_columns _ _).trans (hv i))).trans hr

end ExoticS4.Movie.MixedFlagSites

/-! ## Conormal equations on selected sheets -/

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

variable {I Y : Type*} [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (L : (Fin (k + 1) → Q) →L[ℝ] Y) (mark : I ↪ Fin (k + 1))

/-- Position rows followed by the pairing of the same covector with
both tangent columns of every selected sheet (F l.587–601). -/
def conormalRows (n : Q →L[ℝ] ℝ) : (J → Sheet) →L[ℝ] (Y × (I → V)) :=
  let val (i : J) := (fst ℝ Q (Q × Q)).comp (proj (R := ℝ) (φ := fun _ : J => Sheet) i)
  let col (i : I) := (snd ℝ Q (Q × Q)).comp (proj (R := ℝ) (φ := fun _ : J => Sheet) (mark i))
  (L.comp (pi val)).prod (pi fun i =>
    (n.comp ((fst ℝ Q Q).comp (col i))).prod (n.comp ((snd ℝ Q Q).comp (col i))))

omit [Fintype I] in
theorem conormalRows_apply (n : Q →L[ℝ] ℝ) (j : J → Sheet) :
    conormalRows L mark n j = (L (fun i => (j i).1), fun i =>
      (n (j (mark i)).2.1, n (j (mark i)).2.2)) := rfl

theorem smooth_conormalRows :
    ContDiff ℝ ∞ (fun z : (Q →L[ℝ] ℝ) × (J → Sheet) => conormalRows L mark z.1 z.2) := by
  simp only [conormalRows_apply]
  refine (L.contDiff.comp (contDiff_pi.mpr fun i => ?_)).prodMk
    (contDiff_pi.mpr fun i => ?_) <;> fun_prop

omit [Fintype I] in
theorem scale_conormalRows (n : Q →L[ℝ] ℝ) (j : J → Sheet)
    (hz : conormalRows L mark n j = 0) (t : ℝ) : conormalRows L mark (t • n) j = 0 := by
  have eq : conormalRows L mark (t • n) j =
      ((conormalRows L mark n j).1, t • (conormalRows L mark n j).2) := rfl
  rw [eq, hz]
  simp

omit [Fintype I] in
theorem onto_conormalRows {L : (J → Q) →L[ℝ] Y} (hL : Surjective L)
    {n : Q →L[ℝ] ℝ} (hn : n ≠ 0) : Surjective (conormalRows L mark n) := by
  rintro ⟨a,b⟩
  obtain ⟨p, hp⟩ := hL a
  choose f hf using ContinuousLinearMap.surjective_iff_ne_zero.mpr hn
  let w (i : I) : Q × Q := (f (b i).1, f (b i).2)
  let cols := extend mark w (fun _ => 0)
  have he (i) : cols (mark i) = w i := mark.injective.extend_apply _ _ i
  refine ⟨fun i => (p i, cols i), Prod.ext hp (funext fun i => ?_)⟩
  change (n (cols (mark i)).1, n (cols (mark i)).2) = b i
  rw [he]
  exact Prod.ext (hf _) (hf _)

/-- A proper tangent image admits a nonzero annihilator. -/
theorem exists_conormal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] Q) (h : ¬ Surjective T) :
    ∃ n : Q →L[ℝ] ℝ, n ≠ 0 ∧ ∀ x, n (T x) = 0 := by
  have hr : T.range ≠ ⊤ := fun h' => h (LinearMap.range_eq_top.mp h')
  obtain ⟨f, hf, hk⟩ := T.range.exists_le_ker_of_lt_top hr.lt_top
  exact ⟨f.toContinuousLinearMap,
    (map_ne_zero_iff _ LinearMap.toContinuousLinearMap.injective).mpr hf,
    fun x => hk (LinearMap.mem_range_self _ x)⟩

end ExoticS4.Movie.MixedFlagSites

/-! ## Excluding a common normal on the active locus -/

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

variable {I Y : Type*} [Fintype I] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (L : (Fin (k + 1) → Q) →L[ℝ] Y) (mark : I ↪ Fin (k + 1))

/-- Common normal covectors at the chosen sheets impose two independent
linear conditions per source after the covector is fixed. Homogeneity costs
one fewer parameter than the dimension of the dual space (F l.587–601). -/
theorem ae_avoid_conormal [FiniteDimensional ℝ Y]
    (F : FlagFamily M) (e : (ℝ × A) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : 1 + 2 * k ≤ d) (hL : Surjective L)
    (dim : 1 + (k + 1) * 2 + 3 ≤ Module.finrank ℝ Y + Fintype.card I * 2) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ hu : RelativeDisplacement (projectedPolynomialMotion e b a),
      let B := F.displace _ hu.smooth hu.spatial
      ∀ s (x : J → M), Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        L (B.projection s ∘ x) = 0 → ∀ n : Q →L[ℝ] ℝ, n ≠ 0 →
        ¬∀ i, ∀ w ∈ (mvfderiv 𝓘(ℝ, V) (B.projection s) (x (mark i))).range, n w = 0 := by
  let G := {n : Q →L[ℝ] ℝ | n ≠ 0}
  have h := ae_avoid_rows F e hb budget G (conormalRows L mark)
    (smooth_conormalRows L mark) (fun _ hn => onto_conormalRows mark hL hn)
    (fun n _ => scale_conormalRows L mark n) (by
      rw [ContinuousLinearMap.dual_finrank_eq]
      simpa [Module.finrank_prod, Module.finrank_pi_fintype, FlagSourcePlane,
        FlagProjectionSpace] using dim)
  filter_upwards [h] with a ha
  intro hu B s x hx hc hact hpos n hn hmem
  obtain ⟨D, hD, avoid⟩ := ha hu s x hx hc hact
  apply avoid n hn hn
  have col (i : I) (v : V) : n (D (mark i) v) = 0 :=
    hmem i _ (by rw [← hD]; exact LinearMap.mem_range_self _ _)
  rw [conormalRows_apply]
  exact Prod.ext hpos (funext fun i => Prod.ext (col i _) (col i _))

end ExoticS4.Movie.MixedFlagSites
