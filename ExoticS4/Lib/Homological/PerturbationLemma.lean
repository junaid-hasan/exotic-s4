/-
The Basic Homological Perturbation Lemma (Brown 1967, Crainic 2004) for bigraded complexes
over an arbitrary commutative ring `k`.
-/
module

public import ExoticS4.Lib.Homological.SpecialDeformationRetract

/-!
# Basic Homological Perturbation Lemma

Given a special deformation retract `(p, i, h)` from a bigraded complex `A` to `B`
(`p ∘ i = 1`, `d_A h + h d_A = 1 - i p`, and side conditions `h² = 0`, `h i = 0`, `p h = 0`)
and a small perturbation `δ` of `A.d` (meaning `(A.d + δ)² = 0` and `δ ∘ h` is pointwise
locally nilpotent), the perturbation Neumann series

  `S = (1 + δ h)⁻¹ δ = ∑_{n ≥ 0} (-1)^n (δ h)^n δ`

transfers the perturbation to `B` and deforms `(p, i, h)` into a special deformation retract
from `(A, d_A + δ)` to `(B, d_B + p S i)`:

* `d_B' = d_B + p S i`
* `i'   = i - h S i`
* `p'   = p - p S h`
* `h'   = h - h S h`.

## Main results

* `perturbationSeries` and `perturbationSeries_d_comm`: the Neumann series `S` and Crainic's
  master identity `d S + S d = -S i p S`.
* `basicPerturbationLemma`: the perturbed `SpecialDeformationRetract`, together with
  `perturbedProject_quasiIso`, `perturbedIncl_quasiIso`, and `perturbedCohomologyEquiv`.
* `basicPerturbationLemmaOfFiltration`: automatic smallness from an exhaustive,
  bounded-below increasing filtration preserved by `h` and strictly lowered by `δ`.
* Zero-perturbation reduction, acyclic/contractible perturbation stability, and
  Bar-Natan–style Gaussian elimination (`gaussianElimination`) when `h ∘ δ ∘ h = 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k]

namespace Perturbation

/-! ### Perturbations, smallness, and the perturbation series -/

section PerturbationSeries

variable {A B : GComplex k}

/-- The zero perturbation. -/
def zero (A : GComplex k) : Perturbation A where
  toLinearMap := 0
  deg _ := zero_mem _
  d_add_sq := by simpa using A.d_sq

/-- The Maurer–Cartan equation `d δ + δ d + δ² = 0` for a perturbation. -/
theorem anticomm_add_sq (δ : Perturbation A) :
    A.d ∘ₗ δ.toLinearMap + δ.toLinearMap ∘ₗ A.d + δ.toLinearMap ∘ₗ δ.toLinearMap = 0 := by
  have h := δ.d_add_sq
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, A.d_sq, zero_add] at h
  simpa only [add_assoc] using h

/-- Construct a perturbation from the Maurer–Cartan equation `d δ + δ d + δ² = 0`. -/
def ofAnticommAddSq (f : A.V →ₗ[k] A.V)
    (hdeg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → f x ∈ A.deg (h + 1) q)
    (hmc : A.d ∘ₗ f + f ∘ₗ A.d + f ∘ₗ f = 0) : Perturbation A where
  toLinearMap := f
  deg := hdeg
  d_add_sq := by
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, A.d_sq, zero_add]
    simpa only [add_assoc] using hmc

/-- The perturbed complex `(A, A.d + δ)` with the same underlying bigraded module. -/
def perturbedSource (A : GComplex k) (δ : Perturbation A) : GComplex k where
  V := A.V
  deg := A.deg
  d := A.d + δ.toLinearMap
  sgn := A.sgn
  isInternal := A.isInternal
  d_sq := δ.d_add_sq
  d_deg h q x hx := add_mem (A.d_deg h q x hx) (δ.deg hx)
  sgn_deg := A.sgn_deg

/-- A perturbation `δ` of `A` is *small* with respect to a special deformation retract `sdr`
if `δ ∘ h` is pointwise locally nilpotent. -/
def SmallPerturbation (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) : Prop :=
  IsLocallyNilpotent (δ.toLinearMap ∘ₗ sdr.homotopy)

theorem smallPerturbation_iff_homotopy_comp (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) :
    SmallPerturbation sdr δ ↔ IsLocallyNilpotent (sdr.homotopy ∘ₗ δ.toLinearMap) :=
  IsLocallyNilpotent.comp_comm_iff δ.toLinearMap sdr.homotopy

variable (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)

/-- The left Neumann inverse `(1 + δ h)⁻¹ = ∑_{n ≥ 0} (-δ h)^n`. -/
def leftInverseSeries : A.V →ₗ[k] A.V :=
  neumannInv (-(δ.toLinearMap ∘ₗ sdr.homotopy)) hδ.neg

/-- The right Neumann inverse `(1 + h δ)⁻¹ = ∑_{n ≥ 0} (-h δ)^n`. -/
def rightInverseSeries : A.V →ₗ[k] A.V :=
  neumannInv (-(sdr.homotopy ∘ₗ δ.toLinearMap)) (hδ.comp_comm.neg)

/-- The perturbation series `S = (1 + δ h)⁻¹ δ = ∑_{n ≥ 0} (-1)^n (δ h)^n δ`. -/
def perturbationSeries : A.V →ₗ[k] A.V :=
  leftInverseSeries sdr δ hδ ∘ₗ δ.toLinearMap

theorem one_add_comp_leftInverseSeries :
    (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ leftInverseSeries sdr δ hδ =
      LinearMap.id := by
  have h := one_sub_comp_neumannInv hδ.neg
  simpa only [leftInverseSeries, sub_neg_eq_add] using h

theorem leftInverseSeries_comp_one_add :
    leftInverseSeries sdr δ hδ ∘ₗ (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) =
      LinearMap.id := by
  have h := neumannInv_comp_one_sub hδ.neg
  simpa only [leftInverseSeries, sub_neg_eq_add] using h

theorem one_add_comp_rightInverseSeries :
    (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) ∘ₗ rightInverseSeries sdr δ hδ =
      LinearMap.id := by
  have h := one_sub_comp_neumannInv hδ.comp_comm.neg
  simpa only [rightInverseSeries, sub_neg_eq_add] using h

theorem rightInverseSeries_comp_one_add :
    rightInverseSeries sdr δ hδ ∘ₗ (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) =
      LinearMap.id := by
  have h := neumannInv_comp_one_sub hδ.comp_comm.neg
  simpa only [rightInverseSeries, sub_neg_eq_add] using h

/-- `S = (1 + δ h)⁻¹ δ = δ (1 + h δ)⁻¹`. -/
theorem perturbationSeries_eq_right :
    perturbationSeries sdr δ hδ = δ.toLinearMap ∘ₗ rightInverseSeries sdr δ hδ := by
  symm
  refine comp_neumannInv_eq hδ.comp_comm.neg hδ.neg δ.toLinearMap ?_
  simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_assoc]

/-- Left recursive equation: `S = δ - δ h S`. -/
theorem perturbationSeries_eq_sub_left :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ := by
  have h : (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ perturbationSeries sdr δ hδ =
      δ.toLinearMap := by
    rw [perturbationSeries, ← LinearMap.comp_assoc, one_add_comp_leftInverseSeries,
      LinearMap.id_comp]
  rw [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_assoc] at h
  exact eq_sub_of_add_eq h

/-- Right recursive equation: `S = δ - S h δ`. -/
theorem perturbationSeries_eq_sub_right :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap := by
  have h : perturbationSeries sdr δ hδ ∘ₗ (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) =
      δ.toLinearMap := by
    rw [perturbationSeries_eq_right, LinearMap.comp_assoc, rightInverseSeries_comp_one_add,
      LinearMap.comp_id]
  rw [LinearMap.comp_add, LinearMap.comp_id] at h
  exact eq_sub_of_add_eq h

/-- Explicit finite-sum formula for `S x` once `(δ h)^n (δ x) = 0`. -/
theorem perturbationSeries_apply_eq_sum {x : A.V} {n : ℕ}
    (hn : ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) (δ.toLinearMap x) = 0) :
    perturbationSeries sdr δ hδ x =
      ∑ i ∈ Finset.range n,
        ((-1 : ℤ) ^ i) • (((δ.toLinearMap ∘ₗ sdr.homotopy) ^ i) (δ.toLinearMap x)) := by
  have hn' : ((-(δ.toLinearMap ∘ₗ sdr.homotopy)) ^ n) (δ.toLinearMap x) = 0 := by
    rw [neg_pow, mul_apply_eq_comp, hn, map_zero]
  have hneg : ∀ (i : ℕ) (v : A.V), ((-1 : Module.End k A.V) ^ i) v = ((-1 : ℤ) ^ i) • v := by
    intro i
    induction i with
    | zero => intro v; simp
    | succ i ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, one_apply_eq_self,
        pow_succ', mul_smul, neg_one_smul]
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries,
    neumannInv_apply_eq_sum hδ.neg hn']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow, mul_apply_eq_comp, hneg]

/-- The perturbation series has bidegree `(1, 0)`, matching `A.d`. -/
theorem perturbationSeries_bidegree {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    perturbationSeries sdr δ hδ x ∈ A.deg (h + 1) q := by
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries]
  refine neumannInv_mem_of_map_mem hδ.neg (S := A.deg (h + 1) q) ?_ (δ.deg hx)
  intro y hy
  simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  refine neg_mem ?_
  have h1 : sdr.homotopy y ∈ A.deg h q := by
    simpa only [add_sub_cancel_right] using sdr.homotopy_deg hy
  exact δ.deg h1

/-- **Crainic's master identity**: `d_A S + S d_A = -S i p S`. -/
theorem perturbationSeries_d_comm :
    A.d ∘ₗ perturbationSeries sdr δ hδ + perturbationSeries sdr δ hδ ∘ₗ A.d =
      -(perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f ∘ₗ
          sdr.project.f ∘ₗ perturbationSeries sdr δ hδ) := by
  set U := leftInverseSeries sdr δ hδ
  set V := rightInverseSeries sdr δ hδ
  set S := perturbationSeries sdr δ hδ
  set D := A.d
  set Δ := δ.toLinearMap
  set H := sdr.homotopy
  have hUS : (LinearMap.id + Δ ∘ₗ H) ∘ₗ S = Δ := by
    dsimp only [S, U, Δ, H]
    rw [perturbationSeries, ← LinearMap.comp_assoc,
      one_add_comp_leftInverseSeries, LinearMap.id_comp]
  have hSV : S ∘ₗ (LinearMap.id + H ∘ₗ Δ) = Δ := by
    dsimp only [S, Δ, H]
    rw [perturbationSeries_eq_right, LinearMap.comp_assoc,
      rightInverseSeries_comp_one_add, LinearMap.comp_id]
  have hmc : D ∘ₗ Δ + Δ ∘ₗ D = -(Δ ∘ₗ Δ) := eq_neg_of_add_eq_zero_left δ.anticomm_add_sq
  have hmid : (LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ (LinearMap.id + H ∘ₗ Δ) =
      -(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ) := by
    calc (LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ (LinearMap.id + H ∘ₗ Δ)
        = (LinearMap.id + Δ ∘ₗ H) ∘ₗ D ∘ₗ (S ∘ₗ (LinearMap.id + H ∘ₗ Δ)) +
          ((LinearMap.id + Δ ∘ₗ H) ∘ₗ S) ∘ₗ D ∘ₗ (LinearMap.id + H ∘ₗ Δ) := by
          simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]; abel
      _ = (LinearMap.id + Δ ∘ₗ H) ∘ₗ D ∘ₗ Δ + Δ ∘ₗ D ∘ₗ (LinearMap.id + H ∘ₗ Δ) := by
          rw [hSV, hUS]
      _ = (D ∘ₗ Δ + Δ ∘ₗ D) + Δ ∘ₗ (H ∘ₗ D + D ∘ₗ H) ∘ₗ Δ := by
          simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
            LinearMap.comp_id, LinearMap.comp_assoc]
          abel
      _ = -(Δ ∘ₗ Δ) + Δ ∘ₗ (LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f) ∘ₗ Δ := by
          rw [hmc, add_comm (H ∘ₗ D), sdr.contract_comp]
      _ = -(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ) := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
            LinearMap.comp_assoc]
          abel
  calc D ∘ₗ S + S ∘ₗ D
      = (U ∘ₗ (LinearMap.id + Δ ∘ₗ H)) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ
          ((LinearMap.id + H ∘ₗ Δ) ∘ₗ V) := by
        rw [leftInverseSeries_comp_one_add, one_add_comp_rightInverseSeries,
          LinearMap.id_comp, LinearMap.comp_id]
    _ = U ∘ₗ ((LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ
          (LinearMap.id + H ∘ₗ Δ)) ∘ₗ V := by
        simp only [LinearMap.comp_assoc]
    _ = U ∘ₗ (-(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ)) ∘ₗ V := by rw [hmid]
    _ = -((U ∘ₗ Δ) ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ (Δ ∘ₗ V)) := by
        simp only [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc]
    _ = -(S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) := by
        dsimp only [U, V, S, Δ]
        rw [← perturbationSeries_eq_right]
        rfl

theorem perturbationSeries_d_add_sq :
    A.d ∘ₗ perturbationSeries sdr δ hδ + perturbationSeries sdr δ hδ ∘ₗ A.d +
      perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f ∘ₗ
        sdr.project.f ∘ₗ perturbationSeries sdr δ hδ = 0 := by
  rw [perturbationSeries_d_comm, neg_add_cancel]

end PerturbationSeries

/-! ### The Basic Homological Perturbation Lemma -/

section BasicPerturbationLemma

variable {A B : GComplex k}
variable (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)

/-- The transferred perturbation `δ_B = p ∘ S ∘ i` on the target complex `B`. -/
def transferredPerturbation : Perturbation B :=
  ofAnticommAddSq
    (sdr.project.f ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f)
    (fun hx => sdr.project.map_mem_deg
      (perturbationSeries_bidegree sdr δ hδ (sdr.embed.map_mem_deg hx)))
    (by
      set S := perturbationSeries sdr δ hδ
      calc B.d ∘ₗ (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) +
            (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ B.d +
            (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f)
          = (B.d ∘ₗ sdr.project.f) ∘ₗ S ∘ₗ sdr.embed.f +
            sdr.project.f ∘ₗ S ∘ₗ (sdr.embed.f ∘ₗ B.d) +
            sdr.project.f ∘ₗ (S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) ∘ₗ sdr.embed.f := by
            simp only [LinearMap.comp_assoc]
        _ = sdr.project.f ∘ₗ (A.d ∘ₗ S + S ∘ₗ A.d +
              S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) ∘ₗ sdr.embed.f := by
            rw [← sdr.project.comm, sdr.embed.comm]
            simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
        _ = 0 := by
            rw [perturbationSeries_d_add_sq, LinearMap.zero_comp, LinearMap.comp_zero])

/-- The perturbed target complex `(B, B.d + p ∘ S ∘ i)`. -/
def perturbedTarget : GComplex k :=
  perturbedSource B (transferredPerturbation sdr δ hδ)

/-- The perturbed inclusion `i' = i - h ∘ S ∘ i`. -/
def perturbedEmbed : Hom (perturbedTarget sdr δ hδ) (perturbedSource A δ) where
  f := sdr.embed.f - sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f
  comm := by
    set S := perturbationSeries sdr δ hδ
    set Δ := δ.toLinearMap
    set H := sdr.homotopy
    have hdh : A.d ∘ₗ H = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - H ∘ₗ A.d :=
      eq_sub_of_add_eq sdr.contract_comp
    have hS1 : Δ - S - Δ ∘ₗ H ∘ₗ S = 0 := by
      have h : S + Δ ∘ₗ H ∘ₗ S = Δ :=
        add_eq_of_eq_sub (perturbationSeries_eq_sub_left sdr δ hδ)
      rw [sub_sub, h, sub_self]
    have hdS : A.d ∘ₗ S = -(S ∘ₗ A.d) - S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S := by
      dsimp only [S]
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
        (by rw [← perturbationSeries_d_add_sq sdr δ hδ]; abel))
    symm
    change (A.d + Δ) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) =
      (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f)
    calc (A.d + Δ) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
        = A.d ∘ₗ sdr.embed.f + Δ ∘ₗ sdr.embed.f - (A.d ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
            Δ ∘ₗ H ∘ₗ S ∘ₗ sdr.embed.f := by
          simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
      _ = A.d ∘ₗ sdr.embed.f + (Δ - S - Δ ∘ₗ H ∘ₗ S) ∘ₗ sdr.embed.f +
            sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f +
            H ∘ₗ (A.d ∘ₗ S) ∘ₗ sdr.embed.f := by
          rw [hdh]
          simp only [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]; abel
      _ = sdr.embed.f ∘ₗ B.d + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f -
            H ∘ₗ S ∘ₗ (A.d ∘ₗ sdr.embed.f) -
            H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f := by
          rw [hS1, LinearMap.zero_comp, add_zero, hdS, ← sdr.embed.comm]
          simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_neg,
            LinearMap.neg_comp, LinearMap.comp_assoc]
          rw [sdr.embed.comm]
          abel
      _ = (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
            (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) := by
          rw [← sdr.embed.comm]
          simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
  deg_le h q x hx := by
    change sdr.embed.f x - sdr.homotopy (perturbationSeries sdr δ hδ (sdr.embed.f x)) ∈ A.deg h q
    refine sub_mem (sdr.embed.deg_le h q hx) ?_
    have h1 := perturbationSeries_bidegree sdr δ hδ (sdr.embed.deg_le h q hx)
    simpa only [add_sub_cancel_right] using sdr.homotopy_deg h1

/-- The perturbed projection `p' = p - p ∘ S ∘ h`. -/
def perturbedProject : Hom (perturbedSource A δ) (perturbedTarget sdr δ hδ) where
  f := sdr.project.f - sdr.project.f ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy
  comm := by
    set S := perturbationSeries sdr δ hδ
    set Δ := δ.toLinearMap
    set H := sdr.homotopy
    have hhd : H ∘ₗ A.d = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - A.d ∘ₗ H :=
      eq_sub_of_add_eq' sdr.contract_comp
    have hS2 : Δ - S - S ∘ₗ H ∘ₗ Δ = 0 := by
      have h : S + S ∘ₗ H ∘ₗ Δ = Δ :=
        add_eq_of_eq_sub (perturbationSeries_eq_sub_right sdr δ hδ)
      rw [sub_sub, h, sub_self]
    have hSd : S ∘ₗ A.d = -(A.d ∘ₗ S) - S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S := by
      dsimp only [S]
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
        (by rw [← perturbationSeries_d_add_sq sdr δ hδ]; abel))
    change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
      (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H)
    calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
        = sdr.project.f ∘ₗ A.d + sdr.project.f ∘ₗ Δ -
            sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ A.d) - sdr.project.f ∘ₗ S ∘ₗ H ∘ₗ Δ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
      _ = sdr.project.f ∘ₗ A.d + sdr.project.f ∘ₗ (Δ - S - S ∘ₗ H ∘ₗ Δ) +
            sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f +
            sdr.project.f ∘ₗ (S ∘ₗ A.d) ∘ₗ H := by
          rw [hhd]
          simp only [LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_assoc]; abel
      _ = B.d ∘ₗ sdr.project.f + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f -
            (sdr.project.f ∘ₗ A.d) ∘ₗ S ∘ₗ H -
            sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H := by
          rw [hS2, LinearMap.comp_zero, add_zero, hSd]
          simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_neg,
            LinearMap.neg_comp, LinearMap.comp_assoc]
          rw [sdr.project.comm]
          abel
      _ = (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
            (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) := by
          rw [sdr.project.comm]
          simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
  deg_le h q x hx := by
    refine sub_mem (sdr.project.deg_le h q hx) ?_
    have h1 : sdr.homotopy x ∈ A.deg (h - 1) q := sdr.homotopy_deg hx
    have h2 : perturbationSeries sdr δ hδ (sdr.homotopy x) ∈ A.deg h q := by
      simpa only [sub_add_cancel] using perturbationSeries_bidegree sdr δ hδ h1
    exact sdr.project.deg_le h q h2

/-- The perturbed contracting homotopy `h' = h - h ∘ S ∘ h`. -/
def perturbedHomotopy : (perturbedSource A δ).V →ₗ[k] (perturbedSource A δ).V :=
  sdr.homotopy - sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy

/-- **The Basic Homological Perturbation Lemma** (Brown 1967, Crainic 2004):
given a special deformation retract `sdr : SpecialDeformationRetract A B` and a small
perturbation `δ` of `A`, `(perturbedProject, perturbedEmbed, perturbedHomotopy)` is a
special deformation retract from `perturbedSource A δ` to `perturbedTarget sdr δ hδ`. -/
def basicPerturbationLemma :
    SpecialDeformationRetract (perturbedSource A δ) (perturbedTarget sdr δ hδ) where
  project := perturbedProject sdr δ hδ
  embed := perturbedEmbed sdr δ hδ
  homotopy := perturbedHomotopy sdr δ hδ
  homotopy_deg {h q x} hx := by
    refine sub_mem (sdr.homotopy_deg hx) ?_
    have h1 : sdr.homotopy x ∈ A.deg (h - 1) q := sdr.homotopy_deg hx
    have h2 : perturbationSeries sdr δ hδ (sdr.homotopy x) ∈ A.deg h q := by
      simpa only [sub_add_cancel] using perturbationSeries_bidegree sdr δ hδ h1
    exact sdr.homotopy_deg h2
  project_include x := LinearMap.congr_fun
    (show (perturbedProject sdr δ hδ).f ∘ₗ (perturbedEmbed sdr δ hδ).f = LinearMap.id by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ
        (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) = LinearMap.id
      calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ
            (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
          = sdr.project.f ∘ₗ sdr.embed.f -
              (sdr.project.f ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ sdr.embed.f) +
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = LinearMap.id := by
            rw [sdr.project_comp_embed, sdr.project_comp_homotopy, sdr.homotopy_comp_embed,
              sdr.homotopy_comp_homotopy]
            simp) x
  contract x := LinearMap.congr_fun
    (show (perturbedSource A δ).d ∘ₗ perturbedHomotopy sdr δ hδ +
        perturbedHomotopy sdr δ hδ ∘ₗ (perturbedSource A δ).d =
        LinearMap.id - (perturbedEmbed sdr δ hδ).f ∘ₗ (perturbedProject sdr δ hδ).f by
      set S := perturbationSeries sdr δ hδ
      set Δ := δ.toLinearMap
      set H := sdr.homotopy
      have hdh : A.d ∘ₗ H = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - H ∘ₗ A.d :=
        eq_sub_of_add_eq sdr.contract_comp
      have hhd : H ∘ₗ A.d = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - A.d ∘ₗ H :=
        eq_sub_of_add_eq' sdr.contract_comp
      have hS1 : Δ - S - Δ ∘ₗ H ∘ₗ S = 0 := by
        have h : S + Δ ∘ₗ H ∘ₗ S = Δ :=
          add_eq_of_eq_sub (perturbationSeries_eq_sub_left sdr δ hδ)
        rw [sub_sub, h, sub_self]
      have hS2 : Δ - S - S ∘ₗ H ∘ₗ Δ = 0 := by
        have h : S + S ∘ₗ H ∘ₗ Δ = Δ :=
          add_eq_of_eq_sub (perturbationSeries_eq_sub_right sdr δ hδ)
        rw [sub_sub, h, sub_self]
      have hdS : A.d ∘ₗ S + S ∘ₗ A.d = -(S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) :=
        perturbationSeries_d_comm sdr δ hδ
      have hL : (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) =
          A.d ∘ₗ H + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
        calc (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
            = A.d ∘ₗ H + Δ ∘ₗ H - (A.d ∘ₗ H) ∘ₗ S ∘ₗ H - Δ ∘ₗ H ∘ₗ S ∘ₗ H := by
              simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
          _ = A.d ∘ₗ H + (Δ - S - Δ ∘ₗ H ∘ₗ S) ∘ₗ H +
                sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
              rw [hdh]
              simp only [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]; abel
          _ = A.d ∘ₗ H + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
              rw [hS1, LinearMap.zero_comp, add_zero]
      have hR : (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
          H ∘ₗ A.d + H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
        calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
            = H ∘ₗ A.d + H ∘ₗ Δ - H ∘ₗ S ∘ₗ (H ∘ₗ A.d) - H ∘ₗ S ∘ₗ H ∘ₗ Δ := by
              simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
          _ = H ∘ₗ A.d + H ∘ₗ (Δ - S - S ∘ₗ H ∘ₗ Δ) +
                H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
              rw [hhd]
              simp only [LinearMap.comp_sub, LinearMap.comp_id]; abel
          _ = H ∘ₗ A.d + H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
              rw [hS2, LinearMap.comp_zero, add_zero]
      change (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) + (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
        (LinearMap.id : A.V →ₗ[k] A.V) - (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
          (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H)
      calc (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) + (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
          = (A.d ∘ₗ H + H ∘ₗ A.d) + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H +
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f +
              H ∘ₗ (A.d ∘ₗ S + S ∘ₗ A.d) ∘ₗ H := by
            rw [hL, hR]
            simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]; abel
        _ = (LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f) +
              sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H +
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f -
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H := by
            rw [sdr.contract_comp, hdS]
            simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_assoc]; abel
        _ = LinearMap.id - (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
              (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel) x
  side_hh x := LinearMap.congr_fun
    (show perturbedHomotopy sdr δ hδ ∘ₗ perturbedHomotopy sdr δ hδ = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (H - H ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H) = 0
      calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
          = H ∘ₗ H - (H ∘ₗ H) ∘ₗ S ∘ₗ H - H ∘ₗ S ∘ₗ (H ∘ₗ H) +
              H ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ H := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.homotopy_comp_homotopy]; simp) x
  side_hi x := LinearMap.congr_fun
    (show perturbedHomotopy sdr δ hδ ∘ₗ (perturbedEmbed sdr δ hδ).f = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (H - H ∘ₗ S ∘ₗ H) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) = 0
      calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
          = H ∘ₗ sdr.embed.f - (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
              H ∘ₗ S ∘ₗ (H ∘ₗ sdr.embed.f) +
              H ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.homotopy_comp_embed, sdr.homotopy_comp_homotopy]; simp) x
  side_ph x := LinearMap.congr_fun
    (show (perturbedProject sdr δ hδ).f ∘ₗ perturbedHomotopy sdr δ hδ = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H) = 0
      calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
          = sdr.project.f ∘ₗ H - (sdr.project.f ∘ₗ H) ∘ₗ S ∘ₗ H -
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) +
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ H := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.project_comp_homotopy, sdr.homotopy_comp_homotopy]; simp) x

/-- The perturbed projection is a quasi-isomorphism. -/
theorem perturbedProject_quasiIso : (perturbedProject sdr δ hδ).QuasiIso :=
  (basicPerturbationLemma sdr δ hδ).toDeformationRetract.project_quasiIso

/-- The perturbed inclusion is a quasi-isomorphism. -/
theorem perturbedIncl_quasiIso : (perturbedEmbed sdr δ hδ).QuasiIso :=
  (basicPerturbationLemma sdr δ hδ).embed_quasiIso

/-- The canonical cohomology isomorphism `H(A, d_A + δ) ≃ₗ[k] H(B, d_B + p S i)`. -/
def perturbedCohomologyEquiv :
    (perturbedSource A δ).H ≃ₗ[k] (perturbedTarget sdr δ hδ).H :=
  (basicPerturbationLemma sdr δ hδ).cohomologyEquiv

end BasicPerturbationLemma

/-! ### Filtered perturbation lemma and applications -/

section Applications

variable {A B : GComplex k}

/-- An exhaustive, bounded-below increasing `ℤ`-indexed filtration on the underlying module
of a bigraded complex. -/
structure BoundedFiltration (A : GComplex k) where
  /-- The filtration pieces `F_p`. -/
  F : ℤ → Submodule k A.V
  /-- Monotonicity: `F_p ≤ F_q` for `p ≤ q`. -/
  mono : Monotone F
  /-- Exhaustivity: every vector lies in some stage `F_p`. -/
  exhaustive : ∀ x : A.V, ∃ p : ℤ, x ∈ F p
  /-- Boundedness below: some stage `F_{p₀}` is trivial. -/
  bounded_below : ∃ p₀ : ℤ, F p₀ = ⊥

/-- If a homotopy `h` preserves a bounded-below filtration `F` and a perturbation `δ` strictly
lowers `F`, then `δ` is automatically a small perturbation. -/
theorem smallPerturbation_of_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1)) :
    SmallPerturbation sdr δ := by
  have hpow : ∀ n : ℕ, ∀ p : ℤ, ∀ x ∈ F.F p,
      ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) x ∈ F.F (p - n) := by
    intro n
    induction n with
    | zero => intro p x hx; simpa using hx
    | succ n ih =>
      intro p x hx
      rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
      have h1 : sdr.homotopy (((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) x) ∈ F.F (p - n) :=
        hh (p - n) _ (ih p x hx)
      have h2 := hδF (p - n) _ h1
      simpa only [Nat.cast_succ, sub_sub] using h2
  intro x
  obtain ⟨p, hp⟩ := F.exhaustive x
  obtain ⟨p₀, hp₀⟩ := F.bounded_below
  refine ⟨(p - p₀).toNat, ?_⟩
  have hmem := hpow (p - p₀).toNat p x hp
  have hle : p - ((p - p₀).toNat : ℤ) ≤ p₀ := by omega
  have hbot : F.F (p - ((p - p₀).toNat : ℤ)) ≤ ⊥ := hp₀ ▸ F.mono hle
  exact (Submodule.mem_bot k).mp (hbot hmem)

/-- Under the filtration hypotheses, the perturbation series `S` strictly lowers filtration. -/
theorem perturbationSeries_mem_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1))
    {p : ℤ} {x : A.V} (hx : x ∈ F.F p) :
    perturbationSeries sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF) x ∈
      F.F (p - 1) := by
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries]
  refine neumannInv_mem_of_map_mem _ (S := F.F (p - 1)) ?_ (hδF p x hx)
  intro y hy
  simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  exact neg_mem (F.mono (by omega : p - 1 - 1 ≤ p - 1) (hδF (p - 1) _ (hh (p - 1) y hy)))

/-- **Filtered Basic Perturbation Lemma**: a bounded-below filtration preserved by `h` and
strictly lowered by `δ` automatically yields the perturbed special deformation retract. -/
def basicPerturbationLemmaOfFiltration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1)) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF)) :=
  basicPerturbationLemma sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF)

/-- The perturbed homotopy in the filtered perturbation lemma still preserves the filtration. -/
theorem perturbedHomotopy_mem_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1))
    {p : ℤ} {x : A.V} (hx : x ∈ F.F p) :
    (basicPerturbationLemmaOfFiltration sdr δ F hh hδF).homotopy x ∈ F.F p := by
  change sdr.homotopy x - sdr.homotopy (perturbationSeries sdr δ
    (smallPerturbation_of_filtration sdr δ F hh hδF) (sdr.homotopy x)) ∈ F.F p
  refine sub_mem (hh p x hx) ?_
  have h1 := perturbationSeries_mem_filtration sdr δ F hh hδF (hh p x hx)
  exact F.mono (by omega : p - 1 ≤ p) (hh (p - 1) _ h1)

/-! #### Zero-perturbation reduction -/

theorem smallPerturbation_zero (sdr : SpecialDeformationRetract A B) :
    SmallPerturbation sdr (zero A) := by
  simpa only [SmallPerturbation, zero, LinearMap.zero_comp] using IsLocallyNilpotent.zero

theorem perturbationSeries_zero (sdr : SpecialDeformationRetract A B) :
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) = 0 := by
  simp [perturbationSeries, zero]

theorem perturbedSource_zero (A : GComplex k) :
    perturbedSource A (zero A) = A := by
  cases A
  simp [perturbedSource, zero]

theorem perturbedTarget_zero (sdr : SpecialDeformationRetract A B) :
    perturbedTarget sdr (zero A) (smallPerturbation_zero sdr) = B := by
  cases B
  simp [perturbedTarget, perturbedSource, transferredPerturbation, ofAnticommAddSq,
    perturbationSeries_zero]

theorem basicPerturbationLemma_zero_project (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).project.f =
      sdr.project.f := by
  change sdr.project.f - sdr.project.f ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.homotopy = sdr.project.f
  rw [perturbationSeries_zero]
  simp

theorem basicPerturbationLemma_zero_embed (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).embed.f =
      sdr.embed.f := by
  change sdr.embed.f - sdr.homotopy ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.embed.f = sdr.embed.f
  rw [perturbationSeries_zero]
  simp

theorem basicPerturbationLemma_zero_homotopy (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).homotopy =
      sdr.homotopy := by
  change sdr.homotopy - sdr.homotopy ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.homotopy = sdr.homotopy
  rw [perturbationSeries_zero]
  simp

/-! #### Acyclic and contractible perturbation stability -/

/-- Any complex with a subsingleton underlying module is acyclic. -/
theorem acyclic_of_subsingleton (C : GComplex k) [Subsingleton C.V] : C.Acyclic := by
  refine acyclic_of_cycles_bound fun x _ => ⟨0, Subsingleton.elim _ _⟩

/-- If a special deformation retract has trivial target (`Subsingleton B.V`), then any small
perturbation `perturbedSource A δ` remains contractible with `h'² = 0`. -/
theorem perturbedSource_contractible_of_subsingleton [Subsingleton B.V]
    (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation sdr δ) :
    let h' := (basicPerturbationLemma sdr δ hδ).homotopy
    (∀ x, (perturbedSource A δ).d (h' x) + h' ((perturbedSource A δ).d x) = x) ∧
      (∀ x, h' (h' x) = 0) := by
  set p := basicPerturbationLemma sdr δ hδ
  refine ⟨fun x => ?_, p.side_hh⟩
  have h0 : p.project.f x = 0 := @Subsingleton.elim B.V _ _ _
  simpa only [h0, map_zero, sub_zero] using p.contract x

/-- If `sdr : SpecialDeformationRetract A B` has trivial target (`Subsingleton B.V`), then
any small perturbation `perturbedSource A δ` is acyclic. -/
theorem perturbedSource_acyclic_of_subsingleton [Subsingleton B.V]
    (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation sdr δ) :
    (perturbedSource A δ).Acyclic := by
  obtain ⟨hcon, _⟩ := perturbedSource_contractible_of_subsingleton sdr δ hδ
  refine acyclic_of_cycles_bound fun x hx => ⟨(basicPerturbationLemma sdr δ hδ).homotopy x, ?_⟩
  simpa only [hx, map_zero, add_zero] using hcon x

/-- A special contracting homotopy (`d h + h d = 1`, `h² = 0`, bidegree `(-1, 0)`) induces a
special deformation retract onto the zero complex `ofModule PUnit`. -/
def specialRetractOfContraction (h : A.V →ₗ[k] A.V)
    (hdeg : ∀ {n q : ℤ} {x : A.V}, x ∈ A.deg n q → h x ∈ A.deg (n - 1) q)
    (hcon : ∀ x, A.d (h x) + h (A.d x) = x)
    (hh : ∀ x, h (h x) = 0) :
    SpecialDeformationRetract A (ofModule (k := k) PUnit) where
  project :=
    { f := 0
      comm := by ext; exact @Subsingleton.elim PUnit _ _ _
      deg_le := fun _ _ _ _ => zero_mem _ }
  embed :=
    { f := 0
      comm := by simp
      deg_le := fun _ _ _ _ => zero_mem _ }
  homotopy := h
  homotopy_deg := hdeg
  project_include _ := @Subsingleton.elim PUnit _ _ _
  contract x := by simpa using hcon x
  side_hh := hh
  side_hi _ := by simp
  side_ph _ := @Subsingleton.elim PUnit _ _ _

/-- **Acyclic perturbation stability**: if `A` admits a special contracting homotopy `h` and
`δ ∘ h` is pointwise locally nilpotent, then `perturbedSource A δ` remains acyclic. -/
theorem perturbedSource_acyclic_of_contraction (h : A.V →ₗ[k] A.V)
    (hdeg : ∀ {n q : ℤ} {x : A.V}, x ∈ A.deg n q → h x ∈ A.deg (n - 1) q)
    (hcon : ∀ x, A.d (h x) + h (A.d x) = x)
    (hh : ∀ x, h (h x) = 0)
    (δ : Perturbation A) (hδ : IsLocallyNilpotent (δ.toLinearMap ∘ₗ h)) :
    (perturbedSource A δ).Acyclic :=
  @perturbedSource_acyclic_of_subsingleton k _ A (ofModule (k := k) PUnit)
    (inferInstanceAs (Subsingleton PUnit))
    (specialRetractOfContraction h hdeg hcon hh) δ hδ

/-! #### Transfer from arbitrary deformation retracts and Gaussian elimination -/

/-- Homological perturbation lemma starting from an arbitrary `DeformationRetract A B`
(without side conditions), via `DeformationRetract.toSpecial`. -/
def perturbationLemmaOfDeformationRetract (r : DeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation r.toSpecial δ) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget r.toSpecial δ hδ) :=
  basicPerturbationLemma r.toSpecial δ hδ

/-- When `(δ ∘ h)² = 0`, the perturbation series truncates to two terms: `S = δ - δ h δ`. -/
theorem perturbationSeries_of_sq_zero (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)
    (hsq : (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2 = 0) :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have hn : ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2) (δ.toLinearMap x) = 0 := by simp [hsq]
  rw [perturbationSeries_apply_eq_sum sdr δ hδ hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

private theorem sq_zero_of_hδh (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2 = 0 := by
  calc (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2
      = δ.toLinearMap ∘ₗ (sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy) := by
        rw [pow_two]; rfl
    _ = 0 := by rw [hhδh, LinearMap.comp_zero]

/-- **Gaussian elimination** (Bar-Natan–style 2-term reduction): if `h ∘ δ ∘ h = 0`, then
`δ` is automatically a small perturbation and the basic perturbation lemma yields a special
deformation retract with closed-form formulas
`d_B' = d_B + p δ i - p δ h δ i`, `i' = i - h δ i`, `p' = p - p δ h`, `h' = h`. -/
theorem gaussianElimination_small (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    SmallPerturbation sdr δ :=
  IsLocallyNilpotent.of_pow_eq_zero (sq_zero_of_hδh sdr δ hhδh)

/-- The closed-form Gaussian-eliminated special deformation retract when `h ∘ δ ∘ h = 0`. -/
def gaussianElimination (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget sdr δ (gaussianElimination_small sdr δ hhδh)) :=
  basicPerturbationLemma sdr δ (gaussianElimination_small sdr δ hhδh)

theorem gaussianElimination_d (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (perturbedTarget sdr δ (gaussianElimination_small sdr δ hhδh)).d =
      B.d + sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f -
        sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change B.d + sdr.project.f ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.embed.f = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  abel

theorem gaussianElimination_embed (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).embed.f =
      sdr.embed.f - sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.embed.f - sdr.homotopy ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.embed.f = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  rw [show sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f =
      (sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f by
      simp only [LinearMap.comp_assoc], hhδh]
  simp

theorem gaussianElimination_project (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).project.f =
      sdr.project.f - sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.project.f - sdr.project.f ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.homotopy = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc, hhδh, LinearMap.comp_zero, sub_zero]

theorem gaussianElimination_homotopy (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).homotopy = sdr.homotopy := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.homotopy - sdr.homotopy ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.homotopy = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc, hhδh, LinearMap.comp_zero, sub_zero]

end Applications

end Perturbation

end ExoticS4.GComplex
