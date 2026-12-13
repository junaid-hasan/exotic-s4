/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Cobracket
public import ExoticS4.Lib.ArcGroup.CobracketCocycle
public import ExoticS4.Lib.ArcGroup.Codifferential
public import ExoticS4.Lib.ArcGroup.Sl2Casimir
public import ExoticS4.Lib.ArcGroup.Laplacian
public import ExoticS4.Lib.ArcGroup.LaplacianOperators
public import ExoticS4.Lib.ArcGroup.CurrentLaplacian
public import ExoticS4.Lib.ArcGroup.WeightInverse
public import ExoticS4.Lib.ArcGroup.CurrentCohomology
public import ExoticS4.Lib.ArcGroup.RelativeVanishing
public import ExoticS4.Lib.ArcGroup.ElementaryJets
public import ExoticS4.Lib.ArcGroup.FlagGeneration
public import ExoticS4.Lib.ArcGroup.JetNormalGeneration
public import ExoticS4.Lib.ArcGroup.JetDensity
public import ExoticS4.Lib.ArcGroup.JetFaithfulFlatness

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected

/-!
# Current cohomology, finite-jet flag generation, and congruence density assembly

This pure-library assembly module collects the 15 modules of `ExoticS4/Lib/ArcGroup/`
implementing Paper X §7 (lines 4755–4826, and the characteristic-zero algebraic Lie cohomology
input to Lemma 7.9):

1. **Casimir–Euler Laplacian Identity (`CurrentLaplacianPackage`)**: combines `Cobracket`,
   `Codifferential`, `Sl2Casimir`, `Laplacian`, `LaplacianOperators`, `CurrentLaplacian`, and
   `CobracketCocycle` to establish the full algebraic Laplacian identity `d ∂ + ∂ d = 2 L_E - ½ Ω`
   on alternating forms of `PolyCurrents k = 𝔰𝔩₂[u]` vanishing on constant currents, together with
   `d`-commutation of `Δ` and `L_E`, `𝔰𝔩₂`-equivariance of `∂`, `codiff_zero_cobracket` and
   `cobracket_const` compatibility, and simplification to `Δ = 2 L_E` on relative cochains.
2. **Relative Current Acyclicity & Explicit Contracting Homotopy
   (`RelativeCurrentAcyclicityPackage`)**: combines `WeightInverse`, `CurrentCohomology`, and
   `RelativeVanishing` to promote `weightInv` to a two-sided inverse `LinearEquiv` for `L_E` on
   positive-degree relative cochains, prove weight preservation `∂ ∘ weightInv = weightInv ∘ ∂`,
   construct an explicit chain contracting homotopy `h = ½ ∂ ∘ E⁻¹` satisfying `d h + h d = id`
   on every positive-degree relative cochain space over any `ℚ`-algebra (`CharZero` field),
   deduce primitive uniqueness modulo coboundaries, split cocycle projections, compute
   `H⁰(𝔰𝔩₂[u], 𝔰𝔩₂; k) ≃ₗ[k] k`, and establish `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`.
3. **Finite-Jet Flag & Constant-Torus Generation (`FiniteJetFlagGenerationPackage`)**: unifies
   `ElementaryJets`, `FlagGeneration`, and `JetNormalGeneration` into surjectivity
   theorems onto every finite `SL₂`- and `PGL₂`-jet truncation from Iwahori flag reflection and
   constant-torus normal generation.
4. **Congruence Density, Rational Fixed-Vector Detection, and Faithful Flatness
   (`ArcJetDensityFaithfulFlatnessBridge`)**: combines `JetDensity` and `JetFaithfulFlatness`
   (together with rational loop-group comodule detection) into simultaneous finite-jet
   surjectivity, constant-torus triviality detection for rational `L⁺PGL₂`-comodules, and faithful
   flatness (plus coordinate injectivity) of the moving-wire morphism `f : L⁺PGL₂ ⟶ P`.
5. **Master Assembly (`CurrentCohomologyJetDensityMaster`)**: connects all four packages over any
   algebraically closed characteristic-zero field, alongside `ℚ`-algebra
   master theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.CurrentCohomologyJetDensityAssembly

open CategoryTheory CategoryTheory.Limits AlternatingMap Matrix
open LieAlgebra.SpecialLinear TauCeti WithConv
open TauCeti.HopfAlgebra TauCeti.LieModule.Cohomology
open ExoticS4.ArcGroup
open scoped TensorProduct MatrixGroups Polynomial PowerSeries commutatorElement

/-! ## Section 1: Casimir–Euler Laplacian Identity for `𝔰𝔩₂[u]` -/

section GenericLaplacian

variable {R L N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N]

/-- The codifferential of the zero cobracket is the zero linear map in every degree. -/
theorem codiff_zero_cobracket_eq_zero (n : ℕ) :
    codiff (0 : L →ₗ[R] L ⊗[R] L) n =
      (0 : (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N) :=
  LinearMap.ext fun ω ↦ codiff_zero_cobracket n ω

variable [LieRingModule L N] [LieModule R L N]

/-- The Laplacian of the zero cobracket vanishes identically in every degree. -/
theorem laplacian_zero_cobracket (n : ℕ) :
    laplacian (0 : L →ₗ[R] L ⊗[R] L) n =
      (0 : (L [⋀^Fin n]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N) := by
  cases n with
  | zero => rfl
  | succ n =>
    ext ω v
    simp [laplacian, codiff_zero_cobracket]

/-- The Laplacian `Δ = d ∂ + ∂ d` commutes with the Chevalley–Eilenberg differential `d` in every
degree, as a direct consequence of `d² = 0`. -/
theorem d_comp_laplacian_eq_laplacian_comp_d (δ : L →ₗ[R] L ⊗[R] L) (n : ℕ) :
    d R L N n ∘ₗ laplacian δ n = laplacian δ (n + 1) ∘ₗ d R L N n := by
  cases n with
  | zero =>
    ext ω v
    simp [laplacian, d_d]
  | succ n =>
    ext ω v
    have h1 : d R L N (n + 1) (d R L N n (codiff δ n ω)) = 0 := d_d n (codiff δ n ω)
    have h2 : d R L N (n + 2) (d R L N (n + 1) ω) = 0 := d_d (n + 1) ω
    simp [laplacian, h1, h2]

/-- Pointwise form of `d ∘ Δ = Δ ∘ d`. -/
theorem d_laplacian_apply (δ : L →ₗ[R] L ⊗[R] L) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] N) :
    d R L N n (laplacian δ n ω) = laplacian δ (n + 1) (d R L N n ω) :=
  LinearMap.congr_fun (d_comp_laplacian_eq_laplacian_comp_d δ n) ω

/-- On a cocycle `ω` of positive degree, the Laplacian reduces to the coboundary `d (∂ ω)`. -/
theorem laplacian_eq_d_codiff_of_cocycle (δ : L →ₗ[R] L ⊗[R] L) {n : ℕ}
    {ω : L [⋀^Fin (n + 1)]→ₗ[R] N} (hd : d R L N (n + 1) ω = 0) :
    laplacian δ (n + 1) ω = d R L N n (codiff δ n ω) := by
  simp [laplacian, hd]

/-- A Lie derivation `E : L →ₗ[R] L` satisfies `[L_x, L_E] = L_{E x}` on alternating forms with
trivial coefficients. -/
theorem lie_alternatingDerivation_of_derivation [LieModule.IsTrivial L N] (E : L →ₗ[R] L)
    (hE : ∀ x y : L, E ⁅x, y⁆ = ⁅E x, y⁆ + ⁅x, E y⁆) :
    ∀ (n : ℕ) (x : L) (ω : L [⋀^Fin n]→ₗ[R] N),
      ⁅x, E.alternatingDerivation ω⁆ = E.alternatingDerivation ⁅x, ω⁆ + ⁅E x, ω⁆ := by
  intro n
  induction n with
  | zero =>
    intro x ω
    have h0 : E.alternatingDerivation ω = 0 := by
      ext v
      simp [LinearMap.alternatingDerivation_apply]
    rw [h0, lie_zeroForm, lie_zeroForm, lie_zeroForm, _root_.map_zero, add_zero]
  | succ n ih =>
    intro x ω
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_lie, curryLeft_alternatingDerivation, curryLeft_alternatingDerivation,
      curryLeft_add, LinearMap.add_apply, curryLeft_alternatingDerivation, curryLeft_lie,
      curryLeft_lie, curryLeft_lie, lie_add, _root_.map_sub, ih x (ω.curryLeft y), hE x y,
      _root_.map_add]
    abel

/-- Every Lie derivation `E : L →ₗ[R] L` induces an alternating derivation `L_E` commuting with
the Chevalley–Eilenberg differential `d` for trivial coefficients. -/
theorem d_alternatingDerivation_of_derivation [LieModule.IsTrivial L N] (E : L →ₗ[R] L)
    (hE : ∀ x y : L, E ⁅x, y⁆ = ⁅E x, y⁆ + ⁅x, E y⁆) :
    ∀ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] N),
      d R L N n (E.alternatingDerivation ω) = E.alternatingDerivation (d R L N n ω) := by
  intro n
  induction n with
  | zero =>
    intro ω
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    have h0 : E.alternatingDerivation ω = 0 := by
      ext v
      simp [LinearMap.alternatingDerivation_apply]
    rw [h0, _root_.map_zero, curryLeft_zero, LinearMap.zero_apply, curryLeft_alternatingDerivation,
      curryLeft_d_zero, curryLeft_d_zero, lie_zeroForm, lie_zeroForm, _root_.map_zero, add_zero]
  | succ n ih =>
    intro ω
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_d_succ, curryLeft_alternatingDerivation, curryLeft_alternatingDerivation,
      curryLeft_d_succ, curryLeft_d_succ, _root_.map_sub, _root_.map_add,
      lie_alternatingDerivation_of_derivation E hE (n + 1) x ω, ih (ω.curryLeft x)]
    abel

end GenericLaplacian

section Sl2CurrentLaplacian

open Polynomial

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- `splitPow` vanishes on zero. -/
theorem splitPow_zero : splitPow k 0 = 0 := _root_.map_zero _

/-- `splitPow` vanishes on constants. -/
theorem splitPow_one : splitPow k 1 = 0 := by
  rw [← monomial_zero_one, splitPow_monomial]
  simp

/-- `splitPow` kills the linear polynomial `X`. -/
theorem splitPow_X : splitPow k X = 0 := by
  rw [← monomial_one_one_eq_X, splitPow_monomial]
  simp

/-- On `X²`, `splitPow` produces the single splitting `X ⊗ X`. -/
theorem splitPow_X_sq : splitPow k (X ^ 2) = X ⊗ₜ[k] X := by
  rw [X_pow_eq_monomial, splitPow_monomial]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton]
  simp [monomial_one_one_eq_X]

/-- The cobracket vanishes on every constant current `y ∈ constCurrents k`. -/
theorem cobracket_eq_zero_of_mem_constCurrents {y : PolyCurrents k}
    (hy : y ∈ constCurrents k) : cobracket k y = 0 := by
  obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
  exact cobracket_const k z

/-- The cobracket kills linear currents `u ⊗ z`. -/
theorem cobracket_linear_current (z : 𝔤) : cobracket k (X ⊗ₜ[k] z) = 0 := by
  rw [cobracket_tmul, splitPow_X, _root_.map_zero, LinearMap.zero_apply, smul_zero]

/-- Explicit evaluation of the cobracket on quadratic currents `u² ⊗ z`. -/
theorem cobracket_quad_current (z : 𝔤) :
    cobracket k (((X : k[X]) ^ 2) ⊗ₜ[k] z) =
      (2⁻¹ : k) • place k ((X : k[X]) ⊗ₜ[k] (X : k[X])) (lT k z (casimirTensor k)) := by
  rw [cobracket_tmul, splitPow_X_sq]

/-- The polynomial Euler operator `u d/du` satisfies the Leibniz rule on `k[u]`. -/
theorem eulerPoly_mul (p q : k[X]) :
    eulerPoly k (p * q) = eulerPoly k p * q + p * eulerPoly k q := by
  simp only [eulerPoly, LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_mul]
  ring

/-- The Euler operator `E = u d/du` is a Lie derivation of `PolyCurrents k = 𝔰𝔩₂[u]`. -/
theorem euler_isDerivation (x y : PolyCurrents k) :
    euler k ⁅x, y⁆ = ⁅euler k x, y⁆ + ⁅x, euler k y⁆ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_lie, _root_.map_add, h₁, h₂]
    abel
  | tmul p z =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      simp only [lie_add, _root_.map_add, h₁, h₂]
      abel
    | tmul q z' =>
      simp only [euler, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
        eulerPoly_mul, TensorProduct.add_tmul]

/-- `E = u d/du` kills constant currents. -/
theorem euler_const (z : 𝔤) : euler k ((1 : k[X]) ⊗ₜ[k] z) = 0 := by
  rw [← monomial_zero_one, euler, LinearMap.rTensor_tmul, eulerPoly_monomial]
  simp

/-- `E = u d/du` vanishes on every element of `constCurrents k`. -/
theorem euler_eq_zero_of_mem_constCurrents {y : PolyCurrents k} (hy : y ∈ constCurrents k) :
    euler k y = 0 := by
  obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
  exact euler_const k z

/-- On a pure mode `z uᵐ`, the Euler operator multiplies by its loop-rotation weight `m`. -/
theorem euler_mode (m : ℕ) (z : 𝔤) :
    euler k (monomial m (1 : k) ⊗ₜ[k] z) = (m : k) • (monomial m (1 : k) ⊗ₜ[k] z) := by
  rw [euler, LinearMap.rTensor_tmul, eulerPoly_monomial, TensorProduct.smul_tmul']

/-- On a tuple of modes `(z₁ u^{m₁}, …, zₙ u^{mₙ})`, `L_E` multiplies by the total weight
`m₁ + ⋯ + mₙ`. -/
theorem euler_alternatingDerivation_modes {n : ℕ} (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (m : Fin n → ℕ) (z : Fin n → 𝔤) :
    (euler k).alternatingDerivation ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) =
      ((∑ j, m j : ℕ) : k) • ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) := by
  rw [LinearMap.alternatingDerivation_apply]
  simp only [euler_mode, AlternatingMap.map_update_smul, Function.update_eq_self]
  rw [← Finset.sum_smul, Nat.cast_sum]

/-- The Euler derivation `L_E` commutes with the Chevalley–Eilenberg differential `d`. -/
theorem d_euler_alternatingDerivation (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    d k (PolyCurrents k) (Coeff k) n ((euler k).alternatingDerivation ω) =
      (euler k).alternatingDerivation (d k (PolyCurrents k) (Coeff k) n ω) :=
  d_alternatingDerivation_of_derivation (euler k) (euler_isDerivation k) n ω

/-- The Euler derivation `L_E` is equivariant for the constant currents `constCurrents k`. -/
theorem lie_const_euler_alternatingDerivation {n : ℕ} {y : PolyCurrents k}
    (hy : y ∈ constCurrents k) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    ⁅y, (euler k).alternatingDerivation ω⁆ = (euler k).alternatingDerivation ⁅y, ω⁆ := by
  rw [lie_alternatingDerivation_of_derivation (euler k) (euler_isDerivation k) n y ω,
    euler_eq_zero_of_mem_constCurrents k hy, zero_lie, add_zero]

/-- `L_E` preserves forms vanishing on constant currents. -/
theorem euler_mem_vanishOnConst {n : ℕ} {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k n) :
    (euler k).alternatingDerivation ω ∈ vanishOnConst k n := by
  rw [vanishOnConst, Submodule.mem_conormalForms] at hω ⊢
  intro v j hj
  rw [LinearMap.alternatingDerivation_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [euler_eq_zero_of_mem_constCurrents k hj]
    exact ω.map_update_zero v i
  · exact hω (Function.update v i (euler k (v i))) j
      (by simpa [Function.update_of_ne (Ne.symm hij)] using hj)

/-- `L_E` preserves relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)`. -/
theorem euler_mem_relativeCochains {n : ℕ} {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n) :
    (euler k).alternatingDerivation ω ∈ relativeCochains k (Coeff k) (constCurrents k) n := by
  refine mem_relativeCochains_iff.mpr ⟨?_, ?_⟩
  · intro v j hj
    have hvan := euler_mem_vanishOnConst k (mem_vanishOnConst_of_mem_relativeCochains hω)
    rw [vanishOnConst, Submodule.mem_conormalForms] at hvan
    exact hvan v j hj
  · intro y hy
    rw [lie_const_euler_alternatingDerivation k hy, (mem_relativeCochains_iff.mp hω).right y hy,
      _root_.map_zero]

/-- On any form, the codifferential `∂` anticommutes with interior product by a constant
current. -/
theorem curryLeft_currentCodiff_const {n : ℕ} {y : PolyCurrents k} (hy : y ∈ constCurrents k)
    (ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k) :
    (codiff (cobracket k) (n + 1) ω).curryLeft y =
      -codiff (cobracket k) n (ω.curryLeft y) := by
  rw [curryLeft_codiff_succ, cobracket_eq_zero_of_mem_constCurrents k hy, _root_.map_zero,
    LinearMap.zero_apply, zero_sub]

variable [CharZero k]

/-- The cobracket cocycle defect vanishes at every constant current `y ∈ constCurrents k`. -/
theorem cocycleDefect_eq_zero_of_mem_constCurrents {y : PolyCurrents k}
    (hy : y ∈ constCurrents k) : cocycleDefect (cobracket k) y = 0 := by
  obtain ⟨z, rfl⟩ := mem_constCurrents.mp hy
  exact LinearMap.ext fun x ↦ cocycleDefect_const k z x

/-- The codifferential `∂` is `constCurrents k`-equivariant on all alternating forms. -/
theorem lie_currentCodiff_const {n : ℕ} {y : PolyCurrents k} (hy : y ∈ constCurrents k)
    (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) :
    ⁅y, codiff (cobracket k) n ω⁆ = codiff (cobracket k) n ⁅y, ω⁆ := by
  rw [lie_codiff, cocycleDefect_eq_zero_of_mem_constCurrents k hy, codiff_zero_cobracket, add_zero]

/-- The adjoint Casimir endomorphism of `𝔰𝔩₂` equals `4 • id`. -/
theorem casAd_sl2_eq_four_id :
    casAd (slE k) (slF k) (slH k) (2⁻¹ : k) = (4 : k) • LinearMap.id :=
  LinearMap.ext fun z ↦ casAd_sl2 k z

/-- The adjoint Casimir endomorphism of the constant currents on `𝔰𝔩₂[u]` equals `4 • id`. -/
theorem casAd_polyCurrents_eq_four_id :
    casAd (constE k) (constF k) (constH k) (2⁻¹ : k) = (4 : k) • LinearMap.id :=
  LinearMap.ext fun x ↦ casAd_polyCurrents k x

/-- Expanded Casimir–Euler Laplacian identity on forms vanishing on constant currents:
`Δ ω = 2 L_E ω - ½ Ω ω`. -/
theorem currentLaplacian_eq_euler_sub_casimir (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) (hω : ω ∈ vanishOnConst k n) :
    laplacian (cobracket k) n ω =
      (2 : k) • (euler k).alternatingDerivation ω -
        (2⁻¹ : k) • casimirOp (constE k) (constF k) (constH k) (2⁻¹ : k) n ω := by
  simpa [currentRHS, laplacianRHS] using currentLaplacian_eq k n ω hω

/-- On relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)`, the Casimir term vanishes and the Laplacian equals
twice the Euler derivation: `Δ ω = 2 L_E ω`. -/
theorem currentLaplacian_eq_two_euler_of_relative (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n) :
    laplacian (cobracket k) n ω = (2 : k) • (euler k).alternatingDerivation ω := by
  rw [currentLaplacian_eq_euler_sub_casimir k n ω (mem_vanishOnConst_of_mem_relativeCochains hω),
    casimirOp_eq_zero_of_invariant _ (mem_relativeCochains_iff.mp hω).right, smul_zero, sub_zero]

/-- Mode evaluation of the Laplacian on relative cochains: on a tuple of modes with total weight
`w = ∑ m j`, `Δ` acts by multiplication by `2 w`. -/
theorem currentLaplacian_modes_of_relative {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n)
    (m : Fin n → ℕ) (z : Fin n → 𝔤) :
    laplacian (cobracket k) n ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) =
      (2 * ((∑ j, m j : ℕ) : k)) • ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) := by
  rw [currentLaplacian_eq_two_euler_of_relative k n ω hω, smul_apply,
    euler_alternatingDerivation_modes, smul_smul]

/-- The Laplacian preserves relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)` in every degree. -/
theorem currentLaplacian_mem_relativeCochains {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n) :
    laplacian (cobracket k) n ω ∈ relativeCochains k (Coeff k) (constCurrents k) n := by
  rw [currentLaplacian_eq_two_euler_of_relative k n ω hω]
  exact Submodule.smul_mem _ _ (euler_mem_relativeCochains k hω)

/-- Bundled Casimir–Euler Laplacian package for the polynomial current Lie algebra
`PolyCurrents k = 𝔰𝔩₂[u]` over a field `k` of characteristic zero. Unifies `cobracket`, `codiff`,
`casimirTensor` (`casAd_sl2`), `cocycleDefect`, `euler`, `casimirOp`, `laplacian`, and
`laplacianRHS` (`currentRHS`). -/
structure CurrentLaplacianPackage (k : Type) [Field k] [CharZero k] where
  /-- The cobracket `δ : 𝔰𝔩₂[u] → 𝔰𝔩₂[u] ⊗ 𝔰𝔩₂[u]`. -/
  cobracketOp : PolyCurrents k →ₗ[k] PolyCurrents k ⊗[k] PolyCurrents k
  /-- The degree-`-1` codifferential `∂` induced by `δ`. -/
  codiffOp : (n : ℕ) → (PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) →ₗ[k]
    PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k
  /-- The Casimir tensor `t = e ⊗ f + f ⊗ e + ½ h ⊗ h` of `𝔰𝔩₂`. -/
  casimir : sl (Fin 2) k ⊗[k] sl (Fin 2) k
  /-- The Euler derivation `E = u d/du` on `𝔰𝔩₂[u]`. -/
  eulerOp : PolyCurrents k →ₗ[k] PolyCurrents k
  /-- The Casimir operator `Ω = L_e L_f + L_f L_e + ½ L_h²` on `n`-forms. -/
  casimirMap : (n : ℕ) → (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
    PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k
  /-- The Laplacian `Δ = d ∂ + ∂ d` on `n`-forms. -/
  laplacianOp : (n : ℕ) → (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
    PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k
  /-- The right-hand side `T = 2 L_E - ½ Ω` on `n`-forms. -/
  rhsOp : (n : ℕ) → (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k]
    PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k
  /-- Agreement of `cobracketOp` with `cobracket k`. -/
  cobracketOp_eq : cobracketOp = cobracket k
  /-- Agreement of `codiffOp` with `codiff (cobracket k)`. -/
  codiffOp_eq : ∀ n, codiffOp n = codiff (cobracket k) n
  /-- Agreement of `casimir` with `casimirTensor k`. -/
  casimir_eq : casimir = casimirTensor k
  /-- Agreement of `eulerOp` with `euler k`. -/
  eulerOp_eq : eulerOp = euler k
  /-- Agreement of `casimirMap` with `casimirOp (constE k) (constF k) (constH k) (2⁻¹ : k)`. -/
  casimirMap_eq : ∀ n, casimirMap n = casimirOp (constE k) (constF k) (constH k) (2⁻¹ : k) n
  /-- Agreement of `laplacianOp` with `laplacian (cobracket k)`. -/
  laplacianOp_eq : ∀ n, laplacianOp n = laplacian (cobracket k) n
  /-- Agreement of `rhsOp` with `currentRHS k`. -/
  rhsOp_eq : ∀ n, rhsOp n = currentRHS k n
  /-- `δ` vanishes on constant currents (`cobracket_const`). -/
  cobracket_const_zero : ∀ z : sl (Fin 2) k, cobracketOp ((1 : k[X]) ⊗ₜ[k] z) = 0
  /-- `δ` is equivariant for constant currents (`cocycleDefect_const`). -/
  cocycleDefect_const_zero : ∀ (z : sl (Fin 2) k) (y : PolyCurrents k),
    cocycleDefect cobracketOp ((1 : k[X]) ⊗ₜ[k] z) y = 0
  /-- The codifferential of the zero cobracket vanishes (`codiff_zero_cobracket`). -/
  codiff_zero_eq : ∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k),
    codiff (0 : PolyCurrents k →ₗ[k] PolyCurrents k ⊗[k] PolyCurrents k) n ω = 0
  /-- Adjoint Casimir eigenvalue `4` on `𝔰𝔩₂` (`casAd_sl2`). -/
  casAd_eigenvalue : ∀ z : sl (Fin 2) k,
    ⁅slF k, ⁅slE k, z⁆⁆ + ⁅slE k, ⁅slF k, z⁆⁆ + (2⁻¹ : k) • ⁅slH k, ⁅slH k, z⁆⁆ = (4 : k) • z
  /-- `𝔰𝔩₂`-invariance of the Casimir tensor (`lie_casimirTensor`). -/
  casimir_invariant : ∀ z : sl (Fin 2) k, ⁅z, casimir⁆ = 0
  /-- Symmetry of the Casimir tensor (`comm_casimirTensor`). -/
  casimir_symmetric : TensorProduct.comm k _ _ casimir = casimir
  /-- Cocycle defect contraction identity (`contract₂_sTensor`). -/
  sTensor_contracts_zero : ∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k),
    ω ∈ vanishOnConst k (n + 2) → ∀ x y : PolyCurrents k, contract₂ (sTensor k x y) ω = 0
  /-- The full Casimir–Euler Laplacian identity `Δ = 2 L_E - ½ Ω` on `vanishOnConst`. -/
  laplacian_eq_rhs : ∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
    ω ∈ vanishOnConst k n → laplacianOp n ω = rhsOp n ω

namespace CurrentLaplacianPackage

/-- Canonical Casimir–Euler Laplacian package for `𝔰𝔩₂[u]` over any characteristic-zero field. -/
def canonical (k : Type) [Field k] [CharZero k] : CurrentLaplacianPackage k where
  cobracketOp := cobracket k
  codiffOp := codiff (cobracket k)
  casimir := casimirTensor k
  eulerOp := euler k
  casimirMap := casimirOp (constE k) (constF k) (constH k) (2⁻¹ : k)
  laplacianOp := laplacian (cobracket k)
  rhsOp := currentRHS k
  cobracketOp_eq := rfl
  codiffOp_eq _ := rfl
  casimir_eq := rfl
  eulerOp_eq := rfl
  casimirMap_eq _ := rfl
  laplacianOp_eq _ := rfl
  rhsOp_eq _ := rfl
  cobracket_const_zero := cobracket_const k
  cocycleDefect_const_zero := cocycleDefect_const k
  codiff_zero_eq := codiff_zero_cobracket
  casAd_eigenvalue := casAd_sl2 k
  casimir_invariant := lie_casimirTensor k
  casimir_symmetric := comm_casimirTensor k
  sTensor_contracts_zero _ _ hω x y := contract₂_sTensor hω x y
  laplacian_eq_rhs := currentLaplacian_eq k

/-- Every field equipped with a `ℚ`-algebra structure has characteristic zero. -/
theorem charZero_of_algebra_rat (k : Type*) [Field k] [Algebra ℚ k] : CharZero k :=
  ⟨fun m n h ↦ Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ k).injective (by simpa using h))⟩

/-- Canonical Casimir–Euler Laplacian package over any field that is a `ℚ`-algebra. -/
def ofRatAlgebra (k : Type) [Field k] [Algebra ℚ k] :
    letI : CharZero k := charZero_of_algebra_rat k
    CurrentLaplacianPackage k :=
  letI : CharZero k := charZero_of_algebra_rat k
  canonical k

variable {k : Type} [Field k] [CharZero k]

/-- Expanded Laplacian formula `Δ ω = 2 L_E ω - ½ Ω ω` on forms vanishing on constants. -/
theorem laplacian_eq_euler_sub_casimir (P : CurrentLaplacianPackage k) (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) (hω : ω ∈ vanishOnConst k n) :
    P.laplacianOp n ω =
      (2 : k) • P.eulerOp.alternatingDerivation ω - (2⁻¹ : k) • P.casimirMap n ω := by
  rw [P.laplacian_eq_rhs n ω hω, P.rhsOp_eq, P.eulerOp_eq, P.casimirMap_eq]
  rfl

/-- On relative cochains, the Casimir operator kills `ω` and `Δ ω = 2 L_E ω`. -/
theorem laplacian_eq_two_euler (P : CurrentLaplacianPackage k) (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k)
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) n) :
    P.laplacianOp n ω = (2 : k) • P.eulerOp.alternatingDerivation ω := by
  rw [P.laplacianOp_eq, P.eulerOp_eq]
  exact currentLaplacian_eq_two_euler_of_relative k n ω hω

/-- The packaged Laplacian commutes with the Chevalley–Eilenberg differential `d`. -/
theorem d_comm_laplacian (P : CurrentLaplacianPackage k) (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    d k (PolyCurrents k) (Coeff k) n (P.laplacianOp n ω) =
      P.laplacianOp (n + 1) (d k (PolyCurrents k) (Coeff k) n ω) := by
  rw [P.laplacianOp_eq, P.laplacianOp_eq]
  exact d_laplacian_apply (cobracket k) n ω

/-- The packaged codifferential preserves relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)`. -/
theorem codiff_mem_relative (P : CurrentLaplacianPackage k) {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1)) :
    P.codiffOp n ω ∈ relativeCochains k (Coeff k) (constCurrents k) n := by
  rw [P.codiffOp_eq]
  exact codiff_mem_relativeCochains hω

/-- The packaged codifferential is `constCurrents k`-equivariant on all forms. -/
theorem lie_codiff_const (P : CurrentLaplacianPackage k) {n : ℕ} {y : PolyCurrents k}
    (hy : y ∈ constCurrents k) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) :
    ⁅y, P.codiffOp n ω⁆ = P.codiffOp n ⁅y, ω⁆ := by
  rw [P.codiffOp_eq]
  exact lie_currentCodiff_const k hy ω

/-- On any relative `(n + 1)`-cocycle `ω`, `d (∂ ω) = 2 L_E ω`. -/
theorem d_codiff_eq_two_euler_of_relative_cocycle (P : CurrentLaplacianPackage k) {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω = 0) :
    d k (PolyCurrents k) (Coeff k) n (P.codiffOp n ω) =
      (2 : k) • P.eulerOp.alternatingDerivation ω := by
  rw [← P.laplacian_eq_two_euler (n + 1) ω hω, P.laplacianOp_eq, P.codiffOp_eq,
    laplacian_eq_d_codiff_of_cocycle (cobracket k) hd]

end CurrentLaplacianPackage

end Sl2CurrentLaplacian

/-! ## Section 2: Relative Current Acyclicity and Explicit Contracting Homotopy -/

section RelativeAcyclicity

open Polynomial

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- `weightInv` is additive in the form. -/
theorem weightInv_add (s n : ℕ) (ω η : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightInv k s n (ω + η) = weightInv k s n ω + weightInv k s n η :=
  ext_modes fun m z ↦ by
    simp only [add_apply, weightInv_modes, smul_add]

/-- `weightInv` is homogeneous (`k`-linear) in the form. -/
theorem weightInv_smul (s n : ℕ) (a : k) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightInv k s n (a • ω) = a • weightInv k s n ω :=
  ext_modes fun m z ↦ by
    simp only [smul_apply, weightInv_modes, smul_comm a]

/-- `weightInv` packaged as a `k`-linear endomorphism of alternating forms on `𝔰𝔩₂[u]`. -/
def weightInvLM (s n : ℕ) :
    (PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) →ₗ[k] PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k where
  toFun := weightInv k s n
  map_add' := weightInv_add k s n
  map_smul' := weightInv_smul k s n

/-- Evaluation of `weightInvLM`. -/
@[simp]
theorem weightInvLM_apply (s n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightInvLM k s n ω = weightInv k s n ω := rfl

/-- `weightInvLM` commutes with the Chevalley–Eilenberg differential `d` as linear maps. -/
theorem d_comp_weightInvLM (s n : ℕ) :
    d k (PolyCurrents k) (Coeff k) n ∘ₗ weightInvLM k s n =
      weightInvLM k s (n + 1) ∘ₗ d k (PolyCurrents k) (Coeff k) n :=
  LinearMap.ext fun ω ↦ d_weightInv k n s ω

/-- Contraction with a placed monomial tensor `(u^p ⊗ a) ⊗ (u^q ⊗ b)` shifts the weight
parameter of `weightInv` by `p + q`. -/
theorem contract₂_place_monomial_weightInv (s n p q : ℕ) (τ : 𝔤 ⊗[k] 𝔤)
    (ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k) :
    contract₂ (place k (monomial p (1 : k) ⊗ₜ[k] monomial q (1 : k)) τ)
        (weightInv k s (n + 2) ω) =
      weightInv k (s + (p + q)) n
        (contract₂ (place k (monomial p (1 : k) ⊗ₜ[k] monomial q (1 : k)) τ) ω) := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b =>
    rw [place_tmul_tmul, contract₂_tmul, contract₂_tmul, curryLeft_weightInv, curryLeft_weightInv,
      add_assoc]
  | add τ₁ τ₂ h₁ h₂ =>
    rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂,
      weightInv_add]

/-- Contraction with `cobracket (uᵃ ⊗ z)` shifts the weight parameter of `weightInv` by `a`,
reflecting the fact that the cobracket preserves loop-rotation weight. -/
theorem contract₂_cobracket_mode_weightInv (s n a : ℕ) (z : 𝔤)
    (ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k) :
    contract₂ (cobracket k (monomial a (1 : k) ⊗ₜ[k] z)) (weightInv k s (n + 2) ω) =
      weightInv k (s + a) n (contract₂ (cobracket k (monomial a (1 : k) ⊗ₜ[k] z)) ω) := by
  rw [cobracket_tmul, splitPow_monomial, _root_.map_sum, LinearMap.sum_apply, _root_.map_smul,
    _root_.map_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, weightInv_smul]
  congr 1
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      weightInv k (s + a) n (∑ i ∈ S, f i) = ∑ i ∈ S, weightInv k (s + a) n (f i) :=
    fun S f ↦ _root_.map_sum (weightInvLM k (s + a) n) f S
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [contract₂_place_monomial_weightInv, Nat.add_sub_cancel' (Finset.mem_Ico.mp hi).2.le]

/-- **Weight-preservation of the codifferential**: `∂` commutes with `weightInv` in every degree
and for every weight shift `s`. -/
theorem codiff_weightInv :
    ∀ (n s : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k),
      codiff (cobracket k) n (weightInv k s (n + 1) ω) =
        weightInv k s n (codiff (cobracket k) n ω) := by
  intro n
  induction n with
  | zero =>
    intro s ω
    rw [codiff_zero, codiff_zero, weightInv_zero]
  | succ n ih =>
    intro s ω
    refine ext_curryLeft_modes fun a z ↦ ?_
    rw [curryLeft_codiff_succ, curryLeft_weightInv, curryLeft_weightInv, curryLeft_codiff_succ,
      contract₂_cobracket_mode_weightInv, ih, weightInv_sub]

/-- Left-inverse property of `weightInv 0` for the Euler derivation `L_E` on forms of positive
degree vanishing on constant currents. -/
theorem weightInv_euler [CharZero k] (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hω : ω ∈ vanishOnConst k (n + 1)) :
    weightInv k 0 (n + 1) ((euler k).alternatingDerivation ω) = ω := by
  refine ext_modes fun m z ↦ ?_
  rw [weightInv_modes, euler_alternatingDerivation_modes, zero_add]
  by_cases h0 : ∑ j, m j = 0
  · have hm : m 0 = 0 := (Finset.sum_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    rw [vanishOnConst, Submodule.mem_conormalForms] at hω
    have hz : (monomial (m 0) (1 : k) ⊗ₜ[k] z 0 : PolyCurrents k) ∈ constCurrents k :=
      ⟨z 0, by rw [hm, monomial_zero_one]; rfl⟩
    rw [hω _ 0 (by simpa using hz), smul_zero, smul_zero]
  · rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0), one_smul]

/-- Characterization of `weightInv 0` as the unique inverse to `L_E` on `vanishOnConst`. -/
theorem euler_eq_iff_eq_weightInv [CharZero k] (n : ℕ)
    {ω η : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ vanishOnConst k (n + 1)) (hη : η ∈ vanishOnConst k (n + 1)) :
    (euler k).alternatingDerivation η = ω ↔ η = weightInv k 0 (n + 1) ω := by
  constructor
  · rintro rfl
    exact (weightInv_euler k n η hη).symm
  · rintro rfl
    exact euler_weightInv k n ω hω

/-- On positive-degree relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)`, the Euler derivation `L_E` is a
linear automorphism with explicit inverse `weightInv 0`. -/
def eulerRelativeEquiv [CharZero k] (n : ℕ) :
    relativeCochains k (Coeff k) (constCurrents k) (n + 1) ≃ₗ[k]
      relativeCochains k (Coeff k) (constCurrents k) (n + 1) where
  toFun ω := ⟨(euler k).alternatingDerivation ω.val, euler_mem_relativeCochains k ω.property⟩
  map_add' _ _ := Subtype.ext (_root_.map_add _ _ _)
  map_smul' _ _ := Subtype.ext (_root_.map_smul _ _ _)
  invFun ω := ⟨weightInv k 0 (n + 1) ω.val, weightInv_mem_relativeCochains ω.property⟩
  left_inv ω := Subtype.ext
    (weightInv_euler k n ω.val (mem_vanishOnConst_of_mem_relativeCochains ω.property))
  right_inv ω := Subtype.ext
    (euler_weightInv k n ω.val (mem_vanishOnConst_of_mem_relativeCochains ω.property))

/-- The explicit degree-`-1` contracting homotopy `h = ½ ∂ ∘ E⁻¹` on positive-degree alternating
forms of `𝔰𝔩₂[u]`. -/
def contractingHomotopy (n : ℕ) :
    (PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) →ₗ[k]
      PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k :=
  (2 : k)⁻¹ • (codiff (cobracket k) n ∘ₗ weightInvLM k 0 (n + 1))

/-- Explicit evaluation formula for `contractingHomotopy`. -/
theorem contractingHomotopy_apply (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) :
    contractingHomotopy k n ω =
      (2 : k)⁻¹ • codiff (cobracket k) n (weightInv k 0 (n + 1) ω) := rfl

/-- Because `∂` and `weightInv` commute, `h = ½ ∂ ∘ E⁻¹ = ½ E⁻¹ ∘ ∂` in every degree. -/
theorem contractingHomotopy_eq_weightInv_codiff (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) :
    contractingHomotopy k n ω =
      (2 : k)⁻¹ • weightInv k 0 n (codiff (cobracket k) n ω) := by
  rw [contractingHomotopy_apply, codiff_weightInv]

/-- In degree `1`, the contracting homotopy vanishes (matching `codiff_zero`). -/
@[simp]
theorem contractingHomotopy_zero (ω : PolyCurrents k [⋀^Fin 1]→ₗ[k] Coeff k) :
    contractingHomotopy k 0 ω = 0 := by
  simp [contractingHomotopy_apply]

/-- The relative Chevalley–Eilenberg differential restricted to `relativeCochains`. -/
abbrev relativeD (n : ℕ) :
    relativeCochains k (Coeff k) (constCurrents k) n →ₗ[k]
      relativeCochains k (Coeff k) (constCurrents k) (n + 1) :=
  cochainSubcomplexD (relativeCochains k (Coeff k) (constCurrents k))
    (fun _ _ ↦ d_mem_relativeCochains) n

/-- Coercion of `relativeD` to the ambient Chevalley–Eilenberg differential `d`. -/
theorem coe_relativeD (n : ℕ) (ω : relativeCochains k (Coeff k) (constCurrents k) n) :
    (relativeD k n ω).val = d k (PolyCurrents k) (Coeff k) n ω.val :=
  coe_cochainSubcomplexD (relativeCochains k (Coeff k) (constCurrents k))
    (fun _ _ ↦ d_mem_relativeCochains) ω

/-- On `0`-forms with trivial coefficients, the Chevalley–Eilenberg differential vanishes. -/
theorem d_zero_eq_zero_on_polyCurrents (θ : PolyCurrents k [⋀^Fin 0]→ₗ[k] Coeff k) :
    d k (PolyCurrents k) (Coeff k) 0 θ = 0 :=
  (d_zero_eq_zero_iff θ).mpr fun x ↦ LieModule.IsTrivial.trivial x (θ ![])

/-- The degree-`0` relative differential is identically zero. -/
theorem relativeD_zero_eq_zero : relativeD k 0 = 0 :=
  LinearMap.ext fun θ ↦ Subtype.ext <|
    (coe_cochainSubcomplexD (relativeCochains k (Coeff k) (constCurrents k))
      (fun _ _ ↦ d_mem_relativeCochains) θ).trans (d_zero_eq_zero_on_polyCurrents k θ.val)

/-- Degree-`0` relative cohomology of `(𝔰𝔩₂[u], 𝔰𝔩₂)` with trivial coefficients is canonically
isomorphic to the base field `k`. -/
def relativeCohomologyZeroEquivField :
    relativeCohomology k (Coeff k) (constCurrents k) 0 ≃ₗ[k] k :=
  (relativeCohomologyZeroEquiv k (Coeff k) (constCurrents k)).trans
    { toFun := fun m ↦ (TrivialLieModule.equiv k (PolyCurrents k) k) m.val
      map_add' := fun _ _ ↦ _root_.map_add _ _ _
      map_smul' := fun _ _ ↦ _root_.map_smul _ _ _
      invFun := fun c ↦ ⟨(TrivialLieModule.equiv k (PolyCurrents k) k).symm c,
        (LieModule.mem_maxTrivSubmodule k (PolyCurrents k) (Coeff k) _).mpr
          fun x ↦ LieModule.IsTrivial.trivial x _⟩
      left_inv := fun m ↦ Subtype.ext
        ((TrivialLieModule.equiv k (PolyCurrents k) k).symm_apply_apply m.val)
      right_inv := fun c ↦ (TrivialLieModule.equiv k (PolyCurrents k) k).apply_symm_apply c }

variable [CharZero k]

/-- The contracting homotopy preserves relative cochains of `(𝔰𝔩₂[u], 𝔰𝔩₂)`. -/
theorem contractingHomotopy_mem_relativeCochains {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1)) :
    contractingHomotopy k n ω ∈ relativeCochains k (Coeff k) (constCurrents k) n :=
  Submodule.smul_mem _ _ (codiff_mem_relativeCochains (weightInv_mem_relativeCochains hω))

/-- The explicit contracting homotopy restricted to positive-degree relative cochains. -/
def relativeContractingHomotopy (n : ℕ) :
    relativeCochains k (Coeff k) (constCurrents k) (n + 1) →ₗ[k]
      relativeCochains k (Coeff k) (constCurrents k) n where
  toFun ω := ⟨contractingHomotopy k n ω.val, contractingHomotopy_mem_relativeCochains k ω.property⟩
  map_add' _ _ := Subtype.ext (_root_.map_add _ _ _)
  map_smul' _ _ := Subtype.ext (_root_.map_smul _ _ _)

/-- **Explicit chain contracting homotopy identity**: on every positive-degree relative cochain
`ω` of `(𝔰𝔩₂[u], 𝔰𝔩₂)`, `d (h ω) + h (d ω) = ω`. -/
theorem d_contractingHomotopy_add_contractingHomotopy_d (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1)) :
    d k (PolyCurrents k) (Coeff k) n (contractingHomotopy k n ω) +
        contractingHomotopy k (n + 1) (d k (PolyCurrents k) (Coeff k) (n + 1) ω) = ω := by
  set η := weightInv k 0 (n + 1) ω
  have hηrel : η ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1) :=
    weightInv_mem_relativeCochains hω
  have hlap : laplacian (cobracket k) (n + 1) η = (2 : k) • ω := by
    rw [currentLaplacian_eq_two_euler_of_relative k (n + 1) η hηrel,
      euler_weightInv k n ω (mem_vanishOnConst_of_mem_relativeCochains hω)]
  have h1 : d k (PolyCurrents k) (Coeff k) n (contractingHomotopy k n ω) =
      (2 : k)⁻¹ • d k (PolyCurrents k) (Coeff k) n (codiff (cobracket k) n η) := by
    rw [contractingHomotopy_apply, _root_.map_smul]
  have h2 : contractingHomotopy k (n + 1) (d k (PolyCurrents k) (Coeff k) (n + 1) ω) =
      (2 : k)⁻¹ • codiff (cobracket k) (n + 1) (d k (PolyCurrents k) (Coeff k) (n + 1) η) := by
    rw [contractingHomotopy_apply, ← d_weightInv]
  rw [h1, h2, ← smul_add]
  change (2 : k)⁻¹ • laplacian (cobracket k) (n + 1) η = ω
  rw [hlap, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Operator form of the contracting homotopy identity on relative cochains:
`d_n ∘ h_n + h_{n+1} ∘ d_{n+1} = id` for all `n : ℕ`. -/
theorem relativeD_comp_homotopy_add (n : ℕ) :
    relativeD k n ∘ₗ relativeContractingHomotopy k n +
        relativeContractingHomotopy k (n + 1) ∘ₗ relativeD k (n + 1) =
      LinearMap.id := by
  refine LinearMap.ext fun ω ↦ Subtype.ext ?_
  simpa [relativeContractingHomotopy, coe_relativeD] using
    d_contractingHomotopy_add_contractingHomotopy_d k n ω.val ω.property

/-- Every relative `(n + 1)`-cocycle `ω` admits the canonical primitive `h ω` with `d (h ω) = ω`. -/
theorem d_contractingHomotopy_of_cocycle {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω = 0) :
    d k (PolyCurrents k) (Coeff k) n (contractingHomotopy k n ω) = ω := by
  have h := d_contractingHomotopy_add_contractingHomotopy_d k n ω hω
  rwa [hd, _root_.map_zero, add_zero] at h

/-- **Primitive uniqueness modulo coboundaries**: any two relative primitives `θ₁, θ₂` of the
same `(n + 2)`-form `ω` differ by the explicit relative coboundary `d (h (θ₁ - θ₂))`. -/
theorem primitive_unique_mod_coboundaries {n : ℕ}
    {ω : PolyCurrents k [⋀^Fin (n + 2)]→ₗ[k] Coeff k}
    {θ₁ θ₂ : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k}
    (hθ₁ : θ₁ ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hθ₂ : θ₂ ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd₁ : d k (PolyCurrents k) (Coeff k) (n + 1) θ₁ = ω)
    (hd₂ : d k (PolyCurrents k) (Coeff k) (n + 1) θ₂ = ω) :
    contractingHomotopy k n (θ₁ - θ₂) ∈ relativeCochains k (Coeff k) (constCurrents k) n ∧
      θ₁ - θ₂ = d k (PolyCurrents k) (Coeff k) n (contractingHomotopy k n (θ₁ - θ₂)) := by
  have hsub : θ₁ - θ₂ ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1) :=
    Submodule.sub_mem _ hθ₁ hθ₂
  have hdsub : d k (PolyCurrents k) (Coeff k) (n + 1) (θ₁ - θ₂) = 0 := by
    rw [_root_.map_sub, hd₁, hd₂, sub_self]
  exact ⟨contractingHomotopy_mem_relativeCochains k hsub,
    (d_contractingHomotopy_of_cocycle k hsub hdsub).symm⟩

/-- Exactness of the relative Chevalley–Eilenberg complex in every positive degree as equality
of kernel and range. -/
theorem ker_relativeD_eq_range_relativeD (n : ℕ) :
    LinearMap.ker (relativeD k (n + 1)) = LinearMap.range (relativeD k n) := by
  apply le_antisymm
  · intro ω hω
    refine ⟨relativeContractingHomotopy k n ω, ?_⟩
    have h := LinearMap.congr_fun (relativeD_comp_homotopy_add k n) ω
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp hω, _root_.map_zero, add_zero] at h
    exact h
  · rintro _ ⟨θ, rfl⟩
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    simp [d_d]

/-- Categorical exactness of the relative Chevalley–Eilenberg complex at every positive degree. -/
theorem relativeCochainComplex_exactAt (n : ℕ) :
    (relativeCochainComplex k (Coeff k) (constCurrents k)).ExactAt (n + 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (relativeCurrentCohomologyVanishes k n)

/-- The cocycle projection `p = d ∘ h` on relative `(n + 1)`-cochains. -/
def relativeCocycleProj (n : ℕ) :
    relativeCochains k (Coeff k) (constCurrents k) (n + 1) →ₗ[k]
      relativeCochains k (Coeff k) (constCurrents k) (n + 1) :=
  relativeD k n ∘ₗ relativeContractingHomotopy k n

/-- Every element in the image of `relativeCocycleProj` is a cocycle (`d ∘ p = 0`). -/
theorem relativeD_comp_cocycleProj (n : ℕ) :
    relativeD k (n + 1) ∘ₗ relativeCocycleProj k n = 0 := by
  refine LinearMap.ext fun ω ↦ Subtype.ext ?_
  simp [relativeCocycleProj, d_d]

/-- The cocycle projection `p = d ∘ h` is idempotent (`p² = p`). -/
theorem relativeCocycleProj_idempotent (n : ℕ) :
    relativeCocycleProj k n ∘ₗ relativeCocycleProj k n = relativeCocycleProj k n := by
  ext ω v
  have h := LinearMap.congr_fun (relativeD_comp_homotopy_add k n) (relativeCocycleProj k n ω)
  have hd0 : relativeD k (n + 1) (relativeCocycleProj k n ω) = 0 :=
    LinearMap.congr_fun (relativeD_comp_cocycleProj k n) ω
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hd0, _root_.map_zero,
    add_zero] at h
  exact congrArg (fun η : relativeCochains k (Coeff k) (constCurrents k) (n + 1) ↦ η.val v) h

/-- The image of `relativeCocycleProj k n` is precisely the cocycle submodule
`ker (relativeD k (n + 1))`. -/
theorem range_relativeCocycleProj_eq_ker (n : ℕ) :
    LinearMap.range (relativeCocycleProj k n) = LinearMap.ker (relativeD k (n + 1)) := by
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (relativeD_comp_cocycleProj k n) ω)
  · intro ω hω
    refine ⟨ω, ?_⟩
    have h := LinearMap.congr_fun (relativeD_comp_homotopy_add k n) ω
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [LinearMap.mem_ker.mp hω, _root_.map_zero, add_zero] at h
    exact h

/-- Bundled relative current acyclicity package for `(𝔰𝔩₂[u], 𝔰𝔩₂)` over any characteristic-zero
field `k`, providing the explicit contracting homotopy `h = ½ ∂ ∘ E⁻¹`, exactness, primitive
uniqueness modulo coboundaries, cocycle projection splitting, `H⁰ ≃ₗ[k] k`, and
`H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`. -/
structure RelativeCurrentAcyclicityPackage (k : Type) [Field k] [CharZero k] where
  /-- The underlying Casimir–Euler Laplacian package. -/
  laplacianPkg : CurrentLaplacianPackage k
  /-- The explicit contracting homotopy on positive-degree relative cochains. -/
  homotopy : (n : ℕ) →
    relativeCochains k (Coeff k) (constCurrents k) (n + 1) →ₗ[k]
      relativeCochains k (Coeff k) (constCurrents k) n
  /-- Agreement of `homotopy` with `relativeContractingHomotopy k`. -/
  homotopy_eq : ∀ n, homotopy n = relativeContractingHomotopy k n
  /-- Chain contracting homotopy identity `d h + h d = id` in every positive degree. -/
  homotopy_identity : ∀ n,
    relativeD k n ∘ₗ homotopy n + homotopy (n + 1) ∘ₗ relativeD k (n + 1) = LinearMap.id
  /-- Exactness in every positive degree (`ker d_{n+1} = range d_n`). -/
  ker_eq_range : ∀ n,
    LinearMap.ker (relativeD k (n + 1)) = LinearMap.range (relativeD k n)
  /-- Categorical exactness of the relative cochain complex in every positive degree. -/
  exactAt_pos : ∀ n,
    (relativeCochainComplex k (Coeff k) (constCurrents k)).ExactAt (n + 1)
  /-- Vanishing of relative cohomology in all positive degrees: `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`. -/
  vanishing : RelativeCurrentCohomologyVanishes k
  /-- Degree-zero cohomology identification `H⁰(𝔰𝔩₂[u], 𝔰𝔩₂; k) ≃ₗ[k] k`. -/
  cohomologyZeroEquiv : relativeCohomology k (Coeff k) (constCurrents k) 0 ≃ₗ[k] k

namespace RelativeCurrentAcyclicityPackage

/-- Canonical relative acyclicity package over any field of characteristic zero. -/
def canonical (k : Type) [Field k] [CharZero k] : RelativeCurrentAcyclicityPackage k where
  laplacianPkg := CurrentLaplacianPackage.canonical k
  homotopy := relativeContractingHomotopy k
  homotopy_eq _ := rfl
  homotopy_identity := relativeD_comp_homotopy_add k
  ker_eq_range := ker_relativeD_eq_range_relativeD k
  exactAt_pos := relativeCochainComplex_exactAt k
  vanishing := relativeCurrentCohomologyVanishes k
  cohomologyZeroEquiv := relativeCohomologyZeroEquivField k

/-- Canonical relative acyclicity package over any field equipped with a `ℚ`-algebra structure. -/
def ofRatAlgebra (k : Type) [Field k] [Algebra ℚ k] :
    letI : CharZero k := CurrentLaplacianPackage.charZero_of_algebra_rat k
    RelativeCurrentAcyclicityPackage k :=
  letI : CharZero k := CurrentLaplacianPackage.charZero_of_algebra_rat k
  canonical k

variable {k : Type} [Field k] [CharZero k]

/-- Explicit primitive extraction for every positive-degree relative cocycle via `A.homotopy`. -/
theorem exists_explicit_primitive (A : RelativeCurrentAcyclicityPackage k) (n : ℕ)
    (ω : relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd : relativeD k (n + 1) ω = 0) :
    relativeD k n (A.homotopy n ω) = ω := by
  have h := LinearMap.congr_fun (A.homotopy_identity n) ω
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hd, _root_.map_zero,
    add_zero] at h
  exact h

/-- Any two relative `(n + 1)`-primitives of the same `(n + 2)`-form differ by the explicit
coboundary `d (A.homotopy n (θ₁ - θ₂))`. -/
theorem primitive_diff_is_coboundary (A : RelativeCurrentAcyclicityPackage k) (n : ℕ)
    (θ₁ θ₂ : relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (heq : relativeD k (n + 1) θ₁ = relativeD k (n + 1) θ₂) :
    θ₁ - θ₂ = relativeD k n (A.homotopy n (θ₁ - θ₂)) :=
  (A.exists_explicit_primitive n (θ₁ - θ₂) (by rw [_root_.map_sub, heq, sub_self])).symm

/-- Existence of a relative cochain primitive in raw alternating-form terms. -/
theorem exists_relative_primitive (A : RelativeCurrentAcyclicityPackage k) (n : ℕ)
    (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hω : ω ∈ relativeCochains k (Coeff k) (constCurrents k) (n + 1))
    (hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω = 0) :
    ∃ θ ∈ relativeCochains k (Coeff k) (constCurrents k) n,
      d k (PolyCurrents k) (Coeff k) n θ = ω := by
  have h := A.exists_explicit_primitive n ⟨ω, hω⟩ (Subtype.ext (by simp [hd]))
  exact ⟨(A.homotopy n ⟨ω, hω⟩).val, (A.homotopy n ⟨ω, hω⟩).property,
    by simpa using congrArg Subtype.val h⟩

/-- Every positive-degree relative cohomology object `H^{n+1}(𝔰𝔩₂[u], 𝔰𝔩₂; k)` is zero. -/
theorem isZero_cohomology_pos (A : RelativeCurrentAcyclicityPackage k) (n : ℕ) :
    IsZero (relativeCohomology k (Coeff k) (constCurrents k) (n + 1)) :=
  A.vanishing n

end RelativeCurrentAcyclicityPackage

end RelativeAcyclicity

/-! ## Section 3: Finite-Jet Flag Generation and Constant-Torus Normal Generation -/

section FiniteJetGeneration

open PowerSeries

/-- Entrywise reduction of determinant-one two-by-two arc matrices to order `N`. -/
def slMatrixJet (R : Type*) [CommRing R] (N : ℕ) :
    SL(2, R⟦X⟧) →* SL(2, AdjoinRoot (Polynomial.X ^ N : R[X])) :=
  SpecialLinearGroup.map (PowerSeries.jet R N).toRingHom

/-- `slMatrixJet` sends a transvection to the jet of that transvection. -/
theorem slMatrixJet_transvection {R : Type*} [CommRing R] (N : ℕ) {i j : Fin 2} (hij : i ≠ j)
    (t : R⟦X⟧) :
    slMatrixJet R N (SpecialLinearGroup.transvection hij t) =
      SpecialLinearGroup.transvection hij (PowerSeries.jet R N t) := by
  apply Subtype.ext
  ext p q
  change (PowerSeries.jet R N).toRingHom
      ((1 : Matrix (Fin 2) (Fin 2) R⟦X⟧) p q + Matrix.single i j t p q) =
    (1 : Matrix (Fin 2) (Fin 2) (AdjoinRoot (Polynomial.X ^ N : R[X]))) p q +
      Matrix.single i j (PowerSeries.jet R N t) p q
  simp only [Matrix.one_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

/-- `slMatrixJet` is compatible with the inclusion `SL₂ → GL₂` and `matrixJet`. -/
theorem toGL_slMatrixJet {R : Type*} [CommRing R] (N : ℕ) (g : SL(2, R⟦X⟧)) :
    SpecialLinearGroup.toGL (slMatrixJet R N g) =
      matrixJet R N (SpecialLinearGroup.toGL g) := by
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  rfl

/-- `slMatrixJet` is surjective at every positive jet order over a commutative local ring, proved
directly from monomial transvection generation (`eq_top_of_jet_monomial_transvections`). -/
theorem slMatrixJet_surjective (R : Type*) [CommRing R] [IsLocalRing R] (N : ℕ) [NeZero N] :
    Function.Surjective (slMatrixJet R N) := by
  rw [← MonoidHom.range_eq_top]
  refine eq_top_of_jet_monomial_transvections N (slMatrixJet R N).range fun i j hij a n _ ↦ ?_
  refine ⟨SpecialLinearGroup.transvection hij (PowerSeries.C a * PowerSeries.X ^ n), ?_⟩
  rw [slMatrixJet_transvection, map_mul, map_pow, PowerSeries.jet_X]
  have hc : PowerSeries.jet R N (PowerSeries.C a) = AdjoinRoot.of _ a :=
    (PowerSeries.jet R N).commutes a
  rw [hc]

/-- `torusDiagonal` preserves multiplication of units. -/
theorem torusDiagonal_mul {R : Type*} [CommRing R] (u v : Rˣ) :
    torusDiagonal (u * v) = torusDiagonal u * torusDiagonal v := by
  apply Subtype.ext
  change !![((u * v : Rˣ) : R), 0; 0, (↑(u * v)⁻¹ : R)] =
    !![(u : R), 0; 0, (↑u⁻¹ : R)] * !![(v : R), 0; 0, (↑v⁻¹ : R)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- `torusDiagonal 1 = 1`. -/
theorem torusDiagonal_one {R : Type*} [CommRing R] : torusDiagonal (1 : Rˣ) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusDiagonal]

/-- `torusDiagonal` as a group homomorphism `Rˣ →* SL(2, R)`. -/
def torusDiagonalHom (R : Type*) [CommRing R] : Rˣ →* SL(2, R) where
  toFun := torusDiagonal
  map_one' := torusDiagonal_one
  map_mul' := torusDiagonal_mul

/-- Evaluation of `torusDiagonalHom`. -/
@[simp]
theorem torusDiagonalHom_apply {R : Type*} [CommRing R] (u : Rˣ) :
    torusDiagonalHom R u = torusDiagonal u := rfl

/-- Conjugating an upper transvection by `torusDiagonal u` scales its parameter by `u²`. -/
theorem torusDiagonal_conj_upper {R : Type*} [CommRing R] (u : Rˣ) (t : R) :
    torusDiagonal u * SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t *
        (torusDiagonal u)⁻¹ =
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one ((u : R) ^ 2 * t) := by
  have hinv : (torusDiagonal u)⁻¹ = torusDiagonal u⁻¹ := by
    rw [← torusDiagonalHom_apply, ← map_inv, torusDiagonalHom_apply]
  rw [hinv]
  have ht : (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t).val =
      !![1, t; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
  have ht' : (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
      ((u : R) ^ 2 * t)).val = !![1, (u : R) ^ 2 * t; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
  apply Subtype.ext
  change !![(u : R), 0; 0, (↑u⁻¹ : R)] *
      (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t).val *
      !![(↑u⁻¹ : R), 0; 0, (↑(u⁻¹)⁻¹ : R)] =
    (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one ((u : R) ^ 2 * t)).val
  rw [ht, ht', inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]
  ring

/-- Conjugating a lower transvection by `torusDiagonal u` scales its parameter by `(u⁻¹)²`. -/
theorem torusDiagonal_conj_lower {R : Type*} [CommRing R] (u : Rˣ) (t : R) :
    torusDiagonal u * SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t *
        (torusDiagonal u)⁻¹ =
      SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero ((↑u⁻¹ : R) ^ 2 * t) := by
  have hinv : (torusDiagonal u)⁻¹ = torusDiagonal u⁻¹ := by
    rw [← torusDiagonalHom_apply, ← map_inv, torusDiagonalHom_apply]
  rw [hinv]
  have ht : (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t).val =
      !![1, 0; t, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
  have ht' : (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
      ((↑u⁻¹ : R) ^ 2 * t)).val = !![1, 0; (↑u⁻¹ : R) ^ 2 * t, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
  apply Subtype.ext
  change !![(u : R), 0; 0, (↑u⁻¹ : R)] *
      (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t).val *
      !![(↑u⁻¹ : R), 0; 0, (↑(u⁻¹)⁻¹ : R)] =
    (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero ((↑u⁻¹ : R) ^ 2 * t)).val
  rw [ht, ht', inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]
  ring

/-- Commuting a diagonal with a lower transvection scales its parameter by `(u⁻¹)² - 1`. -/
theorem commutator_torusDiagonal_lower {R : Type*} [CommRing R] (u : Rˣ) (t : R) :
    ⁅torusDiagonal u, SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t⁆ =
      SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
        (((↑u⁻¹ : R) ^ 2 - 1) * t) := by
  rw [commutatorElement_def, torusDiagonal_conj_lower,
    SpecialLinearGroup.transvection_inv, ← SpecialLinearGroup.transvection_add]
  congr 1
  ring

/-- The standard constant Weyl element `w = !![0, -1; 1, 0]` in `SL(2, R)`. -/
def slWeyl (R : Type*) [CommRing R] : SL(2, R) :=
  ⟨!![0, -1; 1, 0], by simp⟩

/-- Conjugating an upper transvection by `slWeyl R` produces a lower transvection. -/
theorem slWeyl_conj_upper {R : Type*} [CommRing R] (t : R) :
    slWeyl R * SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (-t) *
        (slWeyl R)⁻¹ =
      SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t := by
  have hw : slWeyl R * SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (-t) =
      SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t * slWeyl R := by
    apply Subtype.ext
    change !![0, -1; 1, 0] * ((1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 0 1 (-t)) =
      ((1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 1 0 t) * !![0, -1; 1, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hw, mul_inv_cancel_right]

/-- Conjugating a lower transvection by `(slWeyl R)⁻¹` produces an upper transvection. -/
theorem slWeyl_inv_conj_lower {R : Type*} [CommRing R] (t : R) :
    (slWeyl R)⁻¹ * SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero t *
        slWeyl R =
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (-t) := by
  rw [← slWeyl_conj_upper t]
  group

/-- Over any commutative local ring, the normal closure in `SL(2, R)` of a single diagonal
element `torusDiagonal u` with `u² - 1` a unit is the entire group `SL(2, R)`. -/
theorem sl_normalClosure_torusDiagonal {R : Type*} [CommRing R] [IsLocalRing R]
    (u : Rˣ) (hu : IsUnit ((u : R) ^ 2 - 1)) :
    Subgroup.normalClosure ({torusDiagonal u} : Set SL(2, R)) = ⊤ := by
  let H : Subgroup SL(2, R) := Subgroup.normalClosure {torusDiagonal u}
  have hH : H.Normal := inferInstance
  have hD : torusDiagonal u ∈ H := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hU (a : R) : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one a ∈ H := by
    obtain ⟨v, hv⟩ := hu
    let t := (↑v⁻¹ : R) * a
    have hc : ⁅torusDiagonal u,
        SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t⁆ ∈ H := by
      simpa only [commutatorElement_def, mul_assoc] using
        H.mul_mem hD (hH.conj_mem _ (H.inv_mem hD)
          (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one t))
    have ht : ((u : R) ^ 2 - 1) * t = a := by simp [← hv, t, ← mul_assoc]
    rwa [commutator_torusDiagonal_upper, ht] at hc
  have hL (a : R) : SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero a ∈ H := by
    rw [← slWeyl_conj_upper a]
    exact hH.conj_mem _ (hU (-a)) (slWeyl R)
  refine eq_top_of_transvections H fun i j hij a ↦ ?_
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hU a
  · exact hL a
  · exact False.elim (hij rfl)

/-- In every positive jet order over an algebraically closed field with `2 ≠ 0`, the projection
`SL₂ → PGL₂` is surjective (combining `projective_normalClosure_diagonal` with
`jet_projective_normalClosure_diagonal`). -/
theorem toPGL_jet_surjective {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (N : ℕ) [NeZero N] :
    Function.Surjective
      (SpecialLinearGroup.toPGL :
        SL(2, AdjoinRoot (Polynomial.X ^ N : k[X])) →*
          PGL(Fin 2, AdjoinRoot (Polynomial.X ^ N : k[X]))) := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let u : kˣ := Units.mk0 a ha.left
  have hu : (u : k) ^ 2 ≠ 1 := by
    change a ^ 2 ≠ 1
    intro h
    have h' : a ^ 2 = (1 : k) ^ 2 := by simpa using h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h').elim ha.right.left ha.right.right
  let uJet : (AdjoinRoot (Polynomial.X ^ N : k[X]))ˣ :=
    Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u
  have huJet : IsUnit ((uJet : AdjoinRoot (Polynomial.X ^ N : k[X])) ^ 2 - 1) := by
    change IsUnit ((algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))) (u : k) ^ 2 - 1)
    simpa only [_root_.map_sub, map_pow, map_one] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu)).map
        (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X])))
  rw [← MonoidHom.range_eq_top, ← projective_normalClosure_diagonal uJet huJet]
  exact jet_projective_normalClosure_diagonal h2 N u hu

/-- Any normal subgroup of a positive projective jet group containing the constant diagonal torus
is the entire projective jet group. -/
theorem normal_pgl_jet_eq_top_of_constant_torus {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (N : ℕ) [NeZero N]
    (K : Subgroup PGL(Fin 2, AdjoinRoot (Polynomial.X ^ N : k[X]))) [K.Normal]
    (hT : ∀ u : kˣ,
      SpecialLinearGroup.toPGL (torusDiagonal
        (Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u)) ∈ K) :
    K = ⊤ := by
  apply top_unique
  rw [← jet_projective_normalClosure_constant_torus h2 N]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨u, rfl⟩
  exact hT u

/-- Any normal subgroup of a positive `SL₂`-jet group containing the constant diagonal torus
over an algebraically closed field is the entire group. -/
theorem normal_sl_jet_eq_top_of_constant_torus {k : Type*} [Field k] [IsAlgClosed k]
    (N : ℕ) [NeZero N]
    (K : Subgroup SL(2, AdjoinRoot (Polynomial.X ^ N : k[X]))) [K.Normal]
    (hT : ∀ u : kˣ,
      torusDiagonal
        (Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u) ∈ K) :
    K = ⊤ := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let u : kˣ := Units.mk0 a ha.left
  have hu : (u : k) ^ 2 ≠ 1 := by
    change a ^ 2 ≠ 1
    intro h
    have h' : a ^ 2 = (1 : k) ^ 2 := by simpa using h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h').elim ha.right.left ha.right.right
  let uJet : (AdjoinRoot (Polynomial.X ^ N : k[X]))ˣ :=
    Units.map (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))).toMonoidHom u
  have huJet : IsUnit ((uJet : AdjoinRoot (Polynomial.X ^ N : k[X])) ^ 2 - 1) := by
    change IsUnit ((algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X]))) (u : k) ^ 2 - 1)
    simpa only [_root_.map_sub, map_pow, map_one] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu)).map
        (algebraMap k (AdjoinRoot (Polynomial.X ^ N : k[X])))
  apply top_unique
  rw [← sl_normalClosure_torusDiagonal uJet huJet]
  apply Subgroup.normalClosure_le_normal
  rintro _ rfl
  exact hT u

private lemma mul_weyl_injective {A : Type*} [CommRing A] [IsDomain A] {d : A} (hd : d ≠ 0) :
    Function.Injective (fun M : Matrix (Fin 2) (Fin 2) A ↦ M * !![0, 1; d, 0]) := by
  intro M M' h
  ext i j
  fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun B ↦ B i 1) h
  · apply mul_right_cancel₀ hd
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun B ↦ B i 0) h

/-- `SL₂`/`PGL₂` subgroup jet-surjectivity from the constant diagonal torus and
Iwahori flag reflection**: over an algebraically closed field `k`, any subgroup `H ≤ SL(2, k⟦X⟧)`
that contains the constant diagonal torus, one nonzero constant upper root, the constant Weyl
element `slWeyl`, and is stable under Iwahori flag reflection for `c : kˣ`, surjects onto every
finite `SL₂`-jet truncation (and, when `2 ≠ 0`, onto every finite `PGL₂`-jet truncation). -/
theorem sl2_and_pgl2_jet_surjective_of_torus_and_iwahori_reflection {k : Type*} [Field k]
    [IsAlgClosed k] (H : Subgroup SL(2, k⟦X⟧)) (c : kˣ) (a₀ : k) (ha₀ : a₀ ≠ 0)
    (hT : ∀ u : kˣ,
      torusDiagonal (Units.map (PowerSeries.C : k →+* k⟦X⟧).toMonoidHom u) ∈ H)
    (hroot : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (PowerSeries.C a₀) ∈ H)
    (hweyl : slWeyl k⟦X⟧ ∈ H)
    (hiwahori : ∀ g ∈ H, PowerSeries.constantCoeff (g.val 1 0) = 0 →
      ∃ g' ∈ H,
        (!![0, 1; PowerSeries.C (c : k) * PowerSeries.X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) *
            g.val =
          g'.val * !![0, 1; PowerSeries.C (c : k) * PowerSeries.X, 0]) :
    (∀ N : ℕ, H.map (slMatrixJet k (N + 1)) = ⊤) ∧
      ((2 : k) ≠ 0 → ∀ N : ℕ,
        H.map ((projectiveJet k (N + 1)).comp SpecialLinearGroup.toPGL) = ⊤) := by
  have hupper_const : ∀ a : k,
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one (PowerSeries.C a) ∈ H := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [SpecialLinearGroup.transvection_coeff_zero]
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a * a₀⁻¹) (n := 2) (by decide)
      have hr0 : r ≠ 0 := by
        intro hr0
        rw [hr0, zero_pow (by decide)] at hr
        exact mul_ne_zero ha (inv_ne_zero ha₀) hr.symm
      let u : kˣ := Units.mk0 r hr0
      let uC : k⟦X⟧ˣ := Units.map (PowerSeries.C : k →+* k⟦X⟧).toMonoidHom u
      have hconj := H.mul_mem (H.mul_mem (hT u) hroot) (H.inv_mem (hT u))
      rw [torusDiagonal_conj_upper] at hconj
      have hval : (uC : k⟦X⟧) ^ 2 * PowerSeries.C a₀ = PowerSeries.C a := by
        change PowerSeries.C r ^ 2 * PowerSeries.C a₀ = PowerSeries.C a
        rw [← map_pow, ← map_mul, hr, inv_mul_cancel_right₀ ha₀]
      rwa [hval] at hconj
  have hroots : ∀ (n : ℕ) (a : k),
      SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
          (PowerSeries.C a * PowerSeries.X ^ n) ∈ H ∧
        SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
          (PowerSeries.C a * PowerSeries.X ^ n) ∈ H := by
    intro n
    induction n with
    | zero =>
      intro a
      have hu : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
          (PowerSeries.C a * PowerSeries.X ^ 0) ∈ H := by
        simpa using hupper_const a
      have hl : SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
          (PowerSeries.C a * PowerSeries.X ^ 0) ∈ H := by
        rw [← slWeyl_conj_upper]
        have hneg : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
            (-(PowerSeries.C a * PowerSeries.X ^ 0)) ∈ H := by
          simpa [_root_.map_neg] using hupper_const (-a)
        exact H.mul_mem (H.mul_mem hweyl hneg) (H.inv_mem hweyl)
      exact ⟨hu, hl⟩
    | succ n ih =>
      have hlower_step (b : k) :
          SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
            (PowerSeries.C b * PowerSeries.X ^ (n + 1)) ∈ H := by
        have hu_prev := (ih ((↑c⁻¹ : k) * b)).left
        have hzero : PowerSeries.constantCoeff
            ((SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
              (PowerSeries.C ((↑c⁻¹ : k) * b) * PowerSeries.X ^ n)).val 1 0) = 0 := by
          simp [SpecialLinearGroup.transvection_coe]
        obtain ⟨g', hg', hrel⟩ := hiwahori _ hu_prev hzero
        have hmat : (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
            (PowerSeries.C ((↑c⁻¹ : k) * b) * PowerSeries.X ^ n)).val =
            !![1, PowerSeries.C ((↑c⁻¹ : k) * b) * PowerSeries.X ^ n; 0, 1] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
        rw [hmat, ExoticS4.weyl_conj_upper] at hrel
        have hcb : (c : k) * ((↑c⁻¹ : k) * b) = b := by simp
        rw [hcb] at hrel
        have hlower_mat :
            (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
              (PowerSeries.C b * PowerSeries.X ^ (n + 1))).val =
            !![1, 0; PowerSeries.C b * PowerSeries.X ^ (n + 1), 1] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
        have hg'_eq : g' = SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero
            (PowerSeries.C b * PowerSeries.X ^ (n + 1)) := by
          apply Subtype.ext
          have hd : PowerSeries.C (c : k) * PowerSeries.X ≠ 0 :=
            mul_ne_zero (by simp) PowerSeries.X_ne_zero
          exact mul_weyl_injective hd (by dsimp only; rw [← hrel, hlower_mat])
        exact hg'_eq ▸ hg'
      intro a
      have hl := hlower_step a
      have hu : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one
          (PowerSeries.C a * PowerSeries.X ^ (n + 1)) ∈ H := by
        have hconj := H.mul_mem (H.mul_mem (H.inv_mem hweyl) (hlower_step (-a))) hweyl
        rw [slWeyl_inv_conj_lower] at hconj
        simpa [_root_.map_neg, neg_mul, neg_neg] using hconj
      exact ⟨hu, hl⟩
  have hSL : ∀ N : ℕ, H.map (slMatrixJet k (N + 1)) = ⊤ := by
    intro N
    refine eq_top_of_jet_monomial_transvections (N + 1) (H.map (slMatrixJet k (N + 1))) ?_
    intro i j hij a n _
    have hmem : SpecialLinearGroup.transvection hij (PowerSeries.C a * PowerSeries.X ^ n) ∈ H := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact (hroots n a).left
      · exact (hroots n a).right
      · exact False.elim (hij rfl)
    refine ⟨_, hmem, ?_⟩
    rw [slMatrixJet_transvection, map_mul, map_pow, PowerSeries.jet_X]
    have hc : PowerSeries.jet k (N + 1) (PowerSeries.C a) = AdjoinRoot.of _ a :=
      (PowerSeries.jet k (N + 1)).commutes a
    rw [hc]
  refine ⟨hSL, fun h2 N ↦ ?_⟩
  have hcomm : (projectiveJet k (N + 1)).comp SpecialLinearGroup.toPGL =
      SpecialLinearGroup.toPGL.comp (slMatrixJet k (N + 1)) := by
    ext g
    change ProjGenLinGroup.map _ (ProjGenLinGroup.mk (SpecialLinearGroup.toGL g)) =
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL (slMatrixJet k (N + 1) g))
    rw [ProjGenLinGroup.map_mk, toGL_slMatrixJet]
    rfl
  rw [hcomm, ← Subgroup.map_map, hSL N,
    Subgroup.map_top_of_surjective _ (toPGL_jet_surjective h2 (N + 1))]

/-- Canonical projection from the constant-determinant arc subgroup to projective arc matrices. -/
def projectivizeConstDet (A : Type*) [CommRing A] :
    constDetSubgroup A →* PGL(Fin 2, A⟦X⟧) :=
  ProjGenLinGroup.mk.comp (constDetSubgroup A).subtype

/-- Evaluation of `projectivizeConstDet`. -/
@[simp]
theorem projectivizeConstDet_apply {A : Type*} [CommRing A] (g : constDetSubgroup A) :
    projectivizeConstDet A g = ProjGenLinGroup.mk g.val := rfl

/-- Inclusion of `SL(2, A⟦X⟧)` into `constDetSubgroup A`. -/
def slToConstDet (A : Type*) [CommRing A] : SL(2, A⟦X⟧) →* constDetSubgroup A where
  toFun g := ⟨SpecialLinearGroup.toGL g, mem_constDetSubgroup.mpr ⟨1, by simp⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Compatibility of `projectivizeConstDet` with `slToConstDet` and `SpecialLinearGroup.toPGL`. -/
theorem projectivizeConstDet_slToConstDet {A : Type*} [CommRing A] (g : SL(2, A⟦X⟧)) :
    projectivizeConstDet A (slToConstDet A g) = SpecialLinearGroup.toPGL g := rfl

/-- Two `GL(Fin 2, R⟦X⟧)` elements with identical entrywise `trunc N` have the same
`matrixJet R N`. -/
theorem matrixJet_eq_of_trunc_eq {R : Type*} [CommRing R] (N : ℕ) {g h : GL (Fin 2) R⟦X⟧}
    (htrunc : ∀ i j, PowerSeries.trunc N (g.val i j) = PowerSeries.trunc N (h.val i j)) :
    matrixJet R N g = matrixJet R N h := by
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  change PowerSeries.jet R N (g.val i j) = PowerSeries.jet R N (h.val i j)
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro d hd
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff d) (htrunc i j)
  simpa [PowerSeries.coeff_trunc, hd] using hcoeff

/-- Under the hypotheses of `exists_trunc_eq_of_flag_reflection`, the finite jet homomorphism
covers every determinant-one jet `SL(2, AdjoinRoot (X ^ (N + 1)))`. -/
theorem sl_jet_covered_of_flag_reflection {k G : Type*} [Field k] [Group G]
    (ν : G →* constDetSubgroup k) (I : Subgroup G) (σ : I →* I) (c : kˣ)
    (hI : ∀ x : G, x ∈ I ↔ constantCoeff ((ν x).val.val 1 0) = 0)
    (hσ : ∀ x : I, ∃ s : k⟦X⟧ˣ,
      (!![0, 1; C (c : k) * X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * (ν x).val.val =
        (s : k⟦X⟧) • ((ν (σ x)).val.val * !![0, 1; C (c : k) * X, 0]))
    (hc : ∀ b : GL (Fin 2) k, ∃ x : G, (ν x).val = GeneralLinearGroup.map C b)
    (N : ℕ) (s : SL(2, AdjoinRoot (Polynomial.X ^ (N + 1) : k[X]))) :
    ∃ x : G, matrixJet k (N + 1) (ν x).val = SpecialLinearGroup.toGL s := by
  obtain ⟨g, hg⟩ := slMatrixJet_surjective k (N + 1) s
  obtain ⟨x, hx⟩ :=
    exists_trunc_eq_of_flag_reflection ν I σ c hI hσ hc (N + 1) (slToConstDet k g)
  refine ⟨x, ?_⟩
  rw [matrixJet_eq_of_trunc_eq (N + 1) hx]
  change matrixJet k (N + 1) (SpecialLinearGroup.toGL g) = SpecialLinearGroup.toGL s
  rw [← toGL_slMatrixJet, hg]

/-- **Projective finite-jet surjectivity from Iwahori flag reflection**: over an algebraically
closed field with `2 ≠ 0`, any Iwahori flag-reflection system `(ν, I, σ, c)` surjects onto
every positive projective jet `PGL(Fin 2, AdjoinRoot (X ^ (N + 1)))`. -/
theorem projectiveJet_surjective_of_flag_reflection {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] (h2 : (2 : k) ≠ 0)
    (ν : G →* constDetSubgroup k) (I : Subgroup G) (σ : I →* I) (c : kˣ)
    (hI : ∀ x : G, x ∈ I ↔ constantCoeff ((ν x).val.val 1 0) = 0)
    (hσ : ∀ x : I, ∃ s : k⟦X⟧ˣ,
      (!![0, 1; C (c : k) * X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * (ν x).val.val =
        (s : k⟦X⟧) • ((ν (σ x)).val.val * !![0, 1; C (c : k) * X, 0]))
    (hc : ∀ b : GL (Fin 2) k, ∃ x : G, (ν x).val = GeneralLinearGroup.map C b)
    (N : ℕ) :
    Function.Surjective
      (fun x : G ↦ projectiveJet k (N + 1) (projectivizeConstDet k (ν x))) := by
  intro y
  obtain ⟨s, rfl⟩ := toPGL_jet_surjective h2 (N + 1) y
  obtain ⟨x, hx⟩ := sl_jet_covered_of_flag_reflection ν I σ c hI hσ hc N s
  refine ⟨x, ?_⟩
  change ProjGenLinGroup.map (PowerSeries.jet k (N + 1)).toRingHom (ProjGenLinGroup.mk (ν x).val) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL s)
  rw [ProjGenLinGroup.map_mk]
  exact congrArg ProjGenLinGroup.mk hx

/-- Bundled finite-jet flag-generation package unifying `ElementaryJets`, `FlagGeneration`, and
`JetNormalGeneration` for a group `G` acting via `ν : G →* constDetSubgroup k` with an Iwahori
subgroup `I` and flag reflection `σ : I →* I`. -/
structure FiniteJetFlagGenerationPackage (k : Type*) [Field k] (G : Type*) [Group G] where
  /-- The constant-determinant arc representation `ν : G →* J^g(k)`. -/
  ν : G →* constDetSubgroup k
  /-- The Iwahori subgroup `I ≤ G`. -/
  I : Subgroup G
  /-- The Iwahori flag reflection `σ : I →* I`. -/
  σ : I →* I
  /-- The nonzero reflection scalar `c : kˣ`. -/
  c : kˣ
  /-- Characterization of `I` by vanishing of the constant term of the `(1, 0)`-entry. -/
  hI : ∀ x : G, x ∈ I ↔ constantCoeff ((ν x).val.val 1 0) = 0
  /-- Projective matrix reflection identity on `I`. -/
  hσ : ∀ x : I, ∃ s : k⟦X⟧ˣ,
    (!![0, 1; C (c : k) * X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * (ν x).val.val =
      (s : k⟦X⟧) • ((ν (σ x)).val.val * !![0, 1; C (c : k) * X, 0])
  /-- Coverage of constant invertible matrices `GL(Fin 2, k)`. -/
  hc : ∀ b : GL (Fin 2) k, ∃ x : G, (ν x).val = GeneralLinearGroup.map C b

namespace FiniteJetFlagGenerationPackage

variable {k G : Type*} [Field k] [Group G]

/-- The projective arc representation `G →* PGL(Fin 2, k⟦X⟧)` associated to `F`. -/
def projectiveRep (F : FiniteJetFlagGenerationPackage k G) : G →* PGL(Fin 2, k⟦X⟧) :=
  (projectivizeConstDet k).comp F.ν

/-- Evaluation of `projectiveRep`. -/
@[simp]
theorem projectiveRep_apply (F : FiniteJetFlagGenerationPackage k G) (x : G) :
    F.projectiveRep x = ProjGenLinGroup.mk (F.ν x).val := rfl

/-- The affine Weyl conjugation identity specialized to `F.c`. -/
theorem weyl_conj (F : FiniteJetFlagGenerationPackage k G) (a : k) (j : ℕ) :
    (!![0, 1; PowerSeries.C (F.c : k) * PowerSeries.X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) *
        !![1, PowerSeries.C a * PowerSeries.X ^ j; 0, 1] =
      !![1, 0; PowerSeries.C ((F.c : k) * a) * PowerSeries.X ^ (j + 1), 1] *
        !![0, 1; PowerSeries.C (F.c : k) * PowerSeries.X, 0] :=
  ExoticS4.weyl_conj_upper (F.c : k) a j

/-- Entrywise finite-jet surjectivity onto `constDetSubgroup k` (`FlagGeneration`). -/
theorem trunc_surjective (F : FiniteJetFlagGenerationPackage k G) (N : ℕ)
    (g : constDetSubgroup k) :
    ∃ x : G, ∀ i j, trunc N ((F.ν x).val.val i j) = trunc N (g.val.val i j) :=
  exists_trunc_eq_of_flag_reflection F.ν F.I F.σ F.c F.hI F.hσ F.hc N g

/-- Coverage of every determinant-one finite jet `SL(2, AdjoinRoot (X ^ (N + 1)))`. -/
theorem sl_jet_covered (F : FiniteJetFlagGenerationPackage k G) (N : ℕ)
    (s : SL(2, AdjoinRoot (Polynomial.X ^ (N + 1) : k[X]))) :
    ∃ x : G, matrixJet k (N + 1) (F.ν x).val = SpecialLinearGroup.toGL s :=
  sl_jet_covered_of_flag_reflection F.ν F.I F.σ F.c F.hI F.hσ F.hc N s

/-- The constant diagonal torus lies in the range of `F.projectiveRep`. -/
theorem constantArcDiagonal_mem_range (F : FiniteJetFlagGenerationPackage k G) (u : kˣ) :
    constantArcDiagonal u ∈ F.projectiveRep.range := by
  let b : GL (Fin 2) k := SpecialLinearGroup.toGL (torusDiagonal u)
  obtain ⟨x, hx⟩ := F.hc b
  refine ⟨x, ?_⟩
  change ProjGenLinGroup.mk (F.ν x).val = ProjGenLinGroup.mk _
  rw [hx]
  apply congrArg ProjGenLinGroup.mk
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  change PowerSeries.C ((torusDiagonal u).val i j) =
    (torusDiagonal (Units.map (PowerSeries.C : k →+* k⟦X⟧).toMonoidHom u)).val i j
  fin_cases i <;> fin_cases j <;> simp [torusDiagonal]

/-- Over an algebraically closed field with `2 ≠ 0`, `F.projectiveRep` surjects onto every
positive projective jet `PGL(Fin 2, AdjoinRoot (X ^ (N + 1)))`. -/
theorem projectiveJet_surjective [IsAlgClosed k] (F : FiniteJetFlagGenerationPackage k G)
    (h2 : (2 : k) ≠ 0) (N : ℕ) :
    Function.Surjective ((projectiveJet k (N + 1)).comp F.projectiveRep) :=
  projectiveJet_surjective_of_flag_reflection h2 F.ν F.I F.σ F.c F.hI F.hσ F.hc N

/-- The range of `F.projectiveRep` maps onto `⊤` in every positive projective jet. -/
theorem range_map_projectiveJet_eq_top [IsAlgClosed k] (F : FiniteJetFlagGenerationPackage k G)
    (h2 : (2 : k) ≠ 0) (N : ℕ) :
    F.projectiveRep.range.map (projectiveJet k (N + 1)) = ⊤ := by
  rw [← MonoidHom.range_comp, MonoidHom.range_eq_top]
  exact F.projectiveJet_surjective h2 N

end FiniteJetFlagGenerationPackage

end FiniteJetGeneration

/-! ## Section 4: Congruence Density, Rational Fixed Vectors, and Faithful Flatness -/

section DensityFaithfulFlatness

/-- `constantArcDiagonal` packaged as a group homomorphism `Rˣ →* PGL(Fin 2, R⟦X⟧)`. -/
def constantArcDiagonalHom (R : Type*) [CommRing R] : Rˣ →* PGL(Fin 2, R⟦X⟧) :=
  SpecialLinearGroup.toPGL.comp
    ((torusDiagonalHom R⟦X⟧).comp (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom))

/-- Evaluation of `constantArcDiagonalHom`. -/
@[simp]
theorem constantArcDiagonalHom_apply {R : Type*} [CommRing R] (u : Rˣ) :
    constantArcDiagonalHom R u = constantArcDiagonal u := rfl

/-- Any subgroup of `PGL(Fin 2, k⟦X⟧)` containing the normal closure of the constant diagonal
torus surjects onto every positive projective jet. -/
theorem map_projectiveJet_eq_top_of_normalClosure_le {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (H : Subgroup PGL(Fin 2, k⟦X⟧))
    (hD : Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k))) ≤ H) (N : ℕ) :
    H.map (projectiveJet k (N + 1)) = ⊤ :=
  top_unique <| (map_normalClosure_constantArcDiagonal h2 (N + 1)).symm.trans_le
    (Subgroup.map_mono hD)

/-- Compatibility between `loopOfSourcePoint`, `jetProjection`, `projectiveMatrixPoint`, and
`projectiveJet` at every positive jet order. -/
theorem jetPointsMulEquiv_jetProjection_loopOfSourcePoint {k : Type u} [Field k]
    {P : _root_.CommHopfAlgCat.{u} k}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (p : WithConv (P →ₐ[k] k)) (g : PGL(Fin 2, k⟦X⟧))
    (hp : loopOfSourcePoint f p = projectiveMatrixPoint k _ g) (N : ℕ) :
    jetPointsMulEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)
        (jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)
          (loopOfSourcePoint f p)) =
      projectiveMatrixPoint k _ (projectiveJet k (N + 1) g) := by
  rw [jetPointsMulEquiv_jetProjection, hp, mapValue_projectiveMatrixPoint]
  rfl

/-- Projective matrix jet coverage implies scheme-theoretic `jetProjection` surjectivity for
`loopOfSourcePoint f`. -/
theorem jetProjection_surjective_of_projective_matrix_jets {k : Type u} [Field k]
    {P : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (matrices : Γ → PGL(Fin 2, k⟦X⟧))
    (hpoints : ∀ z, loopOfSourcePoint f (points z) = projectiveMatrixPoint k _ (matrices z))
    (hjets : ∀ N : ℕ, Function.Surjective (fun z ↦ projectiveJet k (N + 1) (matrices z)))
    (N : ℕ) :
    Function.Surjective
      ((jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)).comp
        (loopOfSourcePoint f)) := by
  intro q
  let e := jetPointsMulEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)
  obtain ⟨g, hg⟩ := (projectiveMatrixPoint_bijective k _).surjective (e q)
  obtain ⟨z, hz⟩ := hjets N g
  dsimp only at hz
  refine ⟨points z, e.injective ?_⟩
  rw [MonoidHom.comp_apply,
    jetPointsMulEquiv_jetProjection_loopOfSourcePoint f (points z) (matrices z) (hpoints z) N,
    hz, hg]

/-- If compatible projective matrix points of a morphism `f : L⁺PGL₂ ⟶ P` contain the normal
closure of the constant diagonal torus, then `f` is faithfully flat. -/
theorem faithfullyFlat_of_normalClosure_constantArcDiagonal {k : Type u} [Field k] [IsAlgClosed k]
    {P : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} (h2 : (2 : k) ≠ 0)
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (matrices : Γ → PGL(Fin 2, k⟦X⟧))
    (hpoints : ∀ z, loopOfSourcePoint f (points z) = projectiveMatrixPoint k _ (matrices z))
    (hD : ∀ d ∈ Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k))),
      ∃ z : Γ, matrices z = d) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  refine faithfullyFlat_of_projective_matrix_jets f points matrices hpoints fun N y ↦ ?_
  have htop := map_normalClosure_constantArcDiagonal h2 (N + 1)
  obtain ⟨d, hd, hdy⟩ : y ∈
      (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
        (projectiveJet k (N + 1)) :=
    htop ▸ Subgroup.mem_top y
  obtain ⟨z, hz⟩ := hD d hd
  exact ⟨z, by dsimp only; rw [hz, hdy]⟩

/-- Faithful flatness from a `FiniteJetFlagGenerationPackage`: Iwahori flag
reflection implies finite-jet surjectivity, which implies faithful flatness of the moving-wire
morphism `f : L⁺PGL₂ ⟶ P`. -/
theorem faithfullyFlat_of_flag_reflection {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type*} [Group G] {P : _root_.CommHopfAlgCat.{u} k} (h2 : (2 : k) ≠ 0)
    (F : FiniteJetFlagGenerationPackage k G)
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : G → WithConv (P →ₐ[k] k))
    (hpoints : ∀ x : G,
      loopOfSourcePoint f (points x) = projectiveMatrixPoint k _ (F.projectiveRep x)) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_projective_matrix_jets f points F.projectiveRep hpoints
    (F.projectiveJet_surjective h2)

/-- Exact equivalence for rational fixed-vector / triviality detection on a rational
`L⁺PGL₂`-comodule `V` over an algebraically closed field with `2 ≠ 0`: triviality of the coaction
is equivalent to triviality of the constant diagonal torus on basic tensors `1 ⊗ₜ v` (and on all
of `k ⊗[k] V`). -/
theorem projectiveLoop_coact_trivial_iff_constant_torus {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V]
    [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V]
    (h2 : (2 : k) ≠ 0) :
    (∀ v : V,
        Comodule.coact (C := positiveLoopHopfAlgebra k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) v = v ⊗ₜ[k] 1) ↔
      (∀ (u : kˣ) (v : V),
        rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u))
          (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) := by
  constructor
  · intro hcoact u v
    exact (coact_eq_tmul_one_iff_forall_rationalLoopAction (K := k) v).mp (hcoact v)
      (projectiveMatrixPoint k _ (constantArcDiagonal u))
  · intro htorus v
    refine projectiveLoop_coact_eq_tmul_one_of_constant_torus h2 (fun u x ↦ ?_) v
    induction x using TensorProduct.inductionOn with
    | tmul a w =>
      have hsmul : a ⊗ₜ[k] w = a • ((1 : k) ⊗ₜ[k] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, _root_.map_smul, htorus u w]
    | add x₁ x₂ h₁ h₂ =>
      rw [_root_.map_add, h₁, h₂]

/-- Bundled inputs connecting congruence density of the constant diagonal torus (`JetDensity`),
rational fixed-vector detection (`RationalFixedVectors`), and faithful flatness of the
moving-wire morphism `f : L⁺PGL₂ ⟶ P` (`JetFaithfulFlatness`) in Paper X §7 (l.4755–4826). -/
structure ArcJetDensityFaithfulFlatnessBridge {k : Type u} [Field k] [IsAlgClosed k]
    (P : _root_.CommHopfAlgCat.{u} k) (Γ : Type*) where
  /-- Characteristic hypothesis `2 ≠ 0`. -/
  h2 : (2 : k) ≠ 0
  /-- Contravariant coordinate morphism of the moving-wire map `Spec P → L⁺PGL₂`. -/
  f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P
  /-- Indexing family of `k`-points of the source group scheme `Spec P`. -/
  points : Γ → WithConv (P →ₐ[k] k)
  /-- Compatible projective arc matrix representatives in `PGL(Fin 2, k⟦X⟧)`. -/
  matrices : Γ → PGL(Fin 2, k⟦X⟧)
  /-- Agreement of `loopOfSourcePoint f` with `projectiveMatrixPoint` on the family `Γ`. -/
  hpoints : ∀ z : Γ, loopOfSourcePoint f (points z) = projectiveMatrixPoint k _ (matrices z)
  /-- Surjectivity onto every positive projective jet `PGL(Fin 2, AdjoinRoot (X ^ (N + 1)))`. -/
  hjets : ∀ N : ℕ, Function.Surjective (fun z : Γ ↦ projectiveJet k (N + 1) (matrices z))

namespace ArcJetDensityFaithfulFlatnessBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {P : _root_.CommHopfAlgCat.{u} k}

/-- Construct `ArcJetDensityFaithfulFlatnessBridge` directly from a
`FiniteJetFlagGenerationPackage` and compatible source points. -/
def ofFlagGeneration {G : Type*} [Group G] (h2 : (2 : k) ≠ 0)
    (F : FiniteJetFlagGenerationPackage k G)
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : G → WithConv (P →ₐ[k] k))
    (hpoints : ∀ x : G,
      loopOfSourcePoint f (points x) = projectiveMatrixPoint k _ (F.projectiveRep x)) :
    ArcJetDensityFaithfulFlatnessBridge P G where
  h2 := h2
  f := f
  points := points
  matrices := F.projectiveRep
  hpoints := hpoints
  hjets := F.projectiveJet_surjective h2

/-- Construct `ArcJetDensityFaithfulFlatnessBridge` whenever the projective matrix representatives
cover the normal closure of the constant diagonal torus. -/
def ofNormalClosureConstantTorus {Γ : Type*} (h2 : (2 : k) ≠ 0)
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (matrices : Γ → PGL(Fin 2, k⟦X⟧))
    (hpoints : ∀ z : Γ, loopOfSourcePoint f (points z) = projectiveMatrixPoint k _ (matrices z))
    (hD : ∀ d ∈ Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k))),
      ∃ z : Γ, matrices z = d) :
    ArcJetDensityFaithfulFlatnessBridge P Γ where
  h2 := h2
  f := f
  points := points
  matrices := matrices
  hpoints := hpoints
  hjets := fun N y ↦ by
    have htop := map_normalClosure_constantArcDiagonal h2 (N + 1)
    obtain ⟨d, hd, hdy⟩ : y ∈
        (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
          (projectiveJet k (N + 1)) :=
      htop ▸ Subgroup.mem_top y
    obtain ⟨z, hz⟩ := hD d hd
    exact ⟨z, by dsimp only; rw [hz, hdy]⟩

variable {Γ : Type*}

/-- Faithful flatness of the moving-wire coordinate morphism `B.f`. -/
theorem faithfullyFlat (B : ArcJetDensityFaithfulFlatnessBridge P Γ) :
    B.f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_projective_matrix_jets B.f B.points B.matrices B.hpoints B.hjets

/-- Injectivity of the moving-wire coordinate morphism `B.f.hom`. -/
theorem hom_injective (B : ArcJetDensityFaithfulFlatnessBridge P Γ) :
    Function.Injective B.f.hom :=
  B.faithfullyFlat.injective

/-- Scheme-theoretic surjectivity onto every positive jet scheme via `jetProjection`. -/
theorem jetProjection_surjective (B : ArcJetDensityFaithfulFlatnessBridge P Γ) (N : ℕ) :
    Function.Surjective
      ((jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)).comp
        (loopOfSourcePoint B.f)) :=
  jetProjection_surjective_of_projective_matrix_jets B.f B.points B.matrices B.hpoints B.hjets N

/-- Every positive projective jet projection `PGL₂(k⟦X⟧) → PGL₂(k[X]/X^{N+1})` is surjective. -/
theorem projectiveJet_surjective_all (k : Type) [Field k] (N : ℕ) :
    Function.Surjective (projectiveJet k (N + 1)) :=
  projectiveJet_surjective k (N + 1)

/-- Congruence density of the constant diagonal torus in every positive projective jet. -/
theorem constantTorus_dense (B : ArcJetDensityFaithfulFlatnessBridge P Γ) (N : ℕ) :
    (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
      (projectiveJet k (N + 1)) = ⊤ :=
  map_normalClosure_constantArcDiagonal B.h2 (N + 1)

/-- Abstract congruence-stabilizer fixed-point detection by the constant diagonal torus. -/
theorem action_trivial_of_constant_torus (B : ArcJetDensityFaithfulFlatnessBridge P Γ)
    {X : Type*} [MulAction PGL(Fin 2, k⟦X⟧) X]
    (hcong : ∀ x : X, ∃ N : ℕ, (projectiveJet k (N + 1)).ker ≤
      MulAction.stabilizer PGL(Fin 2, k⟦X⟧) x)
    (htorus : ∀ (u : kˣ) (x : X), constantArcDiagonal u • x = x)
    (g : PGL(Fin 2, k⟦X⟧)) (x : X) : g • x = x :=
  smul_eq_self_of_constant_torus B.h2 hcong htorus g x

/-- Rational fixed-vector / coaction triviality detection by the constant diagonal torus for
every rational `L⁺PGL₂`-comodule `V`. -/
theorem coact_trivial_iff_constant_torus (B : ArcJetDensityFaithfulFlatnessBridge P Γ)
    {V : Type*} [AddCommGroup V] [Module k V]
    [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V] :
    (∀ v : V,
        Comodule.coact (C := positiveLoopHopfAlgebra k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) v = v ⊗ₜ[k] 1) ↔
      (∀ (u : kˣ) (v : V),
        rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u))
          (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) :=
  projectiveLoop_coact_trivial_iff_constant_torus B.h2

end ArcJetDensityFaithfulFlatnessBridge

end DensityFaithfulFlatness

/-! ## Section 5: Master Unifying Package and Top-Level Theorems -/

section MasterAssembly

/-- Master unifying package assembling all four subsystems of Paper X §7 over an algebraically
closed field `k` of characteristic zero:
1. `CurrentLaplacianPackage k` (Casimir–Euler Laplacian identity for `𝔰𝔩₂[u]`),
2. `RelativeCurrentAcyclicityPackage k` (explicit contracting homotopy & `H^{>0} = 0`),
3. `FiniteJetFlagGenerationPackage k G` (Iwahori flag reflection → finite-jet surjectivity),
4. `ArcJetDensityFaithfulFlatnessBridge P G` (congruence density, rational fixed-vector detection,
   and faithful flatness of the moving-wire morphism `f : L⁺PGL₂ ⟶ P`). -/
structure CurrentCohomologyJetDensityMaster (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type*) [Group G] (P : _root_.CommHopfAlgCat.{0} k) where
  /-- Casimir–Euler Laplacian package for `𝔰𝔩₂[u]`. -/
  laplacian : CurrentLaplacianPackage k
  /-- Relative current cohomology acyclicity and contracting homotopy package. -/
  acyclicity : RelativeCurrentAcyclicityPackage k
  /-- Finite-jet flag-generation package for `(G, ν, I, σ, c)`. -/
  flagGen : FiniteJetFlagGenerationPackage k G
  /-- Congruence-density and faithful-flatness data for the moving-wire morphism. -/
  densityBridge : ArcJetDensityFaithfulFlatnessBridge P G

namespace CurrentCohomologyJetDensityMaster

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable {G : Type*} [Group G] {P : _root_.CommHopfAlgCat.{0} k}

/-- Canonical constructor assembling all four packages from an Iwahori flag-reflection system
`(ν, I, σ, c)` and a compatible moving-wire morphism `f : L⁺PGL₂ ⟶ P`. -/
def ofFlagReflection (F : FiniteJetFlagGenerationPackage k G)
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : G → WithConv (P →ₐ[k] k))
    (hpoints : ∀ x : G,
      loopOfSourcePoint f (points x) = projectiveMatrixPoint k _ (F.projectiveRep x)) :
    CurrentCohomologyJetDensityMaster k G P where
  laplacian := CurrentLaplacianPackage.canonical k
  acyclicity := RelativeCurrentAcyclicityPackage.canonical k
  flagGen := F
  densityBridge :=
    ArcJetDensityFaithfulFlatnessBridge.ofFlagGeneration two_ne_zero F f points hpoints

/-- **Top-level master theorem for a moving-wire Iwahori flag-reflection system**: simultaneously
delivers the Casimir–Euler Laplacian identity, the explicit contracting homotopy on positive-degree
relative cochains, vanishing `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`, finite-jet surjectivity onto every
`PGL₂`-jet and scheme-theoretic jet projection, congruence density of the constant diagonal torus,
and faithful flatness (with coordinate injectivity) of `f : L⁺PGL₂ ⟶ P`. -/
theorem master_summary (M : CurrentCohomologyJetDensityMaster k G P) :
    (∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      ω ∈ vanishOnConst k n →
        M.laplacian.laplacianOp n ω =
          (2 : k) • M.laplacian.eulerOp.alternatingDerivation ω -
            (2⁻¹ : k) • M.laplacian.casimirMap n ω) ∧
    (∀ n : ℕ,
      relativeD k n ∘ₗ M.acyclicity.homotopy n +
          M.acyclicity.homotopy (n + 1) ∘ₗ relativeD k (n + 1) = LinearMap.id) ∧
    RelativeCurrentCohomologyVanishes k ∧
    (∀ N : ℕ, Function.Surjective ((projectiveJet k (N + 1)).comp M.flagGen.projectiveRep)) ∧
    (∀ N : ℕ,
      (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
        (projectiveJet k (N + 1)) = ⊤) ∧
    (M.densityBridge.f.hom.toAlgHom.toRingHom.FaithfullyFlat ∧
      Function.Injective M.densityBridge.f.hom) :=
  ⟨fun n ω hω ↦ M.laplacian.laplacian_eq_euler_sub_casimir n ω hω,
    M.acyclicity.homotopy_identity,
    M.acyclicity.vanishing,
    M.flagGen.projectiveJet_surjective two_ne_zero,
    M.densityBridge.constantTorus_dense,
    ⟨M.densityBridge.faithfullyFlat, M.densityBridge.hom_injective⟩⟩

end CurrentCohomologyJetDensityMaster

/-- Summary theorem over an algebraically closed field of characteristic zero:
without any external group or morphism data, establishes simultaneously:
1. The Casimir–Euler Laplacian identity `d ∂ + ∂ d = 2 L_E - ½ Ω` on `vanishOnConst k n`,
2. The explicit contracting homotopy `d h + h d = id` on positive-degree relative cochains,
3. Positive-degree relative current cohomology vanishing `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`,
4. Finite-jet `SL₂` and `PGL₂` surjectivity (`slMatrixJet`, `toPGL`, `projectiveJet`),
5. Normal generation and congruence density of the constant diagonal torus in every positive jet,
6. Constant-torus triviality detection for every rational `L⁺PGL₂`-comodule. -/
theorem canonical_currentCohomology_and_jetDensity_theorem (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] :
    (∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      ω ∈ vanishOnConst k n →
        laplacian (cobracket k) n ω =
          (2 : k) • (euler k).alternatingDerivation ω -
            (2⁻¹ : k) • casimirOp (constE k) (constF k) (constH k) (2⁻¹ : k) n ω) ∧
    (∀ n : ℕ,
      relativeD k n ∘ₗ relativeContractingHomotopy k n +
          relativeContractingHomotopy k (n + 1) ∘ₗ relativeD k (n + 1) = LinearMap.id) ∧
    RelativeCurrentCohomologyVanishes k ∧
    (∀ N : ℕ,
      Function.Surjective (slMatrixJet k (N + 1)) ∧
        Function.Surjective
          (SpecialLinearGroup.toPGL :
            SL(2, AdjoinRoot (Polynomial.X ^ (N + 1) : k[X])) →*
              PGL(Fin 2, AdjoinRoot (Polynomial.X ^ (N + 1) : k[X]))) ∧
        Function.Surjective (projectiveJet k (N + 1))) ∧
    (∀ N : ℕ,
      (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
        (projectiveJet k (N + 1)) = ⊤) ∧
    (∀ (V : Type) [AddCommGroup V] [Module k V]
      [Comodule k (positiveLoopHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V],
      (∀ v : V,
        Comodule.coact (C := positiveLoopHopfAlgebra k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) v = v ⊗ₜ[k] 1) ↔
        (∀ (u : kˣ) (v : V),
          rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u))
            (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v)) := by
  refine ⟨fun n ω hω ↦ currentLaplacian_eq_euler_sub_casimir k n ω hω,
    relativeD_comp_homotopy_add k,
    relativeCurrentCohomologyVanishes k,
    fun N ↦ ⟨slMatrixJet_surjective k (N + 1),
      toPGL_jet_surjective two_ne_zero (N + 1),
      projectiveJet_surjective k (N + 1)⟩,
    fun N ↦ map_normalClosure_constantArcDiagonal two_ne_zero (N + 1),
    fun V _ _ _ ↦ projectiveLoop_coact_trivial_iff_constant_torus two_ne_zero⟩

/-- **`ℚ`-algebra master theorem for relative current cohomology**: over any field `k` equipped
with a `ℚ`-algebra structure, simultaneously delivers the Casimir–Euler Laplacian identity,
the explicit contracting homotopy `d h + h d = id`, primitive uniqueness modulo coboundaries,
exactness in every positive degree, and `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`. -/
theorem ratAlgebra_currentCohomology_master (k : Type) [Field k] [Algebra ℚ k] :
    letI : CharZero k := CurrentLaplacianPackage.charZero_of_algebra_rat k
    (∀ (n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      ω ∈ vanishOnConst k n → laplacian (cobracket k) n ω = currentRHS k n ω) ∧
    (∀ n : ℕ,
      relativeD k n ∘ₗ relativeContractingHomotopy k n +
          relativeContractingHomotopy k (n + 1) ∘ₗ relativeD k (n + 1) = LinearMap.id) ∧
    (∀ (n : ℕ) (θ₁ θ₂ : relativeCochains k (Coeff k) (constCurrents k) (n + 1)),
      relativeD k (n + 1) θ₁ = relativeD k (n + 1) θ₂ →
        θ₁ - θ₂ = relativeD k n (relativeContractingHomotopy k n (θ₁ - θ₂))) ∧
    RelativeCurrentCohomologyVanishes k := by
  let _ : CharZero k := CurrentLaplacianPackage.charZero_of_algebra_rat k
  let A := RelativeCurrentAcyclicityPackage.canonical k
  exact ⟨A.laplacianPkg.laplacian_eq_rhs,
    A.homotopy_identity,
    A.primitive_diff_is_coboundary,
    A.vanishing⟩

end MasterAssembly

end ExoticS4.ArcGroup.CurrentCohomologyJetDensityAssembly
