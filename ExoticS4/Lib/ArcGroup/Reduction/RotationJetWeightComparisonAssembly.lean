/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.RotationWeights
public import ExoticS4.Lib.ArcGroup.Reduction.KernelCoordinates
public import ExoticS4.Lib.ArcGroup.Reduction.KernelRotation
public import ExoticS4.Lib.ArcGroup.Reduction.RotationInvariants
public import ExoticS4.Lib.ArcGroup.Reduction.JetWeights
public import ExoticS4.Lib.ArcGroup.Reduction.WeightComplex
public import ExoticS4.Lib.ArcGroup.Reduction.JetWeightComparison
public import ExoticS4.Lib.ArcGroup.Reduction.JetWeightRetraction
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotation
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRotationTangent
public import ExoticS4.Lib.ArcGroup.Reduction.EtaleRotation
public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRotation
public import ExoticS4.Lib.ArcGroup.Reduction.PGLCurrentRotation
public import ExoticS4.Lib.ArcGroup.Reduction.RelativeCurrentWeight
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteRelativeComparison

/-!
# Rotation, Jet-Weight Stabilization, and Relative Comparison Assembly

This pure-library assembly module unifies the 15 rotation, jet-weight, and finite relative
comparison modules of `ExoticS4/Lib/ArcGroup/Reduction/` implementing the characteristic-zero
finite-jet reduction of Paper X Lemma 7.9 (lines 4830–4913):

1. **Kernel Rotation Weights & Conjugation Invariants (`KernelRotationWeightPackage`)**:
   combines `RotationWeights`, `KernelCoordinates`, `KernelRotation`, and `RotationInvariants`.
   Establishes eigenspace disjointness, zero-weight fixed subalgebra structure, finite-product
   weight additivity, multiplicative functoriality (`r ↦ kernelRescale r`, promoted to a
   `BialgEquiv` for units `u : kˣ`), constant-coefficient evaluation of `kernelCoefficient 0`,
   coordinate generation (`adjoin_kernelCoefficient`), and compatibility of loop rescaling with
   the Step A conjugation coaction and fixed Hochschild complex.
2. **Jet-Weight Stabilization, Retraction, and Lemma 7.9 Reduction
   (`JetWeightStabilizationRetractionPackage`)**: combines `JetWeights`, `WeightComplex`,
   `JetWeightComparison`, and `JetWeightRetraction`. Proves orthogonal weight projections,
   categorical splitting and exact `IsZero` iff characterization of positive homology across
   all weights, loop-rescaling equivariance of the Reynolds projection, iterated finite-jet
   truncation isomorphisms beyond the weight cutoff, cutoff-shifting invariance of
   `FiniteJetWeightComparison`, and the Paper X Lemma 7.9 rank-two arc cohomology reduction.
3. **Finite, Étale, and Current-Jet Rotation (`FiniteEtaleCurrentRotationPackage`)**: combines
   `FiniteRotation`, `FiniteRotationTangent`, `EtaleRotation`, `CurrentRotation`, and
   `PGLCurrentRotation`. Proves multiplicative functoriality and unit invertibility of finite
   jet rescaling, compatibility with truncation and formally étale transfers (and their inverses
   and tangent differentials), high-mode vanishing, matrix scaling for arbitrary trace-zero
   elements, and full `PositiveCurrentRotation` witnesses for both `SL₂` and `PGL₂`.
4. **Finite Relative Current Comparison (`FiniteRelativeCurrentComparisonPackage`)**: combines
   `RelativeCurrentWeight` and `FiniteRelativeComparison`. Establishes `ConstantInvariantComparison`
   for both `SL₂` and `PGL₂`, constructs canonical `sl2FiniteRelativeComparison` and
   `pgl2FiniteRelativeComparison` cochain maps, proves monomorphism and uniqueness of the lifted
   relative comparison, explicit positive-mode evaluation, and automatic positive-degree homology
   vanishing and quasi-isomorphism criteria from absolute `hochschildToTangentCE` comparisons.
5. **Unifying Master Assembly (`RotationJetWeightComparisonMaster`)**: binds all four packages
   for both `SL₂` and `PGL₂`, delivering summary theorems reducing
   `CohomologyOfRankTwoArcs` (Paper X Lemma 7.9) to absolute finite tangent comparisons and
   degree-zero checks at any cutoff `N w ≥ w`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.Reduction.RotationJetWeightComparisonAssembly

open CategoryTheory CategoryTheory.Limits TauCeti WithConv LieAlgebra.SpecialLinear
open ExoticS4.ArcGroup ExoticS4.ArcGroup.Unipotent ExoticS4.ArcGroup.Reduction
open TauCeti.LieModule.Cohomology
open scoped PowerSeries Polynomial TensorProduct DirectSum BigOperators

/-! ## Section 1: Kernel Rotation Weights & Conjugation Invariants -/

section KernelRotationWeight

section LinearRotation

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Membership in `rotationWeight T w` is equivalent to the eigenvalue equation `T x = 2^w • x`. -/
theorem mem_rotationWeight_iff (T : Module.End k M) (w : ℕ) {x : M} :
    x ∈ rotationWeight T w ↔ T x = (2 : k) ^ w • x :=
  Module.End.mem_eigenspace_iff

/-- The weight-`0` eigenspace is the fixed-point subspace of `T`. -/
theorem mem_rotationWeight_zero_iff (T : Module.End k M) {x : M} :
    x ∈ rotationWeight T 0 ↔ T x = x := by
  rw [mem_rotationWeight_iff, pow_zero, one_smul]

/-- Distinct rotation-weight eigenspaces are disjoint in characteristic zero. -/
theorem rotationWeight_disjoint [CharZero k] (T : Module.End k M) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (rotationWeight T i) (rotationWeight T j) :=
  (rotationWeights_independent T).pairwiseDisjoint hij

/-- An element lying in two distinct rotation weights must vanish. -/
theorem eq_zero_of_mem_rotationWeight_ne [CharZero k] (T : Module.End k M) {i j : ℕ}
    (hij : i ≠ j) {x : M} (hi : x ∈ rotationWeight T i) (hj : x ∈ rotationWeight T j) :
    x = 0 :=
  Submodule.disjoint_def.mp (rotationWeight_disjoint T hij) x hi hj

/-- An intertwining linear map sends each rotation weight into the corresponding weight. -/
theorem map_rotationWeight_le {T : Module.End k M} {U : Module.End k N} (f : M →ₗ[k] N)
    (hf : f ∘ₗ T = U ∘ₗ f) (w : ℕ) :
    Submodule.map f (rotationWeight T w) ≤ rotationWeight U w := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ rotationWeight T w at hx
  rw [mem_rotationWeight_iff] at hx ⊢
  have hfx := LinearMap.congr_fun hf x
  simp only [LinearMap.comp_apply] at hfx
  rw [← hfx, hx, map_smul]

/-- An intertwining linear map pulls back every target rotation weight over the source weight. -/
theorem rotationWeight_le_comap {T : Module.End k M} {U : Module.End k N} (f : M →ₗ[k] N)
    (hf : f ∘ₗ T = U ∘ₗ f) (w : ℕ) :
    rotationWeight T w ≤ Submodule.comap f (rotationWeight U w) :=
  Submodule.map_le_iff_le_comap.mp (map_rotationWeight_le f hf w)

/-- For an injective intertwining linear map, the preimage of a rotation weight is exact. -/
theorem comap_rotationWeight_eq_of_injective {T : Module.End k M} {U : Module.End k N}
    (f : M →ₗ[k] N) (hf : f ∘ₗ T = U ∘ₗ f) (hinj : Function.Injective f) (w : ℕ) :
    Submodule.comap f (rotationWeight U w) = rotationWeight T w := by
  refine le_antisymm ?_ (rotationWeight_le_comap f hf w)
  intro x hx
  rw [Submodule.mem_comap, mem_rotationWeight_iff] at hx
  rw [mem_rotationWeight_iff]
  apply hinj
  have hfx := LinearMap.congr_fun hf x
  simp only [LinearMap.comp_apply] at hfx
  rw [hfx, hx, map_smul]

end LinearRotation

section AlgebraRotation

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The unit `1` has rotation weight `0`. -/
theorem one_mem_rotationWeight_zero (T : A →ₐ[k] A) :
    (1 : A) ∈ rotationWeight T.toLinearMap 0 := by
  rw [mem_rotationWeight_zero_iff]
  exact map_one T

/-- Every scalar multiple of `1` has rotation weight `0`. -/
theorem algebraMap_mem_rotationWeight_zero (T : A →ₐ[k] A) (c : k) :
    algebraMap k A c ∈ rotationWeight T.toLinearMap 0 := by
  rw [mem_rotationWeight_zero_iff]
  exact T.commutes c

/-- Raising a homogeneous element of weight `w` to the `n`-th power multiplies its weight by `n`. -/
theorem pow_mem_rotationWeight (T : A →ₐ[k] A) {w : ℕ} {x : A}
    (hx : x ∈ rotationWeight T.toLinearMap w) (n : ℕ) :
    x ^ n ∈ rotationWeight T.toLinearMap (n * w) := by
  induction n with
  | zero => simpa only [pow_zero, zero_mul] using one_mem_rotationWeight_zero T
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_rotationWeight T ih hx

/-- Finite products of homogeneous elements have rotation weight equal to the sum of weights. -/
theorem prod_mem_rotationWeight {ι : Type*} (T : A →ₐ[k] A) (s : Finset ι)
    (f : ι → A) (w : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ rotationWeight T.toLinearMap (w i)) :
    (∏ i ∈ s, f i) ∈ rotationWeight T.toLinearMap (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one_mem_rotationWeight_zero T
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_rotationWeight T
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The weight-`0` eigenspace of an algebra endomorphism `T` forms a `k`-subalgebra. -/
def rotationWeightZeroSubalgebra (T : A →ₐ[k] A) : Subalgebra k A where
  carrier := rotationWeight T.toLinearMap 0
  add_mem' hx hy := Submodule.add_mem (rotationWeight T.toLinearMap 0) hx hy
  mul_mem' hx hy := by
    change _ ∈ rotationWeight T.toLinearMap 0
    simpa only [zero_add] using mul_mem_rotationWeight T hx hy
  algebraMap_mem' := algebraMap_mem_rotationWeight_zero T

@[simp]
theorem mem_rotationWeightZeroSubalgebra (T : A →ₐ[k] A) {x : A} :
    x ∈ rotationWeightZeroSubalgebra T ↔ T x = x :=
  mem_rotationWeight_zero_iff T.toLinearMap

end AlgebraRotation

section KernelRescaleFunctoriality

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]

local notation "𝒦" => arcKernelHopfAlgebra k H

/-- Rescaling a power series by `1` is the identity algebra endomorphism. -/
theorem arcRescaleSeries_one (R : Type) [CommRing R] [Algebra k R] :
    arcRescaleSeries k (1 : k) R = AlgHom.id k R⟦X⟧ := by
  apply AlgHom.ext
  intro f
  apply PowerSeries.ext
  intro n
  rw [arcRescaleSeries_apply, PowerSeries.coeff_rescale, map_one, one_pow, one_mul]
  rfl

/-- Rescaling a power series by `r` after `s` equals rescaling by `r * s`. -/
theorem arcRescaleSeries_comp (r s : k) (R : Type) [CommRing R] [Algebra k R] :
    (arcRescaleSeries k r R).comp (arcRescaleSeries k s R) = arcRescaleSeries k (r * s) R := by
  apply AlgHom.ext
  intro f
  apply PowerSeries.ext
  intro n
  rw [AlgHom.comp_apply, arcRescaleSeries_apply, arcRescaleSeries_apply, arcRescaleSeries_apply,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    map_mul, mul_pow, mul_assoc]

/-- Rescaling kernel points by `1` is the identity monoid homomorphism. -/
theorem kernelRescalePoints_one (R : Type) [CommRing R] [Algebra k R] :
    kernelRescalePoints k H 1 R = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply kernelArc_injective k H
  rw [kernelArc_kernelRescalePoints, arcRescaleSeries_one, MonoidHom.id_apply]
  apply ofConv_injective
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.id_comp]

/-- Rescaling kernel points by `r` after `s` agrees with rescaling by `r * s`. -/
theorem kernelRescalePoints_comp (r s : k) (R : Type) [CommRing R] [Algebra k R]
    (x : WithConv (𝒦 →ₐ[k] R)) :
    kernelRescalePoints k H r R (kernelRescalePoints k H s R x) =
      kernelRescalePoints k H (r * s) R x := by
  apply kernelArc_injective k H
  rw [kernelArc_kernelRescalePoints, kernelArc_kernelRescalePoints, kernelArc_kernelRescalePoints,
    ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, arcRescaleSeries_comp]

/-- Coordinate rescaling on the arc kernel by `1` is the identity bialgebra endomorphism. -/
theorem kernelRescale_one :
    kernelRescale k H 1 = BialgHom.id k 𝒦 := by
  let A := CommAlgCat.of k 𝒦
  let p : WithConv (𝒦 →ₐ[k] 𝒦) := toConv (AlgHom.id k 𝒦)
  have h := kernelRescale_points k H 1 A p
  rw [kernelRescalePoints_one, MonoidHom.id_apply] at h
  apply BialgHom.coe_toAlgHom_injective
  change (kernelRescale k H 1).toAlgHom = AlgHom.id k 𝒦
  have hh := congrArg ofConv h
  simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp, A] using hh

/-- Coordinate rescaling on the arc kernel is multiplicative in the scaling parameter. -/
theorem kernelRescale_comp (r s : k) :
    (kernelRescale k H r).comp (kernelRescale k H s) = kernelRescale k H (r * s) := by
  let A := CommAlgCat.of k 𝒦
  let p : WithConv (𝒦 →ₐ[k] 𝒦) := toConv (AlgHom.id k 𝒦)
  have h1 : BialgHom.mapDomain ((kernelRescale k H r).comp (kernelRescale k H s)) p =
      kernelRescalePoints k H s 𝒦 (kernelRescalePoints k H r 𝒦 p) := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      kernelRescale_points k H r A p, kernelRescale_points k H s A]
  have h2 : BialgHom.mapDomain (kernelRescale k H (r * s)) p =
      kernelRescalePoints k H (r * s) 𝒦 p := kernelRescale_points k H (r * s) A p
  have h3 : BialgHom.mapDomain ((kernelRescale k H r).comp (kernelRescale k H s)) p =
      BialgHom.mapDomain (kernelRescale k H (r * s)) p := by
    rw [h1, h2, kernelRescalePoints_comp, mul_comm s r]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h3
  simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp, A] using hh

/-- Rescaling by a unit `u : kˣ` yields a bialgebra automorphism of the arc kernel. -/
def kernelRescaleUnitEquiv (u : kˣ) : 𝒦 ≃ₐc[k] 𝒦 where
  __ := kernelRescale k H (u : k)
  invFun := kernelRescale k H (u⁻¹ : kˣ)
  left_inv x := by
    change ((kernelRescale k H (u⁻¹ : kˣ)).comp (kernelRescale k H (u : k))) x = x
    rw [kernelRescale_comp, Units.inv_mul, kernelRescale_one]
    rfl
  right_inv x := by
    change ((kernelRescale k H (u : k)).comp (kernelRescale k H (u⁻¹ : kˣ))) x = x
    rw [kernelRescale_comp, Units.mul_inv, kernelRescale_one]
    rfl

@[simp]
theorem kernelRescaleUnitEquiv_toBialgHom (u : kˣ) :
    (kernelRescaleUnitEquiv k H u).toBialgHom = kernelRescale k H (u : k) := rfl

@[simp]
theorem kernelRescaleUnitEquiv_symm_toBialgHom (u : kˣ) :
    (kernelRescaleUnitEquiv k H u).symm.toBialgHom = kernelRescale k H (u⁻¹ : kˣ) := rfl

/-- The degree-`0` coefficient of the universal kernel arc is the scalar counit of `h`. -/
theorem kernelCoefficient_zero_eq_counit (h : H) :
    kernelCoefficient k H 0 h = algebraMap k 𝒦 (Coalgebra.counit h) := by
  have hev := kernelArc_mem_ker k H (toConv (AlgHom.id k 𝒦))
  have hh := DFunLike.congr_fun (congrArg ofConv hev) h
  rw [HopfAlgebra.ofConv_positiveLoopEvalZero_apply] at hh
  change PowerSeries.constantCoeff ((kernelArc k H (toConv (AlgHom.id k 𝒦))).ofConv h) =
    (1 : WithConv (H →ₐ[k] 𝒦)).ofConv h at hh
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
  exact hh

/-- Iterating coordinate rescaling by `r` multiplies `kernelCoefficient i h` by `r^(m*i)`. -/
theorem kernelRescale_pow_kernelCoefficient (r : k) (m i : ℕ) (h : H) :
    (kernelRescale k H (r ^ m)).toAlgHom (kernelCoefficient k H i h) =
      (r ^ m) ^ i • kernelCoefficient k H i h :=
  kernelRescale_kernelCoefficient k H (r ^ m) i h

end KernelRescaleFunctoriality

section FixedComplexFunctoriality

attribute [local instance] Comodule.trivial

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

local notation "𝒦" => arcKernelHopfAlgebra k H
local notation "F" => fixedComplex k H (arcKernelCochainComplex k H)

/-- The identity bialgebra endomorphism induces the identity on trivial-coefficient cochains. -/
theorem trivialCochainsMap_id_eq {A : Type} [CommRing A] [Bialgebra k A] (n : ℕ) :
    trivialCochainsMap (BialgHom.id k A) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map (trivialCochainsMap (BialgHom.id k A) n)
      (BialgHom.id k A).toLinearMap = LinearMap.id
    rw [ih]
    exact TensorProduct.map_id

/-- The identity bialgebra endomorphism induces the identity on the Hochschild complex. -/
theorem trivialCochainComplexMap_id_eq {A : Type} [CommRing A] [Bialgebra k A] :
    trivialCochainComplexMap (BialgHom.id k A) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext (trivialCochainsMap_id_eq k n)

/-- Loop rescaling by `1` acts as the identity on the equivariant kernel cochain complex. -/
theorem arcKernelCochainRescale_one :
    arcKernelCochainRescale k H 1 = 𝟙 (arcKernelCochainComplex k H) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Comodule.Hom.toLinearMap_injective
  change (kernelCochainRescaleHom k H 1 n).toLinearMap = LinearMap.id
  rw [kernelCochainRescaleHom_toLinearMap, kernelRescale_one, trivialCochainsMap_id_eq]

/-- Loop rescaling on the equivariant kernel complex is multiplicative in the parameter. -/
theorem arcKernelCochainRescale_comp (r s : k) :
    arcKernelCochainRescale k H r ≫ arcKernelCochainRescale k H s =
      arcKernelCochainRescale k H (s * r) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Comodule.Hom.toLinearMap_injective
  change ((kernelCochainRescaleHom k H s n).comp (kernelCochainRescaleHom k H r n)).toLinearMap =
    (kernelCochainRescaleHom k H (s * r) n).toLinearMap
  rw [Comodule.Hom.comp_toLinearMap, kernelCochainRescaleHom_toLinearMap,
    kernelCochainRescaleHom_toLinearMap, kernelCochainRescaleHom_toLinearMap,
    ← trivialCochainsMap_comp, kernelRescale_comp]

/-- Loop rescaling by `1` acts as the identity on the Step A fixed kernel complex. -/
theorem fixedArcKernelCochainRescale_one :
    fixedArcKernelCochainRescale k H 1 = 𝟙 F := by
  rw [fixedArcKernelCochainRescale, arcKernelCochainRescale_one, CategoryTheory.Functor.map_id]
  rfl

/-- Loop rescaling on the Step A fixed kernel complex is multiplicative in the parameter. -/
theorem fixedArcKernelCochainRescale_comp (r s : k) :
    fixedArcKernelCochainRescale k H r ≫ fixedArcKernelCochainRescale k H s =
      fixedArcKernelCochainRescale k H (s * r) := by
  let G := (fixedFunctor k H).mapHomologicalComplex (ComplexShape.up ℕ)
  change G.map (arcKernelCochainRescale k H r) ≫ G.map (arcKernelCochainRescale k H s) =
    G.map (arcKernelCochainRescale k H (s * r))
  rw [← G.map_comp, arcKernelCochainRescale_comp]

/-- A unit `u : kˣ` induces an automorphism of the Step A fixed kernel complex. -/
def fixedArcKernelCochainRescaleUnitIso (u : kˣ) : F ≅ F where
  hom := fixedArcKernelCochainRescale k H (u : k)
  inv := fixedArcKernelCochainRescale k H (u⁻¹ : kˣ)
  hom_inv_id := by
    rw [fixedArcKernelCochainRescale_comp, Units.inv_mul, fixedArcKernelCochainRescale_one]
  inv_hom_id := by
    rw [fixedArcKernelCochainRescale_comp, Units.mul_inv, fixedArcKernelCochainRescale_one]

/-- The rotation weight in the fixed complex is the exact preimage of the ambient kernel weight. -/
theorem fixedArcKernelRotationWeight_eq_comap (n w : ℕ) :
    rotationWeight ((fixedArcKernelCochainRescale k H 2).f n).hom w =
      Submodule.comap
        (Comodule.fixedSubcomodule k H ((arcKernelCochainComplex k H).X n)).toSubmodule.subtype
        (rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) w) := by
  symm
  refine comap_rotationWeight_eq_of_injective _ ?_ Subtype.val_injective w
  apply LinearMap.ext
  intro x
  exact fixedArcKernelRescale_val k H 2 n x

/-- The differential on the fixed complex preserves rotation weights and computes the ambient
Hochschild coboundary on underlying cochains. -/
theorem fixedArcKernel_d_mem_rotationWeight (n w : ℕ) {x : (F).X n}
    (hx : x ∈ rotationWeight ((fixedArcKernelCochainRescale k H 2).f n).hom w) :
    (F).d n (n + 1) x ∈ rotationWeight ((fixedArcKernelCochainRescale k H 2).f (n + 1)).hom w ∧
      ((F).d n (n + 1) x).val = Comodule.Cohomology.d k 𝒦 k n x.val :=
  ⟨d_mem_rotationWeight (fixedArcKernelCochainRescale k H 2) w n hx,
    fixedArcKernel_d_val k H n x⟩

end FixedComplexFunctoriality

attribute [local instance] Comodule.trivial

/-- Bundled package for Section 1 (`RotationWeights`, `KernelCoordinates`, `KernelRotation`,
`RotationInvariants`): nonnegative rotation-weight independence, multiplicative closure,
congruence-kernel coordinate generation, and compatibility of loop rescaling with Step A
conjugation invariants. -/
structure KernelRotationWeightPackage (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] : Prop where
  /-- Distinct rotation weights are linearly independent on `arcKernelHopfAlgebra k H`. -/
  weights_independent :
    iSupIndep (rotationWeight (kernelRescale k H 2).toLinearMap)
  /-- Products add rotation weights in `arcKernelHopfAlgebra k H`. -/
  mul_weight : ∀ {i j : ℕ} {x y : arcKernelHopfAlgebra k H},
    x ∈ rotationWeight (kernelRescale k H 2).toLinearMap i →
    y ∈ rotationWeight (kernelRescale k H 2).toLinearMap j →
    x * y ∈ rotationWeight (kernelRescale k H 2).toLinearMap (i + j)
  /-- The universal kernel arc coordinates generate `arcKernelHopfAlgebra k H`. -/
  adjoin_coefficients :
    Algebra.adjoin k (Set.range fun p : ℕ × H ↦ kernelCoefficient k H p.1 p.2) = ⊤
  /-- Loop rescaling scales `kernelCoefficient i h` by `r^i`. -/
  rescale_coefficient : ∀ (r : k) (i : ℕ) (h : H),
    (kernelRescale k H r).toAlgHom (kernelCoefficient k H i h) =
      r ^ i • kernelCoefficient k H i h
  /-- Loop rescaling commutes with the constant-group conjugation coaction. -/
  comm_constantCoact : ∀ (r : k),
    (constantKernelCoactAlgHom k H).comp (kernelRescale k H r).toAlgHom =
      (Algebra.TensorProduct.map (kernelRescale k H r).toAlgHom (AlgHom.id k H)).comp
        (constantKernelCoactAlgHom k H)
  /-- The Step A fixed complex differential agrees with the ambient Hochschild differential. -/
  fixed_d_val : ∀ (n : ℕ) (x : (fixedComplex k H (arcKernelCochainComplex k H)).X n),
    ((fixedComplex k H (arcKernelCochainComplex k H)).d n (n + 1) x).val =
      Comodule.Cohomology.d k (arcKernelHopfAlgebra k H) k n x.val

namespace KernelRotationWeightPackage

variable {k H : Type} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- Canonical constructor of `KernelRotationWeightPackage` for any commutative Hopf algebra `H`
over a characteristic-zero field `k`. -/
theorem canonical (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] :
    KernelRotationWeightPackage k H where
  weights_independent := rotationWeights_independent (kernelRescale k H 2).toLinearMap
  mul_weight := mul_mem_rotationWeight (kernelRescale k H 2).toAlgHom
  adjoin_coefficients := adjoin_kernelCoefficient k H
  rescale_coefficient := kernelRescale_kernelCoefficient k H
  comm_constantCoact := kernelRescale_comm_constantCoact k H
  fixed_d_val := fixedArcKernel_d_val k H

/-- Representation of kernel points into positive loops is injective over every test algebra. -/
theorem arc_injective (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] {R : Type}
    [CommRing R] [Algebra k R] : Function.Injective (kernelArc k H (R := R)) :=
  kernelArc_injective k H

/-- Every coefficient of degree `i ≤ N` pulls back from the `N`-th finite congruence kernel
for formally smooth `H`. -/
theorem coefficient_mem_jetRange (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (N i : ℕ) (hi : i ≤ N) (h : H) :
    kernelCoefficient k H i h ∈ (kernelJetPullback k H N).toAlgHom.range :=
  kernelCoefficient_mem_jetRange k H N i hi h

/-- Every regular function on the arc kernel is a finite sum of rotation eigenvectors. -/
theorem rotationWeights_span (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :
    ⨆ i, rotationWeight (kernelRescale k H 2).toLinearMap i = ⊤ :=
  kernelRotationWeights_span k H

/-- Rescaling by a unit `u : kˣ` defines a bialgebra automorphism of the arc kernel. -/
def unitBialgEquiv (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (u : kˣ) :
    arcKernelHopfAlgebra k H ≃ₐc[k] arcKernelHopfAlgebra k H :=
  kernelRescaleUnitEquiv k H u

/-- Rescaling by a unit `u : kˣ` defines an automorphism of the Step A fixed complex. -/
def fixedUnitIso (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (u : kˣ) :
    fixedComplex k H (arcKernelCochainComplex k H) ≅
      fixedComplex k H (arcKernelCochainComplex k H) :=
  fixedArcKernelCochainRescaleUnitIso k H u

/-- The weight-`0` subalgebra of `arcKernelHopfAlgebra k H` under doubling `u ↦ 2u`. -/
def weightZeroSubalgebra (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :
    Subalgebra k (arcKernelHopfAlgebra k H) :=
  rotationWeightZeroSubalgebra (kernelRescale k H 2).toAlgHom

/-- Weight-`w` elements of the Step A fixed complex have underlying weight-`w` kernel cochains. -/
theorem fixedWeight_coe (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (n w : ℕ)
    {x : (fixedComplex k H (arcKernelCochainComplex k H)).X n}
    (hx : x ∈ rotationWeight ((fixedArcKernelCochainRescale k H 2).f n).hom w) :
    x.val ∈ rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) w :=
  fixedArcKernelRotationWeight_coe k H n w hx

end KernelRotationWeightPackage

end KernelRotationWeight

/-! ## Section 2: Jet-Weight Stabilization, Retraction, and Lemma 7.9 Reduction -/

section JetWeightStabilizationRetraction

section WeightProjectionAlgebra

variable {k : Type} [Field k] [CharZero k]
variable {C : CochainComplex (ModuleCat k) ℕ} (T : C ⟶ C)
variable (hspan : ∀ n, ⨆ w, rotationWeight (T.f n).hom w = ⊤)

/-- Distinct rotation-weight inclusions are annihilated by each other's weight projections. -/
theorem rotationWeightInclusion_comp_projection_ne {v w : ℕ} (hvw : v ≠ w) :
    rotationWeightInclusion T v ≫ rotationWeightProjection T hspan w = 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  let V (u : ℕ) := rotationWeight (T.f n).hom u
  let _ := rotationDecomposition T hspan n
  let y : ↥(V v) := x
  change DirectSum.component k ℕ (fun u ↦ ↥(V u)) w
    (DirectSum.decomposeLinearEquiv V y.val) = 0
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.component.of]
  simp only [hvw, ↓reduceDIte]

/-- The composite `projection ≫ inclusion` is an idempotent chain endomorphism of `C`. -/
theorem rotationWeightProjection_idempotent (w : ℕ) :
    (rotationWeightProjection T hspan w ≫ rotationWeightInclusion T w) ≫
      (rotationWeightProjection T hspan w ≫ rotationWeightInclusion T w) =
      rotationWeightProjection T hspan w ≫ rotationWeightInclusion T w := by
  rw [Category.assoc, ← Category.assoc (rotationWeightInclusion T w),
    rotationWeightInclusion_comp_projection, Category.id_comp]

/-- Every weight inclusion is a split monomorphism with retraction `rotationWeightProjection`. -/
def rotationWeightInclusionSplitMono (w : ℕ) : SplitMono (rotationWeightInclusion T w) where
  retraction := rotationWeightProjection T hspan w
  id := rotationWeightInclusion_comp_projection T hspan w

/-- Every weight projection is a split epimorphism with section `rotationWeightInclusion`. -/
def rotationWeightProjectionSplitEpi (w : ℕ) : SplitEpi (rotationWeightProjection T hspan w) where
  section_ := rotationWeightInclusion T w
  id := rotationWeightInclusion_comp_projection T hspan w

include hspan in
/-- Vanishing of homology on `C` implies vanishing on every weight summand, in every degree. -/
theorem isZero_homology_weight_of_isZero (m w : ℕ) (hC : IsZero (C.homology m)) :
    IsZero ((rotationWeightComplex T w).homology m) := by
  let P := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) m
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (P.obj (rotationWeightComplex T w)) = 0
  calc
    𝟙 (P.obj (rotationWeightComplex T w))
      = P.map (rotationWeightInclusion T w ≫ rotationWeightProjection T hspan w) := by
        rw [rotationWeightInclusion_comp_projection, P.map_id]
    _ = P.map (rotationWeightInclusion T w) ≫ P.map (rotationWeightProjection T hspan w) :=
        P.map_comp _ _
    _ = 0 ≫ P.map (rotationWeightProjection T hspan w) := by
        rw [hC.eq_of_tgt (P.map (rotationWeightInclusion T w)) 0]
    _ = 0 := zero_comp

include hspan in
/-- Complete equivalence: positive-degree homology of `C` vanishes if and only if every
rotation-weight subcomplex has vanishing homology in that degree. -/
theorem isZero_homology_iff_forall_rotationWeights (n : ℕ) :
    IsZero (C.homology (n + 1)) ↔
      ∀ w, IsZero ((rotationWeightComplex T w).homology (n + 1)) :=
  ⟨fun hC w ↦ isZero_homology_weight_of_isZero T hspan (n + 1) w hC,
    isZero_homology_of_rotationWeights T hspan n⟩

end WeightProjectionAlgebra

section ReynoldsEquivariance

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
variable (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)

attribute [local instance] Comodule.trivial

local notation "𝒦" => arcKernelHopfAlgebra k H
local notation "A" => Comodule.Cohomology.cochainComplex k 𝒦 k
local notation "E" => arcKernelCochainComplex k H
local notation "F" => fixedComplex k H E

/-- The Reynolds projection composed with the fixed-complex inclusion is idempotent. -/
theorem arcReynoldsProjection_idempotent :
    (arcReynoldsProjection k H hH ≫ fixedArcKernelInclusion k H) ≫
      (arcReynoldsProjection k H hH ≫ fixedArcKernelInclusion k H) =
      arcReynoldsProjection k H hH ≫ fixedArcKernelInclusion k H := by
  rw [Category.assoc, ← Category.assoc (fixedArcKernelInclusion k H),
    fixedArcKernelInclusion_comp_reynolds, Category.id_comp]

/-- The Reynolds projection is equivariant for loop rescaling by any scalar `r : k`. -/
theorem arcReynoldsProjection_comm_rescale (r : k) :
    trivialCochainComplexMap (kernelRescale k H r) ≫ arcReynoldsProjection k H hH =
      arcReynoldsProjection k H hH ≫ fixedArcKernelCochainRescale k H r := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  let I := sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top
  have hI : IsLeftCointegral I := LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
    (isLeftInvariantIntegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
  have h1 : I 1 = 1 := sweedlerIntegral_one _
  have hr := DFunLike.congr_fun
    (hI.fixedMap_comp_codRestrict_coactComponent h1 (kernelCochainRescaleHom k H r n)) x
  exact hr.symm

end ReynoldsEquivariance

section StabilizationAndCutoffShift

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] Comodule.trivial

local notation "T" => fixedArcKernelCochainRescale k H 2
local notation "arcWeightInclusion" w =>
  rotationWeightInclusion T w ≫ fixedArcKernelInclusion k H
local notation "jetPullback" N => trivialCochainComplexMap (kernelJetPullback k H N)

/-- Iterated truncation morphism `fixedJetWeightComplex k H N w ⟶ fixedJetWeightComplex k H (N+d) w`
by recursion on the cutoff increment `d : ℕ`. -/
def fixedJetWeightTruncationAdd (w N : ℕ) :
    (d : ℕ) → (fixedJetWeightComplex k H N w ⟶ fixedJetWeightComplex k H (N + d) w)
  | 0 => 𝟙 _
  | d + 1 => fixedJetWeightTruncationAdd w N d ≫ fixedJetWeightTruncation k H (N + d) w

@[simp]
theorem fixedJetWeightTruncationAdd_zero (w N : ℕ) :
    fixedJetWeightTruncationAdd k H w N 0 = 𝟙 _ := rfl

@[simp]
theorem fixedJetWeightTruncationAdd_succ (w N d : ℕ) :
    fixedJetWeightTruncationAdd k H w N (d + 1) =
      fixedJetWeightTruncationAdd k H w N d ≫ fixedJetWeightTruncation k H (N + d) w := rfl

private theorem fixedJetWeightTruncationAdd_eq_cast (w N : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    fixedJetWeightTruncationAdd k H w N d₁ ≫ eqToHom (by rw [hd]) =
      fixedJetWeightTruncationAdd k H w N d₂ := by
  subst hd
  rw [eqToHom_refl, Category.comp_id]

/-- The iterated truncation morphism preserves the pullback first projection to the arc weight. -/
theorem fixedJetWeightTruncationAdd_comp_fst (w N d : ℕ) :
    fixedJetWeightTruncationAdd k H w N d ≫
      pullback.fst (arcWeightInclusion w)
        (trivialCochainComplexMap (kernelJetPullback k H (N + d))) =
      pullback.fst (arcWeightInclusion w) (trivialCochainComplexMap (kernelJetPullback k H N)) := by
  induction d with
  | zero =>
    rw [fixedJetWeightTruncationAdd_zero, Category.id_comp]
    rfl
  | succ d ih =>
    rw [fixedJetWeightTruncationAdd_succ, Category.assoc]
    have hstep : fixedJetWeightTruncation k H (N + d) w ≫
        pullback.fst (arcWeightInclusion w)
          (trivialCochainComplexMap (kernelJetPullback k H (N + (d + 1)))) =
        pullback.fst (arcWeightInclusion w)
          (trivialCochainComplexMap (kernelJetPullback k H (N + d))) :=
      pullback.lift_fst _ _ _
    rw [hstep, ih]

/-- Iterated truncation morphism `fixedJetWeightComplex k H N w ⟶ fixedJetWeightComplex k H M w`
for any `N ≤ M`. -/
def fixedJetWeightTruncationLe (w N : ℕ) {M : ℕ} (hNM : N ≤ M) :
    fixedJetWeightComplex k H N w ⟶ fixedJetWeightComplex k H M w :=
  fixedJetWeightTruncationAdd k H w N (M - N) ≫ eqToHom (by rw [Nat.add_sub_cancel' hNM])

@[simp]
theorem fixedJetWeightTruncationLe_refl (N w : ℕ) :
    fixedJetWeightTruncationLe k H w N (le_refl N) = 𝟙 _ := by
  rw [fixedJetWeightTruncationLe]
  exact (fixedJetWeightTruncationAdd_eq_cast k H w N (Nat.sub_self N)).trans
    (fixedJetWeightTruncationAdd_zero k H w N)

/-- The iterated truncation morphism preserves the pullback first projection to the arc weight. -/
theorem fixedJetWeightTruncationLe_comp_fst (w : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    fixedJetWeightTruncationLe k H w N hNM ≫
      pullback.fst (arcWeightInclusion w) (jetPullback M) =
      pullback.fst (arcWeightInclusion w) (jetPullback N) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [fixedJetWeightTruncationLe]
  have hcast : fixedJetWeightTruncationAdd k H w N (N + d - N) ≫
      eqToHom (by rw [Nat.add_sub_cancel' (Nat.le_add_right N d)]) =
      fixedJetWeightTruncationAdd k H w N d :=
    fixedJetWeightTruncationAdd_eq_cast k H w N (Nat.add_sub_cancel_left N d)
  rw [hcast]
  exact fixedJetWeightTruncationAdd_comp_fst k H w N d

variable [CharZero k] [Algebra.FormallySmooth k H]

/-- Beyond the weight cutoff `w ≤ N`, every iterated truncation `N ⟶ N + d` is an isomorphism. -/
theorem isIso_fixedJetWeightTruncationAdd {N w : ℕ} (hw : w ≤ N) (d : ℕ) :
    IsIso (fixedJetWeightTruncationAdd k H w N d) := by
  induction d with
  | zero =>
    rw [fixedJetWeightTruncationAdd_zero]
    infer_instance
  | succ d ih =>
    rw [fixedJetWeightTruncationAdd_succ]
    have : IsIso (fixedJetWeightTruncationAdd k H w N d) := ih
    have : IsIso (fixedJetWeightTruncation k H (N + d) w) :=
      isIso_fixedJetWeightTruncation k H (N + d) w (hw.trans (Nat.le_add_right N d))
    infer_instance

/-- Beyond the weight cutoff `w ≤ N ≤ M`, every iterated truncation morphism is an isomorphism. -/
theorem isIso_fixedJetWeightTruncationLe {N M w : ℕ} (hw : w ≤ N) (hNM : N ≤ M) :
    IsIso (fixedJetWeightTruncationLe k H w N hNM) := by
  rw [fixedJetWeightTruncationLe]
  have : IsIso (fixedJetWeightTruncationAdd k H w N (M - N)) :=
    isIso_fixedJetWeightTruncationAdd k H hw (M - N)
  infer_instance

/-- The stabilization isomorphism `fixedJetWeightIso` commutes with iterated truncation. -/
theorem fixedJetWeightTruncationLe_comp_iso {N M w : ℕ} (hw : w ≤ N) (hNM : N ≤ M) :
    fixedJetWeightTruncationLe k H w N hNM ≫ (fixedJetWeightIso k H M w (hw.trans hNM)).hom =
      (fixedJetWeightIso k H N w hw).hom :=
  fixedJetWeightTruncationLe_comp_fst k H w hNM

/-- Iterated truncation is functorial under transitivity `N ≤ M ≤ P` once above the cutoff `w`. -/
theorem fixedJetWeightTruncationLe_trans {N M P w : ℕ} (hw : w ≤ N) (hNM : N ≤ M) (hMP : M ≤ P) :
    fixedJetWeightTruncationLe k H w N hNM ≫ fixedJetWeightTruncationLe k H w M hMP =
      fixedJetWeightTruncationLe k H w N (hNM.trans hMP) := by
  let eP := fixedJetWeightIso k H P w (hw.trans (hNM.trans hMP))
  rw [← cancel_mono eP.hom, Category.assoc,
    fixedJetWeightTruncationLe_comp_iso k H (hw.trans hNM) hMP,
    fixedJetWeightTruncationLe_comp_iso k H hw hNM,
    fixedJetWeightTruncationLe_comp_iso k H hw (hNM.trans hMP)]

/-- The finite-jet weight retraction is compatible with successive truncation maps. -/
theorem finiteJetWeightRetraction_comp_truncation
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N) :
    trivialCochainComplexMap (jetKernelTruncation k H N) ≫
      finiteJetWeightRetraction k H hH (N + 1) w (hw.trans N.le_succ) =
      finiteJetWeightRetraction k H hH N w hw ≫ fixedJetWeightTruncation k H N w := by
  rw [← cancel_mono (fixedJetWeightIso k H (N + 1) w (hw.trans N.le_succ)).hom]
  have htr : fixedJetWeightTruncation k H N w ≫
      (fixedJetWeightIso k H (N + 1) w (hw.trans N.le_succ)).hom =
      (fixedJetWeightIso k H N w hw).hom :=
    pullback.lift_fst _ _ _
  rw [Category.assoc (finiteJetWeightRetraction k H hH N w hw), htr,
    finiteJetWeightRetraction, finiteJetWeightRetraction]
  simp only [Category.assoc, (fixedJetWeightIso k H (N + 1) w (hw.trans N.le_succ)).inv_hom_id,
    Category.comp_id, (fixedJetWeightIso k H N w hw).inv_hom_id]
  rw [← Category.assoc (trivialCochainComplexMap (jetKernelTruncation k H N)),
    ← trivialCochainComplexMap_comp, kernelJetPullback_comp_truncation]

/-- The finite-jet retraction composed with inclusion into finite cochains is idempotent. -/
theorem finiteJetWeightRetraction_idempotent
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N) :
    let r := finiteJetWeightRetraction k H hH N w hw ≫
      pullback.snd (arcWeightInclusion w) (jetPullback N)
    r ≫ r = r := by
  dsimp only
  rw [Category.assoc, ← Category.assoc (pullback.snd _ _),
    finiteJetWeightRetraction_section, Category.id_comp]

/-- Every finite relative weight complex above the weight cutoff has vanishing positive homology. -/
theorem isZero_jetWeightRelativeComplex_homology {N w : ℕ} (hw : w < N) (m : ℕ) :
    IsZero ((jetWeightRelativeComplex k N w).homology (m + 1)) := by
  let P := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) (m + 1)
  exact (weightRelativeCohomologyVanishes k w m).of_iso (P.mapIso (jetWeightRelativeIso k hw))

/-- Any finite cutoff `N ≥ w` suffices to establish `FiniteJetWeightComparison k H`: stabilization
shifts a quasi-isomorphism at level `N` back to level `w`. -/
theorem finiteJetWeightComparison_of_any_cutoff
    (h : ∀ w, ∃ (N : ℕ) (_ : w ≤ N)
      (f : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w), QuasiIso f) :
    FiniteJetWeightComparison k H := by
  intro w
  obtain ⟨N, hw, f, hf⟩ := h w
  let eL : fixedJetWeightComplex k H w w ≅ fixedJetWeightComplex k H N w :=
    fixedJetWeightIso k H w w le_rfl ≪≫ (fixedJetWeightIso k H N w hw).symm
  let eR : jetWeightRelativeComplex k (N + 1) w ≅ jetWeightRelativeComplex k (w + 1) w :=
    jetWeightRelativeIso k (Nat.lt_succ_of_le hw) ≪≫
      (jetWeightRelativeIso k (Nat.lt_succ_self w)).symm
  refine ⟨eL.hom ≫ f ≫ eR.hom, ?_⟩
  have : QuasiIso f := hf
  infer_instance

/-- Given an absolute finite comparison, restricted relative map, commuting triangle, and degree-0
quasi-isomorphism at any cutoff `N w ≥ w`, `FiniteJetWeightComparison k H` follows. -/
theorem finiteJetWeightComparison_of_comparison
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)
    (N : ℕ → ℕ) (hN : ∀ w, w ≤ N w)
    (D : ℕ → CochainComplex (ModuleCat k) ℕ)
    (f : ∀ w, Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H (N w)) k ⟶ D w)
    [∀ w, QuasiIso (f w)]
    (g : ∀ w, fixedJetWeightComplex k H (N w) w ⟶ jetWeightRelativeComplex k (N w + 1) w)
    (j : ∀ w, jetWeightRelativeComplex k (N w + 1) w ⟶ D w)
    (hcomm : ∀ w, pullback.snd (arcWeightInclusion w)
      (trivialCochainComplexMap (kernelJetPullback k H (N w))) ≫ f w = g w ≫ j w)
    (h0 : ∀ w, QuasiIsoAt (g w) 0) :
    FiniteJetWeightComparison k H :=
  finiteJetWeightComparison_of_any_cutoff k H fun w ↦
    ⟨N w, hN w, g w,
      quasiIso_finiteJetWeight_of_comparison k H hH (N w) w (hN w) (f w) (g w) (j w)
        (hcomm w) (h0 w)⟩

/-- Positive-degree homology vanishing of `fixedJetWeightComplex` at any cutoff `N ≥ w`, directly
from a commuting absolute quasi-isomorphism (no degree-0 check required). -/
theorem isZero_fixedJetWeight_pos_homology_of_comparison
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w m : ℕ) (hw : w ≤ N)
    {D : CochainComplex (ModuleCat k) ℕ}
    (f : Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶ D)
    [QuasiIsoAt f (m + 1)]
    (g : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w)
    (j : jetWeightRelativeComplex k (N + 1) w ⟶ D)
    (h : pullback.snd (arcWeightInclusion w) (jetPullback N) ≫ f = g ≫ j) :
    IsZero ((fixedJetWeightComplex k H N w).homology (m + 1)) :=
  isZero_finiteJetWeight_homology_of_comparison k H hH N w (m + 1) hw f g j h
    (isZero_jetWeightRelativeComplex_homology k (Nat.lt_succ_of_le hw) m)

end StabilizationAndCutoffShift

/-- Bundled package for Section 2 (`JetWeights`, `WeightComplex`, `JetWeightComparison`,
`JetWeightRetraction`): fixed-weight finite-jet stabilization, rational weight cochain homology
vanishing, Reynolds weight retraction, and Paper X Lemma 7.9 rank-two arc cohomology reduction. -/
structure JetWeightStabilizationRetractionPackage (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H] : Prop where
  /-- Linear reductivity of the constant algebraic group `H`. -/
  linearlyReductive : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H
  /-- Weight-`w` kernel cochains stabilize inside the `N`-th jet range for `w ≤ N`. -/
  weight_le_jetRange : ∀ (N n w : ℕ), w ≤ N →
    rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) w ≤
      LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n)
  /-- Every regular kernel cochain lifts to a finite jet level. -/
  exists_jetLift : ∀ (n : ℕ) (x : Comodule.Cohomology.cochains k (arcKernelHopfAlgebra k H) k n),
    ∃ N, x ∈ LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n)
  /-- Rotation weights span the Step A fixed complex in every degree. -/
  fixedWeights_span : ∀ n,
    ⨆ w, rotationWeight ((fixedArcKernelCochainRescale k H 2).f n).hom w = ⊤

namespace JetWeightStabilizationRetractionPackage

variable {k H : Type} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H]

attribute [local instance] Comodule.trivial

/-- Canonical constructor from linear reductivity of `H`. -/
theorem canonical (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) :
    JetWeightStabilizationRetractionPackage k H where
  linearlyReductive := hH
  weight_le_jetRange := kernelCochainRotationWeight_le_jetRange k H
  exists_jetLift := kernelCochain_exists_jetLift k H
  fixedWeights_span := fixedArcKernelRotationWeights_span k H hH

/-- Canonical stabilization and retraction package for `SL₂`. -/
theorem forSL2 (k : Type) [Field k] [CharZero k] :
    JetWeightStabilizationRetractionPackage k (SpecialLinear.coordinateHopfAlgebra k 2) :=
  canonical k _ ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
    (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))

/-- Canonical stabilization and retraction package for `PGL₂`. -/
theorem forPGL2 (k : Type) [Field k] [CharZero k] :
    JetWeightStabilizationRetractionPackage k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  canonical k _ ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
    (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k))

/-- Positive-degree homology of the Step A fixed complex vanishes iff every weight summand does. -/
theorem fixedHomology_isZero_iff (P : JetWeightStabilizationRetractionPackage k H) (n : ℕ) :
    IsZero ((fixedComplex k H (arcKernelCochainComplex k H)).homology (n + 1)) ↔
      ∀ w, IsZero ((rotationWeightComplex (fixedArcKernelCochainRescale k H 2) w).homology
        (n + 1)) :=
  isZero_homology_iff_forall_rotationWeights (fixedArcKernelCochainRescale k H 2)
    P.fixedWeights_span n

/-- Finite-jet stabilization iso `fixedJetWeightComplex k H N w ≅ rotationWeightComplex T w`. -/
def stabilizationIso (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] (N w : ℕ) (hw : w ≤ N) :
    fixedJetWeightComplex k H N w ≅
      rotationWeightComplex (fixedArcKernelCochainRescale k H 2) w :=
  fixedJetWeightIso k H N w hw

/-- The Reynolds-weight retraction from finite jet cochains to the stabilized invariant weight. -/
def retraction (P : JetWeightStabilizationRetractionPackage k H) (N w : ℕ) (hw : w ≤ N) :
    Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶
      fixedJetWeightComplex k H N w :=
  finiteJetWeightRetraction k H P.linearlyReductive N w hw

/-- Section property of `retraction`: fixed-weight finite cochains are preserved identically. -/
theorem retraction_section (P : JetWeightStabilizationRetractionPackage k H)
    (N w : ℕ) (hw : w ≤ N) :
    pullback.snd (rotationWeightInclusion (fixedArcKernelCochainRescale k H 2) w ≫
        fixedArcKernelInclusion k H) (trivialCochainComplexMap (kernelJetPullback k H N)) ≫
      P.retraction N w hw = 𝟙 _ :=
  finiteJetWeightRetraction_section k H P.linearlyReductive N w hw

/-- Criterion promoting a commuting finite comparison with degree-0 check to a quasi-isomorphism. -/
theorem quasiIso_of_comparison (P : JetWeightStabilizationRetractionPackage k H)
    (N w : ℕ) (hw : w ≤ N) {D : CochainComplex (ModuleCat k) ℕ}
    (f : Comodule.Cohomology.cochainComplex k (jetKernelHopfAlgebra k H N) k ⟶ D) [QuasiIso f]
    (g : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w)
    (j : jetWeightRelativeComplex k (N + 1) w ⟶ D)
    (h : pullback.snd (rotationWeightInclusion (fixedArcKernelCochainRescale k H 2) w ≫
        fixedArcKernelInclusion k H) (trivialCochainComplexMap (kernelJetPullback k H N)) ≫ f =
      g ≫ j)
    (h0 : QuasiIsoAt g 0) : QuasiIso g :=
  quasiIso_finiteJetWeight_of_comparison k H P.linearlyReductive N w hw f g j h h0

/-- Reduction of positive arc cohomology vanishing to `FiniteJetWeightComparison k H`. -/
theorem positiveCohomologyVanishes (P : JetWeightStabilizationRetractionPackage k H)
    (hB : FiniteJetWeightComparison k H) :
    PositiveCohomologyVanishes k (HopfAlgebra.positiveLoopHopfAlgebra k H) :=
  positiveCohomologyVanishes_of_finiteJetWeightComparison k H P.linearlyReductive hB

/-- Paper X Lemma 7.9 rank-two arc cohomology reduction from finite-jet weight comparisons. -/
theorem cohomologyOfRankTwoArcs (k : Type) [Field k] [CharZero k]
    (hSL : FiniteJetWeightComparison k (SpecialLinear.coordinateHopfAlgebra k 2))
    (hPGL : FiniteJetWeightComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) :
    CohomologyOfRankTwoArcs k :=
  cohomologyOfRankTwoArcs_of_finiteJetWeightComparison k hSL hPGL

end JetWeightStabilizationRetractionPackage

end JetWeightStabilizationRetraction

/-! ## Section 3: Finite, Étale, and Current-Jet Rotation -/

section FiniteEtaleCurrentRotation

section FiniteRescaleFunctoriality

variable (R : Type) [CommRing R] (N : ℕ)

/-- Rescaling truncated jet coefficients by `1` is the identity algebra endomorphism. -/
theorem jetRescaleCoeff_one :
    jetRescaleCoeff R N 1 = AlgHom.id R (TruncatedJetRing R N) := by
  apply AlgHom.ext
  intro z
  obtain ⟨f, rfl⟩ := PowerSeries.jet_surjective z
  rw [jetRescaleCoeff_jet, AlgHom.id_apply]
  congr 1
  apply PowerSeries.ext
  intro n
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom (1 : R)) f]
  rw [PowerSeries.coeff_rescale, one_pow, one_mul]

/-- Rescaling truncated jet coefficients is multiplicative in the scalar parameter. -/
theorem jetRescaleCoeff_comp (r s : R) :
    (jetRescaleCoeff R N r).comp (jetRescaleCoeff R N s) = jetRescaleCoeff R N (r * s) := by
  apply AlgHom.ext
  intro z
  obtain ⟨f, rfl⟩ := PowerSeries.jet_surjective z
  rw [AlgHom.comp_apply, jetRescaleCoeff_jet, jetRescaleCoeff_jet, jetRescaleCoeff_jet]
  congr 1
  apply PowerSeries.ext
  intro n
  erw [DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom r),
    DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom s),
    DFunLike.congr_fun (PowerSeries.coe_rescaleAlgHom (r * s))]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    mul_pow, mul_assoc]

/-- Rescaling multiplies the `m`-th power of the truncated loop parameter by `r^m`. -/
theorem jetRescaleCoeff_root_pow (r : R) (m : ℕ) :
    jetRescaleCoeff R N r ((AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X])) ^ m) =
      algebraMap R (TruncatedJetRing R N) (r ^ m) *
        (AdjoinRoot.root (Polynomial.X ^ (N + 1) : R[X])) ^ m := by
  rw [map_pow, jetRescaleCoeff_root, mul_pow, map_pow]

end FiniteRescaleFunctoriality

section FiniteKernelRescaleFunctoriality

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H] (N : ℕ)

local notation "JetKernel" => jetKernelHopfAlgebra k H N

/-- Rescaling ambient finite jet points by `1` is the identity. -/
theorem jetRescaleAmbient_one (R : Type) [CommRing R] [Algebra k R] :
    jetRescaleAmbient k H 1 R N = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro p
  apply (HopfAlgebra.jetPointsMulEquiv k H R (N + 1)).injective
  rw [jetPointsMulEquiv_rescale, MonoidHom.id_apply, map_one, jetRescaleCoeff_one]
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AlgHom.id_apply]

/-- Rescaling ambient finite jet points is multiplicative in the parameter. -/
theorem jetRescaleAmbient_comp (r s : k) (R : Type) [CommRing R] [Algebra k R]
    (p : WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R)) :
    jetRescaleAmbient k H r R N (jetRescaleAmbient k H s R N p) =
      jetRescaleAmbient k H (r * s) R N p := by
  apply (HopfAlgebra.jetPointsMulEquiv k H R (N + 1)).injective
  rw [jetPointsMulEquiv_rescale, jetPointsMulEquiv_rescale, jetPointsMulEquiv_rescale,
    ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  congr 2
  apply AlgHom.ext
  intro z
  change jetRescaleCoeff R N (algebraMap k R r) (jetRescaleCoeff R N (algebraMap k R s) z) =
    jetRescaleCoeff R N (algebraMap k R (r * s)) z
  rw [← AlgHom.comp_apply, jetRescaleCoeff_comp, map_mul]

/-- Rescaling finite congruence-kernel points by `1` is the identity. -/
theorem jetKernelRescalePoints_one (R : Type) [CommRing R] [Algebra k R] :
    jetKernelRescalePoints k H 1 R N = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro p
  apply jetKernelPointsInclusion_injective k H R N
  rw [jetKernelPointsInclusion_rescale, jetRescaleAmbient_one, MonoidHom.id_apply,
    MonoidHom.id_apply]

/-- Rescaling finite congruence-kernel points is multiplicative in the parameter. -/
theorem jetKernelRescalePoints_comp (r s : k) (R : Type) [CommRing R] [Algebra k R]
    (p : WithConv (JetKernel →ₐ[k] R)) :
    jetKernelRescalePoints k H r R N (jetKernelRescalePoints k H s R N p) =
      jetKernelRescalePoints k H (r * s) R N p := by
  apply jetKernelPointsInclusion_injective k H R N
  rw [jetKernelPointsInclusion_rescale, jetKernelPointsInclusion_rescale,
    jetKernelPointsInclusion_rescale, jetRescaleAmbient_comp]

/-- Coordinate rescaling on the `N`-th finite congruence kernel by `1` is the identity. -/
theorem jetKernelRescale_one :
    jetKernelRescale k H 1 N = BialgHom.id k JetKernel := by
  let A := CommAlgCat.of k JetKernel
  let p : WithConv (JetKernel →ₐ[k] JetKernel) := toConv (AlgHom.id k JetKernel)
  have h := jetKernelRescale_points k H 1 N A p
  rw [jetKernelRescalePoints_one, MonoidHom.id_apply] at h
  apply BialgHom.coe_toAlgHom_injective
  change (jetKernelRescale k H 1 N).toAlgHom = AlgHom.id k JetKernel
  have hh := congrArg ofConv h
  simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp, A] using hh

/-- Coordinate rescaling on the `N`-th finite congruence kernel is multiplicative. -/
theorem jetKernelRescale_comp (r s : k) :
    (jetKernelRescale k H r N).comp (jetKernelRescale k H s N) =
      jetKernelRescale k H (r * s) N := by
  let A := CommAlgCat.of k JetKernel
  let p : WithConv (JetKernel →ₐ[k] JetKernel) := toConv (AlgHom.id k JetKernel)
  have h1 : BialgHom.mapDomain ((jetKernelRescale k H r N).comp (jetKernelRescale k H s N)) p =
      jetKernelRescalePoints k H s JetKernel N (jetKernelRescalePoints k H r JetKernel N p) := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      jetKernelRescale_points k H r N A p, jetKernelRescale_points k H s N A]
  have h2 : BialgHom.mapDomain (jetKernelRescale k H (r * s) N) p =
      jetKernelRescalePoints k H (r * s) JetKernel N p :=
    jetKernelRescale_points k H (r * s) N A p
  have h3 : BialgHom.mapDomain ((jetKernelRescale k H r N).comp (jetKernelRescale k H s N)) p =
      BialgHom.mapDomain (jetKernelRescale k H (r * s) N) p := by
    rw [h1, h2, jetKernelRescalePoints_comp, mul_comm s r]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h3
  simpa only [BialgHom.mapDomain_apply, p, ofConv_toConv, AlgHom.id_comp, A] using hh

/-- Rescaling by a unit `u : kˣ` yields a bialgebra automorphism of the `N`-th finite kernel. -/
def jetKernelRescaleUnitEquiv (u : kˣ) : JetKernel ≃ₐc[k] JetKernel where
  __ := jetKernelRescale k H (u : k) N
  invFun := jetKernelRescale k H (u⁻¹ : kˣ) N
  left_inv x := by
    change ((jetKernelRescale k H (u⁻¹ : kˣ) N).comp (jetKernelRescale k H (u : k) N)) x = x
    rw [jetKernelRescale_comp, Units.inv_mul, jetKernelRescale_one]
    rfl
  right_inv x := by
    change ((jetKernelRescale k H (u : k) N).comp (jetKernelRescale k H (u⁻¹ : kˣ) N)) x = x
    rw [jetKernelRescale_comp, Units.mul_inv, jetKernelRescale_one]
    rfl

@[simp]
theorem jetKernelRescaleUnitEquiv_toBialgHom (u : kˣ) :
    (jetKernelRescaleUnitEquiv k H N u).toBialgHom = jetKernelRescale k H (u : k) N := rfl

/-- Finite-jet truncation `jetKernelTruncation k H N` intertwines coordinate rotations when `H`
is formally smooth over a field `k`. -/
theorem jetKernelTruncation_comp_rescale_of_smooth {F : Type} [Field F] [HopfAlgebra F H]
    [Algebra.FormallySmooth F H] (r : F) :
    (jetKernelTruncation F H N).comp (jetKernelRescale F H r N) =
      (jetKernelRescale F H r (N + 1)).comp (jetKernelTruncation F H N) := by
  apply BialgHom.coe_toAlgHom_injective
  apply AlgHom.ext
  intro x
  apply kernelJetPullback_injective F H (N + 1)
  have h1 : (kernelJetPullback F H (N + 1)).comp
      ((jetKernelTruncation F H N).comp (jetKernelRescale F H r N)) =
      (kernelRescale F H r).comp (kernelJetPullback F H N) := by
    rw [← BialgHom.comp_assoc, kernelJetPullback_comp_truncation, kernelJetPullback_comp_rescale]
  have h2 : (kernelJetPullback F H (N + 1)).comp
      ((jetKernelRescale F H r (N + 1)).comp (jetKernelTruncation F H N)) =
      (kernelRescale F H r).comp (kernelJetPullback F H N) := by
    rw [← BialgHom.comp_assoc, kernelJetPullback_comp_rescale, BialgHom.comp_assoc,
      kernelJetPullback_comp_truncation]
  exact DFunLike.congr_fun (h1.trans h2.symm) x

end FiniteKernelRescaleFunctoriality

section EtaleTransfer

variable (k H K : Type) [CommRing k] [CommRing H] [CommRing K]
  [HopfAlgebra k H] [HopfAlgebra k K] (N : ℕ) (f : H →ₐc[k] K)
  (hf : f.toAlgHom.toRingHom.FormallyEtale)

/-- The inverse of a formally étale finite-kernel equivalence also intertwines Hopf rotations. -/
theorem etaleJetKernelEquiv_symm_comp_rescale (r : k) :
    (etaleJetKernelEquiv k H K N f hf).symm.toBialgHom.comp (jetKernelRescale k K r N) =
      (jetKernelRescale k H r N).comp (etaleJetKernelEquiv k H K N f hf).symm.toBialgHom := by
  let e := etaleJetKernelEquiv k H K N f hf
  have h := etaleJetKernelEquiv_comp_rescale k H K N f hf r
  calc
    e.symm.toBialgHom.comp (jetKernelRescale k K r N)
      = e.symm.toBialgHom.comp
          (((jetKernelRescale k K r N).comp e.toBialgHom).comp e.symm.toBialgHom) := by
        rw [BialgHom.comp_assoc, e.comp_symm, BialgHom.comp_id]
    _ = e.symm.toBialgHom.comp
          ((e.toBialgHom.comp (jetKernelRescale k H r N)).comp e.symm.toBialgHom) := by
        rw [h]
    _ = (e.symm.toBialgHom.comp e.toBialgHom).comp
          ((jetKernelRescale k H r N).comp e.symm.toBialgHom) := by
        simp only [BialgHom.comp_assoc]
    _ = (jetKernelRescale k H r N).comp e.symm.toBialgHom := by
        rw [e.symm_comp, BialgHom.id_comp]

/-- On tangent Lie algebras, a formally étale comparison intertwines the rotation differentials. -/
theorem etaleJetKernelEquiv_derivation_rescale (r : k) :
    (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K N f hf).toBialgHom).comp
        (derivationCompLieHom (B := k) (jetKernelRescale k K r N)) =
      (derivationCompLieHom (B := k) (jetKernelRescale k H r N)).comp
        (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K N f hf).toBialgHom) := by
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp,
    etaleJetKernelEquiv_comp_rescale k H K N f hf r]

/-- On tangent Lie algebras, the inverse étale map also intertwines rotation differentials. -/
theorem etaleJetKernelEquiv_symm_derivation_rescale (r : k) :
    (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K N f hf).symm.toBialgHom).comp
        (derivationCompLieHom (B := k) (jetKernelRescale k H r N)) =
      (derivationCompLieHom (B := k) (jetKernelRescale k K r N)).comp
        (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H K N f hf).symm.toBialgHom) := by
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp,
    etaleJetKernelEquiv_symm_comp_rescale k H K N f hf r]

end EtaleTransfer

section CurrentModeScaling

variable (k : Type) [Field k] (N : ℕ)

/-- Every mode of degree strictly exceeding `N` vanishes in `PositiveCurrentJet k N`. -/
theorem positiveCurrentJetMode_eq_zero_of_gt {m : ℕ} (hm : m ≠ 0) (hgt : N < m) (z : sl (Fin 2) k) :
    positiveCurrentJetMode k N m hm z = 0 := by
  apply Subtype.ext
  change (currentJetIdeal k (N + 1)).mkQ (Polynomial.monomial m (1 : k) ⊗ₜ[k] z) = 0
  rw [(currentJetIdeal k (N + 1)).mkQ_eq_zero]
  exact Submodule.subset_span ⟨m, z, Nat.succ_le_of_lt hgt, rfl⟩

/-- Matrix-entry scaling under `jetRescaleCoeff` holds for an arbitrary trace-zero matrix
`z : sl (Fin 2) k`, extending `currentJetMatrixEquiv_mode_rescale` beyond the basis. -/
theorem currentJetMatrixEquiv_mode_rescale_any (m : ℕ) (r : k) (z : sl (Fin 2) k) :
    let x := currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k] z)
    let M : Matrix (Fin 2) (Fin 2) (TruncatedJetRing k N) := currentJetMatrixEquiv k N x
    M.map (jetRescaleCoeff k N r) = r ^ m • M := by
  let B := TruncatedJetRing k N
  let lhs : sl (Fin 2) k →ₗ[k] Matrix (Fin 2) (Fin 2) B :=
    { toFun := fun w ↦
        (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
          (Polynomial.monomial m (1 : k) ⊗ₜ[k] w))).val.map (jetRescaleCoeff k N r)
      map_add' := fun w₁ w₂ ↦ by
        rw [TensorProduct.tmul_add, map_add, map_add]
        ext a b
        change (jetRescaleCoeff k N r)
            ((currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
                (Polynomial.monomial m (1 : k) ⊗ₜ[k] w₁))).val a b +
              (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
                (Polynomial.monomial m (1 : k) ⊗ₜ[k] w₂))).val a b) = _
        exact map_add (jetRescaleCoeff k N r) _ _
      map_smul' := fun c w ↦ by
        have h1 : (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
            (Polynomial.monomial m (1 : k) ⊗ₜ[k] (c • w)))).val =
            c • (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
              (Polynomial.monomial m (1 : k) ⊗ₜ[k] w))).val := by
          rw [TensorProduct.tmul_smul, map_smul, map_smul]
          rfl
        rw [h1]
        ext a b
        rw [Matrix.map_apply, Matrix.smul_apply, RingHom.id_apply, Matrix.smul_apply,
          Matrix.map_apply, Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes] }
  let rhs : sl (Fin 2) k →ₗ[k] Matrix (Fin 2) (Fin 2) B :=
    { toFun := fun w ↦
        r ^ m • (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
          (Polynomial.monomial m (1 : k) ⊗ₜ[k] w))).val
      map_add' := fun w₁ w₂ ↦ by
        simp only [TensorProduct.tmul_add, map_add]
        exact smul_add _ _ _
      map_smul' := fun c w ↦ by
        have h1 : (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
            (Polynomial.monomial m (1 : k) ⊗ₜ[k] (c • w)))).val =
            c • (currentJetMatrixEquiv k N (currentJetProjection k (N + 1)
              (Polynomial.monomial m (1 : k) ⊗ₜ[k] w))).val := by
          rw [TensorProduct.tmul_smul, map_smul, map_smul]
          rfl
        rw [h1, smul_comm]
        rfl }
  have heq : lhs = rhs := (slFinTwoBasis k).ext fun i ↦
    currentJetMatrixEquiv_mode_rescale k N m r i
  exact LinearMap.congr_fun heq z

/-- Positive-current modes in the `SL₂` tangent Lie algebra are exact rotation eigenvectors of
weight `m` under doubling `u ↦ 2u`. -/
theorem sl2JetTangent_positiveMode_mem_rotationWeight (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k) :
    (sl2JetKernelLieEquivPositiveCurrent k N).symm (positiveCurrentJetMode k N m hm z) ∈
      rotationWeight
        (derivationCompLieHom (B := k)
          (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) 2 N)).toLinearMap m :=
  Module.End.mem_eigenspace_iff.mpr (sl2JetTangent_rescale_positiveMode k N 2 m hm z)

/-- Concrete `PositiveCurrentRotation` witness for `SL₂` at every jet level `N`. -/
theorem sl2PositiveCurrentRotation :
    PositiveCurrentRotation k (SpecialLinear.coordinateHopfAlgebra k 2) N
      (sl2JetKernelLieEquivPositiveCurrent k N) :=
  fun m hm z ↦ sl2JetTangent_rescale_positiveMode k N 2 m hm z

variable [CharZero k]

/-- Positive-current modes in the `PGL₂` tangent Lie algebra are exact rotation eigenvectors of
weight `m` under doubling `u ↦ 2u`. -/
theorem pgl2JetTangent_positiveMode_mem_rotationWeight (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k) :
    (pgl2JetKernelLieEquivPositiveCurrent k N).symm (positiveCurrentJetMode k N m hm z) ∈
      rotationWeight
        (derivationCompLieHom (B := k)
          (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) 2 N)).toLinearMap
        m :=
  Module.End.mem_eigenspace_iff.mpr (pgl2JetTangent_rescale_positiveMode k N 2 m hm z)

/-- Concrete `PositiveCurrentRotation` witness for `PGL₂` at every jet level `N`. -/
theorem pgl2PositiveCurrentRotation :
    PositiveCurrentRotation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N
      (pgl2JetKernelLieEquivPositiveCurrent k N) :=
  fun m hm z ↦ pgl2JetTangent_rescale_positiveMode k N 2 m hm z

/-- The central isogeny `pgl2JetKernelEquivSL2 k N` intertwines the finite Hopf rotations of
`PGL₂` and `SL₂` for every scalar `r : k`. -/
theorem pgl2JetKernelEquivSL2_comp_rescale (r : k) :
    (pgl2JetKernelEquivSL2 k N).toBialgHom.comp
        (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N) =
      (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N).comp
        (pgl2JetKernelEquivSL2 k N).toBialgHom :=
  etaleJetKernelEquiv_comp_rescale k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    (SpecialLinear.coordinateHopfAlgebra k 2) N
    (SpecialLinear.conjugationMap 2 k).hom (sl2ConjugationMap_etale k).formallyEtale r

/-- The tangent differential of the inverse central isogeny intertwines the `PGL₂` and `SL₂`
rotation differentials. -/
theorem pgl2JetKernelEquivSL2_symm_derivation_rescale (r : k) :
    (derivationCompLieHom (B := k) (pgl2JetKernelEquivSL2 k N).symm.toBialgHom).comp
        (derivationCompLieHom (B := k)
          (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N)) =
      (derivationCompLieHom (B := k)
          (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N)).comp
        (derivationCompLieHom (B := k) (pgl2JetKernelEquivSL2 k N).symm.toBialgHom) :=
  etaleJetKernelEquiv_symm_derivation_rescale k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    (SpecialLinear.coordinateHopfAlgebra k 2) N
    (SpecialLinear.conjugationMap 2 k).hom (sl2ConjugationMap_etale k).formallyEtale r

end CurrentModeScaling

/-- Bundled package for Section 3 (`FiniteRotation`, `FiniteRotationTangent`, `EtaleRotation`,
`CurrentRotation`, `PGLCurrentRotation`): finite-jet loop rescaling, tangent-mode scaling,
étale kernel transfer, and positive-mode rescaling for both `SL₂` and `PGL₂` current jets. -/
structure FiniteEtaleCurrentRotationPackage (k : Type) [Field k] [CharZero k] (N : ℕ) : Prop where
  /-- Finite-jet pullback intertwines `SL₂` coordinate rotations. -/
  sl2_pullback_rescale : ∀ (r : k),
    (kernelJetPullback k (SpecialLinear.coordinateHopfAlgebra k 2) N).comp
        (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N) =
      (kernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r).comp
        (kernelJetPullback k (SpecialLinear.coordinateHopfAlgebra k 2) N)
  /-- Finite-jet pullback intertwines `PGL₂` coordinate rotations. -/
  pgl2_pullback_rescale : ∀ (r : k),
    (kernelJetPullback k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N).comp
        (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N) =
      (kernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r).comp
        (kernelJetPullback k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N)
  /-- Matrix entries of any degree-`m` mode scale by `r^m` under truncated substitution. -/
  matrix_mode_rescale : ∀ (m : ℕ) (r : k) (z : sl (Fin 2) k),
    (currentJetMatrixEquiv k N
        (currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k] z))).val.map
        (jetRescaleCoeff k N r) =
      r ^ m • (currentJetMatrixEquiv k N
        (currentJetProjection k (N + 1) (Polynomial.monomial m (1 : k) ⊗ₜ[k] z))).val
  /-- The central isogeny `PGL₂ → SL₂` on finite congruence kernels intertwines Hopf rotations. -/
  etale_rescale : ∀ (r : k),
    (pgl2JetKernelEquivSL2 k N).toBialgHom.comp
        (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N) =
      (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N).comp
        (pgl2JetKernelEquivSL2 k N).toBialgHom
  /-- Positive-mode rescaling for `SL₂` current jets. -/
  sl2_positive_rescale : ∀ (r : k) (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k),
    let d := (sl2JetKernelLieEquivPositiveCurrent k N).symm (positiveCurrentJetMode k N m hm z)
    derivationCompLieHom (B := k)
      (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N) d = r ^ m • d
  /-- Positive-mode rescaling for `PGL₂` current jets. -/
  pgl2_positive_rescale : ∀ (r : k) (m : ℕ) (hm : m ≠ 0) (z : sl (Fin 2) k),
    let d := (pgl2JetKernelLieEquivPositiveCurrent k N).symm (positiveCurrentJetMode k N m hm z)
    derivationCompLieHom (B := k)
      (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N) d = r ^ m • d

namespace FiniteEtaleCurrentRotationPackage

variable {k : Type} [Field k] [CharZero k] {N : ℕ}

/-- Canonical constructor of `FiniteEtaleCurrentRotationPackage` for every jet level `N`. -/
theorem canonical (k : Type) [Field k] [CharZero k] (N : ℕ) :
    FiniteEtaleCurrentRotationPackage k N where
  sl2_pullback_rescale r :=
    kernelJetPullback_comp_rescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N
  pgl2_pullback_rescale r :=
    kernelJetPullback_comp_rescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N
  matrix_mode_rescale := currentJetMatrixEquiv_mode_rescale_any k N
  etale_rescale := pgl2JetKernelEquivSL2_comp_rescale k N
  sl2_positive_rescale := sl2JetTangent_rescale_positiveMode k N
  pgl2_positive_rescale := pgl2JetTangent_rescale_positiveMode k N

/-- Extracts the `PositiveCurrentRotation` property for `SL₂`. -/
theorem sl2_positiveCurrentRotation (P : FiniteEtaleCurrentRotationPackage k N) :
    PositiveCurrentRotation k (SpecialLinear.coordinateHopfAlgebra k 2) N
      (sl2JetKernelLieEquivPositiveCurrent k N) :=
  fun m hm z ↦ P.sl2_positive_rescale 2 m hm z

/-- Extracts the `PositiveCurrentRotation` property for `PGL₂`. -/
theorem pgl2_positiveCurrentRotation (P : FiniteEtaleCurrentRotationPackage k N) :
    PositiveCurrentRotation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N
      (pgl2JetKernelLieEquivPositiveCurrent k N) :=
  fun m hm z ↦ P.pgl2_positive_rescale 2 m hm z

/-- Underlying finite Hochschild cochains of fixed-weight jet complexes are rotation eigenvectors
for any formally smooth group `H`. -/
theorem fixedJetWeight_eigenvector (k : Type) [Field k] (N : ℕ)
    (H : Type) [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H] (w n : ℕ)
    (x : (fixedJetWeightComplex k H N w).X n) :
    (fixedJetWeightToCochains k H N w).f n x ∈
      rotationWeight (trivialCochainsMap (jetKernelRescale k H 2 N) n) w :=
  fixedJetWeight_rotation k H N w n x

/-- Unit rescaling induces a bialgebra automorphism of `SL2JetKernel k N`. -/
def sl2UnitEquiv (k : Type) [Field k] (N : ℕ) (u : kˣ) :
    SL2JetKernel k N ≃ₐc[k] SL2JetKernel k N :=
  jetKernelRescaleUnitEquiv k (SpecialLinear.coordinateHopfAlgebra k 2) N u

/-- Unit rescaling induces a bialgebra automorphism of `PGL2JetKernel k N`. -/
def pgl2UnitEquiv (k : Type) [Field k] (N : ℕ) (u : kˣ) :
    PGL2JetKernel k N ≃ₐc[k] PGL2JetKernel k N :=
  jetKernelRescaleUnitEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N u

end FiniteEtaleCurrentRotationPackage

end FiniteEtaleCurrentRotation

/-! ## Section 4: Finite Relative Current Comparison -/

section FiniteRelativeCurrentComparison

section GeneralComparison

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] (N w : ℕ)

attribute [local instance] Comodule.trivial

local notation "A" => jetKernelHopfAlgebra k H N
local notation "T" => TangentLie k A
local notation "Scalar" => Coeff k
local notation "S" => TangentScalarModule k A
local notation "I" => PositiveCurrentJet k N
local notation "J" => LieHom.range (currentJetConstantSection k N)
local notation "F" => fixedJetWeightComplex k H N w
local notation "D" => jetWeightRelativeComplex k (N + 1) w
local notation "C" => LieModule.Cohomology.cochainComplex k T S

/-- Including the finite relative weight complex into the full relative complex is monic. -/
theorem mono_jetWeightRelativeInclusion :
    Mono (jetWeightRelativeInclusion k N w) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).mpr (jetWeightRelativeInclusion_injective k N w n)

variable (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)

/-- Restricting the finite relative weight complex to the tangent CE complex is a monomorphism. -/
theorem mono_jetWeightRelativeToTangent :
    Mono (jetWeightRelativeToTangent k H N w e) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).mpr (jetWeightRelativeToTangent_injective k H N w e n)

variable [CharZero k] [Algebra.FormallySmooth k H]
variable (hrot : PositiveCurrentRotation k H N e) (hinv : ConstantInvariantComparison k H N w e)

/-- Uniqueness of the lifted finite relative comparison: any cochain map factoring the absolute
comparison through `jetWeightRelativeToTangent` equals `finiteRelativeComparison`. -/
theorem finiteRelativeComparison_unique (g : F ⟶ D)
    (hg : g ≫ jetWeightRelativeToTangent k H N w e =
      fixedJetWeightToCochains k H N w ≫ hochschildToTangentCE k A) :
    g = finiteRelativeComparison k H N w e hrot hinv := by
  have : Mono (jetWeightRelativeToTangent k H N w e) :=
    mono_jetWeightRelativeToTangent k H N w e
  rw [← cancel_mono (jetWeightRelativeToTangent k H N w e), hg, finiteRelativeComparison_comp]

/-- Pointwise evaluation of `finiteRelativeComparison` on positive current arguments recovers the
absolute tangent CE cochain. -/
theorem finiteRelativeComparison_apply_positive (n : ℕ) (x : (F).X n) (v : Fin n → T) :
    ((finiteRelativeComparison k H N w e hrot hinv).f n x).val (fun j ↦ (e (v j)).val) =
      (show T [⋀^Fin n]→ₗ[k] S from
        (hochschildToTangentCE k A).f n ((fixedJetWeightToCochains k H N w).f n x)) v := by
  have hcomp := finiteRelativeComparison_comp k H N w e hrot hinv
  have hf := DFunLike.congr_fun (congrArg (fun φ : F ⟶ C ↦ (φ.f n).hom) hcomp) x
  have hval := congrArg (fun ω : T [⋀^Fin n]→ₗ[k] S ↦ ω v) hf
  rw [← jetWeightRelativeToTangent_apply k H N w e n
    ((finiteRelativeComparison k H N w e hrot hinv).f n x) v]
  exact hval

/-- Explicitly identifies the value of `finiteRelativeComparison` in degree `n` with the
split relative extension `SplitRelative.extend` of `fixedJetWeightPositiveCochain`. -/
theorem finiteRelativeComparison_val_eq_extend (n : ℕ) (x : (F).X n) :
    ((finiteRelativeComparison k H N w e hrot hinv).f n x).val =
      (SplitRelative.extend (M := Scalar) J I (currentJetRelativeProjection k N) n
        ⟨fixedJetWeightPositiveCochain k H N w e n x, hinv n x⟩).val := by
  let p := currentJetRelativeProjection k N
  let ω : LieModule.maxTrivSubmodule k J (I [⋀^Fin n]→ₗ[k] Scalar) :=
    ⟨fixedJetWeightPositiveCochain k H N w e n x, hinv n x⟩
  have hmem : (SplitRelative.extend (M := Scalar) J I p n ω).val ∈
      jetWeightRelativeCochains k (N + 1) w n := by
    refine extend_mem_jetWeightRelativeCochains k N w n ω fun m z hm ↦ ?_
    let v : Fin n → I := fun j ↦
      ⟨currentJetProjection k (N + 1) (Polynomial.monomial (m j) (1 : k) ⊗ₜ[k] z j),
        currentJetMode_mem_positive k N (m j) (hm j) (z j)⟩
    have he := fixedJetWeight_tangentCE_rotation k H N w n x (e.symm ∘ v)
    have hfun : derivationCompLieHom (B := k) (jetKernelRescale k H 2 N) ∘ (e.symm ∘ v) =
        (fun j ↦ e.symm ((2 : k) ^ m j • v j)) := by
      funext j
      exact (hrot (m j) (hm j) (z j)).trans (e.symm.map_smul _ _).symm
    dsimp only at he
    rw [hfun] at he
    change fixedJetWeightPositiveCochain k H N w e n x (fun j ↦ (2 : k) ^ m j • v j) =
      (2 : k) ^ w • fixedJetWeightPositiveCochain k H N w e n x v
    rw [fixedJetWeightPositiveCochain_apply, fixedJetWeightPositiveCochain_apply]
    exact he
  let y : (D).X n := ⟨(SplitRelative.extend (M := Scalar) J I p n ω).val, hmem⟩
  have hy : (jetWeightRelativeToTangent k H N w e).f n
      ((finiteRelativeComparison k H N w e hrot hinv).f n x) =
      (jetWeightRelativeToTangent k H N w e).f n y := by
    apply AlternatingMap.ext
    intro v
    rw [jetWeightRelativeToTangent_apply, jetWeightRelativeToTangent_apply,
      finiteRelativeComparison_apply_positive]
    change _ = ω.val (fun j ↦ p.proj (e (v j)).val)
    have hp : (fun j ↦ p.proj (e (v j)).val) = e ∘ v := funext fun j ↦ p.proj_ideal (e (v j))
    rw [hp]
    change _ = fixedJetWeightPositiveCochain k H N w e n x (e ∘ v)
    rw [fixedJetWeightPositiveCochain_apply]
    have he : e.symm ∘ e ∘ v = v := funext fun j ↦ e.symm_apply_apply (v j)
    rw [he]
  exact congrArg Subtype.val (jetWeightRelativeToTangent_injective k H N w e n hy)

include e hrot hinv in
/-- Given linear reductivity of `H` and an absolute quasi-isomorphism `hochschildToTangentCE`,
every positive-degree homology group of `fixedJetWeightComplex k H N w` vanishes for `w ≤ N`. -/
theorem isZero_fixedJetWeight_pos_homology_of_tangentCE
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (hw : w ≤ N) (m : ℕ)
    [QuasiIsoAt (hochschildToTangentCE k A) (m + 1)] :
    IsZero ((fixedJetWeightComplex k H N w).homology (m + 1)) :=
  isZero_fixedJetWeight_pos_homology_of_comparison k H hH N w m hw
    (hochschildToTangentCE k A)
    (finiteRelativeComparison k H N w e hrot hinv)
    (jetWeightRelativeToTangent k H N w e)
    (finiteRelativeComparison_comp k H N w e hrot hinv).symm

/-- Given linear reductivity of `H`, an absolute quasi-isomorphism `hochschildToTangentCE`,
and a degree-`0` quasi-isomorphism check, `finiteRelativeComparison` is a quasi-isomorphism
in every degree for `w ≤ N`. -/
theorem quasiIso_finiteRelativeComparison_of_tangentCE
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (hw : w ≤ N)
    [QuasiIso (hochschildToTangentCE k A)]
    (h0 : QuasiIsoAt (finiteRelativeComparison k H N w e hrot hinv) 0) :
    QuasiIso (finiteRelativeComparison k H N w e hrot hinv) :=
  quasiIso_finiteJetWeight_of_comparison k H hH N w hw
    (hochschildToTangentCE k A)
    (finiteRelativeComparison k H N w e hrot hinv)
    (jetWeightRelativeToTangent k H N w e)
    (finiteRelativeComparison_comp k H N w e hrot hinv).symm h0

end GeneralComparison

section RankTwoConcreteComparison

variable (k : Type) [Field k] [CharZero k] (N w : ℕ)

/-- Concrete `ConstantInvariantComparison` witness for `SL₂` at level `N` and weight `w`. -/
theorem sl2ConstantInvariantComparison :
    ConstantInvariantComparison k (SpecialLinear.coordinateHopfAlgebra k 2) N w
      (sl2JetKernelLieEquivPositiveCurrent k N) :=
  fun n x ↦ sl2JetTangentCE_lie_invariant k N
    ((fixedJetWeightToCochains k (SpecialLinear.coordinateHopfAlgebra k 2) N w).f n x)
    (fixedJetWeightCochain_arcFixed k N w n x)

/-- Concrete `ConstantInvariantComparison` witness for `PGL₂` at level `N` and weight `w`. -/
theorem pgl2ConstantInvariantComparison :
    ConstantInvariantComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
      (pgl2JetKernelLieEquivPositiveCurrent k N) :=
  fun n x ↦ pgl2JetTangentCE_lie_invariant k N
    ((fixedJetWeightToCochains k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w).f n x)
    (fixedJetWeightCochain_arcFixed k N w n x)

/-- Canonical finite relative weight comparison cochain map for `SL₂`. -/
def sl2FiniteRelativeComparison :
    fixedJetWeightComplex k (SpecialLinear.coordinateHopfAlgebra k 2) N w ⟶
      jetWeightRelativeComplex k (N + 1) w :=
  finiteRelativeComparison k (SpecialLinear.coordinateHopfAlgebra k 2) N w
    (sl2JetKernelLieEquivPositiveCurrent k N)
    (sl2PositiveCurrentRotation k N)
    (sl2ConstantInvariantComparison k N w)

/-- Canonical finite relative weight comparison cochain map for `PGL₂`. -/
def pgl2FiniteRelativeComparison :
    fixedJetWeightComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w ⟶
      jetWeightRelativeComplex k (N + 1) w :=
  finiteRelativeComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
    (pgl2JetKernelLieEquivPositiveCurrent k N)
    (pgl2PositiveCurrentRotation k N)
    (pgl2ConstantInvariantComparison k N w)

/-- The `SL₂` finite relative weight comparison factors the absolute tangent CE comparison. -/
theorem sl2FiniteRelativeComparison_comp :
    sl2FiniteRelativeComparison k N w ≫
      jetWeightRelativeToTangent k (SpecialLinear.coordinateHopfAlgebra k 2) N w
        (sl2JetKernelLieEquivPositiveCurrent k N) =
      fixedJetWeightToCochains k (SpecialLinear.coordinateHopfAlgebra k 2) N w ≫
        hochschildToTangentCE k (SL2JetKernel k N) :=
  finiteRelativeComparison_comp k (SpecialLinear.coordinateHopfAlgebra k 2) N w
    (sl2JetKernelLieEquivPositiveCurrent k N)
    (sl2PositiveCurrentRotation k N)
    (sl2ConstantInvariantComparison k N w)

/-- The `PGL₂` finite relative weight comparison factors the absolute tangent CE comparison. -/
theorem pgl2FiniteRelativeComparison_comp :
    pgl2FiniteRelativeComparison k N w ≫
      jetWeightRelativeToTangent k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
        (pgl2JetKernelLieEquivPositiveCurrent k N) =
      fixedJetWeightToCochains k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w ≫
        hochschildToTangentCE k (PGL2JetKernel k N) :=
  finiteRelativeComparison_comp k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
    (pgl2JetKernelLieEquivPositiveCurrent k N)
    (pgl2PositiveCurrentRotation k N)
    (pgl2ConstantInvariantComparison k N w)

end RankTwoConcreteComparison

/-- Bundled package for Section 4 (`RelativeCurrentWeight`, `FiniteRelativeComparison`):
weight-compatible relative current cochains, injectivity of the jet-weight relative-to-tangent
map, and naturality/range certification of the finite relative weight comparison. -/
structure FiniteRelativeCurrentComparisonPackage (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H] (N w : ℕ) where
  /-- Identification of the finite congruence-kernel tangent Lie algebra with positive currents. -/
  tangentEquiv : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N
  /-- Rotation scales each positive current mode by its degree. -/
  positiveRotation : PositiveCurrentRotation k H N tangentEquiv
  /-- The transported comparison cochains are invariant under the constant Lie algebra. -/
  constantInvariant : ConstantInvariantComparison k H N w tangentEquiv

namespace FiniteRelativeCurrentComparisonPackage

variable {k H : Type} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H] {N w : ℕ}

attribute [local instance] Comodule.trivial

/-- Canonical finite relative current comparison package for `SL₂`. -/
def forSL2 (k : Type) [Field k] [CharZero k] (N w : ℕ) :
    FiniteRelativeCurrentComparisonPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N w where
  tangentEquiv := sl2JetKernelLieEquivPositiveCurrent k N
  positiveRotation := sl2PositiveCurrentRotation k N
  constantInvariant := sl2ConstantInvariantComparison k N w

/-- Canonical finite relative current comparison package for `PGL₂`. -/
def forPGL2 (k : Type) [Field k] [CharZero k] (N w : ℕ) :
    FiniteRelativeCurrentComparisonPackage k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w where
  tangentEquiv := pgl2JetKernelLieEquivPositiveCurrent k N
  positiveRotation := pgl2PositiveCurrentRotation k N
  constantInvariant := pgl2ConstantInvariantComparison k N w

/-- The finite relative weight comparison morphism bundled by the package. -/
def comparison (P : FiniteRelativeCurrentComparisonPackage k H N w) :
    fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w :=
  finiteRelativeComparison k H N w P.tangentEquiv P.positiveRotation P.constantInvariant

/-- The relative-to-tangent restriction morphism bundled by the package. -/
def relativeToTangent (P : FiniteRelativeCurrentComparisonPackage k H N w) :
    jetWeightRelativeComplex k (N + 1) w ⟶
      LieModule.Cohomology.cochainComplex k
        (TangentLie k (jetKernelHopfAlgebra k H N))
        (TangentScalarModule k (jetKernelHopfAlgebra k H N)) :=
  jetWeightRelativeToTangent k H N w P.tangentEquiv

/-- Degreewise injectivity of the jet-weight relative-to-tangent map. -/
theorem relativeToTangent_injective (P : FiniteRelativeCurrentComparisonPackage k H N w) (n : ℕ) :
    Function.Injective (P.relativeToTangent.f n) :=
  jetWeightRelativeToTangent_injective k H N w P.tangentEquiv n

/-- Range certification of the absolute tangent comparison inside `relativeToTangent`. -/
theorem comparison_mem_range (P : FiniteRelativeCurrentComparisonPackage k H N w)
    (n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    ((fixedJetWeightToCochains k H N w ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N)).f n) x ∈
      LinearMap.range (P.relativeToTangent.f n).hom :=
  finiteWeightComparison_mem_range k H N w P.tangentEquiv P.positiveRotation
    P.constantInvariant n x

/-- Naturality factorization
`comparison ≫ relativeToTangent = toCochains ≫ hochschildToTangentCE`. -/
theorem comparison_comp (P : FiniteRelativeCurrentComparisonPackage k H N w) :
    P.comparison ≫ P.relativeToTangent =
      fixedJetWeightToCochains k H N w ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N) :=
  finiteRelativeComparison_comp k H N w P.tangentEquiv P.positiveRotation P.constantInvariant

/-- Uniqueness of `P.comparison` as a lift across `P.relativeToTangent`. -/
theorem comparison_unique (P : FiniteRelativeCurrentComparisonPackage k H N w)
    (g : fixedJetWeightComplex k H N w ⟶ jetWeightRelativeComplex k (N + 1) w)
    (hg : g ≫ P.relativeToTangent =
      fixedJetWeightToCochains k H N w ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N)) :
    g = P.comparison :=
  finiteRelativeComparison_unique k H N w P.tangentEquiv P.positiveRotation P.constantInvariant g hg

/-- Split relative extension lands in `jetWeightRelativeCochains` and matches `P.comparison`. -/
theorem comparison_val_eq_extend (P : FiniteRelativeCurrentComparisonPackage k H N w)
    (n : ℕ) (x : (fixedJetWeightComplex k H N w).X n) :
    (P.comparison.f n x).val =
      (SplitRelative.extend (M := Coeff k)
        (LieHom.range (currentJetConstantSection k N)) (PositiveCurrentJet k N)
        (currentJetRelativeProjection k N) n
        ⟨fixedJetWeightPositiveCochain k H N w P.tangentEquiv n x,
          P.constantInvariant n x⟩).val :=
  finiteRelativeComparison_val_eq_extend k H N w P.tangentEquiv P.positiveRotation
    P.constantInvariant n x

/-- Positive-degree homology vanishing of `fixedJetWeightComplex` from an absolute tangent CE
quasi-isomorphism at level `N ≥ w`. -/
theorem isZero_fixedJetWeight_pos_homology (P : FiniteRelativeCurrentComparisonPackage k H N w)
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (hw : w ≤ N) (m : ℕ)
    [QuasiIsoAt (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)) (m + 1)] :
    IsZero ((fixedJetWeightComplex k H N w).homology (m + 1)) :=
  isZero_fixedJetWeight_pos_homology_of_tangentCE k H N w P.tangentEquiv P.positiveRotation
    P.constantInvariant hH hw m

/-- Promotion of `P.comparison` to a full quasi-isomorphism from an absolute tangent CE
quasi-isomorphism and a degree-`0` check. -/
theorem quasiIso_comparison (P : FiniteRelativeCurrentComparisonPackage k H N w)
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (hw : w ≤ N)
    [QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))]
    (h0 : QuasiIsoAt P.comparison 0) :
    QuasiIso P.comparison :=
  quasiIso_finiteRelativeComparison_of_tangentCE k H N w P.tangentEquiv P.positiveRotation
    P.constantInvariant hH hw h0

@[simp]
theorem forSL2_comparison (k : Type) [Field k] [CharZero k] (N w : ℕ) :
    (forSL2 k N w).comparison = sl2FiniteRelativeComparison k N w := rfl

@[simp]
theorem forPGL2_comparison (k : Type) [Field k] [CharZero k] (N w : ℕ) :
    (forPGL2 k N w).comparison = pgl2FiniteRelativeComparison k N w := rfl

end FiniteRelativeCurrentComparisonPackage

end FiniteRelativeCurrentComparison

/-! ## Section 5: Unifying Master Assembly for Paper X Lemma 7.9 -/

section MasterAssembly

/-- Top-level unifying master assembly connecting all four packages for both rank-two algebraic
groups `SL₂` and `PGL₂` over a characteristic-zero field `k`. -/
structure RotationJetWeightComparisonMaster (k : Type) [Field k] [CharZero k] where
  /-- Kernel rotation-weight and conjugation-invariant package for `SL₂`. -/
  sl2KernelRotation : KernelRotationWeightPackage k (SpecialLinear.coordinateHopfAlgebra k 2)
  /-- Kernel rotation-weight and conjugation-invariant package for `PGL₂`. -/
  pgl2KernelRotation :
    KernelRotationWeightPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Jet-weight stabilization and Reynolds retraction package for `SL₂`. -/
  sl2Stabilization :
    JetWeightStabilizationRetractionPackage k (SpecialLinear.coordinateHopfAlgebra k 2)
  /-- Jet-weight stabilization and Reynolds retraction package for `PGL₂`. -/
  pgl2Stabilization :
    JetWeightStabilizationRetractionPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Finite, étale, and positive-current rotation package at every jet level `N`. -/
  finiteEtaleRotation : ∀ N : ℕ, FiniteEtaleCurrentRotationPackage k N
  /-- Finite relative current comparison package for `SL₂` at every cutoff `N` and weight `w`. -/
  sl2RelativeComparison : ∀ N w : ℕ,
    FiniteRelativeCurrentComparisonPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N w
  /-- Finite relative current comparison package for `PGL₂` at every cutoff `N` and weight `w`. -/
  pgl2RelativeComparison : ∀ N w : ℕ,
    FiniteRelativeCurrentComparisonPackage k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w

namespace RotationJetWeightComparisonMaster

variable {k : Type} [Field k] [CharZero k]

/-- Canonical constructor of the full rank-two rotation and jet-weight comparison
master assembly over any characteristic-zero field `k`. -/
def canonical (k : Type) [Field k] [CharZero k] : RotationJetWeightComparisonMaster k where
  sl2KernelRotation := KernelRotationWeightPackage.canonical k _
  pgl2KernelRotation := KernelRotationWeightPackage.canonical k _
  sl2Stabilization := JetWeightStabilizationRetractionPackage.forSL2 k
  pgl2Stabilization := JetWeightStabilizationRetractionPackage.forPGL2 k
  finiteEtaleRotation := FiniteEtaleCurrentRotationPackage.canonical k
  sl2RelativeComparison := FiniteRelativeCurrentComparisonPackage.forSL2 k
  pgl2RelativeComparison := FiniteRelativeCurrentComparisonPackage.forPGL2 k

/-- Stabilized cochain-complex comparison map at the arc level for `SL₂` obtained by conjugating
`sl2RelativeComparison` with the finite-jet stabilization isomorphisms on both sides. -/
def sl2ArcWeightComparison (M : RotationJetWeightComparisonMaster k) (N w : ℕ) (hw : w ≤ N) :
    rotationWeightComplex
        (fixedArcKernelCochainRescale k (SpecialLinear.coordinateHopfAlgebra k 2) 2) w ⟶
      weightRelativeComplex k w :=
  (JetWeightStabilizationRetractionPackage.stabilizationIso k
      (SpecialLinear.coordinateHopfAlgebra k 2) N w hw).inv ≫
    (M.sl2RelativeComparison N w).comparison ≫
    (jetWeightRelativeIso k (Nat.lt_succ_of_le hw)).hom

/-- Stabilized cochain-complex comparison map at the arc level for `PGL₂` obtained by conjugating
`pgl2RelativeComparison` with the finite-jet stabilization isomorphisms on both sides. -/
def pgl2ArcWeightComparison (M : RotationJetWeightComparisonMaster k) (N w : ℕ) (hw : w ≤ N) :
    rotationWeightComplex
        (fixedArcKernelCochainRescale k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) 2) w ⟶
      weightRelativeComplex k w :=
  (JetWeightStabilizationRetractionPackage.stabilizationIso k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w hw).inv ≫
    (M.pgl2RelativeComparison N w).comparison ≫
    (jetWeightRelativeIso k (Nat.lt_succ_of_le hw)).hom

/-- Positive-degree homology of `fixedJetWeightComplex` vanishes for both `SL₂` and `PGL₂` at
every cutoff `N ≥ w` whenever the absolute finite tangent CE comparisons are quasi-isomorphisms
in positive degree. -/
theorem rankTwo_fixedJetWeight_pos_homology_isZero (M : RotationJetWeightComparisonMaster k)
    (N w m : ℕ) (hw : w ≤ N)
    [QuasiIsoAt (hochschildToTangentCE k (SL2JetKernel k N)) (m + 1)]
    [QuasiIsoAt (hochschildToTangentCE k (PGL2JetKernel k N)) (m + 1)] :
    IsZero ((fixedJetWeightComplex k (SpecialLinear.coordinateHopfAlgebra k 2) N w).homology
        (m + 1)) ∧
      IsZero ((fixedJetWeightComplex k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w).homology (m + 1)) :=
  ⟨(M.sl2RelativeComparison N w).isZero_fixedJetWeight_pos_homology
      M.sl2Stabilization.linearlyReductive hw m,
    (M.pgl2RelativeComparison N w).isZero_fixedJetWeight_pos_homology
      M.pgl2Stabilization.linearlyReductive hw m⟩

/-- Positive-degree homology of every rotation-weight piece of the Step A fixed arc-kernel complex
vanishes for both `SL₂` and `PGL₂` from absolute finite tangent CE quasi-isomorphisms at any
cutoff `N ≥ w`. -/
theorem rankTwo_arcRotationWeight_pos_homology_isZero (M : RotationJetWeightComparisonMaster k)
    (N w m : ℕ) (hw : w ≤ N)
    [QuasiIsoAt (hochschildToTangentCE k (SL2JetKernel k N)) (m + 1)]
    [QuasiIsoAt (hochschildToTangentCE k (PGL2JetKernel k N)) (m + 1)] :
    IsZero ((rotationWeightComplex
        (fixedArcKernelCochainRescale k (SpecialLinear.coordinateHopfAlgebra k 2) 2) w).homology
        (m + 1)) ∧
      IsZero ((rotationWeightComplex
        (fixedArcKernelCochainRescale k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) 2) w).homology
        (m + 1)) := by
  let P := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) (m + 1)
  obtain ⟨hSL, hPGL⟩ := M.rankTwo_fixedJetWeight_pos_homology_isZero N w m hw
  exact ⟨hSL.of_iso (P.mapIso
      (JetWeightStabilizationRetractionPackage.stabilizationIso k
        (SpecialLinear.coordinateHopfAlgebra k 2) N w hw).symm),
    hPGL.of_iso (P.mapIso
      (JetWeightStabilizationRetractionPackage.stabilizationIso k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w hw).symm)⟩

/-- `FiniteJetWeightComparison` for `SL₂` from absolute finite tangent CE quasi-isomorphisms and
degree-`0` checks at arbitrary cutoffs `N w ≥ w`. -/
theorem sl2_finiteJetWeightComparison (M : RotationJetWeightComparisonMaster k)
    (N : ℕ → ℕ) (hN : ∀ w, w ≤ N w)
    [∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k (N w)))]
    (h0 : ∀ w, QuasiIsoAt (M.sl2RelativeComparison (N w) w).comparison 0) :
    FiniteJetWeightComparison k (SpecialLinear.coordinateHopfAlgebra k 2) :=
  finiteJetWeightComparison_of_any_cutoff k (SpecialLinear.coordinateHopfAlgebra k 2) fun w ↦
    ⟨N w, hN w, (M.sl2RelativeComparison (N w) w).comparison,
      (M.sl2RelativeComparison (N w) w).quasiIso_comparison
        M.sl2Stabilization.linearlyReductive (hN w) (h0 w)⟩

/-- `FiniteJetWeightComparison` for `PGL₂` from absolute finite tangent CE quasi-isomorphisms and
degree-`0` checks at arbitrary cutoffs `N w ≥ w`. -/
theorem pgl2_finiteJetWeightComparison (M : RotationJetWeightComparisonMaster k)
    (N : ℕ → ℕ) (hN : ∀ w, w ≤ N w)
    [∀ w, QuasiIso (hochschildToTangentCE k (PGL2JetKernel k (N w)))]
    (h0 : ∀ w, QuasiIsoAt (M.pgl2RelativeComparison (N w) w).comparison 0) :
    FiniteJetWeightComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  finiteJetWeightComparison_of_any_cutoff k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    fun w ↦ ⟨N w, hN w, (M.pgl2RelativeComparison (N w) w).comparison,
      (M.pgl2RelativeComparison (N w) w).quasiIso_comparison
        M.pgl2Stabilization.linearlyReductive (hN w) (h0 w)⟩

/-- Summary theorem at arbitrary cutoffs `N w ≥ w`: absolute finite tangent CE
quasi-isomorphisms plus degree-`0` comparison checks yield Paper X Lemma 7.9
(`CohomologyOfRankTwoArcs k`) for both `SL₂⟦u⟧` and `PGL₂⟦u⟧`. -/
theorem cohomologyOfRankTwoArcs_of_cutoff (M : RotationJetWeightComparisonMaster k)
    (N : ℕ → ℕ) (hN : ∀ w, w ≤ N w)
    [∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k (N w)))]
    [∀ w, QuasiIso (hochschildToTangentCE k (PGL2JetKernel k (N w)))]
    (hSL0 : ∀ w, QuasiIsoAt (M.sl2RelativeComparison (N w) w).comparison 0)
    (hPGL0 : ∀ w, QuasiIsoAt (M.pgl2RelativeComparison (N w) w).comparison 0) :
    CohomologyOfRankTwoArcs k :=
  JetWeightStabilizationRetractionPackage.cohomologyOfRankTwoArcs k
    (M.sl2_finiteJetWeightComparison N hN hSL0)
    (M.pgl2_finiteJetWeightComparison N hN hPGL0)

/-- Summary theorem at the minimal diagonal cutoff `N = w`, without requiring degree-`0`
checks: positive-degree rational cohomology of both `L⁺SL₂` and `L⁺PGL₂` vanishes directly from
absolute finite tangent CE quasi-isomorphisms at every level `w`. -/
theorem cohomologyOfRankTwoArcs_of_absolute (M : RotationJetWeightComparisonMaster k)
    [∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k w))]
    [∀ w, QuasiIso (hochschildToTangentCE k (PGL2JetKernel k w))] :
    CohomologyOfRankTwoArcs k := by
  refine ⟨fun n ↦ ?_, fun _ n ↦ ?_⟩
  · apply IsZero.of_iso _
      (arcStepACohomologyIso k (SpecialLinear.coordinateHopfAlgebra k 2)
        M.sl2Stabilization.linearlyReductive (n + 1))
    rw [M.sl2Stabilization.fixedHomology_isZero_iff n]
    intro w
    exact (M.rankTwo_arcRotationWeight_pos_homology_isZero w w n le_rfl).1
  · apply IsZero.of_iso _
      (arcStepACohomologyIso k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        M.pgl2Stabilization.linearlyReductive (n + 1))
    rw [M.pgl2Stabilization.fixedHomology_isZero_iff n]
    intro w
    exact (M.rankTwo_arcRotationWeight_pos_homology_isZero w w n le_rfl).2

end RotationJetWeightComparisonMaster

/-- Top-level standalone master theorem: absolute finite tangent CE quasi-isomorphisms for
`SL2JetKernel k w` and `PGL2JetKernel k w` at every weight `w` imply `CohomologyOfRankTwoArcs k`
(Paper X Lemma 7.9) over any characteristic-zero field `k`, collecting all 15 reduction modules. -/
theorem cohomologyOfRankTwoArcs_of_finiteTangentCE (k : Type) [Field k] [CharZero k]
    [∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k w))]
    [∀ w, QuasiIso (hochschildToTangentCE k (PGL2JetKernel k w))] :
    CohomologyOfRankTwoArcs k :=
  (RotationJetWeightComparisonMaster.canonical k).cohomologyOfRankTwoArcs_of_absolute

end MasterAssembly

end ExoticS4.ArcGroup.Reduction.RotationJetWeightComparisonAssembly
