/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.ArcKernel
public import ExoticS4.Lib.ArcGroup.Reduction.SplitKernel
public import ExoticS4.Lib.ArcGroup.Reduction.KernelResolution
public import ExoticS4.Lib.ArcGroup.Reduction.KernelCochains
public import ExoticS4.Lib.ArcGroup.Reduction.SplitRelativeCochains
public import ExoticS4.Lib.ArcGroup.Reduction.CurrentRelativeCochains
public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback
public import ExoticS4.Lib.ArcGroup.Reduction.JetPullback
public import ExoticS4.Lib.ArcGroup.Reduction.AmitsurToDeRham
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteDeRhamComparison
public import ExoticS4.Lib.ArcGroup.Reduction.ArcComparisonDegreeZero
public import ExoticS4.Lib.ArcGroup.Reduction.ComparisonNaturality
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteConjugation
public import ExoticS4.Lib.ArcGroup.Reduction.FiniteConjugationTangent
public import ExoticS4.Lib.ArcGroup.Reduction.ConstantLieInvariants

/-!
# Arc Congruence Kernel, de Rham Comparison, and Lie-Invariance Assembly

This pure-library assembly module unifies the 15 congruence-kernel, cochain-pullback,
Amitsur-to-de Rham comparison, and constant-conjugation Lie-invariance modules of
`ExoticS4/Lib/ArcGroup/Reduction/` implementing the characteristic-zero algebraic
framework of Paper X Lemma 7.9 (lines 4830–4913):

1. **Arc Congruence Kernel, Split Kernel & Homogeneous Resolution Package
   (`ArcKernelResolutionPackage`)**: unifies `ArcKernel`, `SplitKernel`, and
   `KernelResolution`. Establishes the right-group-action permutation and semidirect
   decomposition calculus on split affine group kernels, naturality of the first
   congruence-kernel point equivalences, coassociativity and counit laws of the
   constant-group conjugation coaction, exactness of the augmented homogeneous
   arc-kernel complex, and the linearly reductive injective resolution and Step A
   comparison.
2. **Kernel, Split-Relative & Current-Relative Cochains with Pullbacks
   (`KernelRelativeCochainPullbackPackage`)**: unifies `KernelCochains`,
   `SplitRelativeCochains`, `CurrentRelativeCochains`, `CochainPullback`, and
   `JetPullback`. Establishes differential squares across the coordinate shear,
   Step A cohomology vanishing criteria, full functoriality and monomorphism of
   trivial-coefficient Hochschild pullbacks, iterated finite-jet truncations and
   smoothness injectivity, direct-sum splitting and homology isomorphisms for
   split-relative and current-relative Lie cochain complexes, and compatibility with
   jet-weight relative subcomplexes.
3. **Amitsur-to-de Rham Finite Comparison, Degree-Zero Arc Comparison & Naturality
   (`AmitsurDeRhamComparisonNaturalityPackage`)**: unifies `AmitsurToDeRham`,
   `FiniteDeRhamComparison`, `ArcComparisonDegreeZero`, and `ComparisonNaturality`.
   Establishes functoriality of Amitsur pullbacks, low-degree diagonal evaluations,
   two-square cochain-complex naturality of `hochschildToInvariantForms` and
   `hochschildToTangentCE` along arbitrary Hopf morphisms (with étale transfer
   between `SL₂` and `PGL₂` finite kernels), automatic degree-zero quasi-isomorphism
   from absolute comparisons, and promotion to all-degree relative quasi-isomorphisms.
4. **Finite Conjugation, Tangent Action & Constant Lie Invariants Package
   (`FiniteConjugationLieInvariantsPackage`)**: unifies `FiniteConjugation`,
   `FiniteConjugationTangent`, and `ConstantLieInvariants`. Establishes right-action
   `BialgEquiv` group laws for finite and arc-kernel constant conjugation, commutation
   with truncation and loop rescaling, tangent Lie-automorphism actions and étale
   matrix compatibility, differential compatibility of `jetTangentCEPositiveCochain`,
   and full constant Lie invariance and relative-cochain lifting for `SL₂` and `PGL₂`.
5. **Master Arc-Kernel de Rham Comparison & Lie-Invariance Assembly
   (`ArcKernelDeRhamComparisonMaster`)**: binds all four packages for both rank-two
   groups `SL₂` and `PGL₂` over any characteristic-zero field `k`, delivering summary
   master theorems connecting polynomial finite-kernel presentations, étale transfer,
   constant Lie invariance, relative finite-weight quasi-isomorphisms, and positive
   rational cohomology vanishing for Paper X Lemma 7.9.
-/

@[expose] public noncomputable section

namespace ExoticS4.ArcGroup.Reduction.ArcKernelDeRhamComparisonAssembly

open CategoryTheory CategoryTheory.Limits TauCeti WithConv LieAlgebra.SpecialLinear
open ExoticS4.ArcGroup ExoticS4.ArcGroup.Unipotent ExoticS4.ArcGroup.Reduction
open TauCeti.LieModule.Cohomology
open scoped PowerSeries Polynomial TensorProduct BigOperators

set_option maxSynthPendingDepth 6

/-! ## Section 1: Arc Congruence Kernel, Split Kernel & Homogeneous Resolution Package -/

section ArcKernelResolution

section SplitKernelCalculus

universe u

variable {k : Type u} [CommRing k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

include hs

/-- Acting by `g` then `g⁻¹` on a split-kernel point returns the original point. -/
@[simp]
theorem splitKernel_act_inv_right (R : CommAlgCat.{u} k)
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    SplitKernel.act f s hs R (SplitKernel.act f s hs R x g) g⁻¹ = x := by
  rw [SplitKernel.act_mul, mul_inv_cancel, SplitKernel.act_one]

/-- Acting by `g⁻¹` then `g` on a split-kernel point returns the original point. -/
@[simp]
theorem splitKernel_act_inv_left (R : CommAlgCat.{u} k)
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) (g : WithConv (B →ₐ[k] R)) :
    SplitKernel.act f s hs R (SplitKernel.act f s hs R x g⁻¹) g = x := by
  rw [SplitKernel.act_mul, inv_mul_cancel, SplitKernel.act_one]

/-- Each ambient group point acts as a permutation on split-kernel points. -/
def splitKernelActPerm (R : CommAlgCat.{u} k) (g : WithConv (B →ₐ[k] R)) :
    Equiv.Perm (WithConv (SplitKernel.kernel f →ₐ[k] R)) where
  toFun x := SplitKernel.act f s hs R x g
  invFun x := SplitKernel.act f s hs R x g⁻¹
  left_inv x := splitKernel_act_inv_right f s hs R x g
  right_inv x := splitKernel_act_inv_left f s hs R x g

/-- Restricting the homogeneous-space action to the section preserves the kernel identity. -/
theorem splitKernel_act_section_one (R : CommAlgCat.{u} k) (g : WithConv (D →ₐ[k] R)) :
    SplitKernel.act f s hs R 1 (BialgHom.mapDomain s.hom g) = 1 := by
  apply SplitKernel.inclusion_injective f R
  rw [SplitKernel.act_section, map_one, mul_one, inv_mul_cancel]

/-- Restricting the homogeneous-space action to the section acts by group homomorphisms. -/
theorem splitKernel_act_section_mul (R : CommAlgCat.{u} k)
    (x y : WithConv (SplitKernel.kernel f →ₐ[k] R)) (g : WithConv (D →ₐ[k] R)) :
    SplitKernel.act f s hs R (x * y) (BialgHom.mapDomain s.hom g) =
      SplitKernel.act f s hs R x (BialgHom.mapDomain s.hom g) *
        SplitKernel.act f s hs R y (BialgHom.mapDomain s.hom g) := by
  apply SplitKernel.inclusion_injective f R
  rw [map_mul, SplitKernel.act_section, SplitKernel.act_section, SplitKernel.act_section, map_mul]
  group

/-- Restricting the homogeneous-space action to the section commutes with kernel inversion. -/
theorem splitKernel_act_section_inv (R : CommAlgCat.{u} k)
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) (g : WithConv (D →ₐ[k] R)) :
    SplitKernel.act f s hs R x⁻¹ (BialgHom.mapDomain s.hom g) =
      (SplitKernel.act f s hs R x (BialgHom.mapDomain s.hom g))⁻¹ := by
  apply SplitKernel.inclusion_injective f R
  rw [map_inv, SplitKernel.act_section, SplitKernel.act_section, map_inv]
  group

/-- Conjugation by a section point packaged as a group automorphism of split-kernel points. -/
def splitKernelSectionConjAut (R : CommAlgCat.{u} k) (g : WithConv (D →ₐ[k] R)) :
    MulAut (WithConv (SplitKernel.kernel f →ₐ[k] R)) where
  toFun x := SplitKernel.act f s hs R x (BialgHom.mapDomain s.hom g)
  invFun x := SplitKernel.act f s hs R x (BialgHom.mapDomain s.hom g⁻¹)
  left_inv x := by
    dsimp only
    rw [SplitKernel.act_mul, ← map_mul, mul_inv_cancel, map_one, SplitKernel.act_one]
  right_inv x := by
    dsimp only
    rw [SplitKernel.act_mul, ← map_mul, inv_mul_cancel, map_one, SplitKernel.act_one]
  map_mul' x y := splitKernel_act_section_mul f s hs R x y g

/-- Evaluation of `splitKernelSectionConjAut` on a split-kernel point. -/
@[simp]
theorem splitKernelSectionConjAut_apply (R : CommAlgCat.{u} k) (g : WithConv (D →ₐ[k] R))
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) :
    splitKernelSectionConjAut f s hs R g x =
      SplitKernel.act f s hs R x (BialgHom.mapDomain s.hom g) :=
  rfl

/-- Section conjugation is anti-multiplicative in the acting section point. -/
theorem splitKernelSectionConjAut_mul (R : CommAlgCat.{u} k) (g₁ g₂ : WithConv (D →ₐ[k] R))
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) :
    splitKernelSectionConjAut f s hs R (g₁ * g₂) x =
      splitKernelSectionConjAut f s hs R g₂ (splitKernelSectionConjAut f s hs R g₁ x) := by
  rw [splitKernelSectionConjAut_apply, splitKernelSectionConjAut_apply,
    splitKernelSectionConjAut_apply, map_mul, ← SplitKernel.act_mul]

/-- Every ambient point factors uniquely as a section point times a kernel point. -/
theorem splitKernel_ambient_factorization (R : CommAlgCat.{u} k) (b : WithConv (B →ₐ[k] R)) :
    BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom b) *
        SplitKernel.inclusion f R (SplitKernel.act f s hs R 1 b) = b := by
  rw [SplitKernel.inclusion_act, SplitKernel.normalized, map_one, mul_one, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- Recovering the quotient factor from a semidirect product `s(d) * inclusion(x)`. -/
theorem splitKernel_eval_semidirect (R : CommAlgCat.{u} k)
    (d : WithConv (D →ₐ[k] R)) (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) :
    BialgHom.mapDomain f.hom (BialgHom.mapDomain s.hom d * SplitKernel.inclusion f R x) = d := by
  rw [map_mul, SplitKernel.evaluation_section f s hs, SplitKernel.evaluation_inclusion, mul_one]

/-- Recovering the kernel factor from a semidirect product `s(d) * inclusion(x)`. -/
theorem splitKernel_act_one_semidirect (R : CommAlgCat.{u} k)
    (d : WithConv (D →ₐ[k] R)) (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) :
    SplitKernel.act f s hs R 1 (BialgHom.mapDomain s.hom d * SplitKernel.inclusion f R x) = x := by
  apply SplitKernel.inclusion_injective f R
  rw [SplitKernel.inclusion_act, SplitKernel.normalized, splitKernel_eval_semidirect f s hs,
    map_one, mul_one, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Semidirect product bijection identifying ambient `R`-points with pairs `(d, x)` of a
base point and a split-kernel point. -/
def splitKernelPointsSemidirectEquiv (R : CommAlgCat.{u} k) :
    WithConv (B →ₐ[k] R) ≃ WithConv (D →ₐ[k] R) × WithConv (SplitKernel.kernel f →ₐ[k] R) where
  toFun b := (BialgHom.mapDomain f.hom b, SplitKernel.act f s hs R 1 b)
  invFun p := BialgHom.mapDomain s.hom p.1 * SplitKernel.inclusion f R p.2
  left_inv b := splitKernel_ambient_factorization f s hs R b
  right_inv p := Prod.ext (splitKernel_eval_semidirect f s hs R p.1 p.2)
    (splitKernel_act_one_semidirect f s hs R p.1 p.2)

/-- Evaluation of `splitKernelPointsSemidirectEquiv` on an ambient point. -/
@[simp]
theorem splitKernelPointsSemidirectEquiv_apply (R : CommAlgCat.{u} k)
    (b : WithConv (B →ₐ[k] R)) :
    splitKernelPointsSemidirectEquiv f s hs R b =
      (BialgHom.mapDomain f.hom b, SplitKernel.act f s hs R 1 b) :=
  rfl

/-- Multiplication law in the split-kernel semidirect product coordinates. -/
theorem splitKernelPointsSemidirectEquiv_mul (R : CommAlgCat.{u} k)
    (b₁ b₂ : WithConv (B →ₐ[k] R)) :
    splitKernelPointsSemidirectEquiv f s hs R (b₁ * b₂) =
      (BialgHom.mapDomain f.hom b₁ * BialgHom.mapDomain f.hom b₂,
        splitKernelSectionConjAut f s hs R (BialgHom.mapDomain f.hom b₂)
            (SplitKernel.act f s hs R 1 b₁) *
          SplitKernel.act f s hs R 1 b₂) := by
  refine Prod.ext (map_mul (BialgHom.mapDomain f.hom) b₁ b₂) ?_
  change SplitKernel.act f s hs R 1 (b₁ * b₂) =
    SplitKernel.act f s hs R (SplitKernel.act f s hs R 1 b₁)
        (BialgHom.mapDomain s.hom (BialgHom.mapDomain f.hom b₂)) *
      SplitKernel.act f s hs R 1 b₂
  apply SplitKernel.inclusion_injective f R
  rw [map_mul, SplitKernel.act_section, SplitKernel.inclusion_act, SplitKernel.inclusion_act,
    SplitKernel.inclusion_act, SplitKernel.normalized, SplitKernel.normalized,
    SplitKernel.normalized, map_one, mul_one, map_mul, map_mul, mul_inv_rev]
  group

/-- The semidirect product bijection is natural in algebra homomorphisms `φ : R ⟶ S`. -/
theorem splitKernelPointsSemidirectEquiv_natural {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (b : WithConv (B →ₐ[k] R)) :
    splitKernelPointsSemidirectEquiv f s hs S (AlgHom.mapValue φ.hom b) =
      (AlgHom.mapValue φ.hom (splitKernelPointsSemidirectEquiv f s hs R b).1,
        AlgHom.mapValue φ.hom (splitKernelPointsSemidirectEquiv f s hs R b).2) := by
  refine Prod.ext ?_ ?_
  · exact BialgHom.mapDomain_mapValue_apply f.hom φ.hom b
  · change SplitKernel.act f s hs S 1 (AlgHom.mapValue φ.hom b) =
      AlgHom.mapValue φ.hom (SplitKernel.act f s hs R 1 b)
    rw [SplitKernel.act_mapValue, map_one]

/-- The ambient section map `BialgHom.mapDomain s.hom` is injective on `R`-points. -/
theorem splitKernel_mapDomain_section_injective (R : CommAlgCat.{u} k) :
    Function.Injective (BialgHom.mapDomain (A := R) s.hom) :=
  Function.LeftInverse.injective (SplitKernel.evaluation_section f s hs R)

/-- The ambient evaluation map `BialgHom.mapDomain f.hom` is surjective on `R`-points. -/
theorem splitKernel_mapDomain_eval_surjective (R : CommAlgCat.{u} k) :
    Function.Surjective (BialgHom.mapDomain (A := R) f.hom) :=
  Function.RightInverse.surjective (SplitKernel.evaluation_section f s hs R)

/-- On coordinate Hopf algebras, `f.hom` is injective and `s.hom` is surjective. -/
theorem splitKernel_coord_injective_surjective :
    Function.Injective f.hom ∧ Function.Surjective s.hom := by
  have hcomp : ∀ d : D, s.hom (f.hom d) = d := fun d =>
    congrArg (fun g : D ⟶ D => g.hom d) hs
  exact ⟨Function.LeftInverse.injective hcomp, Function.RightInverse.surjective hcomp⟩

/-- The section-restricted conjugation coaction on any split kernel, as an algebra map. -/
def splitKernelConjCoactAlgHom :
    SplitKernel.kernel f →ₐ[k] SplitKernel.kernel f ⊗[k] D :=
  (Algebra.TensorProduct.map (AlgHom.id k (SplitKernel.kernel f)) s.hom.toAlgHom).comp
    (SplitKernel.coactAlgHom f s hs)

/-- Evaluating `splitKernelConjCoactAlgHom` against a pair of points computes section
conjugation. -/
theorem productMap_comp_splitKernelConjCoactAlgHom (R : CommAlgCat.{u} k)
    (x : WithConv (SplitKernel.kernel f →ₐ[k] R)) (g : WithConv (D →ₐ[k] R)) :
    (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp
        (splitKernelConjCoactAlgHom f s hs) =
      (splitKernelSectionConjAut f s hs R g x).ofConv := by
  rw [splitKernelSectionConjAut_apply]
  have hprod :
      (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp
          (Algebra.TensorProduct.map (AlgHom.id k (SplitKernel.kernel f)) s.hom.toAlgHom) =
        Algebra.TensorProduct.productMap x.ofConv (BialgHom.mapDomain s.hom g).ofConv := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [BialgHom.mapDomain_apply, ofConv_toConv]
  rw [splitKernelConjCoactAlgHom, ← AlgHom.comp_assoc, hprod]
  exact SplitKernel.productMap_comp_coactAlgHom f s hs R x (BialgHom.mapDomain s.hom g)

omit hs in
/-- The split kernel quotient annihilates the base algebra via the counit of `D`. -/
theorem splitKernel_quotient_comp_eval :
    (CommHopfAlgCat.mkQuotient B (CommHopfAlgCat.kernelHopfIdeal f)).hom.toAlgHom.comp
        f.hom.toAlgHom =
      (Algebra.ofId k (SplitKernel.kernel f)).comp (Bialgebra.counitAlgHom k D) := by
  let K := SplitKernel.kernel f
  let R := CommAlgCat.of k K
  have h := SplitKernel.evaluation_inclusion f R (toConv (AlgHom.id k K))
  have hincl : SplitKernel.inclusion f R (toConv (AlgHom.id k K)) =
      toConv (CommHopfAlgCat.mkQuotient B (CommHopfAlgCat.kernelHopfIdeal f)).hom.toAlgHom := by
    have hq := CommHopfAlgCat.quotientPointsHom_apply B (CommHopfAlgCat.kernelHopfIdeal f) R
      (toConv (AlgHom.id k K))
    rw [ofConv_toConv] at hq
    exact hq.trans (congrArg toConv (AlgHom.id_comp _))
  rw [hincl, BialgHom.mapDomain_apply, ofConv_toConv] at h
  have h1 := congrArg ofConv h
  rw [ofConv_toConv] at h1
  refine h1.trans (AlgHom.ext fun d => ?_)
  simp only [AlgHom.convOne_apply, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
    Algebra.ofId_apply]
  rfl

end SplitKernelCalculus

section ArcKernelProperties

universe u

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Constant arcs followed by evaluation at zero is the identity natural transformation on
group-valued points. -/
theorem constantArcPoints_comp_arcEvaluationPoints :
    constantArcPoints k H ≫ arcEvaluationPoints k H = 𝟙 _ := by
  ext R g
  change HopfAlgebra.positiveLoopEvalZero k H R
      (HopfAlgebra.positiveLoopPointsMulEquiv k H R
        ((HopfAlgebra.positiveLoopPointsMulEquiv k H R).symm
          (HopfAlgebra.constantPositiveLoop k H R g))) = g
  rw [MulEquiv.apply_symm_apply, HopfAlgebra.positiveLoopEvalZero_constantPositiveLoop]

/-- On coordinate Hopf algebras, `arcEvaluation k H` is injective and `constantArc k H` is
surjective. -/
theorem arcEvaluation_injective_and_constantArc_surjective :
    Function.Injective (arcEvaluation k H) ∧ Function.Surjective (constantArc k H) :=
  splitKernel_coord_injective_surjective (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H)

/-- Restricting the arc evaluation morphism to the first congruence kernel collapses to the
counit of `H`. -/
theorem arcKernelInclusion_comp_arcEvaluation :
    (arcKernelInclusion k H).toAlgHom.comp (arcEvaluation k H).toAlgHom =
      (Algebra.ofId k (arcKernelHopfAlgebra k H)).comp (Bialgebra.counitAlgHom k H) :=
  splitKernel_quotient_comp_eval (arcEvaluationHom k H)

/-- The concrete constant-group conjugation coaction agrees with the general split-kernel
conjugation coaction. -/
theorem constantKernelCoactAlgHom_eq_splitKernelConj :
    constantKernelCoactAlgHom k H =
      splitKernelConjCoactAlgHom (arcEvaluationHom k H) (constantArcHom k H)
        (arcSplitting k H) := by
  unfold constantKernelCoactAlgHom splitKernelConjCoactAlgHom
  rw [kernelCoaction_coactAlgHom]
  rfl

/-- Evaluating `constantKernelCoactAlgHom` at a pair of points `(x, g)` recovers constant-group
inverse conjugation on `arcKernelHopfAlgebra k H`. -/
theorem productMap_comp_constantKernelCoactAlgHom (R : CommAlgCat.{u} k)
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) (g : WithConv (H →ₐ[k] R)) :
    (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp (constantKernelCoactAlgHom k H) =
      (SplitKernel.act (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) R x
        (BialgHom.mapDomain (constantArc k H) g)).ofConv := by
  rw [constantKernelCoactAlgHom_eq_splitKernelConj]
  have h := productMap_comp_splitKernelConjCoactAlgHom
    (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) R x g
  rwa [splitKernelSectionConjAut_apply] at h

/-- The unit of `O(K₁)` is invariant under the constant-group conjugation algebra coaction. -/
@[simp]
theorem constantKernelCoactAlgHom_one :
    constantKernelCoactAlgHom k H 1 = 1 ⊗ₜ[k] (1 : H) := by
  rw [map_one, Algebra.TensorProduct.one_def]

/-- Coassociativity of the constant-group conjugation algebra coaction on `O(K₁)`. -/
theorem constantKernelCoactAlgHom_coassoc :
    (Algebra.TensorProduct.assoc k k k (arcKernelHopfAlgebra k H) H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (constantKernelCoactAlgHom k H) (AlgHom.id k H)).comp
          (constantKernelCoactAlgHom k H)) =
      (Algebra.TensorProduct.map (AlgHom.id k (arcKernelHopfAlgebra k H))
          (Bialgebra.comulAlgHom k H)).comp
        (constantKernelCoactAlgHom k H) := by
  let _ := constantKernelCoaction k H
  apply AlgHom.toLinearMap_injective
  simpa only [AlgHom.comp_toLinearMap, AlgEquiv.toAlgHom_toLinearMap,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
    Algebra.TensorProduct.assoc_toLinearEquiv, TensorProduct.AlgebraTensorModule.assoc_eq,
    Bialgebra.toLinearMap_comulAlgHom, AlgHom.toLinearMap_id,
    constantKernelCoactAlgHom_toLinearMap, ← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
    using (Comodule.coassoc (R := k) (C := H) (M := arcKernelHopfAlgebra k H))

/-- Counit law for the constant-group conjugation algebra coaction on `O(K₁)`. -/
theorem constantKernelCoactAlgHom_counit :
    (Algebra.TensorProduct.map (AlgHom.id k (arcKernelHopfAlgebra k H))
        (Bialgebra.counitAlgHom k H)).comp
      (constantKernelCoactAlgHom k H) =
      Algebra.TensorProduct.includeLeft := by
  let _ := constantKernelCoaction k H
  apply AlgHom.toLinearMap_injective
  simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_counitAlgHom,
    AlgHom.toLinearMap_id, constantKernelCoactAlgHom_toLinearMap, ← LinearMap.lTensor_def,
    Algebra.TensorProduct.toLinearMap_includeLeft, TensorProduct.AlgebraTensorModule.mk_eq]
    using (Comodule.lTensor_counit_comp_coact (R := k) (C := H) (M := arcKernelHopfAlgebra k H))

/-- Naturality of `arcKernelPointsEquiv` with respect to algebra homomorphisms `φ : R ⟶ S`. -/
theorem arcKernelPointsEquiv_natural {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    (arcKernelPointsEquiv k H S (AlgHom.mapValue φ.hom x)).val =
      AlgHom.mapValue (PowerSeries.mapAlgHom φ.hom) (arcKernelPointsEquiv k H R x).val := by
  change HopfAlgebra.positiveLoopPointsMulEquiv k H S
      (SplitKernel.inclusion (arcEvaluationHom k H) S (AlgHom.mapValue φ.hom x)) =
    AlgHom.mapValue (PowerSeries.mapAlgHom φ.hom)
      (HopfAlgebra.positiveLoopPointsMulEquiv k H R
        (SplitKernel.inclusion (arcEvaluationHom k H) R x))
  rw [SplitKernel.inclusion_mapValue, HopfAlgebra.positiveLoopPointsMulEquiv_naturality]

/-- Naturality of `arcKernelCongruencePointsEquiv` in the test algebra `R`. -/
theorem arcKernelCongruencePointsEquiv_natural {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    (arcKernelCongruencePointsEquiv k H S (AlgHom.mapValue φ.hom x)).val =
      AlgHom.mapValue (PowerSeries.mapAlgHom φ.hom)
        (arcKernelCongruencePointsEquiv k H R x).val :=
  arcKernelPointsEquiv_natural k H φ x

/-- Semidirect product decomposition of `R`-valued positive loops into constant points and
first congruence-kernel points: `L⁺G(R) ≃ G(R) × K₁(R)`. -/
def arcGroupSemidirectEquiv (R : CommAlgCat.{u} k) :
    WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R) ≃
      WithConv (H →ₐ[k] R) × WithConv (arcKernelHopfAlgebra k H →ₐ[k] R) :=
  splitKernelPointsSemidirectEquiv (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) R

/-- Semidirect product decomposition of `R`-valued positive loops into constant points and
elements of the scheme-theoretic first congruence subgroup. -/
def arcGroupCongruenceSemidirectEquiv (R : CommAlgCat.{u} k) :
    WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R) ≃
      WithConv (H →ₐ[k] R) ×
        HopfAlgebra.congruenceSubgroup k H (Ideal.span {(PowerSeries.X : PowerSeries R)}) :=
  (arcGroupSemidirectEquiv k H R).trans
    (Equiv.prodCongr (Equiv.refl _) (arcKernelCongruencePointsEquiv k H R).toEquiv)

/-- Evaluation component of `arcGroupSemidirectEquiv` agrees with `positiveLoopEvalZero`. -/
theorem arcGroupSemidirectEquiv_fst (R : CommAlgCat.{u} k)
    (g : WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R)) :
    (arcGroupSemidirectEquiv k H R g).1 =
      HopfAlgebra.positiveLoopEvalZero k H R (HopfAlgebra.positiveLoopPointsMulEquiv k H R g) :=
  arcEvaluation_points k H R g

end ArcKernelProperties

section ArcKernelResolutionField

universe u

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

section Exactness

private theorem homogeneous_exactAt_succ_of_hopf {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] [Comodule k B A]
    (hOne : Comodule.coact (R := k) (C := B) (1 : A) = 1 ⊗ₜ[k] (1 : B)) (n : ℕ) :
    (Homogeneous.complex k B A hOne).ExactAt (n + 1) := by
  have : Nontrivial A := Bialgebra.nontrivial k
  exact Homogeneous.exactAt_succ k B A hOne n

private theorem homogeneous_exact_augmentation_of_hopf {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] [Comodule k B A]
    (hOne : Comodule.coact (R := k) (C := B) (1 : A) = 1 ⊗ₜ[k] (1 : B)) :
    (ShortComplex.mk (Homogeneous.augmentationMap k B A hOne)
      ((Homogeneous.complex k B A hOne).d 0 1)
      (Homogeneous.augmentation_comp_d k B A hOne)).Exact := by
  have : Nontrivial A := Bialgebra.nontrivial k
  exact Homogeneous.exact_augmentation k B A hOne

/-- Exactness of the concrete homogeneous arc-kernel complex in every positive degree `n + 1`,
holding directly in rational arc-group comodules. -/
theorem arcKernelComplex_exactAt_succ (n : ℕ) :
    (arcKernelComplex k H).ExactAt (n + 1) := by
  let _ := kernelCoaction k H
  exact homogeneous_exactAt_succ_of_hopf k (kernelCoaction_unit k H) n

/-- Exactness of the augmentation of `arcKernelComplex k H` at degree `0` in rational
arc-group comodules. -/
theorem arcKernelComplex_exact_augmentation :
    letI := kernelCoaction k H
    (ShortComplex.mk
      (Homogeneous.augmentationMap k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H))
      ((arcKernelComplex k H).d 0 1)
      (Homogeneous.augmentation_comp_d k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelHopfAlgebra k H) (kernelCoaction_unit k H))).Exact := by
  let _ := kernelCoaction k H
  exact homogeneous_exact_augmentation_of_hopf k (kernelCoaction_unit k H)

end Exactness

/-- Both chain maps of `arcFixedHochschildComparison` are quasi-isomorphisms when `H` is
linearly reductive. -/
theorem arcFixedHochschildComparison_quasiIso
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    QuasiIso (arcFixedHochschildComparison k H hH).hom ∧
      QuasiIso (arcFixedHochschildComparison k H hH).inv := by
  let _ : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
  exact ⟨Standard.quasiIso_of_homotopyEquiv (arcFixedHochschildComparison k H hH),
    Standard.quasiIso_of_homotopyEquiv (arcFixedHochschildComparison k H hH).symm⟩

/-- Homology isomorphism induced by `arcFixedHochschildComparison` in every degree `n`. -/
def arcFixedHochschildComparisonHomologyIso
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (n : ℕ) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    (fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelComplex k H)).homology n ≅
      Comodule.Cohomology.cohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) k n := by
  letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
  exact Standard.homologyIsoOfHomotopyEquiv (arcFixedHochschildComparison k H hH) n

/-- Bundled Section 1 package unifying `ArcKernel`, `SplitKernel`, and `KernelResolution` for
a linearly reductive algebraic group `Spec H` over a field `k`. -/
structure ArcKernelResolutionPackage (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Prop where
  /-- Linear reductivity witness for the constant group `Spec H`. -/
  linearlyReductive : Coalgebra.IsLinearlyReductive.{u, u, u} k H
  /-- Coordinate splitting identity `arcEvaluationHom ≫ constantArcHom = 𝟙`. -/
  splitting : arcEvaluationHom k H ≫ constantArcHom k H = 𝟙 _
  /-- Exactness of the augmented homogeneous arc-kernel complex. -/
  augmentationQuasiIso : QuasiIso (arcKernelAugmentation k H)
  /-- Positive-degree exactness of `arcKernelComplex k H`. -/
  exactAtSucc : ∀ n : ℕ, (arcKernelComplex k H).ExactAt (n + 1)
  /-- Termwise injectivity of `arcKernelComplex k H` in rational arc-group comodules. -/
  termInjective : ∀ n : ℕ, Injective ((arcKernelComplex k H).X n)

namespace ArcKernelResolutionPackage

/-- Canonical constructor of `ArcKernelResolutionPackage` for any linearly reductive `H`. -/
theorem canonical (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    ArcKernelResolutionPackage k H where
  linearlyReductive := hH
  splitting := arcSplitting k H
  augmentationQuasiIso := arcKernelAugmentation_quasiIso k H
  exactAtSucc := arcKernelComplex_exactAt_succ k H
  termInjective := arcKernelTerm_injective k H hH

/-- Characteristic-zero specialization of `ArcKernelResolutionPackage` to `SL₂`. -/
theorem forSL2 (k : Type u) [Field k] [CharZero k] :
    ArcKernelResolutionPackage k (SpecialLinear.coordinateHopfAlgebra k 2) :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))

/-- Characteristic-zero specialization of `ArcKernelResolutionPackage` to `PGL₂`. -/
theorem forPGL2 (k : Type u) [Field k] [CharZero k] :
    ArcKernelResolutionPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k))

/-- Semidirect product decomposition of positive loops into constants and congruence kernel. -/
def semidirectEquiv (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (R : CommAlgCat.{u} k) :
    WithConv (HopfAlgebra.positiveLoopHopfAlgebra k H →ₐ[k] R) ≃
      WithConv (H →ₐ[k] R) ×
        HopfAlgebra.congruenceSubgroup k H (Ideal.span {(PowerSeries.X : PowerSeries R)}) :=
  arcGroupCongruenceSemidirectEquiv k H R

/-- Genuine `InjectiveResolution` of the trivial arc-group comodule extracted from the package. -/
def injectiveResolution {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (P : ArcKernelResolutionPackage k H) :
    InjectiveResolution (ComoduleCat.trivial k (HopfAlgebra.positiveLoopHopfAlgebra k H)) :=
  arcKernelInjectiveResolution k H P.linearlyReductive

/-- Cotensor induction identification of each resolution term of `arcKernelComplex k H`. -/
def termInducedIso (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (n : ℕ) :
    (arcKernelComplex k H).X n ≅
      (ComoduleCat.inducedFunctor.{u, u, u, u} (constantArc k H).toCoalgHom).obj
        (arcKernelCochainTerm k H n) :=
  arcKernelTermInducedIso k H n

/-- Homotopy equivalence between the fixed homogeneous complex and trivial Hochschild cochains,
derived from `ArcKernelResolutionPackage`. -/
def fixedHochschildComparison {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (P : ArcKernelResolutionPackage k H) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    HomotopyEquiv
      (fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) (arcKernelComplex k H))
      (Comodule.Cohomology.cochainComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) k) :=
  arcFixedHochschildComparison k H P.linearlyReductive

/-- Degree-`n` cohomology isomorphism extracted from `ArcKernelResolutionPackage`. -/
def homologyIso {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (P : ArcKernelResolutionPackage k H) (n : ℕ) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    (fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelComplex k H)).homology n ≅
      Comodule.Cohomology.cohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) k n := by
  letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
  exact Standard.homologyIsoOfHomotopyEquiv P.fixedHochschildComparison n

end ArcKernelResolutionPackage

end ArcKernelResolutionField

end ArcKernelResolution

/-! ## Section 2: Kernel, Split-Relative & Current-Relative Cochains with Pullbacks -/

section KernelRelativeCochainsAndPullbacks

section StepAKernelCochains

universe u

/-- Two successive left-associated homogeneous differentials compose to zero, proved by
transporting `Amitsur.differential_comp` across `CoordinateShear.revEquiv`. -/
theorem leftHomogeneousDiff_comp_zero (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (n : ℕ) :
    leftHomogeneousDiff k A (n + 1) ∘ₗ leftHomogeneousDiff k A n = 0 := by
  have h1 := revEquiv_comp_differential k A n
  have h2 := revEquiv_comp_differential k A (n + 1)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (CoordinateShear.revEquiv k A n).surjective y
  have hx1 := LinearMap.congr_fun h1 x
  have hx2 := LinearMap.congr_fun h2 (Amitsur.differential (R := k) A k n x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx1 hx2 ⊢
  rw [← hx1, ← hx2]
  have hzero := LinearMap.congr_fun (Amitsur.differential_comp (R := k) A k n) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero ⊢
  rw [hzero, map_zero]

/-- Two successive sheared homogeneous differentials compose to zero in `ComoduleCat k B`. -/
theorem shearedHomogeneousDiff_comp_zero {k : Type u} [Field k]
    {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D) (n : ℕ) :
    shearedHomogeneousDiff f s hs n ≫ shearedHomogeneousDiff f s hs (n + 1) = 0 := by
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  apply Comodule.Hom.toLinearMap_injective
  change ((shearedHomogeneousDiff f s hs (n + 1) : Comodule.Hom k B _ _).comp
    (shearedHomogeneousDiff f s hs n)).toLinearMap = 0
  rw [Comodule.Hom.comp_toLinearMap, shearedHomogeneousDiff_toLinearMap,
    shearedHomogeneousDiff_toLinearMap]
  exact Standard.augLinear_comp_augLinear k (SplitKernel.kernel f) k (n + 1)

/-- Forgetting the `D`-coaction on `kernelCochainComplex f s hs` induces an isomorphism on
cohomology with the Hochschild cohomology of `SplitKernel.kernel f`. -/
def forgetKernelCochainComplexHomologyIso {k : Type u} [Field k]
    {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D) (hs : f ≫ s = 𝟙 D) (n : ℕ) :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    ((((forget₂ (ComoduleCat.{u, u, u} k D) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (kernelCochainComplex f s hs)).homology n) ≅
      Comodule.Cohomology.cohomology k (SplitKernel.kernel f) k n := by
  letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapIso
    (forgetKernelCochainComplexIso f s hs)

/-- Forgetting the constant-group `H`-coaction on `arcKernelCochainComplex k H` recovers
the Hochschild cohomology of `arcKernelHopfAlgebra k H`. -/
def forgetArcKernelCochainComplexHomologyIso (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] (n : ℕ) :
    letI : Comodule k (arcKernelHopfAlgebra k H) k := Comodule.trivial
    ((((forget₂ (ComoduleCat.{u, u, u} k H) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (arcKernelCochainComplex k H)).homology n) ≅
      Comodule.Cohomology.cohomology k (arcKernelHopfAlgebra k H) k n :=
  forgetKernelCochainComplexHomologyIso (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) n

/-- Homology isomorphism induced by `arcFixedHomogeneousIso k H` in every degree `n`. -/
def arcFixedHomogeneousHomologyIso (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (n : ℕ) :
    (fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H)
        (arcKernelComplex k H)).homology n ≅
      (fixedComplex k H (arcKernelCochainComplex k H)).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapIso
    (arcFixedHomogeneousIso k H)

/-- Step A homotopy equivalence (`KernelCochains`) factors explicitly as the inverse of the
fixed homogeneous comparison (`KernelResolution`) composed with `arcFixedHomogeneousIso`. -/
theorem arcStepAHomotopyEquiv_eq_trans (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    arcStepAHomotopyEquiv k H hH =
      (arcFixedHochschildComparison k H hH).symm.trans
        (HomotopyEquiv.ofIso (arcFixedHomogeneousIso k H)) :=
  rfl

/-- Step A cohomology vanishing criterion: for any linearly reductive `H`, degree-`n` rational
cohomology of `L⁺G` vanishes if and only if the `H`-invariant arc-kernel Hochschild cohomology
vanishes in degree `n`. -/
theorem arcStepA_isZero_iff (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (n : ℕ) :
    IsZero (ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n) ↔
      IsZero ((fixedComplex k H (arcKernelCochainComplex k H)).homology n) :=
  ⟨fun h => h.of_iso (arcStepACohomologyIso k H hH n).symm,
    fun h => h.of_iso (arcStepACohomologyIso k H hH n)⟩

/-- Step A cohomology vanishing criterion for `SL₂⟦u⟧` in characteristic zero. -/
theorem sl2ArcStepA_isZero_iff (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    IsZero (ArcGroup.rationalCohomology k (ArcGroup.SL2Arc k) n) ↔
      IsZero ((fixedComplex k (SpecialLinear.coordinateHopfAlgebra k 2)
        (arcKernelCochainComplex k (SpecialLinear.coordinateHopfAlgebra k 2))).homology n) :=
  ⟨fun h => h.of_iso (sl2ArcStepACohomologyIso k n).symm,
    fun h => h.of_iso (sl2ArcStepACohomologyIso k n)⟩

/-- Step A cohomology vanishing criterion for `PGL₂⟦u⟧` in characteristic zero. -/
theorem pgl2ArcStepA_isZero_iff (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    IsZero (ArcGroup.rationalCohomology k (ArcGroup.PGL2Arc k) n) ↔
      IsZero ((fixedComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        (arcKernelCochainComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))).homology
          n) :=
  ⟨fun h => h.of_iso (pgl2ArcStepACohomologyIso k n).symm,
    fun h => h.of_iso (pgl2ArcStepACohomologyIso k n)⟩

end StepAKernelCochains

section TrivialCochainPullbackFunctoriality

variable {k A B D : Type} [Field k] [CommRing A] [CommRing B] [CommRing D]
  [Bialgebra k A] [Bialgebra k B] [Bialgebra k D]

attribute [local instance] Comodule.trivial

/-- Pullback along the identity bialgebra morphism acts as the identity in every degree. -/
@[simp]
theorem trivialCochainsMap_id (n : ℕ) :
    trivialCochainsMap (BialgHom.id k A) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map (trivialCochainsMap (BialgHom.id k A) n)
      (BialgHom.id k A).toLinearMap = LinearMap.id
    rw [ih]
    exact TensorProduct.map_id

/-- Pullback along the identity bialgebra morphism induces the identity on Hochschild complexes. -/
@[simp]
theorem trivialCochainComplexMap_id :
    trivialCochainComplexMap (BialgHom.id k A) =
      𝟙 (Comodule.Cohomology.cochainComplex k A k) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ModuleCat.hom_ext (trivialCochainsMap_id (k := k) (A := A) n)

/-- A bialgebra equivalence induces a linear isomorphism on degree-`n` Hochschild cochains. -/
def trivialCochainsEquiv (e : A ≃ₐc[k] B) (n : ℕ) :
    Comodule.Cohomology.cochains k A k n ≃ₗ[k] Comodule.Cohomology.cochains k B k n :=
  LinearEquiv.ofLinearMap (trivialCochainsMap e.toBialgHom n)
    (trivialCochainsMap e.symm.toBialgHom n)
    (by
      rw [← trivialCochainsMap_comp, e.comp_symm, trivialCochainsMap_id])
    (by
      rw [← trivialCochainsMap_comp, e.symm_comp, trivialCochainsMap_id])

/-- A bialgebra equivalence induces an isomorphism of trivial-coefficient Hochschild complexes. -/
def trivialCochainComplexIso (e : A ≃ₐc[k] B) :
    Comodule.Cohomology.cochainComplex k A k ≅ Comodule.Cohomology.cochainComplex k B k where
  hom := trivialCochainComplexMap e.toBialgHom
  inv := trivialCochainComplexMap e.symm.toBialgHom
  hom_inv_id := by
    rw [← trivialCochainComplexMap_comp, e.symm_comp, trivialCochainComplexMap_id]
  inv_hom_id := by
    rw [← trivialCochainComplexMap_comp, e.comp_symm, trivialCochainComplexMap_id]

/-- An injective bialgebra morphism induces a monomorphism in every degree of the Hochschild
cochain complex. -/
theorem trivialCochainComplexMap_mono_f (f : A →ₐc[k] B) (hf : Function.Injective f) (n : ℕ) :
    Mono ((trivialCochainComplexMap f).f n) :=
  (ModuleCat.mono_iff_injective _).mpr (trivialCochainsMap_injective f hf n)

/-- An injective bialgebra morphism induces a monomorphism of Hochschild cochain complexes. -/
theorem trivialCochainComplexMap_mono (f : A →ₐc[k] B) (hf : Function.Injective f) :
    Mono (trivialCochainComplexMap f) :=
  HomologicalComplex.mono_of_mono_f (trivialCochainComplexMap f)
    (trivialCochainComplexMap_mono_f f hf)

/-- Functoriality of `trivialCochainComplexMap` on Hochschild cohomology for composition. -/
theorem trivialCochainComplexMap_homologyMap_comp (f : A →ₐc[k] B) (g : B →ₐc[k] D) (n : ℕ) :
    HomologicalComplex.homologyMap (trivialCochainComplexMap (g.comp f)) n =
      HomologicalComplex.homologyMap (trivialCochainComplexMap f) n ≫
        HomologicalComplex.homologyMap (trivialCochainComplexMap g) n := by
  rw [trivialCochainComplexMap_comp, HomologicalComplex.homologyMap_comp]

/-- A bialgebra equivalence induces an isomorphism on trivial-coefficient Hochschild cohomology
in every degree `n`. -/
def trivialCochainComplexEquivHomologyIso (e : A ≃ₐc[k] B) (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅ Comodule.Cohomology.cohomology k B k n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (trivialCochainComplexIso e)

end TrivialCochainPullbackFunctoriality

section JetKernelPullbackAndTruncation

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

/-- `kernelArc k H` packaged as an injective group homomorphism from `K₁(R)` to `G(R⟦X⟧)`. -/
def kernelArcMonoidHom {R : Type} [CommRing R] [Algebra k R] :
    WithConv (arcKernelHopfAlgebra k H →ₐ[k] R) →* WithConv (H →ₐ[k] R⟦X⟧) :=
  (HopfAlgebra.positiveLoopPointsMulEquiv k H R).toMonoidHom.comp
    (BialgHom.mapDomain (arcKernelInclusion k H))

@[simp]
theorem kernelArcMonoidHom_apply {R : Type} [CommRing R] [Algebra k R]
    (x : WithConv (arcKernelHopfAlgebra k H →ₐ[k] R)) :
    kernelArcMonoidHom k H x = kernelArc k H x :=
  rfl

/-- `kernelArcMonoidHom` is injective over every test algebra `R`. -/
theorem kernelArcMonoidHom_injective {R : Type} [CommRing R] [Algebra k R] :
    Function.Injective (kernelArcMonoidHom k H (R := R)) :=
  (HopfAlgebra.positiveLoopPointsMulEquiv k H R).injective.comp
    (SplitKernel.inclusion_injective (arcEvaluationHom k H) (CommAlgCat.of k R))

/-- Iterated finite congruence-kernel truncation `O(K₁,M) → O(K₁,N)` for any `M ≤ N`. -/
def jetKernelIterTrunc : {M N : ℕ} → M ≤ N →
    jetKernelHopfAlgebra k H M →ₐc[k] jetKernelHopfAlgebra k H N
  | M, N, h =>
    if hEq : M = N then
      hEq ▸ BialgHom.id k (jetKernelHopfAlgebra k H M)
    else
      match N, h, hEq with
      | 0, h, hEq => (hEq (Nat.le_zero.mp h)).elim
      | N + 1, h, hEq =>
        (jetKernelTruncation k H N).comp
          (jetKernelIterTrunc (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)))

/-- Iterated truncation along `M ≤ M` is the identity morphism. -/
@[simp]
theorem jetKernelIterTrunc_refl (M : ℕ) :
    jetKernelIterTrunc k H (le_refl M) = BialgHom.id k (jetKernelHopfAlgebra k H M) := by
  simp [jetKernelIterTrunc]

/-- Iterated truncation along `M ≤ N + 1` factors through `jetKernelTruncation k H N`. -/
theorem jetKernelIterTrunc_succ {M N : ℕ} (h : M ≤ N) :
    jetKernelIterTrunc k H (Nat.le_succ_of_le h) =
      (jetKernelTruncation k H N).comp (jetKernelIterTrunc k H h) := by
  have hne : M ≠ N + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  conv_lhs => unfold jetKernelIterTrunc
  rw [dite_eq_right (fun hEq => (hne hEq).elim)]

/-- Every iterated finite-jet truncation pulls back compatibly to the arc kernel. -/
theorem kernelJetPullback_comp_iterTrunc {M N : ℕ} (h : M ≤ N) :
    (kernelJetPullback k H N).comp (jetKernelIterTrunc k H h) = kernelJetPullback k H M := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [jetKernelIterTrunc_refl, BialgHom.comp_id]
  | succ m hm ih =>
    rw [jetKernelIterTrunc_succ k H hm, ← BialgHom.comp_assoc,
      kernelJetPullback_comp_truncation, ih]

/-- For formally smooth `H`, every finite congruence-kernel truncation `O(K₁,N) → O(K₁,N+1)`
is injective. -/
theorem jetKernelTruncation_injective [Algebra.FormallySmooth k H] (N : ℕ) :
    Function.Injective (jetKernelTruncation k H N) := by
  have hcomp : Function.Injective
      ((kernelJetPullback k H (N + 1)).comp (jetKernelTruncation k H N)) := by
    rw [kernelJetPullback_comp_truncation]
    exact kernelJetPullback_injective k H N
  exact Function.Injective.of_comp hcomp

/-- For formally smooth `H`, every iterated finite congruence-kernel truncation is injective. -/
theorem jetKernelIterTrunc_injective [Algebra.FormallySmooth k H] {M N : ℕ} (h : M ≤ N) :
    Function.Injective (jetKernelIterTrunc k H h) := by
  have hcomp : Function.Injective
      ((kernelJetPullback k H N).comp (jetKernelIterTrunc k H h)) := by
    rw [kernelJetPullback_comp_iterTrunc]
    exact kernelJetPullback_injective k H M
  exact Function.Injective.of_comp hcomp

/-- Compatibility of finite-to-arc pullback and truncation on trivial-coefficient Hochschild
cochain complexes. -/
theorem trivialCochainComplexMap_kernelJetPullback_comp_truncation (N : ℕ) :
    trivialCochainComplexMap (jetKernelTruncation k H N) ≫
        trivialCochainComplexMap (kernelJetPullback k H (N + 1)) =
      trivialCochainComplexMap (kernelJetPullback k H N) := by
  rw [← trivialCochainComplexMap_comp, kernelJetPullback_comp_truncation]

/-- Compatibility of finite-to-arc pullback and iterated truncation on Hochschild complexes. -/
theorem trivialCochainComplexMap_kernelJetPullback_comp_iterTrunc {M N : ℕ} (h : M ≤ N) :
    trivialCochainComplexMap (jetKernelIterTrunc k H h) ≫
        trivialCochainComplexMap (kernelJetPullback k H N) =
      trivialCochainComplexMap (kernelJetPullback k H M) := by
  rw [← trivialCochainComplexMap_comp, kernelJetPullback_comp_iterTrunc]

/-- For formally smooth `H`, finite-to-arc Hochschild pullback is a monomorphism of complexes. -/
theorem trivialCochainComplexMap_kernelJetPullback_mono [Algebra.FormallySmooth k H] (N : ℕ) :
    Mono (trivialCochainComplexMap (kernelJetPullback k H N)) :=
  trivialCochainComplexMap_mono (kernelJetPullback k H N) (kernelJetPullback_injective k H N)

/-- For formally smooth `H`, finite-jet truncation induces a monomorphism on Hochschild
cochain complexes. -/
theorem trivialCochainComplexMap_jetKernelTruncation_mono [Algebra.FormallySmooth k H] (N : ℕ) :
    Mono (trivialCochainComplexMap (jetKernelTruncation k H N)) :=
  trivialCochainComplexMap_mono (jetKernelTruncation k H N) (jetKernelTruncation_injective k H N)

/-- Compatibility of finite-to-arc pullback and truncation on Hochschild cohomology. -/
theorem kernelJetPullback_homologyMap_comp_truncation (N n : ℕ) :
    HomologicalComplex.homologyMap (trivialCochainComplexMap (jetKernelTruncation k H N)) n ≫
        HomologicalComplex.homologyMap
          (trivialCochainComplexMap (kernelJetPullback k H (N + 1))) n =
      HomologicalComplex.homologyMap (trivialCochainComplexMap (kernelJetPullback k H N)) n := by
  rw [← HomologicalComplex.homologyMap_comp,
    trivialCochainComplexMap_kernelJetPullback_comp_truncation]

end JetKernelPullbackAndTruncation

section SplitAndCurrentRelativeCochains

section SplitRelativeCalculus

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
variable (H : LieSubalgebra k L) (I : LieIdeal k L) (p : SplitRelative.Projection H I)

/-- A split-relative projection is idempotent. -/
@[simp]
theorem splitRelative_proj_idem (x : L) : p.proj (p.proj x).val = p.proj x :=
  p.proj_ideal (p.proj x)

/-- The kernel of a split-relative projection is precisely the relative subalgebra `H`. -/
theorem splitRelative_proj_eq_zero_iff (x : L) : p.proj x = 0 ↔ x ∈ H := by
  constructor
  · intro hx
    have hmem := p.sub_proj_mem x
    rwa [hx, ZeroMemClass.coe_zero, sub_zero] at hmem
  · intro hx
    exact p.proj_subalgebra ⟨x, hx⟩

include p in
/-- The relative subalgebra `H` and complementary ideal `I` have trivial intersection. -/
theorem splitRelative_disjoint : Disjoint (H : Submodule k L) (I : Submodule k L) := by
  rw [Submodule.disjoint_def]
  intro x hxH hxI
  have h1 : p.proj x = ⟨x, hxI⟩ := p.proj_ideal ⟨x, hxI⟩
  have h2 : p.proj x = 0 := p.proj_subalgebra ⟨x, hxH⟩
  exact congrArg Subtype.val (h1.symm.trans h2)

include p in
/-- The relative subalgebra `H` and complementary ideal `I` span `L`. -/
theorem splitRelative_sup_eq_top : (H : Submodule k L) ⊔ (I : Submodule k L) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (x - (p.proj x).val) + (p.proj x).val := (sub_add_cancel x _).symm
  rw [hx]
  exact Submodule.add_mem_sup (p.sub_proj_mem x) (p.proj x).property

/-- Direct-sum linear decomposition `L ≃ₗ[k] H × I` determined by a split-relative projection. -/
def splitRelativeDecompEquiv : L ≃ₗ[k] H × I where
  toFun x := (⟨x - (p.proj x).val, p.sub_proj_mem x⟩, p.proj x)
  invFun y := y.1.val + y.2.val
  map_add' x₁ x₂ := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change x₁ + x₂ - (p.proj (x₁ + x₂)).val = (x₁ - (p.proj x₁).val) + (x₂ - (p.proj x₂).val)
      rw [map_add, AddSubmonoid.coe_add]
      abel
    · exact map_add p.proj x₁ x₂
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change c • x - (p.proj (c • x)).val = c • (x - (p.proj x).val)
      rw [map_smul, SetLike.val_smul, smul_sub]
    · exact map_smul p.proj c x
  left_inv x := sub_add_cancel x (p.proj x).val
  right_inv y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change y.1.val + y.2.val - (p.proj (y.1.val + y.2.val)).val = y.1.val
      rw [map_add, p.proj_subalgebra y.1, p.proj_ideal y.2, zero_add, add_sub_cancel_right]
    · change p.proj (y.1.val + y.2.val) = y.2
      rw [map_add, p.proj_subalgebra y.1, p.proj_ideal y.2, zero_add]

/-- Restricting and then extending a relative cochain is the identity. -/
@[simp]
theorem splitRelative_extend_restrict (n : ℕ) (ω : relativeCochains k M H n) :
    SplitRelative.extend H I p n (SplitRelative.restrict H I n ω) = ω :=
  (SplitRelative.cochainEquiv H I p n).left_inv ω

/-- Extending and then restricting an invariant ideal cochain is the identity. -/
@[simp]
theorem splitRelative_restrict_extend (n : ℕ)
    (ω : LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M)) :
    SplitRelative.restrict H I n (SplitRelative.extend H I p n ω) = ω :=
  (SplitRelative.cochainEquiv H I p n).right_inv ω

/-- Extending the Chevalley–Eilenberg differential of an invariant ideal cochain computes the
relative differential of the extended cochain. -/
theorem splitRelative_extend_d (n : ℕ)
    (ω : LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M)) :
    SplitRelative.extend H I p (n + 1)
        ⟨d k I M n ω.val, SplitRelative.d_mem_invariantIdeal H I p n ω.property⟩ =
      (relativeCochainComplex k M H).d n (n + 1) (SplitRelative.extend H I p n ω) := by
  apply (SplitRelative.cochainEquiv H I p (n + 1)).injective
  change SplitRelative.restrict H I (n + 1) _ = SplitRelative.restrict H I (n + 1) _
  rw [splitRelative_restrict_extend]
  apply Subtype.ext
  rw [SplitRelative.restrict_d, splitRelative_restrict_extend]

/-- Homology isomorphism between the relative Lie cochain complex and the invariant ideal
Chevalley–Eilenberg subcomplex. -/
def splitRelativeHomologyIso (n : ℕ) :
    (relativeCochainComplex k M H).homology n ≅
      (SplitRelative.invariantIdealComplex (M := M) H I p).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (SplitRelative.relativeComplexIso (M := M) H I p)

end SplitRelativeCalculus

section CurrentRelativeCalculus

variable (k : Type) [Field k] (N : ℕ)

local notation "𝔤" => sl (Fin 2) k
local notation "CurrCoeff" => TrivialLieModule k (PolyCurrents k) k

/-- The constant-mode inclusion `𝔤 → CurrentJet k (N + 1)` is injective. -/
theorem currentJetConstantMode_injective :
    Function.Injective (currentJetConstantMode k N) := by
  have hleft : Function.LeftInverse
      (fun y => firstCurrentLieEquiv k
        (currentJetTruncation k (Nat.succ_le_succ (Nat.zero_le N)) y))
      (currentJetConstantMode k N) := by
    intro z
    dsimp only
    rw [currentJetConstantMode_apply, ← LieHom.comp_apply, currentJetTruncation_projection,
      ← currentJetConstantMode_apply k 0, firstCurrentLieEquiv_constant]
  exact hleft.injective

/-- The canonical constant section `CurrentJet k 1 → CurrentJet k (N + 1)` is injective. -/
theorem currentJetConstantSection_injective :
    Function.Injective (currentJetConstantSection k N) :=
  Function.LeftInverse.injective
    (DFunLike.congr_fun (currentJetTruncation_constantSection k N))

/-- Lie algebra isomorphism identifying the constant subalgebra of `CurrentJet k (N + 1)` with
`sl (Fin 2) k`. -/
def currentJetConstantRangeEquiv :
    (currentJetConstantSection k N).range ≃ₗ⁅k⁆ 𝔤 :=
  ((LieEquiv.ofInjective (currentJetConstantSection k N)
      (currentJetConstantSection_injective k N)).symm).trans (firstCurrentLieEquiv k)

/-- Direct-sum decomposition of `CurrentJet k (N + 1)` into constant modes and positive modes. -/
def currentJetDirectSumDecomp :
    CurrentJet k (N + 1) ≃ₗ[k]
      (currentJetConstantSection k N).range × PositiveCurrentJet k N :=
  splitRelativeDecompEquiv _ _ (currentJetRelativeProjection k N)

/-- Constant modes and positive current modes have trivial intersection in
`CurrentJet k (N + 1)`. -/
theorem currentJet_constant_disjoint_positive :
    Disjoint ((currentJetConstantSection k N).range : Submodule k (CurrentJet k (N + 1)))
      (PositiveCurrentJet k N : Submodule k (CurrentJet k (N + 1))) :=
  splitRelative_disjoint _ _ (currentJetRelativeProjection k N)

/-- Constant modes and positive current modes span `CurrentJet k (N + 1)`. -/
theorem currentJet_constant_sup_positive :
    ((currentJetConstantSection k N).range : Submodule k (CurrentJet k (N + 1))) ⊔
      (PositiveCurrentJet k N : Submodule k (CurrentJet k (N + 1))) = ⊤ :=
  splitRelative_sup_eq_top _ _ (currentJetRelativeProjection k N)

/-- Homology isomorphism identifying relative cohomology of `CurrentJet k (N + 1)` with
constant-Lie-invariant cohomology of `PositiveCurrentJet k N`. -/
def currentJetRelativeHomologyIso (n : ℕ) :
    (relativeCochainComplex k CurrCoeff (currentJetConstantSection k N).range).homology n ≅
      (SplitRelative.invariantIdealComplex (M := CurrCoeff)
        (currentJetConstantSection k N).range (PositiveCurrentJet k N)
        (currentJetRelativeProjection k N)).homology n :=
  splitRelativeHomologyIso _ _ (currentJetRelativeProjection k N) n

/-- Canonical embedding of the weight-`w` relative current-jet complex into the
constant-Lie-invariant Chevalley–Eilenberg complex of `PositiveCurrentJet k N`. -/
def jetWeightRelativeToInvariantIdeal (w : ℕ) :
    jetWeightRelativeComplex k (N + 1) w ⟶
      SplitRelative.invariantIdealComplex (M := CurrCoeff)
        (currentJetConstantSection k N).range (PositiveCurrentJet k N)
        (currentJetRelativeProjection k N) :=
  jetWeightRelativeInclusion k N w ≫ (currentJetRelativeComplexIso k N).hom

/-- `jetWeightRelativeToInvariantIdeal` is injective in every cohomological degree `n`. -/
theorem jetWeightRelativeToInvariantIdeal_injective (w n : ℕ) :
    Function.Injective ((jetWeightRelativeToInvariantIdeal k N w).f n) := by
  intro x y h
  apply jetWeightRelativeInclusion_injective k N w n
  have h' : ((currentJetRelativeComplexIso k N).hom.f n)
      ((jetWeightRelativeInclusion k N w).f n x) =
      ((currentJetRelativeComplexIso k N).hom.f n)
        ((jetWeightRelativeInclusion k N w).f n y) := h
  exact (SplitRelative.cochainEquiv (M := CurrCoeff) _ _
    (currentJetRelativeProjection k N) n).injective h'

/-- `jetWeightRelativeToInvariantIdeal` is a monomorphism of cochain complexes. -/
theorem jetWeightRelativeToInvariantIdeal_mono (w : ℕ) :
    Mono (jetWeightRelativeToInvariantIdeal k N w) :=
  HomologicalComplex.mono_of_mono_f (jetWeightRelativeToInvariantIdeal k N w) fun n =>
    (ModuleCat.mono_iff_injective _).mpr (jetWeightRelativeToInvariantIdeal_injective k N w n)

end CurrentRelativeCalculus

end SplitAndCurrentRelativeCochains

/-- Bundled Section 2 package unifying `KernelCochains`, `SplitRelativeCochains`,
`CurrentRelativeCochains`, `CochainPullback`, and `JetPullback` at finite jet cutoff `N`. -/
structure KernelRelativeCochainPullbackPackage (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k H] (N : ℕ) : Prop where
  /-- Linear reductivity of the constant group `Spec H`. -/
  linearlyReductive : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H
  /-- Formal smoothness of `H`, supplying injectivity of finite-jet pullbacks. -/
  formallySmooth : Algebra.FormallySmooth k H
  /-- Injectivity of the finite-to-arc kernel pullback on coordinate Hopf algebras. -/
  jetPullbackInjective : Function.Injective (kernelJetPullback k H N)
  /-- Injectivity of the finite congruence-kernel truncation `N → N + 1`. -/
  truncationInjective : Function.Injective (jetKernelTruncation k H N)
  /-- Compatibility of finite-to-arc pullback with truncation on Hochschild complexes. -/
  pullbackTruncationCompat :
    trivialCochainComplexMap (jetKernelTruncation k H N) ≫
        trivialCochainComplexMap (kernelJetPullback k H (N + 1)) =
      trivialCochainComplexMap (kernelJetPullback k H N)
  /-- Disjointness of constant modes and positive currents in `CurrentJet k (N + 1)`. -/
  constantDisjointPositive :
    Disjoint ((currentJetConstantSection k N).range : Submodule k (CurrentJet k (N + 1)))
      (PositiveCurrentJet k N : Submodule k (CurrentJet k (N + 1)))
  /-- Spanning of `CurrentJet k (N + 1)` by constant modes and positive currents. -/
  constantSupPositive :
    ((currentJetConstantSection k N).range : Submodule k (CurrentJet k (N + 1))) ⊔
      (PositiveCurrentJet k N : Submodule k (CurrentJet k (N + 1))) = ⊤

namespace KernelRelativeCochainPullbackPackage

/-- Canonical constructor of `KernelRelativeCochainPullbackPackage` for any formally smooth
linearly reductive group `Spec H`. -/
theorem canonical (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)
    [hS : Algebra.FormallySmooth k H] (N : ℕ) :
    KernelRelativeCochainPullbackPackage k H N where
  linearlyReductive := hH
  formallySmooth := hS
  jetPullbackInjective := kernelJetPullback_injective k H N
  truncationInjective := jetKernelTruncation_injective k H N
  pullbackTruncationCompat := trivialCochainComplexMap_kernelJetPullback_comp_truncation k H N
  constantDisjointPositive := currentJet_constant_disjoint_positive k N
  constantSupPositive := currentJet_constant_sup_positive k N

/-- Characteristic-zero specialization of `KernelRelativeCochainPullbackPackage` to `SL₂`. -/
theorem forSL2 (k : Type) [Field k] [CharZero k] (N : ℕ) :
    KernelRelativeCochainPullbackPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)) N

/-- Characteristic-zero specialization of `KernelRelativeCochainPullbackPackage` to `PGL₂`. -/
theorem forPGL2 (k : Type) [Field k] [CharZero k] (N : ℕ) :
    KernelRelativeCochainPullbackPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k)) N

/-- Step A isomorphism between fixed homogeneous and fixed inhomogeneous arc-kernel complexes. -/
def fixedHomogeneousIso (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H] :
    fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) (arcKernelComplex k H) ≅
      fixedComplex k H (arcKernelCochainComplex k H) :=
  arcFixedHomogeneousIso k H

/-- Step A rational cohomology isomorphism in every degree `n`. -/
def stepACohomologyIso {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H] {N : ℕ}
    (P : KernelRelativeCochainPullbackPackage k H N) (n : ℕ) :
    ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n ≅
      (fixedComplex k H (arcKernelCochainComplex k H)).homology n :=
  arcStepACohomologyIso k H P.linearlyReductive n

/-- Direct-sum decomposition of `CurrentJet k (N + 1)` into constants and positive currents. -/
def currentJetDecomp (k : Type) [Field k] (N : ℕ) :
    CurrentJet k (N + 1) ≃ₗ[k]
      (currentJetConstantSection k N).range × PositiveCurrentJet k N :=
  currentJetDirectSumDecomp k N

/-- Isomorphism between relative current-jet cochains and invariant positive-current cochains. -/
def currentRelativeComplexIso (k : Type) [Field k] (N : ℕ) :
    relativeCochainComplex k (TrivialLieModule k (PolyCurrents k) k)
        (currentJetConstantSection k N).range ≅
      SplitRelative.invariantIdealComplex (M := TrivialLieModule k (PolyCurrents k) k)
        (currentJetConstantSection k N).range (PositiveCurrentJet k N)
        (currentJetRelativeProjection k N) :=
  currentJetRelativeComplexIso k N

/-- Monomorphism of finite-to-arc Hochschild pullback extracted from the package. -/
theorem jetPullbackComplexMono {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H] {N : ℕ}
    (P : KernelRelativeCochainPullbackPackage k H N) :
    Mono (trivialCochainComplexMap (kernelJetPullback k H N)) :=
  trivialCochainComplexMap_mono (kernelJetPullback k H N) P.jetPullbackInjective

end KernelRelativeCochainPullbackPackage

end KernelRelativeCochainsAndPullbacks

/-! ## Section 3: Amitsur-to-de Rham Comparison, Degree-Zero Arc Comparison & Naturality -/

section AmitsurDeRhamAndNaturality

section AmitsurDiagonalCalculus

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- Pulling back Amitsur cochains along the identity algebra morphism is the identity. -/
@[simp]
theorem tensorPullback_id (n : ℕ) :
    AmitsurToDeRham.tensorPullback k A (AlgHom.id k A) n = LinearMap.id := by
  induction n with
  | zero =>
    change TensorProduct.map (AlgHom.id k A).toLinearMap LinearMap.id = LinearMap.id
    exact TensorProduct.map_id
  | succ n ih =>
    change TensorProduct.map (AlgHom.id k A).toLinearMap
      (AmitsurToDeRham.tensorPullback k A (AlgHom.id k A) n) = LinearMap.id
    rw [ih]
    exact TensorProduct.map_id

/-- Functoriality of `AmitsurToDeRham.tensorPullback` under composition of algebra maps. -/
theorem tensorPullback_comp {B D : Type u} [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]
    (f : A →ₐ[k] B) (g : B →ₐ[k] D) (n : ℕ) :
    AmitsurToDeRham.tensorPullback k A (g.comp f) n =
      AmitsurToDeRham.tensorPullback k B g n ∘ₗ AmitsurToDeRham.tensorPullback k A f n := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun a c => ?_
    rfl
  | succ n ih =>
    refine TensorProduct.ext' fun a x => ?_
    change g (f a) ⊗ₜ[k] AmitsurToDeRham.tensorPullback k A (g.comp f) n x =
      g (f a) ⊗ₜ[k] AmitsurToDeRham.tensorPullback k B g n
        (AmitsurToDeRham.tensorPullback k A f n x)
    rw [ih]
    rfl

/-- Algebra pullback commutes with the homogeneous Amitsur differential in every degree. -/
theorem tensorPullback_differential {B : Type u} [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (n : ℕ) :
    AmitsurToDeRham.tensorPullback k A f (n + 1) ∘ₗ Amitsur.differential (R := k) A k n =
      Amitsur.differential (R := k) B k n ∘ₗ AmitsurToDeRham.tensorPullback k A f n := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun a c => ?_
    simp only [LinearMap.comp_apply]
    erw [Amitsur.differential_zero, Amitsur.differential_zero, LinearMap.neg_apply,
      LinearMap.neg_apply, Amitsur.d₀_tmul, Amitsur.d₀_tmul]
    simp [AmitsurToDeRham.tensorPullback, map_one]
  | succ n ih =>
    refine TensorProduct.ext' fun a x => ?_
    have hx := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply] at hx ⊢
    erw [Amitsur.differential_succ_tmul (R := k) A k n a x]
    change AmitsurToDeRham.tensorPullback k A f (n + 2)
        (1 ⊗ₜ[k] (a ⊗ₜ[k] x) - a ⊗ₜ[k] Amitsur.differential (R := k) A k n x) =
      Amitsur.differential (R := k) B k (n + 1)
        (f a ⊗ₜ[k] AmitsurToDeRham.tensorPullback k A f n x)
    erw [Amitsur.differential_succ_tmul (R := k) B k n (f a)
      (AmitsurToDeRham.tensorPullback k A f n x)]
    rw [map_sub]
    change f 1 ⊗ₜ[k] (f a ⊗ₜ[k] AmitsurToDeRham.tensorPullback k A f n x) -
        f a ⊗ₜ[k] AmitsurToDeRham.tensorPullback k A f (n + 1)
          (Amitsur.differential (R := k) A k n x) = _
    rw [map_one, hx]

/-- Applying `extDeriv` to the diagonal image of an Amitsur coboundary yields zero. -/
theorem extDeriv_diagonal_differential (n : ℕ) (x : Amitsur.cochain (R := k) A k n) :
    TauCeti.KaehlerDeRham.extDeriv k A
      (AmitsurToDeRham.diagonal k A (n + 1) (Amitsur.differential (R := k) A k n x)) = 0 := by
  rw [AmitsurToDeRham.diagonal_differential, TauCeti.KaehlerDeRham.extDeriv_extDeriv]

/-- Degree-zero evaluation of the Amitsur-to-de Rham diagonal formula. -/
theorem diagonal_degree_zero_smul (a : A) (c : k) :
    AmitsurToDeRham.diagonal k A 0 (a ⊗ₜ[k] c) =
      c • IsScalarTower.toAlgHom k A (ExteriorAlgebra A Ω[A⁄k]) a := by
  rw [AmitsurToDeRham.diagonal_zero_tmul, Algebra.smul_def, ← Algebra.commutes]

/-- Degree-one evaluation of the Amitsur-to-de Rham diagonal formula. -/
theorem diagonal_degree_one_tmul (a₀ a₁ : A) (c : k) :
    AmitsurToDeRham.diagonal k A 1 (a₀ ⊗ₜ[k] (a₁ ⊗ₜ[k] c)) =
      c • (IsScalarTower.toAlgHom k A (ExteriorAlgebra A Ω[A⁄k]) a₀ *
        TauCeti.KaehlerDeRham.extDeriv k A
          (IsScalarTower.toAlgHom k A (ExteriorAlgebra A Ω[A⁄k]) a₁)) := by
  rw [AmitsurToDeRham.diagonal_succ_tmul, AmitsurToDeRham.differentialProduct_zero_tmul,
    ← mul_assoc, Algebra.smul_def, Algebra.commutes]

end AmitsurDiagonalCalculus

section FiniteDeRhamProperties

universe u

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

attribute [local instance] Comodule.trivial

/-- Degree-zero evaluation of `hochschildToInvariantForms k A` sends a scalar `c : k` to the
corresponding scalar 0-form `algebraMap k Ω c`. -/
theorem hochschildToInvariantForms_zero_apply (c : k) :
    ((hochschildToInvariantForms k A).f 0 c).val =
      algebraMap k (ExteriorAlgebra A Ω[A⁄k]) c := by
  rw [hochschildToInvariantForms_apply]
  have h0 : (CoordinateShear.termShearEquiv k A 0).symm (c ⊗ₜ[k] (1 : A)) = (1 : A) ⊗ₜ[k] c := by
    apply (CoordinateShear.termShearEquiv k A 0).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h0, AmitsurToDeRham.diagonal_zero_tmul, map_one, one_mul]

/-- Degree-zero evaluation of `hochschildToTangentCE k A` on a scalar `c : k`. -/
theorem hochschildToTangentCE_zero_apply (c : k) (v : Fin 0 → TangentLie k A) :
    (show TangentLie k A [⋀^Fin 0]→ₗ[k] TangentScalarModule k A from
      (hochschildToTangentCE k A).f 0 c) v =
      (TrivialLieModule.equiv k (TangentLie k A) k).symm c := by
  rw [Subsingleton.elim v ![]]
  change invariantFormToCE k A 0 ((hochschildToInvariantForms k A).f 0 c) ![] = _
  rw [invariantFormToCE]
  erw [invariantFormToCEZero_apply_nil, hochschildToInvariantForms_zero_apply]
  exact congrArg (TrivialLieModule.equiv k (TangentLie k A) k).symm
    ((deRhamCounitDG k A).toAlgHom.commutes c)

section PolynomialComparison

variable [CharZero k] {σ : Type*} (e : A ≃ₐ[k] MvPolynomial σ k)

/-- The forward morphism of `regularDeRhamHomotopyEquiv` is `AmitsurToDeRham.regularComparison`. -/
@[simp]
theorem regularDeRhamHomotopyEquiv_hom :
    (regularDeRhamHomotopyEquiv k A e).hom = AmitsurToDeRham.regularComparison k A :=
  rfl

/-- Homology isomorphism between trivial-coefficient Hochschild cohomology and right-invariant
de Rham cohomology for a polynomial Hopf algebra over a characteristic-zero field. -/
def hochschildToInvariantFormsHomologyIso (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅ (invariantFormsCochainComplex k A).homology n := by
  haveI := quasiIso_hochschildToInvariantForms k A e
  exact asIso (HomologicalComplex.homologyMap (hochschildToInvariantForms k A) n)

/-- Homology isomorphism between trivial-coefficient Hochschild cohomology and tangent
Chevalley–Eilenberg cohomology for a finite polynomial Hopf algebra in characteristic zero. -/
def hochschildToTangentCEHomologyIso [Finite σ] (n : ℕ) :
    Comodule.Cohomology.cohomology k A k n ≅
      (LieModule.Cohomology.cochainComplex k (TangentLie k A)
        (TangentScalarModule k A)).homology n := by
  haveI := quasiIso_hochschildToTangentCE k A e
  exact asIso (HomologicalComplex.homologyMap (hochschildToTangentCE k A) n)

include e in
/-- Vanishing of Hochschild cohomology is equivalent to vanishing of right-invariant de Rham
cohomology for polynomial coordinate algebras in characteristic zero. -/
theorem hochschildToInvariantForms_isZero_homology_iff (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero ((invariantFormsCochainComplex k A).homology n) :=
  ⟨fun h => h.of_iso (hochschildToInvariantFormsHomologyIso k A e n).symm,
    fun h => h.of_iso (hochschildToInvariantFormsHomologyIso k A e n)⟩

include e in
/-- Vanishing of Hochschild cohomology is equivalent to vanishing of tangent Chevalley–Eilenberg
cohomology for finite polynomial coordinate algebras in characteristic zero. -/
theorem hochschildToTangentCE_isZero_homology_iff [Finite σ] (n : ℕ) :
    IsZero (Comodule.Cohomology.cohomology k A k n) ↔
      IsZero ((LieModule.Cohomology.cochainComplex k (TangentLie k A)
        (TangentScalarModule k A)).homology n) :=
  ⟨fun h => h.of_iso (hochschildToTangentCEHomologyIso k A e n).symm,
    fun h => h.of_iso (hochschildToTangentCEHomologyIso k A e n)⟩

end PolynomialComparison

end FiniteDeRhamProperties

section ComparisonNaturalityComplex

variable {k A B D : Type} [Field k] [CommRing A] [CommRing B] [CommRing D]
  [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k D]

attribute [local instance] Comodule.trivial

/-- Covariant cochain-complex morphism on right-invariant de Rham forms induced by a bialgebra
morphism `f : A →ₐc[k] B`. -/
def invariantFormsCochainComplexMap (f : A →ₐc[k] B) :
    invariantFormsCochainComplex k A ⟶ invariantFormsCochainComplex k B where
  f n := ModuleCat.ofHom (invariantFormsMap k A f n)
  comm' i j hij := by
    obtain rfl : j = i + 1 := by simpa using hij.symm
    simp only [invariantFormsCochainComplex, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω => (invariantFormsMap_diff k A f i ω).symm)

/-- Identity law for `invariantFormsCochainComplexMap`. -/
@[simp]
theorem invariantFormsCochainComplexMap_id :
    invariantFormsCochainComplexMap (BialgHom.id k A) =
      𝟙 (invariantFormsCochainComplex k A) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => Subtype.ext ?_)
  change TauCeti.KaehlerDeRham.map (AlgHom.id k A) ω.val = ω.val
  simp [TauCeti.KaehlerDeRham.map_id]

/-- Composition law for `invariantFormsCochainComplexMap`. -/
theorem invariantFormsCochainComplexMap_comp (f : A →ₐc[k] B) (g : B →ₐc[k] D) :
    invariantFormsCochainComplexMap (g.comp f) =
      invariantFormsCochainComplexMap f ≫ invariantFormsCochainComplexMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => Subtype.ext ?_)
  change TauCeti.KaehlerDeRham.map (g.toAlgHom.comp f.toAlgHom) ω.val =
    TauCeti.KaehlerDeRham.map g.toAlgHom (TauCeti.KaehlerDeRham.map f.toAlgHom ω.val)
  simp [TauCeti.KaehlerDeRham.map_comp]

/-- Canonical scalar transport between trivial tangent Lie modules. -/
def tangentCEScalarMap (k A B : Type) [Field k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] :
    TangentScalarModule k A →ₗ[k] TangentScalarModule k B :=
  (TrivialLieModule.equiv k (TangentLie k B) k).symm.toLinearMap ∘ₗ
    (TrivialLieModule.equiv k (TangentLie k A) k).toLinearMap

/-- Cochain-complex pullback morphism on tangent Chevalley–Eilenberg complexes induced by a
Hopf morphism `f : A →ₐc[k] B`. -/
def tangentCEPullbackMap (f : A →ₐc[k] B) :
    LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) ⟶
      LieModule.Cohomology.cochainComplex k (TangentLie k B) (TangentScalarModule k B) :=
  cochainComplexMap (tangentCEScalarMap k A B) (derivationCompLieHom (B := k) f)
    (fun _ _ => by simp only [LieModule.IsTrivial.trivial, map_zero])

/-- Componentwise evaluation of `tangentCEPullbackMap`. -/
theorem tangentCEPullbackMap_apply (f : A →ₐc[k] B) (n : ℕ)
    (ω : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A)
    (v : Fin n → TangentLie k B) :
    (show TangentLie k B [⋀^Fin n]→ₗ[k] TangentScalarModule k B from
      (tangentCEPullbackMap f).f n ω) v =
      tangentCEScalarMap k A B (ω (derivationCompLieHom (B := k) f ∘ v)) := by
  erw [tangentCEPullbackMap, cochainComplexMap_f, cochainMap_apply]
  rfl

/-- Identity law for `tangentCEPullbackMap`. -/
@[simp]
theorem tangentCEPullbackMap_id :
    tangentCEPullbackMap (BialgHom.id k A) =
      𝟙 (LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_)
  let ω' : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A := ω
  change (show TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A from
      (tangentCEPullbackMap (BialgHom.id k A)).f n ω') v = ω' v
  rw [tangentCEPullbackMap_apply]
  have hid : derivationCompLieHom (B := k) (BialgHom.id k A) ∘ v = v := by
    funext i
    exact DFunLike.congr_fun (derivationCompLieHom_id (B := k)) (v i)
  rw [hid]
  exact (TrivialLieModule.equiv k (TangentLie k A) k).symm_apply_apply (ω' v)

/-- Composition law for `tangentCEPullbackMap`. -/
theorem tangentCEPullbackMap_comp (f : A →ₐc[k] B) (g : B →ₐc[k] D) :
    tangentCEPullbackMap (g.comp f) =
      tangentCEPullbackMap f ≫ tangentCEPullbackMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_)
  let ω' : TangentLie k A [⋀^Fin n]→ₗ[k] TangentScalarModule k A := ω
  let ω₁ : TangentLie k B [⋀^Fin n]→ₗ[k] TangentScalarModule k B := (tangentCEPullbackMap f).f n ω'
  change (show TangentLie k D [⋀^Fin n]→ₗ[k] TangentScalarModule k D from
      (tangentCEPullbackMap (g.comp f)).f n ω') v =
    (show TangentLie k D [⋀^Fin n]→ₗ[k] TangentScalarModule k D from
      (tangentCEPullbackMap g).f n ω₁) v
  rw [tangentCEPullbackMap_apply, tangentCEPullbackMap_apply,
    show ω₁ (derivationCompLieHom (B := k) g ∘ v) =
      tangentCEScalarMap k A B (ω' (derivationCompLieHom (B := k) f ∘
        (derivationCompLieHom (B := k) g ∘ v))) from
      tangentCEPullbackMap_apply f n ω' (derivationCompLieHom (B := k) g ∘ v)]
  have hcomp : derivationCompLieHom (B := k) (g.comp f) ∘ v =
      derivationCompLieHom (B := k) f ∘ (derivationCompLieHom (B := k) g ∘ v) := by
    funext i
    exact DFunLike.congr_fun (derivationCompLieHom_comp (B := k) g f) (v i)
  rw [hcomp]
  dsimp only [tangentCEScalarMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply]

/-- A bialgebra equivalence induces an isomorphism of tangent Chevalley–Eilenberg complexes. -/
def tangentCEPullbackIso (e : A ≃ₐc[k] B) :
    LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) ≅
      LieModule.Cohomology.cochainComplex k (TangentLie k B) (TangentScalarModule k B) where
  hom := tangentCEPullbackMap e.toBialgHom
  inv := tangentCEPullbackMap e.symm.toBialgHom
  hom_inv_id := by
    rw [← tangentCEPullbackMap_comp, e.symm_comp, tangentCEPullbackMap_id]
  inv_hom_id := by
    rw [← tangentCEPullbackMap_comp, e.comp_symm, tangentCEPullbackMap_id]

/-- Left naturality square: `hochschildToInvariantForms` is natural as a morphism of cochain
complexes along every Hopf morphism `f : A →ₐc[k] B`. -/
theorem hochschildToInvariantForms_naturality_complex (f : A →ₐc[k] B) :
    trivialCochainComplexMap f ≫ hochschildToInvariantForms k B =
      hochschildToInvariantForms k A ≫ invariantFormsCochainComplexMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact hochschildToInvariantForms_pullback f n x

/-- Right naturality square: `invariantFormsToCECochainMap` is natural as a morphism of cochain
complexes along every Hopf morphism `f : A →ₐc[k] B`. -/
theorem invariantFormsToCE_naturality_complex (f : A →ₐc[k] B) :
    invariantFormsCochainComplexMap f ≫ invariantFormsToCECochainMap k B =
      invariantFormsToCECochainMap k A ≫ tangentCEPullbackMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_)
  change invariantFormToCE k B n (invariantFormsMap k A f n ω) v =
    (show TangentLie k B [⋀^Fin n]→ₗ[k] TangentScalarModule k B from
      (tangentCEPullbackMap f).f n (invariantFormToCE k A n ω)) v
  rw [tangentCEPullbackMap_apply, invariantFormToCE_map k A f n ω]
  rfl

/-- Outer naturality rectangle: `hochschildToTangentCE` is natural as a morphism of cochain
complexes along every Hopf morphism `f : A →ₐc[k] B`. -/
theorem hochschildToTangentCE_naturality_complex (f : A →ₐc[k] B) :
    trivialCochainComplexMap f ≫ hochschildToTangentCE k B =
      hochschildToTangentCE k A ≫ tangentCEPullbackMap f := by
  unfold hochschildToTangentCE
  rw [← Category.assoc, hochschildToInvariantForms_naturality_complex,
    Category.assoc, invariantFormsToCE_naturality_complex, Category.assoc]

/-- Naturality of `hochschildToTangentCE` on cohomology in every degree `n`. -/
theorem hochschildToTangentCE_naturality_homology (f : A →ₐc[k] B) (n : ℕ) :
    HomologicalComplex.homologyMap (trivialCochainComplexMap f) n ≫
        HomologicalComplex.homologyMap (hochschildToTangentCE k B) n =
      HomologicalComplex.homologyMap (hochschildToTangentCE k A) n ≫
        HomologicalComplex.homologyMap (tangentCEPullbackMap f) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    hochschildToTangentCE_naturality_complex]

/-- Degree-`n` quasi-isomorphism of `hochschildToTangentCE` transfers across any bialgebra
equivalence `e : A ≃ₐc[k] B`. -/
theorem quasiIsoAt_hochschildToTangentCE_iff_of_equiv (e : A ≃ₐc[k] B) (n : ℕ) :
    QuasiIsoAt (hochschildToTangentCE k A) n ↔ QuasiIsoAt (hochschildToTangentCE k B) n := by
  have hsq := hochschildToTangentCE_naturality_homology e.toBialgHom n
  have hL : IsIso (HomologicalComplex.homologyMap (trivialCochainComplexMap e.toBialgHom) n) :=
    (trivialCochainComplexEquivHomologyIso e n).isIso_hom
  have hR : IsIso (HomologicalComplex.homologyMap (tangentCEPullbackMap e.toBialgHom) n) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (tangentCEPullbackIso e)).isIso_hom
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  constructor
  · intro hA
    have : IsIso (HomologicalComplex.homologyMap (hochschildToTangentCE k A) n ≫
        HomologicalComplex.homologyMap (tangentCEPullbackMap e.toBialgHom) n) := inferInstance
    rw [← hsq] at this
    exact IsIso.of_isIso_comp_left
      (HomologicalComplex.homologyMap (trivialCochainComplexMap e.toBialgHom) n) _
  · intro hB
    have : IsIso (HomologicalComplex.homologyMap (trivialCochainComplexMap e.toBialgHom) n ≫
        HomologicalComplex.homologyMap (hochschildToTangentCE k B) n) := inferInstance
    rw [hsq] at this
    exact IsIso.of_isIso_comp_right _
      (HomologicalComplex.homologyMap (tangentCEPullbackMap e.toBialgHom) n)

/-- All-degree `QuasiIso` of `hochschildToTangentCE` transfers across any bialgebra equivalence. -/
theorem quasiIso_hochschildToTangentCE_iff_of_equiv (e : A ≃ₐc[k] B) :
    QuasiIso (hochschildToTangentCE k A) ↔ QuasiIso (hochschildToTangentCE k B) := by
  simp only [quasiIso_iff, quasiIsoAt_hochschildToTangentCE_iff_of_equiv e]

/-- Étale transfer of the absolute finite tangent comparison between `PGL₂` and `SL₂`
congruence kernels in characteristic zero. -/
theorem quasiIso_hochschildToTangentCE_pgl2_iff_sl2 (k : Type) [Field k] [CharZero k] (N : ℕ) :
    QuasiIso (hochschildToTangentCE k (PGL2JetKernel k N)) ↔
      QuasiIso (hochschildToTangentCE k (SL2JetKernel k N)) :=
  quasiIso_hochschildToTangentCE_iff_of_equiv (pgl2JetKernelEquivSL2 k N)

/-- Any finite polynomial presentation of `SL2JetKernel k N` automatically yields `QuasiIso`
of `hochschildToTangentCE` for both `SL2JetKernel k N` and `PGL2JetKernel k N`. -/
theorem quasiIso_hochschildToTangentCE_rankTwo_of_sl2Poly (k : Type) [Field k] [CharZero k]
    (N : ℕ) {σ : Type*} [Finite σ] (e : SL2JetKernel k N ≃ₐ[k] MvPolynomial σ k) :
    QuasiIso (hochschildToTangentCE k (SL2JetKernel k N)) ∧
      QuasiIso (hochschildToTangentCE k (PGL2JetKernel k N)) := by
  have hSL : QuasiIso (hochschildToTangentCE k (SL2JetKernel k N)) :=
    quasiIso_hochschildToTangentCE k (SL2JetKernel k N) e
  exact ⟨hSL, (quasiIso_hochschildToTangentCE_pgl2_iff_sl2 k N).mpr hSL⟩

/-- Naturality of `hochschildToTangentCE` along finite congruence-kernel truncation `N → N + 1`. -/
theorem hochschildToTangentCE_truncation_naturality (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k H] (N : ℕ) :
    trivialCochainComplexMap (jetKernelTruncation k H N) ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H (N + 1)) =
      hochschildToTangentCE k (jetKernelHopfAlgebra k H N) ≫
        tangentCEPullbackMap (jetKernelTruncation k H N) :=
  hochschildToTangentCE_naturality_complex (jetKernelTruncation k H N)

/-- Equivariance of `hochschildToTangentCE` under finite-kernel loop rescaling
`jetKernelRescale`. -/
theorem hochschildToTangentCE_rescale_naturality (k H : Type) [Field k] [CommRing H]
    [HopfAlgebra k H] (r : k) (N : ℕ) :
    trivialCochainComplexMap (jetKernelRescale k H r N) ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N) =
      hochschildToTangentCE k (jetKernelHopfAlgebra k H N) ≫
        tangentCEPullbackMap (jetKernelRescale k H r N) :=
  hochschildToTangentCE_naturality_complex (jetKernelRescale k H r N)

end ComparisonNaturalityComplex

section DegreeZeroAndRelativePromotion

variable (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H]

attribute [local instance] Comodule.trivial

/-- Beyond the weight cutoff `w ≤ N`, the canonical map from `fixedJetWeightComplex k H N w`
to finite Hochschild cochains is injective in every cohomological degree `n`. -/
theorem fixedJetWeightToCochains_injective
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N) (n : ℕ) :
    Function.Injective ((fixedJetWeightToCochains k H N w).f n) := by
  have hr := finiteJetWeightRetraction_section k H hH N w hw
  have hleft : Function.LeftInverse ((finiteJetWeightRetraction k H hH N w hw).f n)
      ((fixedJetWeightToCochains k H N w).f n) := fun x =>
    DFunLike.congr_fun (congrArg (fun g => (g.f n).hom) hr) x
  exact hleft.injective

/-- Automatic degree-zero quasi-isomorphism for `finiteRelativeComparison` whenever `w ≤ N`
and the absolute tangent comparison `hochschildToTangentCE` is a quasi-isomorphism at degree `0`. -/
theorem quasiIsoAt_zero_finiteRelativeComparison
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N)
    (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (hrot : PositiveCurrentRotation k H N e)
    (hinv : ConstantInvariantComparison k H N w e)
    [QuasiIsoAt (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)) 0] :
    QuasiIsoAt (finiteRelativeComparison k H N w e hrot hinv) 0 :=
  quasiIsoAt_zero_finiteWeight_of_comparison k H N w
    (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))
    (finiteRelativeComparison k H N w e hrot hinv)
    (jetWeightRelativeToTangent k H N w e)
    (fixedJetWeightToCochains_injective k H hH N w hw)
    (jetWeightRelativeToTangent_injective k H N w e)
    (finiteRelativeComparison_comp k H N w e hrot hinv).symm

/-- Automatic all-degree quasi-isomorphism for `finiteRelativeComparison` from an absolute
`hochschildToTangentCE` quasi-isomorphism at cutoff `N ≥ w` (no separate degree-0 check needed). -/
theorem quasiIso_finiteRelativeComparison_of_abs
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N)
    (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (hrot : PositiveCurrentRotation k H N e)
    (hinv : ConstantInvariantComparison k H N w e)
    [QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))] :
    QuasiIso (finiteRelativeComparison k H N w e hrot hinv) := by
  have h0 : QuasiIsoAt (finiteRelativeComparison k H N w e hrot hinv) 0 :=
    quasiIsoAt_zero_finiteRelativeComparison k H hH N w hw e hrot hinv
  exact quasiIso_finiteJetWeight_of_comparison k H hH N w hw
    (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))
    (finiteRelativeComparison k H N w e hrot hinv)
    (jetWeightRelativeToTangent k H N w e)
    (finiteRelativeComparison_comp k H N w e hrot hinv).symm h0

/-- Automatic all-degree quasi-isomorphism for `finiteRelativeComparison` from any finite
polynomial presentation of `jetKernelHopfAlgebra k H N`. -/
theorem quasiIso_finiteRelativeComparison_of_poly
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N)
    {σ : Type*} [Finite σ] (p : jetKernelHopfAlgebra k H N ≃ₐ[k] MvPolynomial σ k)
    (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (hrot : PositiveCurrentRotation k H N e)
    (hinv : ConstantInvariantComparison k H N w e) :
    QuasiIso (finiteRelativeComparison k H N w e hrot hinv) := by
  have : QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)) :=
    quasiIso_hochschildToTangentCE k (jetKernelHopfAlgebra k H N) p
  exact quasiIso_finiteRelativeComparison_of_abs k H hH N w hw e hrot hinv

/-- Homology isomorphism induced by `finiteRelativeComparison` in every degree `n` when the
absolute tangent comparison is a quasi-isomorphism at cutoff `N ≥ w`. -/
def finiteRelativeComparisonHomologyIso
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H) (N w : ℕ) (hw : w ≤ N)
    (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (hrot : PositiveCurrentRotation k H N e)
    (hinv : ConstantInvariantComparison k H N w e)
    [QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))] (n : ℕ) :
    (fixedJetWeightComplex k H N w).homology n ≅
      (jetWeightRelativeComplex k (N + 1) w).homology n := by
  haveI := quasiIso_finiteRelativeComparison_of_abs k H hH N w hw e hrot hinv
  exact asIso (HomologicalComplex.homologyMap (finiteRelativeComparison k H N w e hrot hinv) n)

end DegreeZeroAndRelativePromotion

/-- Bundled Section 3 package unifying `AmitsurToDeRham`, `FiniteDeRhamComparison`,
`ArcComparisonDegreeZero`, and `ComparisonNaturality` at finite jet cutoff `N`. -/
structure AmitsurDeRhamComparisonNaturalityPackage (k H : Type) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] (N : ℕ) : Prop where
  /-- Linear reductivity witness for `H`. -/
  linearlyReductive : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H
  /-- Formal smoothness witness for `H`. -/
  formallySmooth : Algebra.FormallySmooth k H
  /-- Truncation naturality of `hochschildToTangentCE` from level `N` to `N + 1`. -/
  truncationNaturality :
    trivialCochainComplexMap (jetKernelTruncation k H N) ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H (N + 1)) =
      hochschildToTangentCE k (jetKernelHopfAlgebra k H N) ≫
        tangentCEPullbackMap (jetKernelTruncation k H N)
  /-- Loop-rescaling naturality of `hochschildToTangentCE` at level `N`. -/
  rescaleNaturality : ∀ r : k,
    trivialCochainComplexMap (jetKernelRescale k H r N) ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N) =
      hochschildToTangentCE k (jetKernelHopfAlgebra k H N) ≫
        tangentCEPullbackMap (jetKernelRescale k H r N)
  /-- Injectivity of `fixedJetWeightToCochains` for every weight `w ≤ N` and degree `n`. -/
  weightInclusionInjective : ∀ w : ℕ, w ≤ N → ∀ n : ℕ,
    Function.Injective ((fixedJetWeightToCochains k H N w).f n)

namespace AmitsurDeRhamComparisonNaturalityPackage

/-- Canonical constructor of `AmitsurDeRhamComparisonNaturalityPackage`. -/
theorem canonical (k H : Type) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} k H)
    [hS : Algebra.FormallySmooth k H] (N : ℕ) :
    AmitsurDeRhamComparisonNaturalityPackage k H N where
  linearlyReductive := hH
  formallySmooth := hS
  truncationNaturality := hochschildToTangentCE_truncation_naturality k H N
  rescaleNaturality := fun r => hochschildToTangentCE_rescale_naturality k H r N
  weightInclusionInjective := fun w hw => fixedJetWeightToCochains_injective k H hH N w hw

/-- Characteristic-zero specialization of `AmitsurDeRhamComparisonNaturalityPackage` to `SL₂`. -/
theorem forSL2 (k : Type) [Field k] [CharZero k] (N : ℕ) :
    AmitsurDeRhamComparisonNaturalityPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)) N

/-- Characteristic-zero specialization of `AmitsurDeRhamComparisonNaturalityPackage` to `PGL₂`. -/
theorem forPGL2 (k : Type) [Field k] [CharZero k] (N : ℕ) :
    AmitsurDeRhamComparisonNaturalityPackage k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N :=
  canonical k _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k)) N

/-- Promotion to full `QuasiIso` of `finiteRelativeComparison` from an absolute tangent CE
quasi-isomorphism at level `N ≥ w`. -/
theorem promoteRelativeQuasiIso {k H : Type} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FormallySmooth k H] {N : ℕ}
    (P : AmitsurDeRhamComparisonNaturalityPackage k H N)
    (w : ℕ) (hw : w ≤ N)
    (e : TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆ PositiveCurrentJet k N)
    (hrot : PositiveCurrentRotation k H N e)
    (hinv : ConstantInvariantComparison k H N w e)
    [QuasiIso (hochschildToTangentCE k (jetKernelHopfAlgebra k H N))] :
    QuasiIso (finiteRelativeComparison k H N w e hrot hinv) :=
  quasiIso_finiteRelativeComparison_of_abs k H P.linearlyReductive N w hw e hrot hinv

end AmitsurDeRhamComparisonNaturalityPackage

end AmitsurDeRhamAndNaturality

/-! ## Section 4: Finite Conjugation, Tangent Action & Constant Lie Invariants Package -/

section FiniteConjugationAndLieInvariants

section ConjugationGroupLaws

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

/-- Identity constant point acts trivially on finite congruence-kernel points. -/
@[simp]
theorem jetKernelConjugatePoints_one (N : ℕ) {R : Type} [CommRing R] [Algebra k R]
    (x : WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)) :
    jetKernelConjugatePoints k H N (1 : WithConv (H →ₐ[k] R)) x = x := by
  apply jetKernelPointsInclusion_injective k H R N
  rw [jetKernelPointsInclusion_conjugate, map_one, inv_one, one_mul, mul_one]

/-- Right group action law for inverse conjugation on finite congruence-kernel points. -/
theorem jetKernelConjugatePoints_mul (N : ℕ) {R : Type} [CommRing R] [Algebra k R]
    (g₁ g₂ : WithConv (H →ₐ[k] R)) (x : WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)) :
    jetKernelConjugatePoints k H N (g₁ * g₂) x =
      jetKernelConjugatePoints k H N g₂ (jetKernelConjugatePoints k H N g₁ x) := by
  apply jetKernelPointsInclusion_injective k H R N
  rw [jetKernelPointsInclusion_conjugate, jetKernelPointsInclusion_conjugate,
    jetKernelPointsInclusion_conjugate, map_mul, mul_inv_rev]
  group

/-- Conjugation by the identity rational point is the identity Hopf endomorphism on `O(K₁,N)`. -/
@[simp]
theorem jetKernelConjugation_one (N : ℕ) :
    jetKernelConjugation k H N 1 = BialgHom.id k (jetKernelHopfAlgebra k H N) := by
  let J := jetKernelHopfAlgebra k H N
  let A := CommAlgCat.of k J
  let x : WithConv (J →ₐ[k] A) := toConv (AlgHom.id k J)
  have h := jetKernelConjugation_points k H N 1 A x
  rw [map_one, jetKernelConjugatePoints_one] at h
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k J).comp (jetKernelConjugation k H N 1).toAlgHom = AlgHom.id k J at hh
  rwa [AlgHom.id_comp] at hh

/-- Contravariant composition law for finite-kernel constant conjugation on coordinate algebras. -/
theorem jetKernelConjugation_mul (N : ℕ) (g₁ g₂ : WithConv (H →ₐ[k] k)) :
    jetKernelConjugation k H N (g₁ * g₂) =
      (jetKernelConjugation k H N g₁).comp (jetKernelConjugation k H N g₂) := by
  let J := jetKernelHopfAlgebra k H N
  let A := CommAlgCat.of k J
  let x : WithConv (J →ₐ[k] A) := toConv (AlgHom.id k J)
  have h : BialgHom.mapDomain (jetKernelConjugation k H N (g₁ * g₂)) x =
      BialgHom.mapDomain ((jetKernelConjugation k H N g₁).comp (jetKernelConjugation k H N g₂))
        x := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, jetKernelConjugation_points,
      jetKernelConjugation_points, jetKernelConjugation_points, map_mul,
      jetKernelConjugatePoints_mul]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k J).comp (jetKernelConjugation k H N (g₁ * g₂)).toAlgHom =
    (AlgHom.id k J).comp
      ((jetKernelConjugation k H N g₁).comp (jetKernelConjugation k H N g₂)).toAlgHom at hh
  rwa [AlgHom.id_comp, AlgHom.id_comp] at hh

/-- Rational constant conjugation packaged as a Hopf algebra automorphism of `O(K₁,N)`. -/
def jetKernelConjugationEquiv (N : ℕ) (g : WithConv (H →ₐ[k] k)) :
    jetKernelHopfAlgebra k H N ≃ₐc[k] jetKernelHopfAlgebra k H N :=
  BialgEquiv.ofBialgHom (jetKernelConjugation k H N g) (jetKernelConjugation k H N g⁻¹)
    (by rw [← jetKernelConjugation_mul, mul_inv_cancel, jetKernelConjugation_one])
    (by rw [← jetKernelConjugation_mul, inv_mul_cancel, jetKernelConjugation_one])

/-- Conjugation by the identity rational point is the identity Hopf endomorphism on `O(K₁)`. -/
@[simp]
theorem arcKernelConjugation_one :
    arcKernelConjugation k H 1 = BialgHom.id k (arcKernelHopfAlgebra k H) := by
  let K := arcKernelHopfAlgebra k H
  let A := CommAlgCat.of k K
  let x : WithConv (K →ₐ[k] A) := toConv (AlgHom.id k K)
  have h := arcKernelConjugation_points k H 1 A x
  rw [map_one] at h
  have h1 : arcKernelConstantAct k H A x 1 = x := by
    unfold arcKernelConstantAct
    rw [map_one, SplitKernel.act_one]
  rw [h1] at h
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k K).comp (arcKernelConjugation k H 1).toAlgHom = AlgHom.id k K at hh
  rwa [AlgHom.id_comp] at hh

/-- Contravariant composition law for arc-kernel constant conjugation on coordinate algebras. -/
theorem arcKernelConjugation_mul (g₁ g₂ : WithConv (H →ₐ[k] k)) :
    arcKernelConjugation k H (g₁ * g₂) =
      (arcKernelConjugation k H g₁).comp (arcKernelConjugation k H g₂) := by
  let K := arcKernelHopfAlgebra k H
  let A := CommAlgCat.of k K
  let x : WithConv (K →ₐ[k] A) := toConv (AlgHom.id k K)
  have h : BialgHom.mapDomain (arcKernelConjugation k H (g₁ * g₂)) x =
      BialgHom.mapDomain ((arcKernelConjugation k H g₁).comp (arcKernelConjugation k H g₂)) x := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, arcKernelConjugation_points,
      arcKernelConjugation_points, arcKernelConjugation_points, map_mul]
    unfold arcKernelConstantAct
    rw [map_mul, ← SplitKernel.act_mul]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k K).comp (arcKernelConjugation k H (g₁ * g₂)).toAlgHom =
    (AlgHom.id k K).comp
      ((arcKernelConjugation k H g₁).comp (arcKernelConjugation k H g₂)).toAlgHom at hh
  rwa [AlgHom.id_comp, AlgHom.id_comp] at hh

/-- Rational constant conjugation packaged as a Hopf algebra automorphism of `O(K₁)`. -/
def arcKernelConjugationEquiv (g : WithConv (H →ₐ[k] k)) :
    arcKernelHopfAlgebra k H ≃ₐc[k] arcKernelHopfAlgebra k H :=
  BialgEquiv.ofBialgHom (arcKernelConjugation k H g) (arcKernelConjugation k H g⁻¹)
    (by rw [← arcKernelConjugation_mul, mul_inv_cancel, arcKernelConjugation_one])
    (by rw [← arcKernelConjugation_mul, inv_mul_cancel, arcKernelConjugation_one])

/-- Finite-kernel truncation `N → N + 1` commutes with rational constant conjugation. -/
theorem jetKernelConjugation_comm_truncation (N : ℕ) (g : WithConv (H →ₐ[k] k)) :
    (jetKernelConjugation k H (N + 1) g).comp (jetKernelTruncation k H N) =
      (jetKernelTruncation k H N).comp (jetKernelConjugation k H N g) := by
  let J₁ := jetKernelHopfAlgebra k H (N + 1)
  let A := CommAlgCat.of k J₁
  let x : WithConv (J₁ →ₐ[k] A) := toConv (AlgHom.id k J₁)
  have h : BialgHom.mapDomain
        ((jetKernelConjugation k H (N + 1) g).comp (jetKernelTruncation k H N)) x =
      BialgHom.mapDomain
        ((jetKernelTruncation k H N).comp (jetKernelConjugation k H N g)) x := by
    apply jetKernelPointsInclusion_injective k H J₁ N
    rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      MonoidHom.comp_apply, jetKernelConjugation_points k H (N + 1) g A x,
      jetKernelConjugation_points k H N g A _,
      jetKernelTruncation_points, jetKernelPointsInclusion_conjugate,
      jetKernelPointsInclusion_conjugate, jetKernelTruncation_points,
      map_mul, map_mul, map_inv]
    have hconst : BialgHom.mapDomain (HopfAlgebra.jetTruncation k H (N + 1))
        (constantJetPoints k H (N + 1) J₁ (AlgHom.mapValue (Algebra.ofId k J₁) g)) =
        constantJetPoints k H N J₁ (AlgHom.mapValue (Algebra.ofId k J₁) g) :=
      HopfAlgebra.mapDomain_jetTruncation_jetProjection _
    rw [hconst]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k J₁).comp
      ((jetKernelConjugation k H (N + 1) g).comp (jetKernelTruncation k H N)).toAlgHom =
    (AlgHom.id k J₁).comp
      ((jetKernelTruncation k H N).comp (jetKernelConjugation k H N g)).toAlgHom at hh
  rwa [AlgHom.id_comp, AlgHom.id_comp] at hh

/-- Finite-kernel constant conjugation commutes with loop rescaling `jetKernelRescale`. -/
theorem jetKernelConjugation_comm_rescale (N : ℕ) (r : k) (g : WithConv (H →ₐ[k] k)) :
    (jetKernelConjugation k H N g).comp (jetKernelRescale k H r N) =
      (jetKernelRescale k H r N).comp (jetKernelConjugation k H N g) := by
  let J := jetKernelHopfAlgebra k H N
  let A := CommAlgCat.of k J
  let x : WithConv (J →ₐ[k] A) := toConv (AlgHom.id k J)
  have hconst : jetRescaleAmbient k H r N (R := J)
      (constantJetPoints k H N J (AlgHom.mapValue (Algebra.ofId k J) g)) =
      constantJetPoints k H N J (AlgHom.mapValue (Algebra.ofId k J) g) := by
    apply (HopfAlgebra.jetPointsMulEquiv k H J (N + 1)).injective
    rw [jetPointsMulEquiv_rescale, jetPointsMulEquiv_constantJetPoints]
    apply ofConv_injective
    apply AlgHom.ext
    intro a
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    change jetRescaleCoeff J N (algebraMap k J r)
        (algebraMap J (TruncatedJetRing J N) (algebraMap k J (g.ofConv a))) =
      algebraMap J (TruncatedJetRing J N) (algebraMap k J (g.ofConv a))
    exact AlgHom.commutes (jetRescaleCoeff J N (algebraMap k J r)) _
  have h : BialgHom.mapDomain
        ((jetKernelConjugation k H N g).comp (jetKernelRescale k H r N)) x =
      BialgHom.mapDomain
        ((jetKernelRescale k H r N).comp (jetKernelConjugation k H N g)) x := by
    apply jetKernelPointsInclusion_injective k H J N
    rw [BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      MonoidHom.comp_apply, jetKernelConjugation_points, jetKernelRescale_points,
      jetKernelRescale_points, jetKernelConjugation_points,
      jetKernelPointsInclusion_rescale, jetKernelPointsInclusion_conjugate,
      jetKernelPointsInclusion_conjugate, jetKernelPointsInclusion_rescale,
      map_mul, map_mul, map_inv, hconst]
  apply BialgHom.coe_toAlgHom_injective
  have hh := congrArg ofConv h
  simp only [x, BialgHom.mapDomain_apply, ofConv_toConv] at hh
  change (AlgHom.id k J).comp
      ((jetKernelConjugation k H N g).comp (jetKernelRescale k H r N)).toAlgHom =
    (AlgHom.id k J).comp
      ((jetKernelRescale k H r N).comp (jetKernelConjugation k H N g)).toAlgHom at hh
  rwa [AlgHom.id_comp, AlgHom.id_comp] at hh

/-- Finite-to-arc Hochschild pullback intertwines finite and arc constant conjugation on cochain
complexes. -/
theorem trivialCochainComplexMap_kernelJetPullback_conjugation (N : ℕ)
    (g : WithConv (H →ₐ[k] k)) :
    trivialCochainComplexMap (jetKernelConjugation k H N g) ≫
        trivialCochainComplexMap (kernelJetPullback k H N) =
      trivialCochainComplexMap (kernelJetPullback k H N) ≫
        trivialCochainComplexMap (arcKernelConjugation k H g) := by
  rw [← trivialCochainComplexMap_comp, ← trivialCochainComplexMap_comp,
    kernelJetPullback_conjugation]

end ConjugationGroupLaws

section TangentConjugationAndComparison

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] Comodule.trivial

/-- Rational constant conjugation packaged as a Lie algebra automorphism of the finite-kernel
tangent algebra `TangentLie k (jetKernelHopfAlgebra k H N)`. -/
def jetKernelTangentConjAut (N : ℕ) (g : WithConv (H →ₐ[k] k)) :
    TangentLie k (jetKernelHopfAlgebra k H N) ≃ₗ⁅k⁆
      TangentLie k (jetKernelHopfAlgebra k H N) :=
  LieEquiv.ofBijective (derivationCompLieHom (B := k) (jetKernelConjugation k H N g))
    (Function.bijective_iff_has_inverse.mpr
      ⟨derivationCompLieHom (B := k) (jetKernelConjugation k H N g⁻¹),
        fun d => by
          rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, ← jetKernelConjugation_mul,
            mul_inv_cancel, jetKernelConjugation_one, derivationCompLieHom_id]
          rfl,
        fun d => by
          rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, ← jetKernelConjugation_mul,
            inv_mul_cancel, jetKernelConjugation_one, derivationCompLieHom_id]
          rfl⟩)

/-- The tangent differential of finite-kernel constant conjugation commutes with the tangent
differential of finite-kernel loop rescaling. -/
theorem derivationCompLieHom_conjugation_comm_rescale (N : ℕ) (r : k)
    (g : WithConv (H →ₐ[k] k)) :
    (derivationCompLieHom (B := k) (jetKernelConjugation k H N g)).comp
        (derivationCompLieHom (B := k) (jetKernelRescale k H r N)) =
      (derivationCompLieHom (B := k) (jetKernelRescale k H r N)).comp
        (derivationCompLieHom (B := k) (jetKernelConjugation k H N g)) := by
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp,
    jetKernelConjugation_comm_rescale]

/-- Cochain-complex naturality of `hochschildToTangentCE` under rational constant conjugation. -/
theorem hochschildToTangentCE_conjugation_naturality (N : ℕ) (g : WithConv (H →ₐ[k] k)) :
    trivialCochainComplexMap (jetKernelConjugation k H N g) ≫
        hochschildToTangentCE k (jetKernelHopfAlgebra k H N) =
      hochschildToTangentCE k (jetKernelHopfAlgebra k H N) ≫
        tangentCEPullbackMap (jetKernelConjugation k H N g) :=
  hochschildToTangentCE_naturality_complex (jetKernelConjugation k H N g)

/-- For any finite Hochschild cochain with rationally fixed arc pullback, its image under
`hochschildToTangentCE` is fixed by the tangent pullback of every rational constant conjugation. -/
theorem jetTangentCE_conjugation_pullback_eq_of_fixed [Algebra.FormallySmooth k H]
    (N : ℕ) (g : WithConv (H →ₐ[k] k)) (n : ℕ)
    (z : Comodule.Cohomology.cochains k (jetKernelHopfAlgebra k H N) k n)
    (hz : JetCochainArcFixed k N z) :
    (tangentCEPullbackMap (jetKernelConjugation k H N g)).f n
        ((hochschildToTangentCE k (jetKernelHopfAlgebra k H N)).f n z) =
      (hochschildToTangentCE k (jetKernelHopfAlgebra k H N)).f n z := by
  apply AlternatingMap.ext
  intro v
  erw [tangentCEPullbackMap_apply]
  dsimp only [tangentCEScalarMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]
  exact jetTangentCE_conjugation_eq_of_fixed_pullback k H N g n z hz v

/-- An étale morphism `f : H →ₐc[k] L` induces a tangent comparison intertwining constant
conjugations on `TangentLie k (jetKernelHopfAlgebra k L N)` and
`TangentLie k (jetKernelHopfAlgebra k H N)`. -/
theorem etaleJetKernelEquiv_conjugation_tangent (N : ℕ) (L : Type) [CommRing L] [HopfAlgebra k L]
    (f : H →ₐc[k] L) (hf : f.toAlgHom.toRingHom.FormallyEtale) (g : WithConv (L →ₐ[k] k)) :
    (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H L N f hf).toBialgHom).comp
        (derivationCompLieHom (B := k) (jetKernelConjugation k L N g)) =
      (derivationCompLieHom (B := k) (jetKernelConjugation k H N (BialgHom.mapDomain f g))).comp
        (derivationCompLieHom (B := k) (etaleJetKernelEquiv k H L N f hf).toBialgHom) := by
  rw [← derivationCompLieHom_comp, ← derivationCompLieHom_comp,
    etaleJetKernelEquiv_conjugation k H N L f hf g]

end TangentConjugationAndComparison

section RankTwoLieInvariantsAndLifting

variable (k : Type) [Field k] [CharZero k]

local notation "SL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "PGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "CurrCoeff" => TrivialLieModule k (PolyCurrents k) k

attribute [local instance] Comodule.trivial

/-- `ConstantInvariantComparison` holds for `SL₂` at every jet cutoff `N` and
rotation weight `w`, bridging `fixedJetWeightCochain_arcFixed` and
`sl2JetTangentCE_lie_invariant`. -/
theorem sl2ConstantInvariantComparison (N w : ℕ) :
    ConstantInvariantComparison k SL N w (sl2JetKernelLieEquivPositiveCurrent k N) :=
  fun n x => sl2JetTangentCE_lie_invariant k N
    ((fixedJetWeightToCochains k SL N w).f n x)
    (fixedJetWeightCochain_arcFixed k N w n x)

/-- `ConstantInvariantComparison` holds for `PGL₂` at every jet cutoff `N` and
rotation weight `w`, bridging `fixedJetWeightCochain_arcFixed` and
`pgl2JetTangentCE_lie_invariant`. -/
theorem pgl2ConstantInvariantComparison (N w : ℕ) :
    ConstantInvariantComparison k PGL N w (pgl2JetKernelLieEquivPositiveCurrent k N) :=
  fun n x => pgl2JetTangentCE_lie_invariant k N
    ((fixedJetWeightToCochains k PGL N w).f n x)
    (fixedJetWeightCochain_arcFixed k N w n x)

/-- Extending the `SL₂` positive-current tangent comparison cochain of an arc-fixed finite
cochain along `currentJetRelativeProjection k N` yields a relative cochain of `CurrentJet k (N+1)`
whose jet pullback is relative for `constCurrents k`. -/
theorem sl2_extendedPositiveCochain_mem_relative (N n : ℕ)
    (z : Comodule.Cohomology.cochains k (SL2JetKernel k N) k n)
    (hz : JetCochainArcFixed k N z) :
    let ω : LieModule.maxTrivSubmodule k (currentJetConstantSection k N).range
        (PositiveCurrentJet k N [⋀^Fin n]→ₗ[k] CurrCoeff) :=
      ⟨jetTangentCEPositiveCochain k N (sl2JetKernelLieEquivPositiveCurrent k N) n z,
        sl2JetTangentCE_lie_invariant k N z hz⟩
    let extω := SplitRelative.extend (M := CurrCoeff)
      (currentJetConstantSection k N).range (PositiveCurrentJet k N)
      (currentJetRelativeProjection k N) n ω
    extω.val ∈ relativeCochains k CurrCoeff (currentJetConstantSection k N).range n ∧
      jetCochainPullback k (N + 1) n extω.val ∈
        relativeCochains k CurrCoeff (constCurrents k) n := by
  dsimp only
  let ω : LieModule.maxTrivSubmodule k (currentJetConstantSection k N).range
      (PositiveCurrentJet k N [⋀^Fin n]→ₗ[k] CurrCoeff) :=
    ⟨jetTangentCEPositiveCochain k N (sl2JetKernelLieEquivPositiveCurrent k N) n z,
      sl2JetTangentCE_lie_invariant k N z hz⟩
  let extω := SplitRelative.extend (M := CurrCoeff)
    (currentJetConstantSection k N).range (PositiveCurrentJet k N)
    (currentJetRelativeProjection k N) n ω
  exact ⟨extω.property, (jetCochainPullback_mem_relative_iff k N n extω.val).mpr extω.property⟩

/-- Extending the `PGL₂` positive-current tangent comparison cochain of an arc-fixed finite
cochain along `currentJetRelativeProjection k N` yields a relative cochain of `CurrentJet k (N+1)`
whose jet pullback is relative for `constCurrents k`. -/
theorem pgl2_extendedPositiveCochain_mem_relative (N n : ℕ)
    (z : Comodule.Cohomology.cochains k (PGL2JetKernel k N) k n)
    (hz : JetCochainArcFixed k N z) :
    let ω : LieModule.maxTrivSubmodule k (currentJetConstantSection k N).range
        (PositiveCurrentJet k N [⋀^Fin n]→ₗ[k] CurrCoeff) :=
      ⟨jetTangentCEPositiveCochain k N (pgl2JetKernelLieEquivPositiveCurrent k N) n z,
        pgl2JetTangentCE_lie_invariant k N z hz⟩
    let extω := SplitRelative.extend (M := CurrCoeff)
      (currentJetConstantSection k N).range (PositiveCurrentJet k N)
      (currentJetRelativeProjection k N) n ω
    extω.val ∈ relativeCochains k CurrCoeff (currentJetConstantSection k N).range n ∧
      jetCochainPullback k (N + 1) n extω.val ∈
        relativeCochains k CurrCoeff (constCurrents k) n := by
  dsimp only
  let ω : LieModule.maxTrivSubmodule k (currentJetConstantSection k N).range
      (PositiveCurrentJet k N [⋀^Fin n]→ₗ[k] CurrCoeff) :=
    ⟨jetTangentCEPositiveCochain k N (pgl2JetKernelLieEquivPositiveCurrent k N) n z,
      pgl2JetTangentCE_lie_invariant k N z hz⟩
  let extω := SplitRelative.extend (M := CurrCoeff)
    (currentJetConstantSection k N).range (PositiveCurrentJet k N)
    (currentJetRelativeProjection k N) n ω
  exact ⟨extω.property, (jetCochainPullback_mem_relative_iff k N n extω.val).mpr extω.property⟩

/-- Canonical finite relative weight comparison morphism for `SL₂` at every `(N, w)`,
assembled from `sl2JetTangent_rescale_positiveMode` and `sl2ConstantInvariantComparison`. -/
def sl2FiniteRelativeComparisonMap (N w : ℕ) :
    fixedJetWeightComplex k SL N w ⟶ jetWeightRelativeComplex k (N + 1) w :=
  finiteRelativeComparison k SL N w (sl2JetKernelLieEquivPositiveCurrent k N)
    (sl2JetTangent_rescale_positiveMode k N 2) (sl2ConstantInvariantComparison k N w)

/-- Automatic all-degree quasi-isomorphism for `sl2FiniteRelativeComparisonMap k N w` whenever
`w ≤ N` and `hochschildToTangentCE k (SL2JetKernel k N)` is a quasi-isomorphism. -/
theorem sl2FiniteRelativeComparisonMap_quasiIso_of_abs (N w : ℕ) (hw : w ≤ N)
    [QuasiIso (hochschildToTangentCE k (SL2JetKernel k N))] :
    QuasiIso (sl2FiniteRelativeComparisonMap k N w) :=
  quasiIso_finiteRelativeComparison_of_abs k SL
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))
    N w hw (sl2JetKernelLieEquivPositiveCurrent k N)
    (sl2JetTangent_rescale_positiveMode k N 2) (sl2ConstantInvariantComparison k N w)

/-- Automatic all-degree quasi-isomorphism for `sl2FiniteRelativeComparisonMap k N w` from any
finite polynomial presentation of `SL2JetKernel k N` when `w ≤ N`. -/
theorem sl2FiniteRelativeComparisonMap_quasiIso_of_poly (N w : ℕ) (hw : w ≤ N)
    {σ : Type*} [Finite σ] (p : SL2JetKernel k N ≃ₐ[k] MvPolynomial σ k) :
    QuasiIso (sl2FiniteRelativeComparisonMap k N w) := by
  have : QuasiIso (hochschildToTangentCE k (SL2JetKernel k N)) :=
    quasiIso_hochschildToTangentCE k (SL2JetKernel k N) p
  exact sl2FiniteRelativeComparisonMap_quasiIso_of_abs k N w hw

end RankTwoLieInvariantsAndLifting

/-- Bundled Section 4 package unifying `FiniteConjugation`, `FiniteConjugationTangent`, and
`ConstantLieInvariants` for both rank-two algebraic groups `SL₂` and `PGL₂` at jet level `N`. -/
structure FiniteConjugationLieInvariantsPackage (k : Type) [Field k] [CharZero k] (N : ℕ) :
    Prop where
  /-- Commutation of finite conjugation with truncation for `SL₂`. -/
  sl2ConjTruncComm : ∀ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
    (jetKernelConjugation k (SpecialLinear.coordinateHopfAlgebra k 2) (N + 1) g).comp
        (jetKernelTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) N) =
      (jetKernelTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) N).comp
        (jetKernelConjugation k (SpecialLinear.coordinateHopfAlgebra k 2) N g)
  /-- Commutation of finite conjugation with truncation for `PGL₂`. -/
  pgl2ConjTruncComm : ∀ g : WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] k),
    (jetKernelConjugation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) (N + 1) g).comp
        (jetKernelTruncation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N) =
      (jetKernelTruncation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N).comp
        (jetKernelConjugation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N g)
  /-- Commutation of finite conjugation with loop rescaling for `SL₂`. -/
  sl2ConjRescaleComm : ∀ (r : k) (g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k)),
    (jetKernelConjugation k (SpecialLinear.coordinateHopfAlgebra k 2) N g).comp
        (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N) =
      (jetKernelRescale k (SpecialLinear.coordinateHopfAlgebra k 2) r N).comp
        (jetKernelConjugation k (SpecialLinear.coordinateHopfAlgebra k 2) N g)
  /-- Commutation of finite conjugation with loop rescaling for `PGL₂`. -/
  pgl2ConjRescaleComm :
    ∀ (r : k) (g : WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] k)),
      (jetKernelConjugation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N g).comp
          (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N) =
        (jetKernelRescale k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) r N).comp
          (jetKernelConjugation k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N g)
  /-- Constant Lie invariance of the finite `SL₂` tangent comparison for every weight `w`. -/
  sl2ConstantInvariant : ∀ w : ℕ,
    ConstantInvariantComparison k (SpecialLinear.coordinateHopfAlgebra k 2) N w
      (sl2JetKernelLieEquivPositiveCurrent k N)
  /-- Constant Lie invariance of the finite `PGL₂` tangent comparison for every weight `w`. -/
  pgl2ConstantInvariant : ∀ w : ℕ,
    ConstantInvariantComparison k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N w
      (pgl2JetKernelLieEquivPositiveCurrent k N)

namespace FiniteConjugationLieInvariantsPackage

/-- Canonical constructor of `FiniteConjugationLieInvariantsPackage k N`. -/
theorem canonical (k : Type) [Field k] [CharZero k] (N : ℕ) :
    FiniteConjugationLieInvariantsPackage k N where
  sl2ConjTruncComm := jetKernelConjugation_comm_truncation k _ N
  pgl2ConjTruncComm := jetKernelConjugation_comm_truncation k _ N
  sl2ConjRescaleComm := jetKernelConjugation_comm_rescale k _ N
  pgl2ConjRescaleComm := jetKernelConjugation_comm_rescale k _ N
  sl2ConstantInvariant := sl2ConstantInvariantComparison k N
  pgl2ConstantInvariant := pgl2ConstantInvariantComparison k N

end FiniteConjugationLieInvariantsPackage

end FiniteConjugationAndLieInvariants

/-! ## Section 5: Master Arc-Kernel de Rham Comparison & Lie-Invariance Assembly -/

section MasterAssembly

/-- Combined assembly collecting the 15 `ArcGroup.Reduction` modules of the arc congruence
kernel, cochain pullback, Amitsur-to-de Rham comparison, and constant-conjugation Lie-invariance
for Paper X Lemma 7.9 over any characteristic-zero field `k`. -/
structure ArcKernelDeRhamComparisonMaster (k : Type) [Field k] [CharZero k] : Prop where
  /-- Section 1 arc congruence-kernel and homogeneous resolution package for `SL₂`. -/
  sl2Resolution : ArcKernelResolutionPackage k (SpecialLinear.coordinateHopfAlgebra k 2)
  /-- Section 1 arc congruence-kernel and homogeneous resolution package for `PGL₂`. -/
  pgl2Resolution :
    ArcKernelResolutionPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Section 2 kernel, split-relative, and pullback cochain package for `SL₂` at every level. -/
  sl2Cochains : ∀ N : ℕ,
    KernelRelativeCochainPullbackPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N
  /-- Section 2 kernel, split-relative, and pullback cochain package for `PGL₂` at every level. -/
  pgl2Cochains : ∀ N : ℕ,
    KernelRelativeCochainPullbackPackage k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N
  /-- Section 3 Amitsur-to-de Rham comparison and naturality package for `SL₂` at every level. -/
  sl2Comparison : ∀ N : ℕ,
    AmitsurDeRhamComparisonNaturalityPackage k (SpecialLinear.coordinateHopfAlgebra k 2) N
  /-- Section 3 Amitsur-to-de Rham comparison and naturality package for `PGL₂` at every level. -/
  pgl2Comparison : ∀ N : ℕ,
    AmitsurDeRhamComparisonNaturalityPackage k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) N
  /-- Section 4 finite conjugation, tangent action, and constant Lie invariants at every level. -/
  conjugationInvariants : ∀ N : ℕ, FiniteConjugationLieInvariantsPackage k N

namespace ArcKernelDeRhamComparisonMaster

variable {k : Type} [Field k] [CharZero k]

local notation "SL" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "PGL" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k

attribute [local instance] Comodule.trivial

/-- Canonical constructor of `ArcKernelDeRhamComparisonMaster k` over any
characteristic-zero field `k`. -/
theorem canonical (k : Type) [Field k] [CharZero k] : ArcKernelDeRhamComparisonMaster k where
  sl2Resolution := ArcKernelResolutionPackage.forSL2 k
  pgl2Resolution := ArcKernelResolutionPackage.forPGL2 k
  sl2Cochains := KernelRelativeCochainPullbackPackage.forSL2 k
  pgl2Cochains := KernelRelativeCochainPullbackPackage.forPGL2 k
  sl2Comparison := AmitsurDeRhamComparisonNaturalityPackage.forSL2 k
  pgl2Comparison := AmitsurDeRhamComparisonNaturalityPackage.forPGL2 k
  conjugationInvariants := FiniteConjugationLieInvariantsPackage.canonical k

/-- `SL₂` finite-jet weight comparison given absolute `hochschildToTangentCE`
quasi-isomorphisms at every diagonal cutoff `w`. -/
theorem sl2_finiteJetWeightComparison_of_abs (M : ArcKernelDeRhamComparisonMaster k)
    [∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k w))] :
    FiniteJetWeightComparison k SL := fun w =>
  ⟨finiteRelativeComparison k SL w w (sl2JetKernelLieEquivPositiveCurrent k w)
      (sl2JetTangent_rescale_positiveMode k w 2)
      ((M.conjugationInvariants w).sl2ConstantInvariant w),
    (M.sl2Comparison w).promoteRelativeQuasiIso w le_rfl
      (sl2JetKernelLieEquivPositiveCurrent k w)
      (sl2JetTangent_rescale_positiveMode k w 2)
      ((M.conjugationInvariants w).sl2ConstantInvariant w)⟩

/-- `SL₂` finite-jet weight comparison and positive rational cohomology vanishing
from finite polynomial presentations of `SL2JetKernel k w`. -/
theorem sl2_positiveCohomologyVanishes_of_poly (M : ArcKernelDeRhamComparisonMaster k)
    {σ : ℕ → Type*} [∀ w, Finite (σ w)]
    (pSL : ∀ w, SL2JetKernel k w ≃ₐ[k] MvPolynomial (σ w) k) :
    FiniteJetWeightComparison k SL ∧ PositiveCohomologyVanishes k (ArcGroup.SL2Arc k) := by
  have : ∀ w, QuasiIso (hochschildToTangentCE k (SL2JetKernel k w)) := fun w =>
    quasiIso_hochschildToTangentCE k (SL2JetKernel k w) (pSL w)
  have hB : FiniteJetWeightComparison k SL := M.sl2_finiteJetWeightComparison_of_abs
  exact ⟨hB, positiveCohomologyVanishes_of_finiteJetWeightComparison k SL
    M.sl2Resolution.linearlyReductive hB⟩

/-- `PGL₂` finite-jet weight comparison and positive rational cohomology vanishing
from `SL₂` polynomial presentations (transferred via étale equivalence `pgl2JetKernelEquivSL2`)
and positive-current rotation eigenvalues for `PGL₂`. -/
theorem pgl2_positiveCohomologyVanishes_of_sl2Poly (M : ArcKernelDeRhamComparisonMaster k)
    {σ : ℕ → Type*} [∀ w, Finite (σ w)]
    (pSL : ∀ w, SL2JetKernel k w ≃ₐ[k] MvPolynomial (σ w) k)
    (hrotPGL : ∀ w, PositiveCurrentRotation k PGL w
      (pgl2JetKernelLieEquivPositiveCurrent k w)) :
    FiniteJetWeightComparison k PGL ∧ PositiveCohomologyVanishes k (ArcGroup.PGL2Arc k) := by
  have hPGLAbs : ∀ w, QuasiIso (hochschildToTangentCE k (PGL2JetKernel k w)) := fun w =>
    (quasiIso_hochschildToTangentCE_rankTwo_of_sl2Poly k w (pSL w)).2
  have hB : FiniteJetWeightComparison k PGL := fun w => by
    have : QuasiIso (hochschildToTangentCE k (PGL2JetKernel k w)) := hPGLAbs w
    exact ⟨finiteRelativeComparison k PGL w w (pgl2JetKernelLieEquivPositiveCurrent k w)
        (hrotPGL w) ((M.conjugationInvariants w).pgl2ConstantInvariant w),
      (M.pgl2Comparison w).promoteRelativeQuasiIso w le_rfl
        (pgl2JetKernelLieEquivPositiveCurrent k w)
        (hrotPGL w) ((M.conjugationInvariants w).pgl2ConstantInvariant w)⟩
  exact ⟨hB, positiveCohomologyVanishes_of_finiteJetWeightComparison k PGL
    M.pgl2Resolution.linearlyReductive hB⟩

/-- Master Paper X Lemma 7.9 theorem: given finite polynomial presentations of `SL2JetKernel k w`
and the `PGL₂` positive-current rotation eigenvalues, all positive-degree rational cohomology of
both `SL₂⟦u⟧` and `PGL₂⟦u⟧` vanishes (`CohomologyOfRankTwoArcs k`). -/
theorem cohomologyOfRankTwoArcs_of_sl2Poly_and_pglRotation
    (M : ArcKernelDeRhamComparisonMaster k)
    {σ : ℕ → Type*} [∀ w, Finite (σ w)]
    (pSL : ∀ w, SL2JetKernel k w ≃ₐ[k] MvPolynomial (σ w) k)
    (hrotPGL : ∀ w, PositiveCurrentRotation k PGL w
      (pgl2JetKernelLieEquivPositiveCurrent k w)) :
    CohomologyOfRankTwoArcs k :=
  cohomologyOfRankTwoArcs_of_finiteJetWeightComparison k
    (M.sl2_positiveCohomologyVanishes_of_poly pSL).1
    (M.pgl2_positiveCohomologyVanishes_of_sl2Poly pSL hrotPGL).1

end ArcKernelDeRhamComparisonMaster

/-- Top-level standalone master theorem for Paper X Lemma 7.9: finite polynomial presentations of
`SL2JetKernel k w` (automatically transferred to `PGL2JetKernel k w` via étale equivalence) and
positive-current rotation eigenvalues for `PGL₂` yield `CohomologyOfRankTwoArcs k` over any
characteristic-zero field `k`, collecting all 15 reduction modules. -/
theorem cohomologyOfRankTwoArcs_of_sl2PolynomialPresentations (k : Type) [Field k] [CharZero k]
    {σ : ℕ → Type*} [∀ w, Finite (σ w)]
    (pSL : ∀ w, SL2JetKernel k w ≃ₐ[k] MvPolynomial (σ w) k)
    (hrotPGL : ∀ w, PositiveCurrentRotation k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) w
      (pgl2JetKernelLieEquivPositiveCurrent k w)) :
    CohomologyOfRankTwoArcs k :=
  (ArcKernelDeRhamComparisonMaster.canonical k).cohomologyOfRankTwoArcs_of_sl2Poly_and_pglRotation
    pSL hrotPGL

end MasterAssembly

end ExoticS4.ArcGroup.Reduction.ArcKernelDeRhamComparisonAssembly
