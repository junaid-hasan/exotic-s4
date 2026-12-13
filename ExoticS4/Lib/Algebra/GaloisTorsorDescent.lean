/-
Semilinear `G`-modules, Galois descent and ascent equivalences, Hom/End descent, exactness,
and descent of projectivity, finiteness, and tensor products for CHR Galois ring extensions.
-/
module

public import ExoticS4.Lib.Algebra.GaloisRingExt
import Mathlib.Tactic.Ring

/-!
# Galois Descent for Semilinear Modules

Continuing `ExoticS4.Lib.Algebra.GaloisRingExt` (Chase–Harrison–Rosenberg Galois descent):

1. **Semilinear `G`-modules and Galois descent equivalence**: `SemilinearGModule`, `invariants`,
   `galoisDescentEquiv : S ⊗[R] invariants G R S M ≃ₗ[S] M`,
   `galoisAscentEquiv : N ≃ₗ[R] invariants G R S (S ⊗[R] N)`, `invariantsHomEquiv`, and
   `invariantsEndEquiv`.
2. **Exactness, descent of projectivity/finiteness, and tensor product descent**:
   `invariants_exact`, `projective_iff_invariants_projective`, `finite_iff_invariants_finite`,
   and `invariantsTensorEquiv`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GaloisTorsorDescent

open scoped TensorProduct
open TensorProduct

/-! ### Section 5: Semilinear `G`-modules, invariants, descent & ascent equivalences -/

section SemilinearDescent

/-- A semilinear `G`-module over `S`: an `S`-module `M` carrying a distributive `G`-action
compatible with the `G`-action on `S`, i.e. `g • (s • m) = (g • s) • (g • m)`. -/
class SemilinearGModule (G S M : Type*) [Group G] [CommRing S] [MulSemiringAction G S]
    [AddCommGroup M] [Module S M] [DistribMulAction G M] : Prop where
  smul_smul_eq : ∀ (g : G) (s : S) (m : M), g • (s • m) = (g • s) • (g • m)

export SemilinearGModule (smul_smul_eq)

section BasicSemilinear

variable {G R S M : Type*} [Group G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [DistribMulAction G M] [SemilinearGModule G S M]

/-- The `G`-action on any semilinear `G`-module commutes with the base `R`-action. -/
theorem SemilinearGModule.smul_comm_base (S : Type*) [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    [Module S M] [IsScalarTower R S M] [SemilinearGModule G S M]
    (g : G) (r : R) (m : M) :
    g • (r • m) = r • (g • m) := by
  rw [← algebraMap_smul S r m, smul_smul_eq, smul_algebraMap G R S g r, algebraMap_smul]

/-- `S` itself is a semilinear `G`-module over `S`. -/
instance semilinearGModule_self : SemilinearGModule G S S where
  smul_smul_eq g s₁ s₂ := smul_mul' g s₁ s₂

/-- For any `R`-module `N`, `S ⊗[R] N` with Mathlib's `TensorProduct.leftDistribMulAction`
(`g • (s ⊗ₜ n) = (g • s) ⊗ₜ n`) is a semilinear `G`-module over `S`. -/
instance semilinearGModule_baseChange [SMulCommClass R G S]
    {N : Type*} [AddCommGroup N] [Module R N] :
    SemilinearGModule G S (S ⊗[R] N) where
  smul_smul_eq g a u := by
    induction u with
    | tmul s n =>
      change g • ((a * s) ⊗ₜ[R] n) = (g • a) • ((g • s) ⊗ₜ[R] n)
      simp [TensorProduct.smul_tmul', smul_mul']
    | add u₁ u₂ ih₁ ih₂ =>
      rw [smul_add, smul_add, ih₁, ih₂, smul_add, smul_add]

end BasicSemilinear

section InvariantsAndEquivs

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The `R`-submodule `M^G` of `G`-invariant elements of a semilinear `G`-module `M`. -/
def invariants (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] : Submodule R M where
  carrier := { m : M | ∀ g : G, g • m = m }
  add_mem' {m₁ m₂} h₁ h₂ g := by rw [smul_add, h₁ g, h₂ g]
  zero_mem' g := smul_zero g
  smul_mem' r {m} hm g := by rw [SemilinearGModule.smul_comm_base S, hm g]

@[simp]
theorem mem_invariants {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] {m : M} :
    m ∈ invariants G R S M ↔ ∀ g : G, g • m = m :=
  Iff.rfl

/-- The `R`-linear trace map `M →ₗ[R] M^G`, sending `m ↦ ∑ g : G, g • m`. -/
def traceToInvariants [Fintype G] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    M →ₗ[R] invariants G R S M where
  toFun m := ⟨∑ g : G, g • m, fun h => by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp [mul_smul]⟩
  map_add' m₁ m₂ := Subtype.ext (by simp [smul_add, Finset.sum_add_distrib])
  map_smul' r m := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => SemilinearGModule.smul_comm_base S g r m)

@[simp]
theorem traceToInvariants_apply [Fintype G] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] (m : M) :
    (traceToInvariants G R S M m : M) = ∑ g : G, g • m :=
  rfl

/-- The `R`-linear retraction `M →ₗ[R] M^G`, sending `m ↦ ∑ g, g • (t • m)` where `tr(t) = 1`.
This splits the inclusion `M^G ↪ M`, showing `M^G` is always an `R`-direct summand of `M`. -/
def invariantsRetract [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    M →ₗ[R] invariants G R S M :=
  (traceToInvariants G R S M).comp
    ((LinearMap.lsmul S M (traceOneElem G R S)).restrictScalars R)

@[simp]
theorem invariantsRetract_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [DistribMulAction G M]
    [SemilinearGModule G S M] (m : M) :
    (invariantsRetract G R S M m : M) = ∑ g : G, g • (traceOneElem G R S • m) :=
  rfl

/-- `invariantsRetract` is a left inverse to `(invariants G R S M).subtype`. -/
theorem invariantsRetract_comp_subtype [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    (invariantsRetract G R S M).comp (invariants G R S M).subtype = LinearMap.id := by
  ext ⟨m, hm⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply,
    invariantsRetract_apply]
  calc
    ∑ g : G, g • (traceOneElem G R S • m)
        = ∑ g : G, (g • traceOneElem G R S) • m := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_smul_eq, hm g]
    _ = (∑ g : G, g • traceOneElem G R S) • m := Finset.sum_smul.symm
    _ = m := by rw [sum_smul_traceOneElem, one_smul]

/-- The canonical `S`-linear descent map `S ⊗[R] M^G →ₗ[S] M`, sending `s ⊗ₜ m ↦ s • m`. -/
def descentMap (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    S ⊗[R] invariants G R S M →ₗ[S] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun m => s • (m : M)
          map_add' := fun m₁ m₂ => smul_add s (m₁ : M) (m₂ : M)
          map_smul' := fun r m => by
            simp only [SetLike.val_smul, RingHom.id_apply]
            rw [← algebraMap_smul S r (m : M), smul_comm, algebraMap_smul] }
      map_add' := fun s₁ s₂ => by ext m; exact add_smul s₁ s₂ (m : M)
      map_smul' := fun a s => by ext m; exact mul_smul a s (m : M) }

@[simp]
theorem descentMap_tmul {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (s : S) (m : invariants G R S M) :
    descentMap G R S M (s ⊗ₜ[R] m) = s • (m : M) :=
  rfl

/-- The descent map `S ⊗[R] M^G →ₗ[S] M` is `G`-equivariant. -/
theorem descentMap_smul_G [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (u : S ⊗[R] invariants G R S M) :
    descentMap G R S M (g • u) = g • descentMap G R S M u := by
  induction u with
  | tmul s m =>
    rw [TensorProduct.smul_tmul', descentMap_tmul, descentMap_tmul, smul_smul_eq, m.property g]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]

/-- **Galois Descent Equivalence for Modules**: for every semilinear `G`-module `M` over a
CHR Galois ring extension `S / R` (with no finiteness assumption on `M`), the canonical map
`S ⊗[R] M^G →ₗ[S] M` is an `S`-linear isomorphism. -/
def galoisDescentEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    S ⊗[R] invariants G R S M ≃ₗ[S] M := by
  let c : GaloisCoords G S := (GaloisCoords.ofIsGaloisRingExt G R S).some
  let invFun : M → S ⊗[R] invariants G R S M :=
    fun m => ∑ i : Fin c.n, c.x i ⊗ₜ[R] traceToInvariants G R S M (c.y i • m)
  refine LinearEquiv.ofBijective (descentMap G R S M) ⟨?_, ?_⟩
  · have hinv_add : ∀ m₁ m₂ : M, invFun (m₁ + m₂) = invFun m₁ + invFun m₂ := by
      intro m₁ m₂
      simp [invFun, smul_add, map_add, tmul_add, Finset.sum_add_distrib]
    have hleft : ∀ u : S ⊗[R] invariants G R S M, invFun (descentMap G R S M u) = u := by
      intro u
      induction u with
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, hinv_add, ih₁, ih₂]
      | tmul s m =>
        simp only [descentMap_tmul, invFun]
        have hterm : ∀ i : Fin c.n,
            traceToInvariants G R S M (c.y i • (s • (m : M))) =
            galoisTraceR G R S (c.y i * s) • m := by
          intro i
          ext
          simp only [traceToInvariants_apply, SetLike.val_smul]
          calc
            ∑ g : G, g • (c.y i • (s • (m : M)))
                = ∑ g : G, (g • (c.y i * s)) • (m : M) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← mul_smul, smul_smul_eq, m.property g]
            _ = (∑ g : G, g • (c.y i * s)) • (m : M) := Finset.sum_smul.symm
            _ = galoisTraceR G R S (c.y i * s) • (m : M) := by
                  rw [← algebraMap_galoisTraceR G R S, algebraMap_smul]
        simp_rw [hterm, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
        congr 1
        calc
          ∑ i : Fin c.n, galoisTraceR G R S (c.y i * s) • c.x i
              = ∑ i : Fin c.n, (∑ g : G, g • (c.y i * s)) * c.x i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Algebra.smul_def, algebraMap_galoisTraceR]
          _ = ∑ i : Fin c.n, ∑ g : G, (g • s) * (c.x i * (g • c.y i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [smul_mul']
                ring
          _ = ∑ g : G, (g • s) * ∑ i : Fin c.n, c.x i * (g • c.y i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ g : G, (g • s) * (if g = 1 then 1 else 0) := by
                refine Finset.sum_congr rfl fun g _ => by rw [c.sum_mul_smul]
          _ = s := by simp
    intro u₁ u₂ h
    rw [← hleft u₁, ← hleft u₂, h]
  · intro m
    refine ⟨invFun m, ?_⟩
    simp only [invFun, map_sum, descentMap_tmul, traceToInvariants_apply]
    calc
      ∑ i : Fin c.n, c.x i • ∑ g : G, g • (c.y i • m)
          = ∑ i : Fin c.n, ∑ g : G, (c.x i * (g • c.y i)) • (g • m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_smul_eq, smul_smul]
      _ = ∑ g : G, (∑ i : Fin c.n, c.x i * (g • c.y i)) • (g • m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_smul.symm
      _ = ∑ g : G, (if g = 1 then (1 : S) else 0) • (g • m) := by
            refine Finset.sum_congr rfl fun g _ => congrArg (· • (g • m)) (c.sum_mul_smul g)
      _ = m := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]

@[simp]
theorem galoisDescentEquiv_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [DistribMulAction G M]
    [SemilinearGModule G S M] (s : S) (m : invariants G R S M) :
    galoisDescentEquiv G R S M (s ⊗ₜ[R] m) = s • (m : M) :=
  rfl

@[simp]
theorem galoisDescentEquiv_symm_mem_invariants [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] (m : invariants G R S M) :
    (galoisDescentEquiv G R S M).symm (m : M) = (1 : S) ⊗ₜ[R] m := by
  apply (galoisDescentEquiv G R S M).injective
  simp

theorem galoisDescentEquiv_smul_G [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (u : S ⊗[R] invariants G R S M) :
    galoisDescentEquiv G R S M (g • u) = g • galoisDescentEquiv G R S M u :=
  descentMap_smul_G G R S g u

theorem galoisDescentEquiv_symm_smul_G [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (m : M) :
    (galoisDescentEquiv G R S M).symm (g • m) = g • (galoisDescentEquiv G R S M).symm m := by
  apply (galoisDescentEquiv G R S M).injective
  rw [LinearEquiv.apply_symm_apply, galoisDescentEquiv_smul_G, LinearEquiv.apply_symm_apply]

/-- The canonical `R`-linear ascent map `N →ₗ[R] (S ⊗[R] N)^G`, sending `n ↦ 1 ⊗ₜ n`. -/
def ascentMap [SMulCommClass R G S] (N : Type*) [AddCommGroup N] [Module R N] :
    N →ₗ[R] invariants G R S (S ⊗[R] N) where
  toFun n := ⟨(1 : S) ⊗ₜ[R] n, fun g => by rw [TensorProduct.smul_tmul', smul_one]⟩
  map_add' n₁ n₂ := Subtype.ext (tmul_add 1 n₁ n₂)
  map_smul' r n := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, TensorProduct.tmul_smul])

@[simp]
theorem ascentMap_apply [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (n : N) :
    (ascentMap G R S N n : S ⊗[R] N) = (1 : S) ⊗ₜ[R] n :=
  rfl

/-- The `R`-linear retraction `S ⊗[R] N →ₗ[R] N` induced by `galoisRetract : S →ₗ[R] R`,
sending `s ⊗ₜ n ↦ (galoisRetract s) • n`. -/
def baseChangeRetract [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (N : Type*)
    [AddCommGroup N] [Module R N] :
    S ⊗[R] N →ₗ[R] N :=
  TensorProduct.lift
    { toFun := fun s => (galoisRetract G R S s) • LinearMap.id
      map_add' := fun s₁ s₂ => by ext n; simp [map_add, add_smul]
      map_smul' := fun r s => by ext n; simp [map_smul, mul_smul] }

@[simp]
theorem baseChangeRetract_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {N : Type*}
    [AddCommGroup N] [Module R N] (s : S) (n : N) :
    baseChangeRetract G R S N (s ⊗ₜ[R] n) = (galoisRetract G R S s) • n :=
  rfl

/-- Key identity: for every `u : S ⊗[R] N`, `∑ g, g • (t • u) = 1 ⊗ₜ (baseChangeRetract u)`. -/
theorem sum_smul_traceOneElem_baseChange [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (u : S ⊗[R] N) :
    ∑ g : G, g • (traceOneElem G R S • u) = (1 : S) ⊗ₜ[R] baseChangeRetract G R S N u := by
  induction u with
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [smul_add, Finset.sum_add_distrib, map_add, tmul_add, ih₁, ih₂]
  | tmul s n =>
    simp only [baseChangeRetract_tmul, galoisRetract_apply]
    change ∑ g : G, g • ((traceOneElem G R S * s) ⊗ₜ[R] n) =
      (1 : S) ⊗ₜ[R] (galoisTraceR G R S (traceOneElem G R S * s) • n)
    calc
      ∑ g : G, g • ((traceOneElem G R S * s) ⊗ₜ[R] n)
          = ∑ g : G, (g • (traceOneElem G R S * s)) ⊗ₜ[R] n := by
            refine Finset.sum_congr rfl fun g _ => TensorProduct.smul_tmul' _ _ _
      _ = (∑ g : G, g • (traceOneElem G R S * s)) ⊗ₜ[R] n :=
            (TensorProduct.sum_tmul _ _ _).symm
      _ = (galoisTraceR G R S (traceOneElem G R S * s) • (1 : S)) ⊗ₜ[R] n := by
            rw [← algebraMap_galoisTraceR G R S, Algebra.algebraMap_eq_smul_one]
      _ = (1 : S) ⊗ₜ[R] (galoisTraceR G R S (traceOneElem G R S * s) • n) :=
            TensorProduct.smul_tmul _ _ _

/-- **Galois Ascent Equivalence**: for every `R`-module `N`, `N ≃ₗ[R] (S ⊗[R] N)^G` via
`n ↦ 1 ⊗ₜ n` with inverse `baseChangeRetract`. -/
def galoisAscentEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] [SMulCommClass R G S]
    (N : Type*) [AddCommGroup N] [Module R N] :
    N ≃ₗ[R] invariants G R S (S ⊗[R] N) :=
  LinearEquiv.ofLinearMap
    (ascentMap G R S N)
    ((baseChangeRetract G R S N).comp (invariants G R S (S ⊗[R] N)).subtype)
    (by
      ext ⟨u, hu⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply, ascentMap_apply]
      rw [← sum_smul_traceOneElem_baseChange G R S u]
      calc
        ∑ g : G, g • (traceOneElem G R S • u)
            = ∑ g : G, (g • traceOneElem G R S) • u := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [smul_smul_eq, hu g]
        _ = (∑ g : G, g • traceOneElem G R S) • u := Finset.sum_smul.symm
        _ = u := by rw [sum_smul_traceOneElem, one_smul])
    (by
      ext n
      simp)

@[simp]
theorem galoisAscentEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (n : N) :
    (galoisAscentEquiv G R S N n : S ⊗[R] N) = (1 : S) ⊗ₜ[R] n :=
  rfl

@[simp]
theorem galoisAscentEquiv_symm_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N]
    (u : invariants G R S (S ⊗[R] N)) :
    (galoisAscentEquiv G R S N).symm u = baseChangeRetract G R S N (u : S ⊗[R] N) :=
  rfl

end InvariantsAndEquivs

end SemilinearDescent

/-! ### Section 6: Hom-bijection, endomorphism descent, and functorial equivalence -/

section HomAndEndDescent

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The `R`-submodule of `G`-equivariant `S`-linear maps `M₁ →ₗ[S] M₂`. -/
def semilinearHom (M₁ M₂ : Type*) [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    Submodule R (M₁ →ₗ[S] M₂) where
  carrier := { f : M₁ →ₗ[S] M₂ | ∀ (g : G) (m : M₁), f (g • m) = g • f m }
  add_mem' {f₁ f₂} h₁ h₂ g m := by simp [h₁ g m, h₂ g m, smul_add]
  zero_mem' g m := by simp
  smul_mem' r {f} hf g m := by
    simp only [LinearMap.smul_apply]
    rw [hf g m, SemilinearGModule.smul_comm_base S]

@[simp]
theorem mem_semilinearHom {M₁ M₂ : Type*} [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] {f : M₁ →ₗ[S] M₂} :
    f ∈ semilinearHom G R S M₁ M₂ ↔ ∀ (g : G) (m : M₁), f (g • m) = g • f m :=
  Iff.rfl

/-- The `R`-subalgebra of `G`-equivariant `S`-linear endomorphisms of `M`. -/
def semilinearEnd (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    Subalgebra R (Module.End S M) where
  carrier := { f : Module.End S M | ∀ (g : G) (m : M), f (g • m) = g • f m }
  mul_mem' {f₁ f₂} h₁ h₂ g m := by
    change f₁ (f₂ (g • m)) = g • f₁ (f₂ m)
    rw [h₂ g m, h₁ g (f₂ m)]
  one_mem' _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ g m := by simp [h₁ g m, h₂ g m, smul_add]
  zero_mem' g m := by simp
  algebraMap_mem' r g m := by
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      SemilinearGModule.smul_comm_base S]

@[simp]
theorem mem_semilinearEnd {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    {f : Module.End S M} :
    f ∈ semilinearEnd G R S M ↔ ∀ (g : G) (m : M), f (g • m) = g • f m :=
  Iff.rfl

/-- Functorial action of `invariants` on a `G`-equivariant `S`-linear map `f : M₁ →ₗ[S] M₂`. -/
def invariantsMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁]
    [IsScalarTower R S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) :
    invariants G R S M₁ →ₗ[R] invariants G R S M₂ where
  toFun m := ⟨f (m : M₁), fun g => by rw [← hf g (m : M₁), m.property g]⟩
  map_add' m₁ m₂ := Subtype.ext (map_add f (m₁ : M₁) (m₂ : M₁))
  map_smul' r m := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [← algebraMap_smul S r (m : M₁), map_smul, algebraMap_smul])

@[simp]
theorem invariantsMap_apply {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁]
    [IsScalarTower R S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) (m : invariants G R S M₁) :
    (invariantsMap G R S f hf m : M₂) = f (m : M₁) :=
  rfl

theorem invariantsMap_id {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    invariantsMap G R S (LinearMap.id : M →ₗ[S] M) (fun _ _ => rfl) = LinearMap.id :=
  rfl

theorem invariantsMap_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₂ →ₗ[S] M₃) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₁ →ₗ[S] M₂) (hh : ∀ g m, h (g • m) = g • h m) :
    invariantsMap G R S (f.comp h) (fun g m => by simp [hh, hf]) =
      (invariantsMap G R S f hf).comp (invariantsMap G R S h hh) :=
  rfl

/-- Naturality of `descentMap` with respect to `G`-equivariant `S`-linear maps. -/
theorem descentMap_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m) :
    f.comp (descentMap G R S M₁) =
      (descentMap G R S M₂).comp ((invariantsMap G R S f hf).baseChange S) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  simp

end HomAndEndDescent

/-- Base change of an `R`-linear map `φ : N₁ →ₗ[R] N₂` is `G`-equivariant. -/
theorem baseChange_smul_G (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass R G S] {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂) (g : G) (u : S ⊗[R] N₁) :
    φ.baseChange S (g • u) = g • φ.baseChange S u := by
  induction u with
  | tmul s n => simp [TensorProduct.smul_tmul']
  | add u₁ u₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]

section HomEquivs

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- Naturality of `ascentMap` with respect to `R`-linear maps. -/
theorem ascentMap_naturality [SMulCommClass R G S] {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂) :
    (invariantsMap G R S (φ.baseChange S) (baseChange_smul_G G R S φ)).comp
        (ascentMap G R S N₁) =
      (ascentMap G R S N₂).comp φ := by
  ext n
  simp

/-- **Hom-bijection for Galois Descent**: `G`-equivariant `S`-linear maps `M₁ →ₗ[S] M₂`
correspond bijectively (and `R`-linearly) to `R`-linear maps `M₁^G →ₗ[R] M₂^G`. -/
def invariantsHomEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    semilinearHom G R S M₁ M₂ ≃ₗ[R] (invariants G R S M₁ →ₗ[R] invariants G R S M₂) where
  toFun f := invariantsMap G R S f.val f.property
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl
  invFun φ :=
    ⟨(galoisDescentEquiv G R S M₂).toLinearMap.comp
      ((φ.baseChange S).comp (galoisDescentEquiv G R S M₁).symm.toLinearMap),
     fun g m => by
      have : SMulCommClass R G S := SMulCommClass.symm G R S
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [galoisDescentEquiv_symm_smul_G, baseChange_smul_G, galoisDescentEquiv_smul_G]⟩
  left_inv f := by
    ext m
    have hnat := descentMap_naturality G R S f.val f.property
    change descentMap G R S M₂
      ((invariantsMap G R S f.val f.property).baseChange S
        ((galoisDescentEquiv G R S M₁).symm m)) = f.val m
    rw [← LinearMap.comp_apply, ← hnat, LinearMap.comp_apply]
    exact congrArg f.val ((galoisDescentEquiv G R S M₁).apply_symm_apply m)
  right_inv φ := by
    ext m
    change (galoisDescentEquiv G R S M₂)
      ((φ.baseChange S) ((galoisDescentEquiv G R S M₁).symm (m : M₁))) = (φ m : M₂)
    simp

@[simp]
theorem invariantsHomEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : semilinearHom G R S M₁ M₂) (m : invariants G R S M₁) :
    (invariantsHomEquiv G R S M₁ M₂ f m : M₂) = f.val (m : M₁) :=
  rfl

/-- **Base-change Hom-bijection**: `R`-linear maps `N₁ →ₗ[R] N₂` correspond bijectively
(and `R`-linearly) to `G`-equivariant `S`-linear maps `S ⊗[R] N₁ →ₗ[S] S ⊗[R] N₂`. -/
def baseChangeHomEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] [SMulCommClass R G S]
    (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    (N₁ →ₗ[R] N₂) ≃ₗ[R] semilinearHom G R S (S ⊗[R] N₁) (S ⊗[R] N₂) where
  toFun φ := ⟨φ.baseChange S, baseChange_smul_G G R S φ⟩
  map_add' φ₁ φ₂ := Subtype.ext (LinearMap.baseChange_add φ₁ φ₂)
  map_smul' r φ := Subtype.ext (LinearMap.baseChange_smul r φ)
  invFun f :=
    (galoisAscentEquiv G R S N₂).symm.toLinearMap.comp
      ((invariantsMap G R S f.val f.property).comp (galoisAscentEquiv G R S N₁).toLinearMap)
  left_inv φ := by
    ext n
    change baseChangeRetract G R S N₂ ((φ.baseChange S) ((1 : S) ⊗ₜ[R] n)) = φ n
    simp
  right_inv f := by
    apply (invariantsHomEquiv G R S (S ⊗[R] N₁) (S ⊗[R] N₂)).injective
    ext u
    have hu : (u : S ⊗[R] N₁) = (1 : S) ⊗ₜ[R] (galoisAscentEquiv G R S N₁).symm u := by
      have h := congrArg Subtype.val ((galoisAscentEquiv G R S N₁).apply_symm_apply u)
      exact h.symm
    change ((LinearMap.baseChange S _) (u : S ⊗[R] N₁)) = f.val (u : S ⊗[R] N₁)
    rw [hu, LinearMap.baseChange_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    have h2 := congrArg Subtype.val
      ((galoisAscentEquiv G R S N₂).apply_symm_apply (invariantsMap G R S f.val f.property u))
    rw [← hu]
    exact h2

/-- **Endomorphism Algebra Descent**: the `R`-algebra of `G`-equivariant `S`-endomorphisms of `M`
is isomorphic to `Module.End R (invariants G R S M)`. -/
def invariantsEndEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    semilinearEnd G R S M ≃ₐ[R] Module.End R (invariants G R S M) :=
  AlgEquiv.ofLinearEquiv
    ({ toFun := fun f => invariantsMap G R S f.val f.property
       invFun := fun φ =>
         let g := (invariantsHomEquiv G R S M M).symm φ
         ⟨g.val, g.property⟩
       left_inv := fun f => Subtype.ext (congrArg Subtype.val
         ((invariantsHomEquiv G R S M M).left_inv ⟨f.val, f.property⟩))
       right_inv := fun φ => (invariantsHomEquiv G R S M M).right_inv φ
       map_add' := fun _ _ => by ext m; rfl
       map_smul' := fun _ _ => by ext m; rfl } :
      semilinearEnd G R S M ≃ₗ[R] Module.End R (invariants G R S M))
    (fun _ _ => by ext m; rfl)

@[simp]
theorem invariantsEndEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M]
    (f : semilinearEnd G R S M) (m : invariants G R S M) :
    (invariantsEndEquiv G R S M f m : M) = f.val (m : M) :=
  rfl

end HomEquivs

/-! ### Section 7: Exactness, descent of projectivity/finiteness, and tensor product descent -/

section ExactnessAndProperties

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-! #### Exactness of `M ↦ M^G` -/

/-- Taking `G`-invariants preserves injective `G`-equivariant `S`-linear maps. -/
theorem invariants_injective_of_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (hinj : Function.Injective f) :
    Function.Injective (invariantsMap G R S f hf) := by
  intro m₁ m₂ h
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- Taking `G`-invariants preserves surjective `G`-equivariant `S`-linear maps,
even when `|G|` is NOT invertible in `R`. -/
theorem invariants_surjective_of_surjective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (hsurj : Function.Surjective f) :
    Function.Surjective (invariantsMap G R S f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hsurj (y : M₂)
  refine ⟨invariantsRetract G R S M₁ x, Subtype.ext ?_⟩
  simp only [invariantsMap_apply, invariantsRetract_apply, map_sum]
  calc
    ∑ g : G, f (g • (traceOneElem G R S • x))
        = ∑ g : G, (g • traceOneElem G R S) • (y : M₂) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hf, map_smul, hx, smul_smul_eq, y.property g]
    _ = (∑ g : G, g • traceOneElem G R S) • (y : M₂) := Finset.sum_smul.symm
    _ = (y : M₂) := by rw [sum_smul_traceOneElem, one_smul]

/-- **Exactness of Galois invariants**: `M ↦ M^G` preserves exactness of every sequence
`M₁ → M₂ → M₃` of `G`-equivariant `S`-linear maps (without requiring `|G|` to be a unit). -/
theorem invariants_exact [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₂ →ₗ[S] M₃) (hh : ∀ g m, h (g • m) = g • h m)
    (hex : Function.Exact f h) :
    Function.Exact (invariantsMap G R S f hf) (invariantsMap G R S h hh) := by
  intro y
  constructor
  · intro hy
    have hy0 : h (y : M₂) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (hex (y : M₂)).mp hy0
    refine ⟨invariantsRetract G R S M₁ x, Subtype.ext ?_⟩
    simp only [invariantsMap_apply, invariantsRetract_apply, map_sum]
    calc
      ∑ g : G, f (g • (traceOneElem G R S • x))
          = ∑ g : G, (g • traceOneElem G R S) • (y : M₂) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hf, map_smul, hx, smul_smul_eq, y.property g]
      _ = (∑ g : G, g • traceOneElem G R S) • (y : M₂) := Finset.sum_smul.symm
      _ = (y : M₂) := by rw [sum_smul_traceOneElem, one_smul]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((hex (f (x : M₁))).mpr ⟨(x : M₁), rfl⟩)

/-- Taking `G`-invariants preserves short exact sequences of semilinear `G`-modules. -/
theorem invariants_shortExact [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₂ →ₗ[S] M₃) (hh : ∀ g m, h (g • m) = g • h m)
    (hinj : Function.Injective f) (hex : Function.Exact f h)
    (hsurj : Function.Surjective h) :
    Function.Injective (invariantsMap G R S f hf) ∧
      Function.Exact (invariantsMap G R S f hf) (invariantsMap G R S h hh) ∧
      Function.Surjective (invariantsMap G R S h hh) :=
  ⟨invariants_injective_of_injective G R S f hf hinj,
   invariants_exact G R S f hf h hh hex,
   invariants_surjective_of_surjective G R S h hh hsurj⟩

/-! #### Descent of projectivity and finiteness -/

/-- **Descent of Projectivity**: if a semilinear `G`-module `M` is projective over `S`,
then its `G`-invariants `M^G` form a projective `R`-module. -/
theorem invariants_projective_of_projective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] [Module.Projective S M] :
    Module.Projective R (invariants G R S M) := by
  have : Module.Projective R S := galois_projective G R S
  have : Module.Projective R M := Module.Projective.trans R S M
  exact Module.Projective.of_split (invariants G R S M).subtype
    (invariantsRetract G R S M) (invariantsRetract_comp_subtype G R S M)

/-- **Descent of Finiteness**: if a semilinear `G`-module `M` is finitely generated over `S`,
then its `G`-invariants `M^G` form a finitely generated `R`-module. -/
theorem invariants_finite_of_finite [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] [Module.Finite S M] :
    Module.Finite R (invariants G R S M) := by
  have : Module.Finite R S := galois_finite G R S
  have : Module.Finite R M := Module.Finite.trans S M
  refine Module.Finite.of_surjective (invariantsRetract G R S M) fun m => ⟨m, ?_⟩
  exact congrArg (fun L => L m) (invariantsRetract_comp_subtype G R S M)

/-- `M` is a projective `S`-module if and only if `M^G` is a projective `R`-module. -/
theorem projective_iff_invariants_projective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    Module.Projective S M ↔ Module.Projective R (invariants G R S M) := by
  constructor
  · intro _
    exact invariants_projective_of_projective G R S M
  · intro _
    exact Module.Projective.of_equiv (galoisDescentEquiv G R S M)

private theorem finite_baseChange_of_finite {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.Finite S (S ⊗[R] N) := by
  classical
  refine ⟨?_⟩
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := N)
  refine ⟨t.image (fun x => (1 : S) ⊗ₜ[R] x), Submodule.eq_top_iff'.mpr fun u => ?_⟩
  induction u with
  | add u₁ u₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | tmul a x =>
    have hx : x ∈ Submodule.span R (t : Set N) := by rw [ht]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have hmem : (1 : S) ⊗ₜ[R] y ∈ Submodule.span S
          ((t.image (fun z => (1 : S) ⊗ₜ[R] z) : Finset (S ⊗[R] N)) : Set (S ⊗[R] N)) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ a hmem
    | zero =>
      rw [tmul_zero]
      exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [tmul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul S r]
      exact Submodule.smul_mem _ (algebraMap R S r) ih

/-- `M` is a finitely generated `S`-module if and only if `M^G` is a finitely generated
`R`-module. -/
theorem finite_iff_invariants_finite [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    Module.Finite S M ↔ Module.Finite R (invariants G R S M) := by
  constructor
  · intro _
    exact invariants_finite_of_finite G R S M
  · intro _
    have : Module.Finite S (S ⊗[R] invariants G R S M) := finite_baseChange_of_finite R S
    exact Module.Finite.equiv (galoisDescentEquiv G R S M)

/-! #### Descent of tensor products -/

/-- Wrapper of an `S`-module `P` with scalar multiplication twisted by `g : G`:
`s • ⟨p⟩ = ⟨(g • s) • p⟩`. Used to construct semilinear maps out of `M₁ ⊗[S] M₂`
via `TensorProduct.lift` without local instance diamonds. -/
structure TwistedTensor (G S P : Type*) (g : G) where
  /-- Underlying element of `P`. -/
  val : P

instance {G S P : Type*} {g : G} [AddCommGroup P] :
    AddCommGroup (TwistedTensor G S P g) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg TwistedTensor.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg TwistedTensor.mk (zero_add a.val)
  add_zero a := congrArg TwistedTensor.mk (add_zero a.val)
  nsmul_zero a := congrArg TwistedTensor.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg TwistedTensor.mk (succ_nsmul a.val n)
  neg_add_cancel a := congrArg TwistedTensor.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg TwistedTensor.mk (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := congrArg TwistedTensor.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg TwistedTensor.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg TwistedTensor.mk (SubNegMonoid.zsmul_neg' n a.val)
  add_comm a b := congrArg TwistedTensor.mk (add_comm a.val b.val)

instance {G S P : Type*} {g : G} [Group G] [CommRing S] [MulSemiringAction G S]
    [AddCommGroup P] [Module S P] : Module S (TwistedTensor G S P g) where
  smul s a := ⟨(g • s) • a.val⟩
  one_smul a := congrArg TwistedTensor.mk (by rw [smul_one, one_smul])
  mul_smul s₁ s₂ a := congrArg TwistedTensor.mk (by
    change (g • (s₁ * s₂)) • a.val = (g • s₁) • ((g • s₂) • a.val)
    rw [smul_mul', mul_smul])
  smul_zero s := congrArg TwistedTensor.mk (smul_zero _)
  smul_add s a b := congrArg TwistedTensor.mk (smul_add _ a.val b.val)
  add_smul s₁ s₂ a := congrArg TwistedTensor.mk (by
    change (g • (s₁ + s₂)) • a.val = (g • s₁) • a.val + (g • s₂) • a.val
    rw [smul_add, add_smul])
  zero_smul a := congrArg TwistedTensor.mk (by rw [smul_zero, zero_smul])

/-- Auxiliary `AddMonoidHom` giving the diagonal action `m₁ ⊗ₜ m₂ ↦ (g • m₁) ⊗ₜ (g • m₂)`
on `M₁ ⊗[S] M₂` for a fixed `g : G`. -/
def diagTensorSmulHom {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (g : G) : M₁ ⊗[S] M₂ →+ M₁ ⊗[S] M₂ :=
  let unwrap : TwistedTensor G S (M₁ ⊗[S] M₂) g →+ M₁ ⊗[S] M₂ :=
    { toFun := TwistedTensor.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let bil : M₁ →ₗ[S] M₂ →ₗ[S] TwistedTensor G S (M₁ ⊗[S] M₂) g :=
    { toFun := fun m₁ =>
        { toFun := fun m₂ => ⟨(g • m₁) ⊗ₜ[S] (g • m₂)⟩
          map_add' := fun a b => congrArg TwistedTensor.mk (by rw [smul_add, tmul_add])
          map_smul' := fun s m₂ => congrArg TwistedTensor.mk (by
            simp only [RingHom.id_apply]
            change (g • m₁) ⊗ₜ[S] (g • (s • m₂)) = (g • s) • ((g • m₁) ⊗ₜ[S] (g • m₂))
            rw [smul_smul_eq, TensorProduct.tmul_smul]) }
      map_add' := fun a b => by
        ext m₂
        exact congrArg TwistedTensor.mk (by
          change (g • (a + b)) ⊗ₜ[S] (g • m₂) =
            (g • a) ⊗ₜ[S] (g • m₂) + (g • b) ⊗ₜ[S] (g • m₂)
          rw [smul_add, add_tmul])
      map_smul' := fun s m₁ => by
        ext m₂
        exact congrArg TwistedTensor.mk (by
          simp only [RingHom.id_apply]
          change (g • (s • m₁)) ⊗ₜ[S] (g • m₂) = (g • s) • ((g • m₁) ⊗ₜ[S] (g • m₂))
          rw [smul_smul_eq, TensorProduct.smul_tmul']) }
  unwrap.comp (TensorProduct.lift bil).toAddMonoidHom

@[simp]
theorem diagTensorSmulHom_tmul {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (g : G) (m₁ : M₁) (m₂ : M₂) :
    diagTensorSmulHom G S g (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂) :=
  rfl

/-- The diagonal `DistribMulAction G (M₁ ⊗[S] M₂)` sending
`g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂)`.
Exposed as a `def` rather than a global instance to avoid diamonds with
`TensorProduct.leftDistribMulAction`. -/
@[instance_reducible]
def diagDistribMulAction (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    DistribMulAction G (M₁ ⊗[S] M₂) where
  smul g u := diagTensorSmulHom G S g u
  one_smul u := by
    induction u with
    | tmul m₁ m₂ =>
      change diagTensorSmulHom G S 1 (m₁ ⊗ₜ[S] m₂) = m₁ ⊗ₜ[S] m₂
      simp [diagTensorSmulHom_tmul]
    | add u₁ u₂ ih₁ ih₂ =>
      change diagTensorSmulHom G S 1 (u₁ + u₂) = u₁ + u₂
      rw [map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
  mul_smul g₁ g₂ u := by
    induction u with
    | tmul m₁ m₂ =>
      change diagTensorSmulHom G S (g₁ * g₂) (m₁ ⊗ₜ[S] m₂) =
        diagTensorSmulHom G S g₁ (diagTensorSmulHom G S g₂ (m₁ ⊗ₜ[S] m₂))
      simp [diagTensorSmulHom_tmul, mul_smul]
    | add u₁ u₂ ih₁ ih₂ =>
      change diagTensorSmulHom G S (g₁ * g₂) (u₁ + u₂) =
        diagTensorSmulHom G S g₁ (diagTensorSmulHom G S g₂ (u₁ + u₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
  smul_zero g := map_zero _
  smul_add g u₁ u₂ := map_add _ u₁ u₂

theorem diagSemilinearGModule (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    @SemilinearGModule G S (M₁ ⊗[S] M₂) _ _ _ _ _ (diagDistribMulAction G S M₁ M₂) := by
  let : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
  refine ⟨fun g s u => ?_⟩
  induction u with
  | tmul m₁ m₂ =>
    change diagTensorSmulHom G S g ((s • m₁) ⊗ₜ[S] m₂) =
      (g • s) • diagTensorSmulHom G S g (m₁ ⊗ₜ[S] m₂)
    rw [diagTensorSmulHom_tmul, diagTensorSmulHom_tmul, smul_smul_eq, TensorProduct.smul_tmul']
  | add u₁ u₂ ih₁ ih₂ =>
    rw [smul_add, smul_add, ih₁, ih₂, smul_add, smul_add]

/-- **Tensor Product Descent**: for any two semilinear `G`-modules `M₁, M₂` over a CHR Galois
ring extension `S / R` and any semilinear `G`-action on `M₁ ⊗[S] M₂` acting diagonally on pure
tensors (`g • (m₁ ⊗ₜ m₂) = (g • m₁) ⊗ₜ (g • m₂)`), we have a canonical `R`-linear isomorphism
`(M₁ ⊗[S] M₂)^G ≃ₗ[R] M₁^G ⊗[R] M₂^G`. -/
def invariantsTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [DistribMulAction G (M₁ ⊗[S] M₂)] [SemilinearGModule G S (M₁ ⊗[S] M₂)]
    (hdiag : ∀ (g : G) (m₁ : M₁) (m₂ : M₂), g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂)) :
    invariants G R S (M₁ ⊗[S] M₂) ≃ₗ[R] invariants G R S M₁ ⊗[R] invariants G R S M₂ := by
  have : SMulCommClass R G S := SMulCommClass.symm G R S
  let Φ : S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂) ≃ₗ[S] M₁ ⊗[S] M₂ :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S
        (invariants G R S M₁) (invariants G R S M₂)).trans
      (TensorProduct.congr (galoisDescentEquiv G R S M₁) (galoisDescentEquiv G R S M₂))
  have hΦ_tmul : ∀ (s : S) (m₁ : invariants G R S M₁) (m₂ : invariants G R S M₂),
      Φ (s ⊗ₜ[R] (m₁ ⊗ₜ[R] m₂)) = (s • (m₁ : M₁)) ⊗ₜ[S] (m₂ : M₂) := by
    intro s m₁ m₂
    simp [Φ]
  have hΦ_G : ∀ (g : G) (u : S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂)),
      Φ (g • u) = g • Φ u := by
    intro g u
    induction u with
    | add u₁ u₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
    | tmul s v =>
      induction v with
      | add v₁ v₂ ih₁ ih₂ =>
        rw [tmul_add, smul_add, map_add, map_add, smul_add, ih₁, ih₂]
      | tmul m₁ m₂ =>
        rw [TensorProduct.smul_tmul', hΦ_tmul, hΦ_tmul, hdiag, smul_smul_eq,
          m₁.property g, m₂.property g]
  have hΦsymm_G : ∀ (g : G) (z : M₁ ⊗[S] M₂), Φ.symm (g • z) = g • Φ.symm z := by
    intro g z
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, hΦ_G, LinearEquiv.apply_symm_apply]
  let eInv : invariants G R S (S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂)) ≃ₗ[R]
      invariants G R S (M₁ ⊗[S] M₂) :=
    LinearEquiv.ofLinearMap
      (invariantsMap G R S Φ.toLinearMap hΦ_G)
      (invariantsMap G R S Φ.symm.toLinearMap hΦsymm_G)
      (by ext z; simp)
      (by ext u; simp)
  exact ((galoisAscentEquiv G R S (invariants G R S M₁ ⊗[R] invariants G R S M₂)).trans eInv).symm

@[simp]
theorem invariantsTensorEquiv_symm_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [DistribMulAction G (M₁ ⊗[S] M₂)] [SemilinearGModule G S (M₁ ⊗[S] M₂)]
    (hdiag : ∀ (g : G) (m₁ : M₁) (m₂ : M₂), g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂))
    (m₁ : invariants G R S M₁) (m₂ : invariants G R S M₂) :
    ((invariantsTensorEquiv G R S M₁ M₂ hdiag).symm (m₁ ⊗ₜ[R] m₂) : M₁ ⊗[S] M₂) =
      (m₁ : M₁) ⊗ₜ[S] (m₂ : M₂) := by
  simp [invariantsTensorEquiv]

/-- Specialized tensor product descent using the canonical diagonal action
`diagDistribMulAction`. -/
def invariantsDiagTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    letI : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
    letI : SemilinearGModule G S (M₁ ⊗[S] M₂) := diagSemilinearGModule G S M₁ M₂
    invariants G R S (M₁ ⊗[S] M₂) ≃ₗ[R] invariants G R S M₁ ⊗[R] invariants G R S M₂ :=
  letI : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
  letI : SemilinearGModule G S (M₁ ⊗[S] M₂) := diagSemilinearGModule G S M₁ M₂
  invariantsTensorEquiv G R S M₁ M₂ (diagTensorSmulHom_tmul G S)

end ExactnessAndProperties

end ExoticS4.GaloisTorsorDescent
