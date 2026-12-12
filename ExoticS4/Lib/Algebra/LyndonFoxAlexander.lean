/-
Free basis of the augmentation ideal, the exact 2-term Lyndon–Fox resolution of `FreeGroup α`,
group cohomology/homology, Fox Jacobian, and concrete Alexander polynomials.
-/
module

public import ExoticS4.Lib.Algebra.FoxCalculus

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Lyndon–Fox Resolution and Concrete Alexander Polynomials

Continuing `ExoticS4.Lib.Algebra.FoxCalculus`: proves `augIdealEquiv`, `lyndonFoxResolution`,
`freeGroup_cohomDim_le_one`, `foxJacobianMatrix_row_identity`, `alexanderPoly_trefoil`, and
`alexanderPoly_figureEight`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FoxMagnusCalculus

section FoxAndLyndon

open MonoidAlgebra

/-! ### Part 2: Free Basis of the Augmentation Ideal and Lyndon–Fox Resolution -/

section LyndonFox

variable (R : Type*) [CommRing R] (α : Type*) [DecidableEq α]

/-- Explicit left `R[F_α]`-linear isomorphism `augIdeal R (FreeGroup α) ≃ₗ[R[F_α]] (α →₀ R[F_α])`
whose forward map is `u ↦ (i ↦ ∂_i u)` and whose inverse is `f ↦ ∑ i, f i * (x_i - 1)`. -/
def augIdealEquiv :
    augIdeal R (FreeGroup α) ≃ₗ[MonoidAlgebra R (FreeGroup α)]
      (α →₀ MonoidAlgebra R (FreeGroup α)) where
  toFun u := foxDerivFinsupp R u.val
  map_add' u v := map_add (foxDerivFinsupp R) u.val v.val
  map_smul' a u := by
    refine Finsupp.ext fun i => ?_
    simp only [foxDerivFinsupp_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
      Finsupp.coe_smul, Pi.smul_apply]
    exact foxDeriv_mul_of_mem_augIdeal R i a u.property
  invFun f :=
    ⟨f.sum fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1), by
      rw [mem_augIdeal_iff]
      have hsum : ∀ s : Finset α,
          aug R (FreeGroup α)
            (∑ i ∈ s, f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) = 0 := by
        intro s
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        simp
      exact hsum f.support⟩
  left_inv u := by
    apply Subtype.ext
    have h0 := fox_fundamental_formula R u.val
    rw [(mem_augIdeal_iff R (FreeGroup α)).mp u.property, map_zero, sub_zero] at h0
    exact h0.symm
  right_inv f := by
    refine Finsupp.ext fun j => ?_
    simp only [foxDerivFinsupp_apply]
    change foxDeriv R j
      (∑ i ∈ f.support, f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) = f j
    rw [map_sum]
    have hterm : ∀ i : α,
        foxDeriv R j (f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) =
          if j = i then f i else 0 := by
      intro i
      rw [foxDeriv_mul_of_mem_augIdeal R j (f i) (of_sub_one_mem_augIdeal R _ _),
        map_sub, foxDeriv_of, foxDeriv_one, sub_zero]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · intro hnot
        exact absurd hj hnot
    · rw [Finsupp.notMem_support_iff.mp hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [hji]

/-- The free left `R[F_α]`-module basis of `augIdeal R (FreeGroup α)` indexed by `α`, given by
`i ↦ x_i - 1`. -/
def augIdealBasis :
    Module.Basis α (MonoidAlgebra R (FreeGroup α)) (augIdeal R (FreeGroup α)) :=
  Module.Basis.ofRepr (augIdealEquiv R α)

/-- The `i`-th basis vector of `augIdealBasis R α` is `of (FreeGroup.of i) - 1`. -/
@[simp]
theorem augIdeal_free_basis (i : α) :
    ((augIdealBasis R α i : augIdeal R (FreeGroup α)) : MonoidAlgebra R (FreeGroup α)) =
      MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1 := by
  have hrepr : (augIdealEquiv R α) (augIdealBasis R α i) = Finsupp.single i 1 := by
    simp [augIdealBasis]
  have h1 : augIdealBasis R α i = (augIdealEquiv R α).symm (Finsupp.single i 1) := by
    rw [← hrepr, (augIdealEquiv R α).symm_apply_apply]
  rw [h1]
  change ((Finsupp.single i (1 : MonoidAlgebra R (FreeGroup α))).sum fun j c =>
    c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j) - 1)) = _
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

end LyndonFox

section TrivialAugModuleDef

/-- The base ring `R` endowed with the trivial left `R[G]`-module structure via `aug R G`. -/
structure TrivialAugModule (R : Type*) (G : Type*) where
  /-- The underlying element of `R`. -/
  val : R

@[ext]
theorem TrivialAugModule.ext {R G : Type*} {x y : TrivialAugModule R G}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance (R G : Type*) [AddCommGroup R] : AddCommGroup (TrivialAugModule R G) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := TrivialAugModule.ext (add_assoc _ _ _)
  zero_add _ := TrivialAugModule.ext (zero_add _)
  add_zero _ := TrivialAugModule.ext (add_zero _)
  add_comm _ _ := TrivialAugModule.ext (add_comm _ _)
  neg_add_cancel _ := TrivialAugModule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TrivialAugModule.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := TrivialAugModule.ext (zero_smul _ _)
  nsmul_succ _ _ := TrivialAugModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := TrivialAugModule.ext (zero_smul _ _)
  zsmul_succ' n x := TrivialAugModule.ext <| by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := TrivialAugModule.ext <| by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul]
    rfl

instance (R G : Type*) [CommRing R] [Monoid G] :
    Module (MonoidAlgebra R G) (TrivialAugModule R G) where
  smul a x := ⟨aug R G a * x.val⟩
  one_smul x := TrivialAugModule.ext (by change aug R G 1 * x.val = x.val; simp)
  mul_smul a b x := TrivialAugModule.ext <| by
    change aug R G (a * b) * x.val = aug R G a * (aug R G b * x.val)
    rw [map_mul, mul_assoc]
  smul_zero a := TrivialAugModule.ext (mul_zero _)
  smul_add a x y := TrivialAugModule.ext (mul_add _ _ _)
  add_smul a b x := TrivialAugModule.ext <| by
    change aug R G (a + b) * x.val = aug R G a * x.val + aug R G b * x.val
    rw [map_add, add_mul]
  zero_smul x := TrivialAugModule.ext (by change aug R G 0 * x.val = 0; simp)

end TrivialAugModuleDef

section LyndonFoxResolution

variable (R : Type*) [CommRing R] (α : Type*)

/-- The augmentation `ε : R[F_α] →ₗ[R[F_α]] TrivialAugModule R (FreeGroup α)`. -/
def lyndonFoxAug :
    MonoidAlgebra R (FreeGroup α) →ₗ[MonoidAlgebra R (FreeGroup α)]
      TrivialAugModule R (FreeGroup α) where
  toFun u := ⟨aug R (FreeGroup α) u⟩
  map_add' u v := TrivialAugModule.ext (map_add (aug R (FreeGroup α)) u v)
  map_smul' a u := TrivialAugModule.ext (map_mul (aug R (FreeGroup α)) a u)

theorem lyndonFoxAug_surjective : Function.Surjective (lyndonFoxAug R α) := by
  rintro ⟨r⟩
  refine ⟨algebraMap R (MonoidAlgebra R (FreeGroup α)) r, ?_⟩
  apply TrivialAugModule.ext
  change aug R (FreeGroup α) (algebraMap R (MonoidAlgebra R (FreeGroup α)) r) = r
  simp

section WithDecidableEq

variable [DecidableEq α]

/-- The differential `δ₁ : (α →₀ R[F_α]) →ₗ[R[F_α]] R[F_α]` of the Lyndon–Fox resolution,
sending `f ↦ ∑ i, f i * (x_i - 1)`. -/
def lyndonFoxD1 :
    (α →₀ MonoidAlgebra R (FreeGroup α)) →ₗ[MonoidAlgebra R (FreeGroup α)]
      MonoidAlgebra R (FreeGroup α) :=
  (augIdeal R (FreeGroup α)).subtype.comp (augIdealEquiv R α).symm.toLinearMap

@[simp]
theorem lyndonFoxD1_apply (f : α →₀ MonoidAlgebra R (FreeGroup α)) :
    lyndonFoxD1 R α f =
      f.sum fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := rfl

theorem lyndonFoxD1_single (i : α) (c : MonoidAlgebra R (FreeGroup α)) :
    lyndonFoxD1 R α (Finsupp.single i c) =
      c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  rw [lyndonFoxD1_apply, Finsupp.sum_single_index (zero_mul _)]

theorem lyndonFoxD1_injective : Function.Injective (lyndonFoxD1 R α) :=
  Subtype.val_injective.comp (augIdealEquiv R α).symm.injective

theorem lyndonFox_exact :
    LinearMap.ker (lyndonFoxAug R α) = LinearMap.range (lyndonFoxD1 R α) := by
  ext u
  constructor
  · intro hu
    have hmem : u ∈ augIdeal R (FreeGroup α) := by
      rw [mem_augIdeal_iff]
      exact congrArg TrivialAugModule.val hu
    refine ⟨augIdealEquiv R α ⟨u, hmem⟩, ?_⟩
    exact congrArg Subtype.val ((augIdealEquiv R α).symm_apply_apply ⟨u, hmem⟩)
  · rintro ⟨f, rfl⟩
    apply TrivialAugModule.ext
    change aug R (FreeGroup α) ((augIdealEquiv R α).symm f).val = 0
    exact (mem_augIdeal_iff R (FreeGroup α)).mp ((augIdealEquiv R α).symm f).property

/-- **Lyndon–Fox 2-Term Free Resolution**: the sequence
`0 → (α →₀ R[F_α]) —(lyndonFoxD1)→ R[F_α] —(lyndonFoxAug)→ R → 0`
is exact at every term (`δ₁` is injective, `ker ε = range δ₁`, and `ε` is surjective). -/
theorem lyndonFoxResolution :
    Function.Injective (lyndonFoxD1 R α) ∧
      LinearMap.ker (lyndonFoxAug R α) = LinearMap.range (lyndonFoxD1 R α) ∧
      Function.Surjective (lyndonFoxAug R α) :=
  ⟨lyndonFoxD1_injective R α, lyndonFox_exact R α, lyndonFoxAug_surjective R α⟩

end WithDecidableEq

/-! #### Cohomology and Homology of `FreeGroup α` via the Lyndon–Fox Resolution -/

section CohomologyAndHomology

universe u v w

variable {R : Type u} [CommRing R] {α : Type v} {M : Type w}
variable [AddCommGroup M] [Module R M]
variable [Module (MonoidAlgebra R (FreeGroup α)) M]
variable [IsScalarTower R (MonoidAlgebra R (FreeGroup α)) M]

variable (R α M)

/-- The coboundary map `d⁰ : M →ₗ[R] (α → M)` induced by applying `Hom_{R[F_α]}(-, M)` to
`lyndonFoxD1`: `(d⁰ m) i = (x_i - 1) • m`. -/
def freeGroupCoboundary : M →ₗ[R] (α → M) where
  toFun m i := (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m
  map_add' m₁ m₂ := by
    funext i
    exact smul_add _ _ _
  map_smul' r m := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
      smul_smul, smul_smul, Algebra.commutes]

/-- The submodule of `F_α`-invariants `M^{F_α} = {m : M | ∀ g, g • m = m}`. -/
def freeGroupInvariants : Submodule R M where
  carrier := {m : M | ∀ g : FreeGroup α, MonoidAlgebra.of R (FreeGroup α) g • m = m}
  add_mem' {m₁ m₂} h₁ h₂ g := by rw [smul_add, h₁ g, h₂ g]
  zero_mem' g := smul_zero _
  smul_mem' r {m} hm g := by
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      smul_smul, ← Algebra.commutes, ← smul_smul, hm g, algebraMap_smul]

/-- The submodule of principal (inner) derivations `g ↦ (of g - 1) • m` inside
`GroupDerivation R (FreeGroup α) M`. -/
def principalDerivations : Submodule R (GroupDerivation R (FreeGroup α) M) where
  carrier := Set.range (principalDerivation (R := R) (G := FreeGroup α) (M := M))
  add_mem' := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨m₁ + m₂, ?_⟩
    ext g
    simp [smul_add]
  zero_mem' := ⟨0, by ext g; simp⟩
  smul_mem' := by
    rintro r _ ⟨m, rfl⟩
    refine ⟨r • m, ?_⟩
    ext g
    simp only [principalDerivation_apply, GroupDerivation.smul_apply]
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
      smul_smul, smul_smul, Algebra.commutes]

/-- Degree-`k` group cohomology `H^k(F_α, M)` computed from the 2-term Lyndon–Fox free resolution
`0 → (α →₀ R[F_α]) → R[F_α] → R → 0`. -/
abbrev FreeGroupCohom : ℕ → Type (max v w)
  | 0 => ULift.{v} (LinearMap.ker (freeGroupCoboundary R α M))
  | 1 => (α → M) ⧸ LinearMap.range (freeGroupCoboundary R α M)
  | _ + 2 => PUnit.{max v w + 1}

/-- `H^0(F_α, M) ≃ₗ[R] M^{F_α}`: the kernel of `d⁰` coincides with the `F_α`-invariants. -/
theorem ker_freeGroupCoboundary_eq_invariants :
    LinearMap.ker (freeGroupCoboundary R α M) = freeGroupInvariants R α M := by
  ext m
  change freeGroupCoboundary R α M m = 0 ↔
    ∀ g : FreeGroup α, MonoidAlgebra.of R (FreeGroup α) g • m = m
  constructor
  · intro hm g
    have hgen : ∀ i : α, MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) • m = m := by
      intro i
      have hi : (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m = 0 :=
        congrFun hm i
      rw [sub_smul, one_smul, sub_eq_zero] at hi
      exact hi
    induction g using FreeGroup.induction_on with
    | one => rw [map_one, one_smul]
    | of i => exact hgen i
    | inv_of i ih =>
      calc MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ • m
          = MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ •
              (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) • m) := by rw [ih]
        _ = (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ *
              MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)) • m := by rw [smul_smul]
        _ = m := by rw [← map_mul, inv_mul_cancel, map_one, one_smul]
    | mul x y ihx ihy =>
      rw [map_mul, mul_smul, ihy, ihx]
  · intro hm
    funext i
    change (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m = 0
    rw [sub_smul, one_smul, hm (FreeGroup.of i), sub_self]

/-- `H^0(F_α, M) ≃ₗ[R] M^{F_α}`. -/
def freeGroupCohomZeroEquiv :
    FreeGroupCohom R α M 0 ≃ₗ[R] freeGroupInvariants R α M :=
  (ULift.moduleEquiv (R := R) (M := LinearMap.ker (freeGroupCoboundary R α M))).trans
    (LinearEquiv.ofEq _ _ (ker_freeGroupCoboundary_eq_invariants R α M))

/-- `H^1(F_α, M) ≃ₗ[R] Der(F_α, M) ⧸ PrinDer(F_α, M)`. -/
def freeGroupCohomOneEquiv :
    (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) ≃ₗ[R]
      FreeGroupCohom R α M 1 :=
  let e := groupDerivationLinearEquiv R α M
  let fwd : (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) →ₗ[R]
      FreeGroupCohom R α M 1 :=
    Submodule.liftQ (principalDerivations R α M)
      ((Submodule.mkQ (LinearMap.range (freeGroupCoboundary R α M))).comp e.toLinearMap) <| by
      rintro D ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨m, rfl⟩
  let bwd : FreeGroupCohom R α M 1 →ₗ[R]
      (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) :=
    Submodule.liftQ (LinearMap.range (freeGroupCoboundary R α M))
      ((Submodule.mkQ (principalDerivations R α M)).comp e.symm.toLinearMap) <| by
      rintro f ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨m, ?_⟩
      apply e.injective
      change e (principalDerivation m) = e (e.symm (freeGroupCoboundary R α M m))
      rw [e.apply_symm_apply]
      rfl
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply Submodule.linearMap_qext (LinearMap.range (freeGroupCoboundary R α M))
      ext f
      change Submodule.Quotient.mk (e (e.symm f)) = Submodule.Quotient.mk f
      rw [e.apply_symm_apply])
    (by
      apply Submodule.linearMap_qext (principalDerivations R α M)
      ext D
      change Submodule.Quotient.mk (e.symm (e D)) = Submodule.Quotient.mk D
      rw [e.symm_apply_apply])

/-- The boundary map `∂₁ : (α →₀ M) →ₗ[R] M` induced by the Lyndon–Fox resolution:
`Finsupp.single i m ↦ (x_i - 1) • m`. -/
def freeGroupBoundary : (α →₀ M) →ₗ[R] M :=
  Finsupp.lsum R fun i =>
    { toFun := fun m => (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r m => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
          ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
          smul_smul, smul_smul, Algebra.commutes] }

/-- Degree-`k` group homology `H_k(F_α, M)` computed from the 2-term Lyndon–Fox free resolution. -/
abbrev FreeGroupHom : ℕ → Type (max v w)
  | 0 => ULift.{v} (M ⧸ LinearMap.range (freeGroupBoundary R α M))
  | 1 => LinearMap.ker (freeGroupBoundary R α M)
  | _ + 2 => PUnit.{max v w + 1}

/-- Cohomological and homological dimension of `FreeGroup α` is at most `1`:
for all `k ≥ 2`, both `H^k(F_α, M)` and `H_k(F_α, M)` vanish (`Subsingleton`). -/
theorem freeGroup_cohomDim_le_one (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (FreeGroupCohom R α M k) ∧ Subsingleton (FreeGroupHom R α M k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨inferInstanceAs (Subsingleton PUnit), inferInstanceAs (Subsingleton PUnit)⟩

end CohomologyAndHomology

end LyndonFoxResolution

/-! ### Part 3: Fox Jacobian and Concrete Alexander Polynomials -/

section AlexanderPolynomials

open LaurentPolynomial

/-- The `ℤ`-algebra homomorphism `ℤ[F_α] →ₐ[ℤ] ℤ[T;T⁻¹]` induced by an abelianization map
`ab : FreeGroup α →* Multiplicative ℤ`. -/
def evalLaurent {α : Type*} (ab : FreeGroup α →* Multiplicative ℤ) :
    MonoidAlgebra ℤ (FreeGroup α) →ₐ[ℤ] LaurentPolynomial ℤ :=
  MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) (FreeGroup α)
    { toFun := fun g => LaurentPolynomial.T (Multiplicative.toAdd (ab g))
      map_one' := by
        rw [map_one, toAdd_one, LaurentPolynomial.T_zero]
      map_mul' := fun g h => by
        rw [map_mul, toAdd_mul, LaurentPolynomial.T_add] }

theorem evalLaurent_of {α : Type*} (ab : FreeGroup α →* Multiplicative ℤ) (g : FreeGroup α) :
    evalLaurent ab (MonoidAlgebra.of ℤ (FreeGroup α) g) =
      LaurentPolynomial.T (Multiplicative.toAdd (ab g)) := by
  simp [evalLaurent]

/-- The Fox Jacobian matrix of a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩` evaluated
under `ab : FreeGroup (Fin n) →* Multiplicative ℤ` in `LaurentPolynomial ℤ`. -/
def foxJacobianMatrix {n m : ℕ} (rels : Fin m → FreeGroup (Fin n))
    (ab : FreeGroup (Fin n) →* Multiplicative ℤ) :
    Matrix (Fin m) (Fin n) (LaurentPolynomial ℤ) :=
  fun r c => evalLaurent ab (foxDeriv ℤ c (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rels r)))

/-- The Fox fundamental identity for the Fox Jacobian matrix:
`∑ c, J_{r, c} * (t_c - 1) = ab(rels r) - 1`. -/
theorem foxJacobianMatrix_row_identity {n m : ℕ} (rels : Fin m → FreeGroup (Fin n))
    (ab : FreeGroup (Fin n) →* Multiplicative ℤ) (r : Fin m) :
    ∑ c : Fin n,
        foxJacobianMatrix rels ab r c *
          (LaurentPolynomial.T (Multiplicative.toAdd (ab (FreeGroup.of c))) - 1) =
      LaurentPolynomial.T (Multiplicative.toAdd (ab (rels r))) - 1 := by
  have h := congrArg (evalLaurent ab)
    (fox_fundamental_formula_fintype ℤ (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rels r)))
  rw [aug_of, map_one, map_sub, map_one, evalLaurent_of, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_sub, evalLaurent_of, map_one]
  rfl

/-- Standard knot-group abelianization `FreeGroup (Fin 2) →* Multiplicative ℤ` sending both
Wirtinger meridian generators `a, b` to `t = Multiplicative.ofAdd 1`. -/
def knotAb : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)

@[simp]
theorem knotAb_of (i : Fin 2) : knotAb (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [knotAb]

/-- The Wirtinger relator `r = a b a b⁻¹ a⁻¹ b⁻¹` for the trefoil knot `⟨a, b | a b a = b a b⟩`. -/
def trefoilRelator : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  a * b * a * b⁻¹ * a⁻¹ * b⁻¹

/-- **Alexander polynomial of the trefoil knot**:
evaluating `∂_a(a b a b⁻¹ a⁻¹ b⁻¹)` under `a, b ↦ T 1` yields `T 2 - T 1 + 1`
(i.e. `1 - t + t²`). -/
theorem alexanderPoly_trefoil :
    foxJacobianMatrix (fun _ : Fin 1 => trefoilRelator) knotAb 0 0 =
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp [foxJacobianMatrix, trefoilRelator]
  simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_of, foxDeriv_of_inv,
    h01, ↓reduceIte, mul_zero, add_zero, mul_one, map_add, map_neg, map_one,
    evalLaurent_of, map_inv, knotAb_of, toAdd_ofAdd]
  have h11 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 2 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  have h1m1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  calc
    1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
        LaurentPolynomial.T 1 * LaurentPolynomial.T 1 * LaurentPolynomial.T 1 *
          LaurentPolynomial.T (-1) * -LaurentPolynomial.T (-1)
      = 1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 -
          LaurentPolynomial.T 1 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = 1 + LaurentPolynomial.T 2 - LaurentPolynomial.T 1 * 1 * 1 := by rw [h11, h1m1]
    _ = LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by ring

/-- The Wirtinger relator `r = w a w⁻¹ b⁻¹` (with `w = a b⁻¹ a⁻¹ b`) for the figure-eight knot
`⟨a, b | w a = b w⟩`. -/
def figureEightRelator : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let w := a * b⁻¹ * a⁻¹ * b
  w * a * w⁻¹ * b⁻¹

/-- Exact Fox derivative of the figure-eight knot relator evaluated at `a, b ↦ t`:
`∂_a(r)|_{ab} = -T (-1) + 3 - T 1`. -/
theorem foxDeriv_figureEight_eval :
    foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
      -LaurentPolynomial.T (-1) + 3 - LaurentPolynomial.T 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  set t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  set ti : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
  have h1m1 : t * ti = 1 := by
    dsimp [t, ti]
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  set a := FreeGroup.of (0 : Fin 2)
  set b := FreeGroup.of (1 : Fin 2)
  set w := a * b⁻¹ * a⁻¹ * b
  have hrel : figureEightRelator = w * a * w⁻¹ * b⁻¹ := rfl
  have hw_ab : Multiplicative.toAdd (knotAb w) = 0 := by
    simp [w, a, b]
  have hdw :
      evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) =
        1 - ti := by
    dsimp [w]
    simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_of, foxDeriv_of_inv,
      a, b, h01, ↓reduceIte, mul_zero, add_zero, map_add, map_neg, map_one,
      evalLaurent_of, map_inv, knotAb_of, toAdd_inv, toAdd_ofAdd]
    change 1 + t * ti * -ti = 1 - ti
    calc
      1 + t * ti * -ti = 1 - (t * ti) * ti := by ring
      _ = 1 - 1 * ti := by rw [h1m1]
      _ = 1 - ti := by ring
  have hstep :
      evalLaurent knotAb
        (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (w * a * w⁻¹ * b⁻¹))) =
      evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) +
        1 -
        t * evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) := by
    simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_inv, foxDeriv_of,
      a, b, h01, ↓reduceIte, mul_zero, add_zero, mul_one, map_add, map_neg,
      evalLaurent_of, map_inv, knotAb_of, toAdd_inv, toAdd_ofAdd, hw_ab,
      neg_zero, LaurentPolynomial.T_zero]
    change _ + 1 + 1 * t * -(1 * _) = _
    ring
  change evalLaurent knotAb
    (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) figureEightRelator)) = -ti + 3 - t
  rw [hrel, hstep, hdw]
  calc
    1 - ti + 1 - t * (1 - ti) = 2 - ti - t + t * ti := by ring
    _ = 2 - ti - t + 1 := by rw [h1m1]
    _ = -ti + 3 - t := by ring

/-- **Alexander polynomial of the figure-eight knot**:
`∂_a(r)|_{ab}` is associated (up to the Laurent unit `-T 1`) to `T 2 - 3 * T 1 + 1`. -/
theorem alexanderPoly_figureEight :
    (-LaurentPolynomial.T 1) *
        foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
      LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1 ∧
      Associated
        (foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0)
        (LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1) := by
  have heq :
      (-LaurentPolynomial.T 1) *
          foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
        LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1 := by
    rw [foxDeriv_figureEight_eval]
    set t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
    set ti : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
    set t2 : LaurentPolynomial ℤ := LaurentPolynomial.T 2
    have h1 : t * ti = 1 := by
      dsimp [t, ti]
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h2 : t * t = t2 := by
      dsimp [t, t2]
      rw [← LaurentPolynomial.T_add]
      rfl
    calc
      (-t) * (-ti + 3 - t) = t * ti - 3 * t + t * t := by ring
      _ = 1 - 3 * t + t2 := by rw [h1, h2]
      _ = t2 - 3 * t + 1 := by ring
  refine ⟨heq, ?_⟩
  let u : (LaurentPolynomial ℤ)ˣ :=
    { val := -LaurentPolynomial.T 1
      inv := -LaurentPolynomial.T (-1)
      val_inv := by
        rw [neg_mul_neg, ← LaurentPolynomial.T_add (R := ℤ), add_neg_cancel,
          LaurentPolynomial.T_zero]
      inv_val := by
        rw [neg_mul_neg, ← LaurentPolynomial.T_add (R := ℤ), neg_add_cancel,
          LaurentPolynomial.T_zero] }
  refine ⟨u, ?_⟩
  change foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 *
      (-LaurentPolynomial.T 1) = _
  rw [mul_comm]
  exact heq

end AlexanderPolynomials

end FoxAndLyndon

end ExoticS4.FoxMagnusCalculus
