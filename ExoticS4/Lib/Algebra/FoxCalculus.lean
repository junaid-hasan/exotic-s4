/-
Group derivations (1-cocycles), augmentation ideal, and Fox free differential calculus
for free groups over an arbitrary commutative ring `R`.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Augmentation, Group Derivations, and Fox Free Derivatives

Defines `aug`, `augIdeal`, `GroupDerivation`, `foxDeriv`, `foxDerivFinsupp`, the Fox chain rule
`foxDeriv_comp_chainRule`, and the fundamental formula `fox_fundamental_formula`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FoxMagnusCalculus

section FoxAndLyndon

open MonoidAlgebra

/-! ### Part 1: Augmentation, Group Derivations, and Fox Free Derivatives -/

section Augmentation

variable (R : Type*) (G : Type*) [CommRing R] [Monoid G]

/-- The augmentation `R`-algebra homomorphism `R[G] →ₐ[R] R` sending every group element to `1`. -/
def aug : MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G (1 : G →* R)

@[simp]
theorem aug_single (g : G) (r : R) : aug R G (single g r) = r := by
  simp [aug]

theorem aug_of (g : G) : aug R G (MonoidAlgebra.of R G g) = 1 := by
  simp [aug]

/-- The augmentation ideal `ker (aug R G)` of the group algebra `R[G]`. -/
def augIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (aug R G).toRingHom

theorem mem_augIdeal_iff {u : MonoidAlgebra R G} :
    u ∈ augIdeal R G ↔ aug R G u = 0 :=
  Iff.rfl

theorem of_sub_one_mem_augIdeal (g : G) :
    MonoidAlgebra.of R G g - 1 ∈ augIdeal R G := by
  simp [mem_augIdeal_iff]

theorem sub_algebraMap_aug_mem_augIdeal (u : MonoidAlgebra R G) :
    u - algebraMap R (MonoidAlgebra R G) (aug R G u) ∈ augIdeal R G := by
  simp [mem_augIdeal_iff]

end Augmentation

section AffinePairDef

/-- The affine semidirect product `M ⋊ G`, represented as pairs `(val, grp)` with multiplication
`(m₁, g₁) * (m₂, g₂) = (m₁ + of g₁ • m₂, g₁ * g₂)`. -/
structure AffinePair (R : Type*) (G : Type*) (M : Type*) where
  /-- The translation (module) component. -/
  val : M
  /-- The linear (group) component. -/
  grp : G

@[ext]
theorem AffinePair.ext {R G M : Type*} {x y : AffinePair R G M}
    (hv : x.val = y.val) (hg : x.grp = y.grp) : x = y := by
  cases x
  cases y
  congr

end AffinePairDef

section GroupDerivation

variable (R : Type*) (G : Type*) (M : Type*)
variable [CommRing R] [Group G] [AddCommGroup M] [Module (MonoidAlgebra R G) M]

/-- A group derivation (1-cocycle / crossed homomorphism) `D : G → M` with values in a left
`R[G]`-module `M`, satisfying `D (g * h) = D g + of g • D h`. -/
structure GroupDerivation where
  /-- The underlying map `G → M`. -/
  toFun : G → M
  /-- The crossed homomorphism identity `D (g * h) = D g + of g • D h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + MonoidAlgebra.of R G g • toFun h

instance : FunLike (GroupDerivation R G M) G M where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr

variable {R G M}

@[ext]
theorem GroupDerivation.ext {D₁ D₂ : GroupDerivation R G M} (h : ∀ g, D₁ g = D₂ g) :
    D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem GroupDerivation.map_mul (D : GroupDerivation R G M) (g h : G) :
    D (g * h) = D g + MonoidAlgebra.of R G g • D h :=
  D.map_mul' g h

@[simp]
theorem GroupDerivation.map_one (D : GroupDerivation R G M) : D 1 = 0 := by
  have h : D (1 * 1) = D 1 + MonoidAlgebra.of R G 1 • D 1 := D.map_mul 1 1
  rw [mul_one, MonoidHom.map_one, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (D 1)).symm)

@[simp]
theorem GroupDerivation.map_inv (D : GroupDerivation R G M) (g : G) :
    D g⁻¹ = -(MonoidAlgebra.of R G g⁻¹ • D g) := by
  have h := D.map_mul g⁻¹ g
  rw [inv_mul_cancel, D.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

instance : AddCommGroup (GroupDerivation R G M) where
  add D₁ D₂ :=
    { toFun := fun g => D₁ g + D₂ g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_add]
        abel }
  zero :=
    { toFun := fun _ => 0
      map_mul' := fun _ _ => by simp }
  neg D :=
    { toFun := fun g => -D g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_neg, neg_add] }
  sub D₁ D₂ :=
    { toFun := fun g => D₁ g - D₂ g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_sub]
        abel }
  nsmul n D :=
    { toFun := fun g => n • D g
      map_mul' := fun g h => by
        rw [GroupDerivation.map_mul, smul_add, smul_comm] }
  zsmul n D :=
    { toFun := fun g => n • D g
      map_mul' := fun g h => by
        rw [GroupDerivation.map_mul, smul_add, smul_comm] }
  add_assoc _ _ _ := GroupDerivation.ext fun _ => add_assoc _ _ _
  zero_add _ := GroupDerivation.ext fun _ => zero_add _
  add_zero _ := GroupDerivation.ext fun _ => add_zero _
  add_comm _ _ := GroupDerivation.ext fun _ => add_comm _ _
  neg_add_cancel _ := GroupDerivation.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := GroupDerivation.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := GroupDerivation.ext fun _ => zero_smul _ _
  nsmul_succ _ _ := GroupDerivation.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := GroupDerivation.ext fun _ => zero_smul _ _
  zsmul_succ' n D := GroupDerivation.ext fun g => by
    change ((n.succ : ℕ) : ℤ) • D g = (n : ℤ) • D g + D g
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n D := GroupDerivation.ext fun g => by
    change Int.negSucc n • D g = -(((n.succ : ℕ) : ℤ) • D g)
    rw [Int.negSucc_eq, neg_smul]
    rfl

@[simp]
theorem GroupDerivation.add_apply (D₁ D₂ : GroupDerivation R G M) (g : G) :
    (D₁ + D₂) g = D₁ g + D₂ g := rfl

@[simp]
theorem GroupDerivation.zero_apply (g : G) :
    (0 : GroupDerivation R G M) g = 0 := rfl

@[simp]
theorem GroupDerivation.neg_apply (D : GroupDerivation R G M) (g : G) :
    (-D) g = -D g := rfl

@[simp]
theorem GroupDerivation.sub_apply (D₁ D₂ : GroupDerivation R G M) (g : G) :
    (D₁ - D₂) g = D₁ g - D₂ g := rfl

instance [Module R M] [IsScalarTower R (MonoidAlgebra R G) M] :
    Module R (GroupDerivation R G M) where
  smul r D :=
    { toFun := fun g => r • D g
      map_mul' := fun g h => by
        have hcomm :
            MonoidAlgebra.of R G g • (r • D h) = r • (MonoidAlgebra.of R G g • D h) := by
          rw [← algebraMap_smul (MonoidAlgebra R G) r (D h),
            ← algebraMap_smul (MonoidAlgebra R G) r (MonoidAlgebra.of R G g • D h),
            smul_smul, smul_smul, Algebra.commutes]
        rw [GroupDerivation.map_mul, smul_add, hcomm] }
  one_smul _ := GroupDerivation.ext fun _ => one_smul R _
  mul_smul _ _ _ := GroupDerivation.ext fun _ => mul_smul _ _ _
  smul_zero _ := GroupDerivation.ext fun _ => smul_zero _
  smul_add _ _ _ := GroupDerivation.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := GroupDerivation.ext fun _ => add_smul _ _ _
  zero_smul _ := GroupDerivation.ext fun _ => zero_smul R _

@[simp]
theorem GroupDerivation.smul_apply [Module R M] [IsScalarTower R (MonoidAlgebra R G) M]
    (r : R) (D : GroupDerivation R G M) (g : G) :
    (r • D) g = r • D g := rfl

/-- The principal (inner) derivation associated to `m : M`: `g ↦ (of g - 1) • m`. -/
def principalDerivation (m : M) : GroupDerivation R G M where
  toFun g := (MonoidAlgebra.of R G g - 1) • m
  map_mul' g h := by
    rw [map_mul, sub_smul, sub_smul, sub_smul, smul_sub, one_smul, mul_smul]
    abel

@[simp]
theorem principalDerivation_apply (m : M) (g : G) :
    principalDerivation (R := R) (G := G) m g = (MonoidAlgebra.of R G g - 1) • m := rfl

instance : Group (AffinePair R G M) where
  mul x y := ⟨x.val + MonoidAlgebra.of R G x.grp • y.val, x.grp * y.grp⟩
  one := ⟨0, 1⟩
  inv x := ⟨-(MonoidAlgebra.of R G x.grp⁻¹ • x.val), x.grp⁻¹⟩
  mul_assoc x y z := by
    apply AffinePair.ext
    · change (x.val + MonoidAlgebra.of R G x.grp • y.val) +
          MonoidAlgebra.of R G (x.grp * y.grp) • z.val =
        x.val + MonoidAlgebra.of R G x.grp • (y.val + MonoidAlgebra.of R G y.grp • z.val)
      rw [map_mul, mul_smul, smul_add, add_assoc]
    · exact mul_assoc x.grp y.grp z.grp
  one_mul x := by
    apply AffinePair.ext
    · change 0 + MonoidAlgebra.of R G 1 • x.val = x.val
      rw [MonoidHom.map_one, one_smul, zero_add]
    · exact one_mul x.grp
  mul_one x := by
    apply AffinePair.ext
    · change x.val + MonoidAlgebra.of R G x.grp • (0 : M) = x.val
      rw [smul_zero, add_zero]
    · exact mul_one x.grp
  inv_mul_cancel x := by
    apply AffinePair.ext
    · change -(MonoidAlgebra.of R G x.grp⁻¹ • x.val) +
          MonoidAlgebra.of R G x.grp⁻¹ • x.val = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel x.grp

/-- Projection from the affine semidirect product `M ⋊ G` to `G`. -/
def AffinePair.proj : AffinePair R G M →* G where
  toFun := AffinePair.grp
  map_one' := rfl
  map_mul' _ _ := rfl

section FreeGroupDeriv

variable {α : Type*}

/-- Lift a map `f : α → M` to a group homomorphism `FreeGroup α →* AffinePair R (FreeGroup α) M`
sending `FreeGroup.of i ↦ ⟨f i, FreeGroup.of i⟩`. -/
def liftAffine (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) :
    FreeGroup α →* AffinePair R (FreeGroup α) M :=
  FreeGroup.lift fun i => ⟨f i, FreeGroup.of i⟩

theorem liftAffine_grp (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) (g : FreeGroup α) :
    (liftAffine R α M f g).grp = g := by
  have hcomp : (AffinePair.proj (R := R) (G := FreeGroup α) (M := M)).comp
      (liftAffine R α M f) = MonoidHom.id (FreeGroup α) := by
    apply FreeGroup.ext_hom
    intro i
    simp [liftAffine, AffinePair.proj]
  exact DFunLike.congr_fun hcomp g

/-- The unique `GroupDerivation R (FreeGroup α) M` sending `FreeGroup.of i ↦ f i`. -/
def liftDerivation (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) :
    GroupDerivation R (FreeGroup α) M where
  toFun g := (liftAffine R α M f g).val
  map_mul' g h := by
    have hm := congrArg AffinePair.val (map_mul (liftAffine R α M f) g h)
    change (liftAffine R α M f (g * h)).val =
      (liftAffine R α M f g).val +
        MonoidAlgebra.of R (FreeGroup α) g • (liftAffine R α M f h).val
    rw [hm]
    change (liftAffine R α M f g).val +
        MonoidAlgebra.of R (FreeGroup α) (liftAffine R α M f g).grp •
          (liftAffine R α M f h).val = _
    rw [liftAffine_grp]

/-- Classification of group derivations on a free group `FreeGroup α`: every derivation
`D : FreeGroup α → M` is uniquely determined by its values on the generators `FreeGroup.of i`. -/
def groupDerivationEquiv (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] :
    GroupDerivation R (FreeGroup α) M ≃ (α → M) where
  toFun D i := D (FreeGroup.of i)
  invFun f := liftDerivation R α M f
  left_inv D := by
    apply GroupDerivation.ext
    intro g
    set D' := liftDerivation R α M (fun i => D (FreeGroup.of i))
    induction g using FreeGroup.induction_on with
    | one =>
      rw [D'.map_one, D.map_one]
    | of i =>
      change (liftAffine R α M (fun j => D (FreeGroup.of j)) (FreeGroup.of i)).val =
        D (FreeGroup.of i)
      simp [liftAffine]
    | inv_of i ih =>
      rw [D'.map_inv, D.map_inv, ih]
    | mul x y ihx ihy =>
      rw [D'.map_mul, D.map_mul, ihx, ihy]
  right_inv f := by
    funext i
    change (liftAffine R α M f (FreeGroup.of i)).val = f i
    simp [liftAffine]

@[simp]
theorem groupDerivationEquiv_apply {R : Type*} [CommRing R] {α : Type*} {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    (D : GroupDerivation R (FreeGroup α) M) (i : α) :
    groupDerivationEquiv R α M D i = D (FreeGroup.of i) := rfl

@[simp]
theorem groupDerivationEquiv_symm_of {R : Type*} [CommRing R] {α : Type*} {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    (f : α → M) (i : α) :
    (groupDerivationEquiv R α M).symm f (FreeGroup.of i) = f i :=
  congrFun ((groupDerivationEquiv R α M).right_inv f) i

/-- `groupDerivationEquiv` promoted to an `R`-linear equivalence. -/
def groupDerivationLinearEquiv (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module R M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    [IsScalarTower R (MonoidAlgebra R (FreeGroup α)) M] :
    GroupDerivation R (FreeGroup α) M ≃ₗ[R] (α → M) where
  __ := groupDerivationEquiv R α M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FreeGroupDeriv

end GroupDerivation

section FoxDeriv

variable (R : Type*) [CommRing R] {α : Type*} [DecidableEq α]

/-- The `i`-th Fox derivative on `FreeGroup α` as a `GroupDerivation` valued in `R[F_α]`. -/
def foxDerivGroup (i : α) :
    GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
  (groupDerivationEquiv R α (MonoidAlgebra R (FreeGroup α))).symm
    (fun j => if i = j then 1 else 0)

@[simp]
theorem foxDerivGroup_of (i j : α) :
    foxDerivGroup R i (FreeGroup.of j) = if i = j then 1 else 0 :=
  groupDerivationEquiv_symm_of _ j

/-- The `i`-th Fox free derivative `∂_i : R[F_α] →ₗ[R] R[F_α]`, defined as the `R`-linear
extension of `foxDerivGroup R i`. -/
def foxDeriv (i : α) :
    MonoidAlgebra R (FreeGroup α) →ₗ[R] MonoidAlgebra R (FreeGroup α) :=
  (Finsupp.linearCombination R (fun g => foxDerivGroup R i g)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem foxDeriv_single (i : α) (g : FreeGroup α) (r : R) :
    foxDeriv R i (single g r) = r • foxDerivGroup R i g := by
  simp [foxDeriv]

theorem foxDeriv_of_elem (i : α) (g : FreeGroup α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g) = foxDerivGroup R i g := by
  simp [MonoidAlgebra.of_apply]

@[simp]
theorem foxDeriv_one (i : α) :
    foxDeriv R i (1 : MonoidAlgebra R (FreeGroup α)) = 0 := by
  rw [← map_one (MonoidAlgebra.of R (FreeGroup α)), foxDeriv_of_elem, GroupDerivation.map_one]

theorem foxDeriv_of (i j : α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)) =
      if i = j then 1 else 0 := by
  rw [foxDeriv_of_elem, foxDerivGroup_of]

theorem foxDeriv_inv (i : α) (g : FreeGroup α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g⁻¹) =
      -(MonoidAlgebra.of R (FreeGroup α) g⁻¹ *
        foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g)) := by
  rw [foxDeriv_of_elem, GroupDerivation.map_inv, foxDeriv_of_elem]
  rfl

theorem foxDeriv_of_inv (i j : α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)⁻¹) =
      if i = j then -(MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)⁻¹) else 0 := by
  rw [foxDeriv_inv, foxDeriv_of]
  split_ifs <;> simp

/-- The twisted Leibniz rule for Fox free derivatives:
`∂_i(u * v) = ∂_i(u) * algebraMap R _ (aug v) + u * ∂_i(v)`. -/
theorem foxDeriv_mul (i : α) (u v : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R i (u * v) =
      foxDeriv R i u * algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) v) +
        u * foxDeriv R i v := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    induction v using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul, foxDeriv_of_elem, GroupDerivation.map_mul, foxDeriv_of_elem,
        foxDeriv_of_elem, aug_of, map_one, mul_one]
      rfl
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂]
      abel
    | smul r v ih =>
      simp only [mul_smul_comm, map_smul, ih, smul_add]
      congr 1
      rw [Algebra.smul_def, smul_eq_mul, map_mul, ← mul_assoc, Algebra.commutes, mul_assoc]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂]
    abel
  | smul r u ih =>
    simp only [smul_mul_assoc, map_smul, ih, smul_add]

/-- Equivalent scalar-multiplication form of the Fox product rule:
`∂_i(u * v) = aug v • ∂_i u + u * ∂_i v`. -/
theorem foxDeriv_mul_smul (i : α) (u v : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R i (u * v) =
      aug R (FreeGroup α) v • foxDeriv R i u + u * foxDeriv R i v := by
  rw [foxDeriv_mul, Algebra.smul_def, Algebra.commutes]

theorem foxDeriv_mul_of_mem_augIdeal (i : α) (u : MonoidAlgebra R (FreeGroup α))
    {v : MonoidAlgebra R (FreeGroup α)} (hv : v ∈ augIdeal R (FreeGroup α)) :
    foxDeriv R i (u * v) = u * foxDeriv R i v := by
  rw [foxDeriv_mul_smul, (mem_augIdeal_iff R (FreeGroup α)).mp hv, zero_smul, zero_add]

theorem foxDeriv_algebraMap (i : α) (r : R) :
    foxDeriv R i (algebraMap R (MonoidAlgebra R (FreeGroup α)) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, foxDeriv_one, smul_zero]

/-- For each `g : FreeGroup α`, only finitely many Fox derivatives `∂_i g` are nonzero. -/
theorem foxDerivGroup_finite_support (g : FreeGroup α) :
    (Function.support fun i : α => foxDerivGroup R i g).Finite := by
  induction g using FreeGroup.induction_on with
  | one =>
    simp [Function.support]
  | of j =>
    refine (Set.finite_singleton j).subset fun i hi => ?_
    simp only [Function.mem_support, foxDerivGroup_of, ne_eq] at hi
    by_contra hne
    have hne' : i ≠ j := hne
    simp [hne'] at hi
  | inv_of j ih =>
    refine ih.subset fun i hi => ?_
    simp only [Function.mem_support, GroupDerivation.map_inv, ne_eq] at hi ⊢
    intro h0
    apply hi
    simp [h0]
  | mul x y ihx ihy =>
    refine (ihx.union ihy).subset fun i hi => ?_
    simp only [Function.mem_support, GroupDerivation.map_mul, ne_eq] at hi
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
    apply hi
    simp [hnot.1, hnot.2]

/-- For any `u : R[F_α]`, only finitely many Fox derivatives `∂_i u` are nonzero. -/
theorem foxDeriv_finite_support (u : MonoidAlgebra R (FreeGroup α)) :
    (Function.support fun i : α => foxDeriv R i u).Finite := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    simpa [foxDeriv_of_elem] using foxDerivGroup_finite_support R g
  | add u₁ u₂ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset fun i hi => ?_
    simp only [Function.mem_support, map_add, ne_eq] at hi
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
    apply hi
    simp [hnot.1, hnot.2]
  | smul r u ih =>
    refine ih.subset fun i hi => ?_
    simp only [Function.mem_support, map_smul, ne_eq] at hi ⊢
    intro h0
    apply hi
    simp [h0]

/-- The bundled Fox gradient `u ↦ (i ↦ ∂_i u)` as an `R`-linear map `R[F_α] →ₗ[R] (α →₀ R[F_α])`. -/
def foxDerivFinsupp :
    MonoidAlgebra R (FreeGroup α) →ₗ[R] (α →₀ MonoidAlgebra R (FreeGroup α)) where
  toFun u := Finsupp.ofSupportFinite (fun i => foxDeriv R i u) (foxDeriv_finite_support R u)
  map_add' u v := Finsupp.ext fun i => map_add (foxDeriv R i) u v
  map_smul' r u := Finsupp.ext fun i => map_smul (foxDeriv R i) r u

@[simp]
theorem foxDerivFinsupp_apply (u : MonoidAlgebra R (FreeGroup α)) (i : α) :
    foxDerivFinsupp R u i = foxDeriv R i u := rfl

/-- **Fundamental Formula of Fox Free Differential Calculus** (arbitrary generator set `α`):
for every `u ∈ R[F_α]`,
`u - algebraMap R _ (aug u) = ∑ i, ∂_i(u) * (x_i - 1)`. -/
theorem fox_fundamental_formula (u : MonoidAlgebra R (FreeGroup α)) :
    u - algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) u) =
      (foxDerivFinsupp R u).sum fun i c =>
        c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  have hgrp : ∀ g : FreeGroup α,
      MonoidAlgebra.of R (FreeGroup α) g - 1 =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
          c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
    let D₁ : GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
      principalDerivation (1 : MonoidAlgebra R (FreeGroup α))
    let D₂ : GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
      { toFun := fun g =>
          (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
            c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)
        map_mul' := fun g h => by
          have hfg :
              foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (g * h)) =
                foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g) +
                  MonoidAlgebra.of R (FreeGroup α) g •
                    foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) h) := by
            refine Finsupp.ext fun i => ?_
            simp only [foxDerivFinsupp_apply, map_mul, foxDeriv_mul_smul, aug_of, one_smul,
              Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hfg]
          rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
          congr 1
          rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
          simp only [smul_eq_mul, mul_assoc]
          rw [← Finsupp.mul_sum] }
    have hD : D₁ = D₂ := by
      apply (groupDerivationEquiv R α (MonoidAlgebra R (FreeGroup α))).injective
      funext j
      simp only [groupDerivationEquiv_apply]
      have hsingle :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)) =
            Finsupp.single j 1 := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      change (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j) - 1) • (1 : _) =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j))).sum
          fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)
      rw [hsingle, Finsupp.sum_single_index (zero_mul _), one_mul, smul_eq_mul, mul_one]
    intro g
    have hg := DFunLike.congr_fun hD g
    change (MonoidAlgebra.of R (FreeGroup α) g - 1) • (1 : _) =
      (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
        c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) at hg
    simpa using hg
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    simpa [aug_of, map_one] using hgrp g
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), ← ih₁, ← ih₂]
    abel
  | smul r u ih =>
    rw [map_smul (aug R (FreeGroup α)), smul_eq_mul, map_mul, ← Algebra.smul_def,
      map_smul (foxDerivFinsupp R), Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_mul_assoc]
    rw [← Finsupp.smul_sum, ← ih, smul_sub]

/-- **Fundamental Formula of Fox Calculus** for a finite generator set `[Fintype α]`. -/
theorem fox_fundamental_formula_fintype [Fintype α] (u : MonoidAlgebra R (FreeGroup α)) :
    u - algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) u) =
      ∑ i : α, foxDeriv R i u * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  rw [fox_fundamental_formula, Finsupp.sum_fintype]
  · rfl
  · intro _
    exact zero_mul _

/-- **Fox Chain Rule**: for any group homomorphism `φ : FreeGroup α →* FreeGroup β`,
`∂_j(φ(u)) = ∑_i φ(∂_i(u)) * ∂_j(φ(x_i))`. -/
theorem foxDeriv_comp_chainRule {β : Type*} [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) (j : β) (u : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R j (MonoidAlgebra.mapDomainAlgHom R R φ u) =
      (foxDerivFinsupp R u).sum fun i c =>
        MonoidAlgebra.mapDomainAlgHom R R φ c *
          foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
  set φA : MonoidAlgebra R (FreeGroup α) →ₐ[R] MonoidAlgebra R (FreeGroup β) :=
    MonoidAlgebra.mapDomainAlgHom R R φ
  have hφ_of : ∀ g : FreeGroup α,
      φA (MonoidAlgebra.of R (FreeGroup α) g) = MonoidAlgebra.of R (FreeGroup β) (φ g) := by
    intro g
    simp [φA, MonoidAlgebra.of_apply]
  have hgrp : ∀ g : FreeGroup α,
      foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ g)) =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
          φA c * foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
    intro g
    induction g using FreeGroup.induction_on with
    | one =>
      have h0 : foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (1 : FreeGroup α)) = 0 := by
        refine Finsupp.ext fun i => ?_
        simp
      rw [map_one, map_one, foxDeriv_one, h0, Finsupp.sum_zero_index]
    | of k =>
      have hsingle :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)) =
            Finsupp.single k 1 := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      rw [hsingle, Finsupp.sum_single_index (by simp), map_one, one_mul]
    | inv_of k ih =>
      have hinv :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)⁻¹) =
            Finsupp.single k (-(MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)⁻¹)) := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      rw [hinv, Finsupp.sum_single_index (by simp), map_neg, hφ_of, map_inv, neg_mul,
        foxDeriv_inv]
    | mul x y ihx ihy =>
      have hfg :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (x * y)) =
            foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) x) +
              MonoidAlgebra.of R (FreeGroup α) x •
                foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) y) := by
        refine Finsupp.ext fun i => ?_
        simp only [foxDerivFinsupp_apply, map_mul, foxDeriv_mul_smul, aug_of, one_smul,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfg,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
        Finsupp.sum_smul_index' (fun _ => by simp)]
      simp only [smul_eq_mul, map_mul, hφ_of, mul_assoc]
      rw [← Finsupp.mul_sum, ← ihx, ← ihy, foxDeriv_mul_smul, aug_of, one_smul]
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [hφ_of, hgrp g]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
      ih₁, ih₂]
  | smul r u ih =>
    rw [map_smul, map_smul, map_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [map_smul, smul_mul_assoc]
    rw [← Finsupp.smul_sum, ih]

/-- **Fox Chain Rule** for a finite generator set `[Fintype α]`. -/
theorem foxDeriv_comp_chainRule_fintype [Fintype α] {β : Type*} [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) (j : β) (u : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R j (MonoidAlgebra.mapDomainAlgHom R R φ u) =
      ∑ i : α, MonoidAlgebra.mapDomainAlgHom R R φ (foxDeriv R i u) *
        foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
  rw [foxDeriv_comp_chainRule, Finsupp.sum_fintype]
  · rfl
  · intro _
    simp

end FoxDeriv

end FoxAndLyndon

end ExoticS4.FoxMagnusCalculus
