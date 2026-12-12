/-
Upper-triangular `2 × 2` matrix algebras `TriMat A B M = [[A, M], [0, B]]` over a commutative
ring `k`, with corner idempotents, square-zero off-diagonal ideal, and functoriality
(Loday, Cyclic Homology, Thm. 1.2.15).
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Ring

/-!
# Upper-Triangular Matrix Algebras `TriMat A B M`

Defines `TriMat A B M = [[A, M], [0, B]]` with `Ring` and `Algebra k` instances, orthogonal
corner idempotents `eA` and `eB`, the square-zero ideal `offDiagIdeal`, diagonal inclusion and
projection `diagIncl`/`diagProj`, and functoriality `TriMat.map`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 1: Upper-Triangular Matrix Algebra `TriMat A B M` -/

/-- Elements of the upper-triangular `2 × 2` matrix algebra `[[A, M], [0, B]]`. -/
@[ext]
structure TriMat (A : Type uA) (B : Type uB) (M : Type uM) where
  /-- Top-left diagonal entry in `A`. -/
  tl : A
  /-- Top-right off-diagonal entry in `M`. -/
  tr : M
  /-- Bottom-right diagonal entry in `B`. -/
  br : B

namespace TriMat

section AddStructure

variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]

instance : Zero (TriMat A B M) := ⟨⟨0, 0, 0⟩⟩
instance : One (TriMat A B M) := ⟨⟨1, 0, 1⟩⟩
instance : Add (TriMat A B M) := ⟨fun x y => ⟨x.tl + y.tl, x.tr + y.tr, x.br + y.br⟩⟩
instance : Neg (TriMat A B M) := ⟨fun x => ⟨-x.tl, -x.tr, -x.br⟩⟩
instance : Sub (TriMat A B M) := ⟨fun x y => ⟨x.tl - y.tl, x.tr - y.tr, x.br - y.br⟩⟩

@[simp] theorem zero_tl : (0 : TriMat A B M).tl = 0 := rfl
@[simp] theorem zero_tr : (0 : TriMat A B M).tr = 0 := rfl
@[simp] theorem zero_br : (0 : TriMat A B M).br = 0 := rfl
@[simp] theorem one_tl : (1 : TriMat A B M).tl = 1 := rfl
@[simp] theorem one_tr : (1 : TriMat A B M).tr = 0 := rfl
@[simp] theorem one_br : (1 : TriMat A B M).br = 1 := rfl
@[simp] theorem add_tl (x y : TriMat A B M) : (x + y).tl = x.tl + y.tl := rfl
@[simp] theorem add_tr (x y : TriMat A B M) : (x + y).tr = x.tr + y.tr := rfl
@[simp] theorem add_br (x y : TriMat A B M) : (x + y).br = x.br + y.br := rfl
@[simp] theorem neg_tl (x : TriMat A B M) : (-x).tl = -x.tl := rfl
@[simp] theorem neg_tr (x : TriMat A B M) : (-x).tr = -x.tr := rfl
@[simp] theorem neg_br (x : TriMat A B M) : (-x).br = -x.br := rfl
@[simp] theorem sub_tl (x y : TriMat A B M) : (x - y).tl = x.tl - y.tl := rfl
@[simp] theorem sub_tr (x y : TriMat A B M) : (x - y).tr = x.tr - y.tr := rfl
@[simp] theorem sub_br (x y : TriMat A B M) : (x - y).br = x.br - y.br := rfl

instance : AddCommGroup (TriMat A B M) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- Top-left corner idempotent `eA = ⟨1, 0, 0⟩`. -/
def eA : TriMat A B M := ⟨1, 0, 0⟩

/-- Bottom-right corner idempotent `eB = ⟨0, 0, 1⟩`. -/
def eB : TriMat A B M := ⟨0, 0, 1⟩

@[simp] theorem eA_tl : (eA : TriMat A B M).tl = 1 := rfl
@[simp] theorem eA_tr : (eA : TriMat A B M).tr = 0 := rfl
@[simp] theorem eA_br : (eA : TriMat A B M).br = 0 := rfl
@[simp] theorem eB_tl : (eB : TriMat A B M).tl = 0 := rfl
@[simp] theorem eB_tr : (eB : TriMat A B M).tr = 0 := rfl
@[simp] theorem eB_br : (eB : TriMat A B M).br = 1 := rfl

end AddStructure

section RingStructure

variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M]

instance : Mul (TriMat A B M) :=
  ⟨fun x y => ⟨x.tl * y.tl, x.tl • y.tr + MulOpposite.op y.br • x.tr, x.br * y.br⟩⟩

@[simp] theorem mul_tl (x y : TriMat A B M) : (x * y).tl = x.tl * y.tl := rfl
@[simp] theorem mul_tr (x y : TriMat A B M) :
    (x * y).tr = x.tl • y.tr + MulOpposite.op y.br • x.tr := rfl
@[simp] theorem mul_br (x y : TriMat A B M) : (x * y).br = x.br * y.br := rfl

variable [SMulCommClass A Bᵐᵒᵖ M]

instance : Ring (TriMat A B M) where
  left_distrib x y z := by
    ext
    · exact left_distrib _ _ _
    · simp only [mul_tr, add_tr, add_br, MulOpposite.op_add, smul_add, add_smul]
      abel
    · exact left_distrib _ _ _
  right_distrib x y z := by
    ext
    · exact right_distrib _ _ _
    · simp only [mul_tr, add_tl, add_tr, add_smul, smul_add]
      abel
    · exact right_distrib _ _ _
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_tl, mul_tr, mul_br, MulOpposite.op_mul, smul_add, mul_smul]
      rw [smul_comm x.tl (MulOpposite.op z.br) y.tr, add_assoc]
    · exact mul_assoc _ _ _
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eA : (eA : TriMat A B M) * eA = eA := by ext <;> simp [eA]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eB : (eB : TriMat A B M) * eB = eB := by ext <;> simp [eB]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eB : (eA : TriMat A B M) * eB = 0 := by ext <;> simp [eA, eB]
omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eA : (eB : TriMat A B M) * eA = 0 := by ext <;> simp [eA, eB]
omit [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_add_eB : (eA : TriMat A B M) + eB = 1 := by ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eA_proj (x : TriMat A B M) : eA * x * eA = ⟨x.tl, 0, 0⟩ := by
  ext <;> simp [eA]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eA_mul_eB_proj (x : TriMat A B M) : eA * x * eB = ⟨0, x.tr, 0⟩ := by
  ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_eB_proj (x : TriMat A B M) : eB * x * eB = ⟨0, 0, x.br⟩ := by
  ext <;> simp [eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
@[simp] theorem eB_mul_mul_eA (x : TriMat A B M) : eB * x * eA = 0 := by
  ext <;> simp [eA, eB]

omit [SMulCommClass A Bᵐᵒᵖ M] in
theorem decomp (x : TriMat A B M) : x = eA * x * eA + eA * x * eB + eB * x * eB := by
  ext <;> simp [eA, eB]

end RingStructure

section AlgebraStructure

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Algebra k A] [Algebra k B] [Module k M]

instance : SMul k (TriMat A B M) :=
  ⟨fun c x => ⟨c • x.tl, c • x.tr, c • x.br⟩⟩

@[simp] theorem smul_tl (c : k) (x : TriMat A B M) : (c • x).tl = c • x.tl := rfl
@[simp] theorem smul_tr (c : k) (x : TriMat A B M) : (c • x).tr = c • x.tr := rfl
@[simp] theorem smul_br (c : k) (x : TriMat A B M) : (c • x).br = c • x.br := rfl

variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

instance : Algebra k (TriMat A B M) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k A c, 0, algebraMap k B c⟩
      map_one' := by ext <;> simp
      map_mul' := fun c d => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun c d => by ext <;> simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.tl
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_tr, smul_zero,
        add_zero, zero_add]
      rw [algebraMap_smul A c x.tr]
      change c • x.tr = (algebraMap k Bᵐᵒᵖ c) • x.tr
      rw [algebraMap_smul Bᵐᵒᵖ c x.tr]
    · exact Algebra.commutes c x.br
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.tl
    · simp only [smul_tr, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_tr, smul_zero,
        add_zero]
      exact (algebraMap_smul A c x.tr).symm
    · exact Algebra.smul_def c x.br

@[simp] theorem algebraMap_tl (c : k) :
    (algebraMap k (TriMat A B M) c).tl = algebraMap k A c := rfl
@[simp] theorem algebraMap_tr (c : k) :
    (algebraMap k (TriMat A B M) c).tr = 0 := rfl
@[simp] theorem algebraMap_br (c : k) :
    (algebraMap k (TriMat A B M) c).br = algebraMap k B c := rfl

/-- Diagonal algebra inclusion `A × B →ₐ[k] TriMat A B M`, `(a, b) ↦ ⟨a, 0, b⟩`. -/
def diagIncl : A × B →ₐ[k] TriMat A B M where
  toFun p := ⟨p.fst, 0, p.snd⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  commutes' _ := rfl

/-- Diagonal algebra projection `TriMat A B M →ₐ[k] A × B`, `⟨a, m, b⟩ ↦ (a, b)`. -/
def diagProj : TriMat A B M →ₐ[k] A × B where
  toFun x := (x.tl, x.br)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem diagIncl_apply (p : A × B) :
    (diagIncl (k := k) (M := M) p) = ⟨p.fst, 0, p.snd⟩ := rfl

@[simp] theorem diagProj_apply (x : TriMat A B M) :
    (diagProj (k := k) x) = (x.tl, x.br) := rfl

theorem diagProj_comp_diagIncl :
    (diagProj (k := k) (A := A) (B := B) (M := M)).comp diagIncl = AlgHom.id k (A × B) := by
  ext p <;> rfl

/-- Top-left algebra projection `TriMat A B M →ₐ[k] A`. -/
def projA : TriMat A B M →ₐ[k] A := (AlgHom.fst k A B).comp diagProj

/-- Bottom-right algebra projection `TriMat A B M →ₐ[k] B`. -/
def projB : TriMat A B M →ₐ[k] B := (AlgHom.snd k A B).comp diagProj

@[simp] theorem projA_apply (x : TriMat A B M) : projA (k := k) x = x.tl := rfl
@[simp] theorem projB_apply (x : TriMat A B M) : projB (k := k) x = x.br := rfl

/-- Non-unital top-left corner inclusion `A →ₙₐ[k] TriMat A B M`, `a ↦ ⟨a, 0, 0⟩`. -/
def inclA : A →ₙₐ[k] TriMat A B M where
  toFun a := ⟨a, 0, 0⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Non-unital bottom-right corner inclusion `B →ₙₐ[k] TriMat A B M`, `b ↦ ⟨0, 0, b⟩`. -/
def inclB : B →ₙₐ[k] TriMat A B M where
  toFun b := ⟨0, 0, b⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem inclA_apply (a : A) : (inclA (k := k) (B := B) (M := M) a) = ⟨a, 0, 0⟩ := rfl
@[simp] theorem inclB_apply (b : B) : (inclB (k := k) (A := A) (M := M) b) = ⟨0, 0, b⟩ := rfl

/-- The square-zero off-diagonal ideal `[[0, M], [0, 0]]` inside `TriMat A B M`. -/
def offDiagIdeal : Submodule k (TriMat A B M) where
  carrier := {x | x.tl = 0 ∧ x.br = 0}
  add_mem' hx hy := ⟨by simp [hx.left, hy.left], by simp [hx.right, hy.right]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := ⟨by simp [hx.left], by simp [hx.right]⟩

theorem mem_offDiagIdeal {x : TriMat A B M} :
    x ∈ offDiagIdeal (k := k) ↔ x.tl = 0 ∧ x.br = 0 := Iff.rfl

theorem offDiagIdeal_mul_left {x : TriMat A B M} (y : TriMat A B M)
    (hx : x ∈ offDiagIdeal (k := k)) : y * x ∈ offDiagIdeal (k := k) :=
  ⟨by simp [hx.left], by simp [hx.right]⟩

theorem offDiagIdeal_mul_right {x : TriMat A B M} (y : TriMat A B M)
    (hx : x ∈ offDiagIdeal (k := k)) : x * y ∈ offDiagIdeal (k := k) :=
  ⟨by simp [hx.left], by simp [hx.right]⟩

theorem eA_mul_mem_offDiagIdeal_mul_eB {x : TriMat A B M}
    (hx : x ∈ offDiagIdeal (k := k)) : eA * x * eB = x := by
  ext <;> simp [eA, eB, hx.left, hx.right]

theorem offDiagIdeal_mul_eq_zero {x y : TriMat A B M}
    (hx : x ∈ offDiagIdeal (k := k)) (hy : y ∈ offDiagIdeal (k := k)) : x * y = 0 := by
  ext <;> simp [hx.left, hx.right, hy.left, hy.right]

end AlgebraStructure

section Functoriality

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

variable {A' : Type*} {B' : Type*} {M' : Type*}
variable [Ring A'] [Ring B'] [AddCommGroup M']
variable [Module A' M'] [Module B'ᵐᵒᵖ M'] [SMulCommClass A' B'ᵐᵒᵖ M']
variable [Algebra k A'] [Algebra k B'] [Module k M']
variable [IsScalarTower k A' M'] [IsScalarTower k B'ᵐᵒᵖ M']

/-- Functoriality of `TriMat` for a morphism triple `(fA, fB, fM)`. -/
def map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    TriMat A B M →ₐ[k] TriMat A' B' M' where
  toFun x := ⟨fA x.tl, fM x.tr, fB x.br⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [mul_tr, map_add, hleft, hright]
    · simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by ext <;> simp

@[simp] theorem map_apply (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (x : TriMat A B M) :
    map fA fB fM hleft hright x = ⟨fA x.tl, fM x.tr, fB x.br⟩ := rfl

theorem projA_comp_map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    (projA (k := k)).comp (map fA fB fM hleft hright) = fA.comp projA := by
  ext x; rfl

theorem projB_comp_map (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ a m, fM (a • m) = fA a • fM m)
    (hright : ∀ b m, fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m) :
    (projB (k := k)).comp (map fA fB fM hleft hright) = fB.comp projB := by
  ext x; rfl

end Functoriality

/-- `A × B ≃ₐ[k] TriMat A B PUnit.{1}` (trivial off-diagonal bimodule). -/
def prodEquivTriMatUnit (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    (A × B) ≃ₐ[k] TriMat A B PUnit.{1} where
  toFun p := ⟨p.fst, PUnit.unit, p.snd⟩
  invFun x := (x.tl, x.br)
  left_inv _ := rfl
  right_inv x := by cases x.tr; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TriMat

end ExoticS4.Hochschild.TriangularSplitting
