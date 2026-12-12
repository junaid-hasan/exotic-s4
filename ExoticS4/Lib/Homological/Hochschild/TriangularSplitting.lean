/-
Loday Theorem 1.2.15: Hochschild homology of upper-triangular matrix algebras
`[[A, M], [0, B]]` splits canonically and naturally as `HH_*(A) ⊕ HH_*(B)`
(Loday, Cyclic Homology, Thm. 1.2.15; supporting the Hochschild context of Paper X §7.1,
l.3921–4040).
-/
module

public import ExoticS4.Lib.Homological.Hochschild.TriangularHomotopy

/-!
# Hochschild Homology of Upper-Triangular Matrix Algebras (Loday Thm. 1.2.15)

Completes Loday's Theorem 1.2.15 on top of `TriangularHomotopy`:

* `hhTriMatDiagEquiv`, `hhTriMatEquiv`, `hhProdEquiv`: canonical natural splittings
  `HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`.
* `UpperTriMat`, `hhIteratedTriangularEquiv`: iterated splitting
  `HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)` for `r × r` upper-triangular matrices.
* `hhUpperTriangularBaseZero`, `hhUpperTriangularBasePos`: for `A = k`,
  `HH k (UpperTriMat k r k) 0 ≃ₗ[k] (Fin r → k)` and
  `Subsingleton (HH k (UpperTriMat k r k) (n + 1))`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 5: Main Splitting Theorems (`hhTriMatEquiv`, `hhProdEquiv`, Naturality) -/

section MainSplitting

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- Diagonal splitting `HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n` via `diagProj` / `diagIncl`. -/
def hhTriMatDiagEquiv (n : ℕ) :
    HH k (TriMat A B M) n ≃ₗ[k] HH k (A × B) n :=
  LinearEquiv.ofLinearMap
    (hhHomologyMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n)
    (hhHomologyMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n)
    (by
      rw [← hhHomologyMap_comp, TriMat.diagProj_comp_diagIncl, hhHomologyMap_id])
    (by
      have h := hhHomologyOfChainMap_eq_of_homotopy
        (HHChainMap.id k (TriMat A B M))
        ((hhChainMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M))).comp
          (hhChainMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M))))
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M))
        (triangularHomotopy_contract_zero (k := k) (A := A) (B := B) (M := M))
        (triangularHomotopy_contract (k := k) (A := A) (B := B) (M := M))
        n
      rw [hhHomologyOfChainMap_id, hhHomologyOfChainMap_comp] at h
      exact h.symm)

@[simp] theorem hhTriMatDiagEquiv_apply (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatDiagEquiv (k := k) (A := A) (B := B) (M := M) n x =
      hhHomologyMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n x := rfl

@[simp] theorem hhTriMatDiagEquiv_symm_apply (n : ℕ) (x : HH k (A × B) n) :
    (hhTriMatDiagEquiv (k := k) (A := A) (B := B) (M := M) n).symm x =
      hhHomologyMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n x := rfl

/-- Loday Theorem 1.2.15: canonical splitting
`HH k (TriMat A B M) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hhTriMatEquiv (n : ℕ) :
    HH k (TriMat A B M) n ≃ₗ[k] HH k A n × HH k B n :=
  LinearEquiv.ofLinearMap
    ((hhHomologyMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n).prod
      (hhHomologyMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n))
    ((hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (LinearMap.fst k (HH k A n) (HH k B n)) +
      (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (LinearMap.snd k (HH k A n) (HH k B n)))
    (by
      have hAA : (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) =
          (AlgHom.id k A).toNonUnitalAlgHom := by ext a; rfl
      have hAB : (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) = 0 := by ext b; rfl
      have hBA : (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) = 0 := by ext a; rfl
      have hBB : (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom.comp
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) =
          (AlgHom.id k B).toNonUnitalAlgHom := by ext b; rfl
      apply LinearMap.ext; rintro ⟨x, y⟩
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply, map_add]
      ext
      · change hhHomologyMapNonUnital
            (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n x) +
          hhHomologyMapNonUnital
            (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n y) = x
        have h1 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n) x
        have h2 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projA (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n) y
        simp only [LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hAA, hAB, hhHomologyMapNonUnital_zero, LinearMap.zero_apply, add_zero]
        exact LinearMap.congr_fun (hhHomologyMap_id (k := k) (R := A) n) x
      · change hhHomologyMapNonUnital
            (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n x) +
          hhHomologyMapNonUnital
            (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom n
            (hhHomologyMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n y) = y
        have h1 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n) x
        have h2 := LinearMap.congr_fun (hhHomologyMapNonUnital_comp
          (TriMat.projB (k := k) (A := A) (B := B) (M := M)).toNonUnitalAlgHom
          (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n) y
        simp only [LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hBA, hBB, hhHomologyMapNonUnital_zero, LinearMap.zero_apply, zero_add]
        exact LinearMap.congr_fun (hhHomologyMap_id (k := k) (R := B) n) y)
    (by
      have h := hhHomologyOfChainMap_eq_of_homotopy
        (HHChainMap.id k (TriMat A B M))
        (((hhChainMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M))).comp
            (hhChainMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)))).add
          ((hhChainMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M))).comp
            (hhChainMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)))))
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M))
        (fullTriangularHomotopy_contract_zero (k := k) (A := A) (B := B) (M := M))
        (fullTriangularHomotopy_contract (k := k) (A := A) (B := B) (M := M))
        n
      rw [hhHomologyOfChainMap_id, hhHomologyOfChainMap_add, hhHomologyOfChainMap_comp,
        hhHomologyOfChainMap_comp] at h
      apply LinearMap.ext; intro x
      have hx := LinearMap.congr_fun h.symm x
      simpa [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
        hhHomologyMap, hhHomologyMapNonUnital] using hx)

@[simp] theorem hhTriMatEquiv_apply (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatEquiv (k := k) (A := A) (B := B) (M := M) n x =
      (hhHomologyMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n x,
        hhHomologyMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n x) :=
  rfl

/-- Central-idempotent product splitting `HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hhProdEquiv (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] (n : ℕ) :
    HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n :=
  (hhHomologyEquiv (TriMat.prodEquivTriMatUnit k A B) n).trans (hhTriMatEquiv (k := k) n)

@[simp] theorem hhProdEquiv_apply (k : Type u) [CommRing k] (A : Type uA) (B : Type uB)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] (n : ℕ) (x : HH k (A × B) n) :
    hhProdEquiv k A B n x =
      (hhHomologyMap (AlgHom.fst k A B) n x, hhHomologyMap (AlgHom.snd k A B) n x) := by
  simp only [hhProdEquiv, LinearEquiv.trans_apply, hhHomologyEquiv_apply, hhTriMatEquiv_apply]
  have h1 : (TriMat.projA (k := k) (A := A) (B := B) (M := PUnit.{1})).comp
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom = AlgHom.fst k A B := by ext p; rfl
  have h2 : (TriMat.projB (k := k) (A := A) (B := B) (M := PUnit.{1})).comp
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom = AlgHom.snd k A B := by ext p; rfl
  ext
  · have := LinearMap.congr_fun (hhHomologyMap_comp
      (TriMat.projA (k := k) (A := A) (B := B) (M := PUnit.{1}))
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom n) x
    rw [h1] at this; exact this.symm
  · have := LinearMap.congr_fun (hhHomologyMap_comp
      (TriMat.projB (k := k) (A := A) (B := B) (M := PUnit.{1}))
      (TriMat.prodEquivTriMatUnit k A B).toAlgHom n) x
    rw [h2] at this; exact this.symm

section Naturality

variable {A' : Type*} {B' : Type*} {M' : Type*}
variable [Ring A'] [Ring B'] [AddCommGroup M']
variable [Module A' M'] [Module B'ᵐᵒᵖ M'] [SMulCommClass A' B'ᵐᵒᵖ M']
variable [Algebra k A'] [Algebra k B'] [Module k M']
variable [IsScalarTower k A' M'] [IsScalarTower k B'ᵐᵒᵖ M']

/-- Naturality of `hhTriMatEquiv` under any morphism triple `(fA, fB, fM)`. -/
theorem hhTriMatEquiv_natural (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (n : ℕ) (x : HH k (TriMat A B M) n) :
    hhTriMatEquiv (k := k) n (hhHomologyMap (TriMat.map fA fB fM hleft hright) n x) =
      (hhHomologyMap fA n (hhTriMatEquiv (k := k) n x).fst,
        hhHomologyMap fB n (hhTriMatEquiv (k := k) n x).snd) := by
  simp only [hhTriMatEquiv_apply]
  ext
  · have h1 := LinearMap.congr_fun
      (hhHomologyMap_comp (TriMat.projA (k := k)) (TriMat.map fA fB fM hleft hright) n) x
    have h2 := LinearMap.congr_fun (hhHomologyMap_comp fA (TriMat.projA (k := k)) n) x
    rw [TriMat.projA_comp_map] at h1
    simpa [LinearMap.comp_apply] using h1.symm.trans h2
  · have h1 := LinearMap.congr_fun
      (hhHomologyMap_comp (TriMat.projB (k := k)) (TriMat.map fA fB fM hleft hright) n) x
    have h2 := LinearMap.congr_fun (hhHomologyMap_comp fB (TriMat.projB (k := k)) n) x
    rw [TriMat.projB_comp_map] at h1
    simpa [LinearMap.comp_apply] using h1.symm.trans h2

/-- Naturality of `hhTriMatEquiv.symm` under any morphism triple `(fA, fB, fM)`. -/
theorem hhTriMatEquiv_symm_natural (fA : A →ₐ[k] A') (fB : B →ₐ[k] B') (fM : M →ₗ[k] M')
    (hleft : ∀ (a : A) (m : M), fM (a • m) = fA a • fM m)
    (hright : ∀ (b : B) (m : M),
      fM (MulOpposite.op b • m) = MulOpposite.op (fB b) • fM m)
    (n : ℕ) (p : HH k A n × HH k B n) :
    hhHomologyMap (TriMat.map fA fB fM hleft hright) n ((hhTriMatEquiv (k := k) n).symm p) =
      (hhTriMatEquiv (k := k) n).symm (hhHomologyMap fA n p.fst, hhHomologyMap fB n p.snd) := by
  apply (hhTriMatEquiv (k := k) n).injective
  rw [hhTriMatEquiv_natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Naturality

end MainSplitting

/-! ### Part 6: Iterated Upper-Triangular Matrices `UpperTriMat k r A` -/

section IteratedUpperTriangular

variable (k : Type u) [CommRing k]

/-- The `k`-subalgebra of `r × r` upper-triangular matrices over `A`. -/
def upperTriSubalgebra (r : ℕ) (A : Type v) [Ring A] [Algebra k A] :
    Subalgebra k (Matrix (Fin r) (Fin r) A) where
  carrier := {X | ∀ i j : Fin r, j < i → X i j = 0}
  mul_mem' {X Y} hX hY i j hji := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : l < i
    · rw [hX i l hli, zero_mul]
    · rw [hY l j (lt_of_lt_of_le hji (not_lt.mp hli)), mul_zero]
  one_mem' i j hji := by
    simp [ne_of_gt hji]
  add_mem' {X Y} hX hY i j hji := by
    simp [hX i j hji, hY i j hji]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c i j hji := by
    simp [Algebra.algebraMap_eq_smul_one, ne_of_gt hji]

/-- The `k`-algebra of `r × r` upper-triangular matrices over `A`. -/
abbrev UpperTriMat (r : ℕ) (A : Type v) [Ring A] [Algebra k A] : Type v :=
  upperTriSubalgebra k r A

/-- Projection onto the `i`-th diagonal entry `UpperTriMat k r A →ₐ[k] A`. -/
def UpperTriMat.diagEntryProj (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (i : Fin r) :
    UpperTriMat k r A →ₐ[k] A where
  toFun X := X.val i i
  map_one' := by simp
  map_mul' X Y := by
    change (X.val * Y.val) i i = X.val i i * Y.val i i
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [X.property i l hlt, zero_mul]
      · rw [Y.property l i hgt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change (algebraMap k (Matrix (Fin r) (Fin r) A) c) i i = algebraMap k A c
    simp [Algebra.algebraMap_eq_smul_one]

/-- Row vectors `Fin r → A` wrapped as an `(A, UpperTriMat k r A)`-bimodule. -/
@[ext]
structure UpperTriRow (r : ℕ) (A : Type v) where
  /-- Underlying `r`-tuple of entries in `A`. -/
  vec : Fin r → A

namespace UpperTriRow

section Instances

variable {r : ℕ} {A : Type v} [Ring A]

instance : Zero (UpperTriRow r A) := ⟨⟨0⟩⟩
instance : Add (UpperTriRow r A) := ⟨fun u v => ⟨u.vec + v.vec⟩⟩
instance : Neg (UpperTriRow r A) := ⟨fun u => ⟨-u.vec⟩⟩
instance : Sub (UpperTriRow r A) := ⟨fun u v => ⟨u.vec - v.vec⟩⟩

instance : AddCommGroup (UpperTriRow r A) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _

instance : SMul A (UpperTriRow r A) := ⟨fun a u => ⟨fun j => a * u.vec j⟩⟩

instance : Module A (UpperTriRow r A) where
  one_smul u := by ext j; exact one_mul _
  mul_smul a b u := by ext j; exact mul_assoc _ _ _
  smul_zero a := by ext j; exact mul_zero _
  smul_add a u v := by ext j; exact mul_add _ _ _
  add_smul a b u := by ext j; exact add_mul _ _ _
  zero_smul u := by ext j; exact zero_mul _

variable {k : Type u} [CommRing k] [Algebra k A]

instance : SMul k (UpperTriRow r A) := ⟨fun c u => ⟨fun j => c • u.vec j⟩⟩

instance : Module k (UpperTriRow r A) where
  one_smul u := by ext j; exact one_smul _ _
  mul_smul c d u := by ext j; exact mul_smul _ _ _
  smul_zero c := by ext j; exact smul_zero _
  smul_add c u v := by ext j; exact smul_add _ _ _
  add_smul c d u := by ext j; exact add_smul _ _ _
  zero_smul u := by ext j; exact zero_smul _ _

instance : IsScalarTower k A (UpperTriRow r A) where
  smul_assoc c a u := by
    ext j
    change (c • a) * u.vec j = c • (a * u.vec j)
    exact smul_mul_assoc c a (u.vec j)

instance : SMul (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) :=
  ⟨fun B u => ⟨fun j => ∑ l : Fin r, u.vec l * B.unop.val l j⟩⟩

instance : Module (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  one_smul u := by
    ext j
    change ∑ l : Fin r, u.vec l * (1 : Matrix (Fin r) (Fin r) A) l j = u.vec j
    simp [Matrix.one_apply]
  mul_smul B₁ B₂ u := by
    ext j
    change ∑ l : Fin r, u.vec l * (B₂.unop.val * B₁.unop.val) l j =
      ∑ p : Fin r, (∑ l : Fin r, u.vec l * B₂.unop.val l p) * B₁.unop.val p j
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  smul_zero B := by
    ext j
    change ∑ l : Fin r, (0 : A) * B.unop.val l j = 0
    simp
  smul_add B u v := by
    ext j
    change ∑ l : Fin r, (u.vec l + v.vec l) * B.unop.val l j =
      (∑ l : Fin r, u.vec l * B.unop.val l j) + (∑ l : Fin r, v.vec l * B.unop.val l j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  add_smul B₁ B₂ u := by
    ext j
    change ∑ l : Fin r, u.vec l * (B₁.unop.val l j + B₂.unop.val l j) =
      (∑ l : Fin r, u.vec l * B₁.unop.val l j) + (∑ l : Fin r, u.vec l * B₂.unop.val l j)
    simp_rw [mul_add, Finset.sum_add_distrib]
  zero_smul u := by
    ext j
    change ∑ l : Fin r, u.vec l * (0 : A) = 0
    simp

instance : SMulCommClass A (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  smul_comm a B u := by
    ext j
    change a * ∑ l : Fin r, u.vec l * B.unop.val l j =
      ∑ l : Fin r, (a * u.vec l) * B.unop.val l j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

instance : IsScalarTower k (UpperTriMat k r A)ᵐᵒᵖ (UpperTriRow r A) where
  smul_assoc c B u := by
    ext j
    change ∑ l : Fin r, u.vec l * (c • B.unop.val) l j =
      c • ∑ l : Fin r, u.vec l * B.unop.val l j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change u.vec l * (c • B.unop.val l j) = c • (u.vec l * B.unop.val l j)
    exact mul_smul_comm c (u.vec l) (B.unop.val l j)

end Instances

end UpperTriRow

/-- Block decomposition isomorphism
`UpperTriMat k (r + 1) A ≃ₐ[k] TriMat A (UpperTriMat k r A) (UpperTriRow r A)`. -/
def upperTriMatSuccEquiv (r : ℕ) (A : Type v) [Ring A] [Algebra k A] :
    UpperTriMat k (r + 1) A ≃ₐ[k] TriMat A (UpperTriMat k r A) (UpperTriRow r A) where
  toFun X :=
    ⟨X.val 0 0, ⟨fun j => X.val 0 j.succ⟩,
      ⟨fun i j => X.val i.succ j.succ,
        fun i j hji => X.property i.succ j.succ (Fin.succ_lt_succ_iff.mpr hji)⟩⟩
  invFun t :=
    ⟨fun i j =>
      Fin.cases (Fin.cases t.tl t.tr.vec j)
        (fun i' => Fin.cases 0 (fun j' => t.br.val i' j') j) i,
      by
        intro i j hji
        refine Fin.cases ?_ (fun i' => ?_) i hji
        · intro h; exact absurd h (Fin.not_lt_zero j)
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro h
            exact t.br.property i' j' (Fin.succ_lt_succ_iff.mp h)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases rfl (fun j' => rfl) j
    · refine Fin.cases ?_ (fun j' => rfl) j
      exact (X.property i'.succ 0 (Fin.succ_pos i')).symm
  right_inv t := by ext <;> rfl
  map_mul' X Y := by
    apply TriMat.ext
    · change (X.val * Y.val) 0 0 = X.val 0 0 * Y.val 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : ∑ l : Fin r, X.val 0 l.succ * Y.val l.succ 0 = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [Y.property l.succ 0 (Fin.succ_pos l), mul_zero]
      rw [h0, add_zero]
    · ext j
      change (X.val * Y.val) 0 j.succ =
        X.val 0 0 * Y.val 0 j.succ + ∑ l : Fin r, X.val 0 l.succ * Y.val l.succ j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
    · apply Subtype.ext; ext i j
      change (X.val * Y.val) i.succ j.succ = ∑ l : Fin r, X.val i.succ l.succ * Y.val l.succ j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, X.property i.succ 0 (Fin.succ_pos i), zero_mul,
        zero_add]
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

theorem subsingleton_hhChain_of_subsingleton {R : Type v} [Ring R] [Algebra k R]
    [Subsingleton R] (n : ℕ) : Subsingleton (HHChain k R n) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : HHChain k R n, z = 0 := fun z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      have hf : f = 0 := funext fun _ => Subsingleton.elim _ _
      rw [hf, MultilinearMap.map_coord_zero (tprod k) 0 rfl, smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hzero x, hzero y]

theorem subsingleton_hh_of_subsingleton {R : Type v} [Ring R] [Algebra k R]
    [Subsingleton R] (n : ℕ) : Subsingleton (HH k R n) := by
  have : Subsingleton (HHChain k R n) := subsingleton_hhChain_of_subsingleton k n
  infer_instance

/-- Iterated upper-triangular splitting:
`HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)` for all `r : ℕ`. -/
def hhIteratedTriangularEquiv :
    ∀ (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (n : ℕ),
      HH k (UpperTriMat k r A) n ≃ₗ[k] (Fin r → HH k A n)
  | 0, A, _, _, n =>
    haveI : Subsingleton (UpperTriMat k 0 A) :=
      ⟨fun X Y => Subtype.ext (Matrix.ext fun i _ => Fin.elim0 i)⟩
    haveI : Subsingleton (HH k (UpperTriMat k 0 A) n) := subsingleton_hh_of_subsingleton k n
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      map_smul' := fun _ _ => funext fun i => Fin.elim0 i
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | r + 1, A, _, _, n =>
    let e1 : HH k (UpperTriMat k (r + 1) A) n ≃ₗ[k]
        HH k (TriMat A (UpperTriMat k r A) (UpperTriRow r A)) n :=
      hhHomologyEquiv (upperTriMatSuccEquiv k r A) n
    let e2 : HH k (TriMat A (UpperTriMat k r A) (UpperTriRow r A)) n ≃ₗ[k]
        (HH k A n × HH k (UpperTriMat k r A) n) :=
      hhTriMatEquiv (k := k) n
    let e3 : (HH k A n × HH k (UpperTriMat k r A) n) ≃ₗ[k]
        (HH k A n × (Fin r → HH k A n)) :=
      LinearEquiv.prodCongr (LinearEquiv.refl k _) (hhIteratedTriangularEquiv r A n)
    let e4 : (HH k A n × (Fin r → HH k A n)) ≃ₗ[k] (Fin (r + 1) → HH k A n) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun f => (f 0, fun i => f i.succ)
        map_add' := fun p q => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun c p => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i }
    ((e1.trans e2).trans e3).trans e4

/-- The `i`-th component of `hhIteratedTriangularEquiv` is projection onto diagonal entry `i`. -/
theorem hhIteratedTriangularEquiv_apply :
    ∀ (r : ℕ) (A : Type v) [Ring A] [Algebra k A] (n : ℕ)
      (x : HH k (UpperTriMat k r A) n) (i : Fin r),
      hhIteratedTriangularEquiv k r A n x i =
        hhHomologyMap (UpperTriMat.diagEntryProj k r A i) n x
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | r + 1, A, _, _, n, x, i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · change hhHomologyMap (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) n
        (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x) =
        hhHomologyMap (UpperTriMat.diagEntryProj k (r + 1) A 0) n x
      have hcomp : (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)).comp (upperTriMatSuccEquiv k r A).toAlgHom =
          UpperTriMat.diagEntryProj k (r + 1) A 0 := by ext X; rfl
      have h := LinearMap.congr_fun
        (hhHomologyMap_comp (TriMat.projA (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) (upperTriMatSuccEquiv k r A).toAlgHom n) x
      rw [hcomp] at h
      exact h.symm
    · change hhIteratedTriangularEquiv k r A n
        (hhHomologyMap (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A)
          (M := UpperTriRow r A)) n
          (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x)) i' =
        hhHomologyMap (UpperTriMat.diagEntryProj k (r + 1) A i'.succ) n x
      rw [hhIteratedTriangularEquiv_apply r A n]
      have hcomp : ((UpperTriMat.diagEntryProj k r A i').comp
          (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A))).comp
          (upperTriMatSuccEquiv k r A).toAlgHom =
          UpperTriMat.diagEntryProj k (r + 1) A i'.succ := by
        ext X; rfl
      have h1 := LinearMap.congr_fun
        (hhHomologyMap_comp (UpperTriMat.diagEntryProj k r A i')
          (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A)) n)
        (hhHomologyMap (upperTriMatSuccEquiv k r A).toAlgHom n x)
      have h2 := LinearMap.congr_fun
        (hhHomologyMap_comp
          ((UpperTriMat.diagEntryProj k r A i').comp
            (TriMat.projB (k := k) (A := A) (B := UpperTriMat k r A) (M := UpperTriRow r A)))
          (upperTriMatSuccEquiv k r A).toAlgHom n) x
      rw [hcomp] at h2
      simpa [LinearMap.comp_apply] using h1.symm.trans h2.symm

end IteratedUpperTriangular

/-! ### Part 7: Base Ring Computation `hhUpperTriangularBase` -/

section BaseRingComputation

variable (k : Type u) [CommRing k]

/-- `HHChain k k n ≃ₗ[k] k` via multiplication of all `n + 1` factors. -/
def hhChainBaseEquiv (n : ℕ) : HHChain k k n ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin (n + 1)) k))
    { toFun := fun c => c • tprod k (fun _ : Fin (n + 1) => (1 : k))
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
    (by
      apply LinearMap.ext; intro c
      simp [LinearMap.comp_apply, MultilinearMap.mkPiAlgebra_apply])
    (by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.id_apply]
      have hsmul := (tprod k).map_smul_univ x (fun _ : Fin (n + 1) => (1 : k))
      simp only [RingHom.id_apply, smul_eq_mul, mul_one] at hsmul
      exact hsmul.symm)

@[simp] theorem hhChainBaseEquiv_tprod (n : ℕ) (x : Fin (n + 1) → k) :
    hhChainBaseEquiv k n (tprod k x) = ∏ i : Fin (n + 1), x i := by
  simp [hhChainBaseEquiv, MultilinearMap.mkPiAlgebra_apply]

theorem hhChainBaseEquiv_symm_apply (n : ℕ) (c : k) :
    (hhChainBaseEquiv k n).symm c = c • tprod k (fun _ : Fin (n + 1) => (1 : k)) := rfl

private theorem sum_smul_const {ι : Type*} {M : Type*} [AddCommGroup M] [Module k M]
    (s : Finset ι) (f : ι → k) (m : M) :
    ∑ i ∈ s, f i • m = (∑ i ∈ s, f i) • m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]

private theorem faceMap_base_eq (n : ℕ) (i : Fin (n + 2)) :
    faceMap k k n i =
      (hhChainBaseEquiv k n).symm.toLinearMap.comp (hhChainBaseEquiv k (n + 1)).toLinearMap := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
  apply (hhChainBaseEquiv k n).injective
  simp only [LinearMap.compMultilinearMap_apply, faceMap_tprod, hhChainBaseEquiv_tprod,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h1 : ∀ j : Fin (n + 2), faceMap k k n j (tprod k (fun _ : Fin (n + 2) => (1 : k))) =
      tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    intro j
    rw [faceMap_tprod]
    congr 1; funext r; simp only [faceTuple]; split_ifs <;> simp
  have hx : tprod k x = (∏ r : Fin (n + 2), x r) • tprod k (fun _ : Fin (n + 2) => (1 : k)) := by
    have hsmul := (tprod k).map_smul_univ x (fun _ : Fin (n + 2) => (1 : k))
    simp only [RingHom.id_apply, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hfm : faceMap k k n i (tprod k x) =
      (∏ r : Fin (n + 2), x r) • tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    rw [hx, map_smul, h1 i]
  have hprod : hhChainBaseEquiv k n (faceMap k k n i (tprod k x)) = ∏ r : Fin (n + 2), x r := by
    rw [hfm, map_smul, hhChainBaseEquiv_tprod]
    simp
  simpa [faceMap_tprod, hhChainBaseEquiv_tprod] using hprod

private theorem altSum_two_mul (m : ℕ) :
    ∑ i : Fin (2 * m), (-1 : k) ^ (i : ℕ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, zero_add]
    rw [pow_succ, pow_mul]
    norm_num

private theorem altSum_two_mul_add_one (m : ℕ) :
    ∑ i : Fin (2 * m + 1), (-1 : k) ^ (i : ℕ) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, altSum_two_mul, zero_add, pow_mul]
  norm_num

theorem hhBoundary_base_even (m : ℕ) : hhBoundary k k (2 * m) = 0 := by
  apply LinearMap.ext; intro x
  rw [hhBoundary_apply, LinearMap.zero_apply]
  simp_rw [faceMap_base_eq k (2 * m)]
  rw [sum_smul_const]
  have hsum : ∑ i : Fin (2 * m + 2), (-1 : k) ^ (i : ℕ) = 0 := by
    have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2]; exact altSum_two_mul k (m + 1)
  rw [hsum, zero_smul]

theorem hhBoundary_base_odd (m : ℕ) :
    hhBoundary k k (2 * m + 1) =
      (hhChainBaseEquiv k (2 * m + 1)).symm.toLinearMap.comp
        (hhChainBaseEquiv k (2 * m + 2)).toLinearMap := by
  apply LinearMap.ext; intro x
  rw [hhBoundary_apply]
  simp_rw [faceMap_base_eq k (2 * m + 1)]
  rw [sum_smul_const]
  have hsum : ∑ i : Fin (2 * m + 3), (-1 : k) ^ (i : ℕ) = 1 := by
    have h2 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
    rw [h2]; exact altSum_two_mul_add_one k (m + 1)
  rw [hsum, one_smul]

/-- Degree-`0` Hochschild homology of the base ring `k` is `k`. -/
def hhBaseZeroEquiv : HH k k 0 ≃ₗ[k] k :=
  have hb0 : hhBoundariesInCycles k k 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨x, hx⟩
    have h0 := LinearMap.congr_fun (hhBoundary_base_even k 0) x
    simp only [Nat.mul_zero, LinearMap.zero_apply] at h0
    rw [h0] at hx
    exact Subtype.ext hx.symm
  ((Submodule.quotEquivOfEq _ _ hb0).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
    ((Submodule.topEquiv (R := k) (M := HHChain k k 0)).trans (hhChainBaseEquiv k 0))

/-- All positive-degree Hochschild homology groups of the base ring `k` vanish. -/
theorem hhBasePos_subsingleton (n : ℕ) : Subsingleton (HH k k (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have htop : hhBoundariesInCycles k k (2 * m + 1) = ⊤ := by
      rw [eq_top_iff]
      rintro z _
      change z.val ∈ hhBoundaries k k (2 * m + 1)
      refine ⟨(hhChainBaseEquiv k (2 * m + 2)).symm (hhChainBaseEquiv k (2 * m + 1) z.val), ?_⟩
      rw [hhBoundary_base_odd]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply]
    have : Subsingleton (hhCycles k k (2 * m + 1) ⧸ (⊤ : Submodule k _)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact (Submodule.quotEquivOfEq _ _ htop).toEquiv.subsingleton
  · subst hm
    have hbot : hhCycles k k (2 * m + 2) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      change hhBoundary k k (2 * m + 1) z = 0 at hz
      rw [hhBoundary_base_odd] at hz
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
      have hz' : hhChainBaseEquiv k (2 * m + 2) z = 0 := by
        simpa using congrArg (hhChainBaseEquiv k (2 * m + 1)) hz
      exact (hhChainBaseEquiv k (2 * m + 2)).injective (by simpa using hz')
    have : Subsingleton (hhCycles k k (2 * m + 2)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.val = 0 := (Submodule.mem_bot k).mp (hbot ▸ a.property)
      have hb : b.val = 0 := (Submodule.mem_bot k).mp (hbot ▸ b.property)
      rw [ha, hb]
    infer_instance

/-- Degree-`0` Hochschild homology of `r × r` upper-triangular matrices over `k` is `Fin r → k`. -/
def hhUpperTriangularBaseZero (r : ℕ) : HH k (UpperTriMat k r k) 0 ≃ₗ[k] (Fin r → k) :=
  (hhIteratedTriangularEquiv k r k 0).trans
    (LinearEquiv.piCongrRight (fun _ : Fin r => hhBaseZeroEquiv k))

/-- Every positive-degree Hochschild homology of `r × r` upper-triangular matrices over `k`
vanishes. -/
theorem hhUpperTriangularBasePos (r n : ℕ) :
    Subsingleton (HH k (UpperTriMat k r k) (n + 1)) := by
  have : Subsingleton (HH k k (n + 1)) := hhBasePos_subsingleton k n
  have : Subsingleton (Fin r → HH k k (n + 1)) := inferInstance
  exact (hhIteratedTriangularEquiv k r k (n + 1)).toEquiv.subsingleton

end BaseRingComputation

end ExoticS4.Hochschild.TriangularSplitting
