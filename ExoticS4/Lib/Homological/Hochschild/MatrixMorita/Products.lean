module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.ChainHomotopy

/-!
# Products and the ground-ring Hochschild homology

Given an associative algebra over a commutative ring, these constructions concern
ordinary Hochschild homology. They supply algebraic results relevant to the
Hochschild chains in X 1754–1768; no comparison with the geometric complexes is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

section Complex

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-! ### Central-Idempotent Splitting and Finite Product Additivity -/

section CentralIdempotents

variable {k} {A}
variable {J : Type*} [Fintype J]

/-- Diagonal projection `a₀ ⊗ ⋯ ⊗ a_n ↦ ∑ j, (e j * a₀) ⊗ ⋯ ⊗ (e j * a_n)` attached to a
finite family `e : J → A` of central idempotents. -/
def centralIdemProj (e : J → A) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k A n :=
  ∑ j : J, liftMkMultilinear (fun (v : Fin (n + 1) → A) r => e j * v r) fun m p => by
    refine ⟨p, LinearMap.mulLeft k (e j), fun z => ?_⟩
    funext r
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [Function.update_of_ne hrp]

@[simp]
theorem centralIdemProj_tprod (e : J → A) {n : ℕ} (v : Fin (n + 1) → A) :
    centralIdemProj e n (PiTensorProduct.tprod k v) =
      ∑ j : J, PiTensorProduct.tprod k (fun r => e j * v r) := by
  simp [centralIdemProj, LinearMap.sum_apply]

/-- Tuple action for the `s`-th central-idempotent homotopy term. -/
def centralIdemHomFun (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A) :
    Fin (n + 2) → A :=
  fun r =>
    if hr : r.val ≤ s.val then e * v ⟨r.val, by omega⟩
    else if r.val = s.val + 1 then e
    else v ⟨r.val - 1, by omega⟩

theorem centralIdemHomFun_le (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : r.val ≤ s.val) :
    centralIdemHomFun e s v r = e * v ⟨r.val, by omega⟩ := by
  simp [centralIdemHomFun, hr]

theorem centralIdemHomFun_eq (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : r.val = s.val + 1) :
    centralIdemHomFun e s v r = e := by
  have h1 : ¬ r.val ≤ s.val := by omega
  simp [centralIdemHomFun, hr]

theorem centralIdemHomFun_gt (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : s.val + 1 < r.val) :
    centralIdemHomFun e s v r = v ⟨r.val - 1, by omega⟩ := by
  have h1 : ¬ r.val ≤ s.val := by omega
  have h2 : r.val ≠ s.val + 1 := by omega
  simp [centralIdemHomFun, h1, h2]

/-- The `s`-th presimplicial homotopy operator for central-idempotent splitting. -/
def centralIdemHomTerm (e : J → A) (n : ℕ) (s : Fin (n + 1)) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  ∑ j : J, liftMkMultilinear (centralIdemHomFun (e j) s) fun m p => by
    by_cases hp : p.val ≤ s.val
    · refine ⟨⟨p.val, by omega⟩, LinearMap.mulLeft k (e j), fun z => ?_⟩
      funext r
      by_cases hr1 : r.val ≤ s.val
      · rw [centralIdemHomFun_le _ _ _ hr1]
        by_cases hrp : r = ⟨p.val, by omega⟩
        · have hpeq : (⟨r.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
            have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
          rw [hpeq, hrp]; simp
        · have hpne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => hrp (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this ⊢; exact this))
          rw [Function.update_of_ne hrp, centralIdemHomFun_le _ _ _ hr1,
            Function.update_of_ne hpne]
      · by_cases hr2 : r.val = s.val + 1
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_eq _ _ _ hr2, Function.update_of_ne hrp,
            centralIdemHomFun_eq _ _ _ hr2]
        · have hr3 : s.val + 1 < r.val := by omega
          have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_gt _ _ _ hr3, Function.update_of_ne hrp,
            centralIdemHomFun_gt _ _ _ hr3, Function.update_of_ne hpne]
    · refine ⟨⟨p.val + 1, by omega⟩, LinearMap.id, fun z => ?_⟩
      funext r
      by_cases hr1 : r.val ≤ s.val
      · have hrp : r ≠ ⟨p.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hpne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [centralIdemHomFun_le _ _ _ hr1, Function.update_of_ne hrp,
          centralIdemHomFun_le _ _ _ hr1, Function.update_of_ne hpne]
      · by_cases hr2 : r.val = s.val + 1
        · have hrp : r ≠ ⟨p.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_eq _ _ _ hr2, Function.update_of_ne hrp,
            centralIdemHomFun_eq _ _ _ hr2]
        · have hr3 : s.val + 1 < r.val := by omega
          rw [centralIdemHomFun_gt _ _ _ hr3]
          by_cases hrp : r = ⟨p.val + 1, by omega⟩
          · have hpeq : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
              have := congrArg Fin.val hrp; dsimp at this ⊢; omega)
            rw [hpeq, hrp]; simp
          · have hpne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => hrp (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this ⊢; omega))
            rw [Function.update_of_ne hrp, centralIdemHomFun_gt _ _ _ hr3,
              Function.update_of_ne hpne]

@[simp]
theorem centralIdemHomTerm_tprod (e : J → A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A) :
    centralIdemHomTerm e n s (PiTensorProduct.tprod k v) =
      ∑ j : J, PiTensorProduct.tprod k (centralIdemHomFun (e j) s v) := by
  simp [centralIdemHomTerm, LinearMap.sum_apply]

/-- The alternating-sum central-idempotent chain homotopy `H_n = ∑ s, (-1)^s • h_{n, s}`. -/
def centralIdemHomotopy (e : J → A) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  ∑ s : Fin (n + 1), ((-1 : k) ^ s.val) • centralIdemHomTerm e n s

/-- The central-idempotent diagonal projection `centralIdemProj e` is chain-homotopic to `id`. -/
theorem centralIdemProj_homotopic_id (e : J → A)
    (he_idem : ∀ j, e j * e j = e j)
    (he_comm : ∀ j a, e j * a = a * e j)
    (he_sum : ∑ j : J, e j = 1) :
    ((hochschildBoundary k A 0).comp (centralIdemHomotopy e 0) =
      LinearMap.id - centralIdemProj e 0) ∧
    (∀ m, (hochschildBoundary k A (m + 1)).comp (centralIdemHomotopy e (m + 1)) +
      (centralIdemHomotopy e m).comp (hochschildBoundary k A m) =
      LinearMap.id - centralIdemProj e (m + 1)) := by
  have hd0 : ∀ n, (faceMap k A 0).comp (centralIdemHomTerm e n 0) = LinearMap.id := by
    intro n
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    have hterm : ∀ j : J,
        faceFun A 0 (centralIdemHomFun (e j) 0 v) = Function.update v 0 (e j * v 0) := by
      intro j; funext r
      have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp only [Fin.val_zero]; omega
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [faceFun_lt_of_eq A h0lt _ (by simp only [Fin.val_zero]; exact hr0),
          centralIdemHomFun_le _ _ _ (by simp only [Fin.val_zero]; exact le_rfl),
          centralIdemHomFun_eq _ _ _ (by simp only [Fin.val_zero]),
          mul_assoc, ← he_comm j (v _), ← mul_assoc, he_idem j]
        simp [hr_eq]
      · have hr_ne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
        rw [faceFun_lt_of_gt A h0lt _ (by simp only [Fin.val_zero]; omega),
          centralIdemHomFun_gt _ _ _ (by simp only [Fin.val_succ, Fin.val_zero]; omega),
          Function.update_of_ne hr_ne]
        exact congrArg v (Fin.ext (by simp))
    simp_rw [hterm]
    rw [← (PiTensorProduct.tprod k).map_update_sum, ← Finset.sum_mul, he_sum, one_mul,
      Function.update_eq_self]
  have hdlast : ∀ n, (faceMap k A (Fin.last (n + 1))).comp
      (centralIdemHomTerm e n (Fin.last n)) = centralIdemProj e n := by
    intro n
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, centralIdemProj_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    funext r
    by_cases hr0 : r.val = 0
    · rw [faceFun_last_zero A (by simp) _ hr0,
        centralIdemHomFun_eq _ _ _ (by simp [Fin.last]),
        centralIdemHomFun_le _ _ _ (by simp),
        ← mul_assoc, he_idem j]
      exact congrArg (e j * v ·) (Fin.ext hr0.symm)
    · rw [faceFun_last_pos A (by simp) _ hr0,
        centralIdemHomFun_le _ _ _ (by simp [Fin.last]; omega)]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
  have hlt : ∀ (m : ℕ) (i : Fin (m + 3)) (s : Fin (m + 2)) (_ : i.val < s.val),
      (faceMap k A i).comp (centralIdemHomTerm e (m + 1) s) =
        (centralIdemHomTerm e m ⟨s.val - 1, by omega⟩).comp (faceMap k A ⟨i.val, by omega⟩) := by
    intro m i s his
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    have hi1 : i.val < m + 2 := by omega
    have hi2 : (⟨i.val, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    funext r
    rcases lt_trichotomy r.val i.val with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi1 _ hri,
        centralIdemHomFun_le _ _ _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
    · rw [faceFun_lt_of_eq A hi1 _ hri,
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
      have heq : ∀ x y : A, (e j * x) * (e j * y) = e j * (x * y) := fun x y => by
        rw [mul_assoc, ← mul_assoc x (e j), ← he_comm j x, ← mul_assoc, ← mul_assoc (e j),
          he_idem j, mul_assoc]
      rw [heq]
    · rw [faceFun_lt_of_gt A hi1 _ hri]
      by_cases hrs1 : r.val ≤ s.val - 1
      · rw [centralIdemHomFun_le _ _ _ (by simp; omega),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
        exact congrArg (e j * v ·) (Fin.ext (by simp))
      · by_cases hrs2 : r.val = s.val
        · rw [centralIdemHomFun_eq _ _ _ (by simp; omega),
            centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
        · rw [centralIdemHomFun_gt _ _ _ (by simp; omega),
            centralIdemHomFun_gt _ _ _ (by dsimp; omega),
            faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
          exact congrArg v (Fin.ext (by simp; omega))
  have hgt : ∀ (m : ℕ) (i : Fin (m + 3)) (s : Fin (m + 2)) (_ : s.val + 1 < i.val),
      (faceMap k A i).comp (centralIdemHomTerm e (m + 1) s) =
        (centralIdemHomTerm e m ⟨s.val, by omega⟩).comp (faceMap k A ⟨i.val - 1, by omega⟩) := by
    intro m i s hsi
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    funext r
    by_cases hi1 : i.val < m + 2
    · have hi2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
      by_cases hrs1 : r.val ≤ s.val
      · rw [faceFun_lt_of_lt A hi1 _ (by omega),
          centralIdemHomFun_le _ _ _ (by simp; omega),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
        exact congrArg (e j * v ·) (Fin.ext (by simp))
      · by_cases hrs2 : r.val = s.val + 1
        · rw [faceFun_lt_of_lt A hi1 _ (by omega),
            centralIdemHomFun_eq _ _ _ (by simp; omega),
            centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
        · rcases lt_trichotomy r.val i.val with hri | hri | hri
          · rw [faceFun_lt_of_lt A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp))
          · rw [faceFun_lt_of_eq A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
            exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by dsimp)))
              (congrArg v (Fin.ext (by dsimp; omega)))
          · rw [faceFun_lt_of_gt A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp; omega))
    · have hi2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
      by_cases hr0 : r.val = 0
      · rw [faceFun_last_zero A hi1 _ hr0,
          centralIdemHomFun_gt _ _ _ (by simp [Fin.last]; omega),
          centralIdemHomFun_le _ _ _ (by simp),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_last_zero A hi2 _ (by dsimp; omega),
          ← mul_assoc, ← he_comm j (v _), mul_assoc]
        exact congrArg (e j * ·) (congrArg₂ (· * ·)
          (congrArg v (Fin.ext (by simp [Fin.last])))
          (congrArg v (Fin.ext (by simp))))
      · by_cases hrs1 : r.val ≤ s.val
        · rw [faceFun_last_pos A hi1 _ hr0,
            centralIdemHomFun_le _ _ _ (by simp; omega),
            centralIdemHomFun_le _ _ _ (by dsimp; omega),
            faceFun_last_pos A hi2 _ (by dsimp; omega)]
          exact congrArg (e j * v ·) (Fin.ext (by simp))
        · by_cases hrs2 : r.val = s.val + 1
          · rw [faceFun_last_pos A hi1 _ hr0,
              centralIdemHomFun_eq _ _ _ (by simp; omega),
              centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
          · rw [faceFun_last_pos A hi1 _ hr0,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_last_pos A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp))
  have hdiag : ∀ (n : ℕ) (s : Fin n),
      (faceMap k A s.castSucc.succ).comp (centralIdemHomTerm e n s.castSucc) =
        (faceMap k A s.castSucc.succ).comp (centralIdemHomTerm e n s.succ) := by
    intro n s
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    have hi : s.castSucc.succ.val < n + 1 := by simp
    funext r
    rcases lt_trichotomy r.val (s.val + 1) with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi _ (by simp; omega),
        faceFun_lt_of_lt A hi _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by simp; omega)]
    · rw [faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hri),
        faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hri),
        centralIdemHomFun_eq _ _ _ (by simp),
        centralIdemHomFun_gt _ _ _ (by simp),
        centralIdemHomFun_le _ _ _ (by simp),
        centralIdemHomFun_eq _ _ _ (by simp),
        mul_assoc, ← he_comm j (v _), ← mul_assoc, he_idem j]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
    · rw [faceFun_lt_of_gt A hi _ (by simp; omega),
        faceFun_lt_of_gt A hi _ (by simp; omega),
        centralIdemHomFun_gt _ _ _ (by simp; omega),
        centralIdemHomFun_gt _ _ _ (by simp; omega)]
  have hmain := presimplicial_homotopy_eq (centralIdemHomTerm e) hlt hgt hdiag
  dsimp only at hmain
  refine ⟨?_, fun m => ?_⟩
  · rw [centralIdemHomotopy, hmain.1, hd0 0]
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h1, h0, hdlast 0]
  · rw [centralIdemHomotopy, centralIdemHomotopy, hmain.2 m, hd0 (m + 1), hdlast (m + 1)]

end CentralIdempotents

end Complex

/-! ### Finite Product Additivity (`HHPiEquiv` and `HHProdEquiv`) -/

section ProductSplitting

variable (k : Type*) [CommRing k]

/-- Non-unital algebra inclusion of the `j`-th factor into a dependent product `∀ j, A j`. -/
def piSingleNonUnitalAlgHom {J : Type*} [DecidableEq J] (A : J → Type*)
    [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (j : J) :
    A j →ₙₐ[k] (∀ j', A j') where
  toFun a := Pi.single j a
  map_zero' := Pi.single_zero j
  map_add' a b := Pi.single_add j a b
  map_mul' a b := Pi.single_mul j a b
  map_smul' c a := Pi.single_smul j c a

/-- Finite product additivity of Hochschild homology:
`HH k (∀ j, A j) n ≃ₗ[k] ∀ j, HH k (A j) n`. -/
def HHPiEquiv {J : Type*} [Fintype J] [DecidableEq J] (A : J → Type*)
    [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (n : ℕ) :
    HH k (∀ j, A j) n ≃ₗ[k] (∀ j, HH k (A j) n) :=
  let toF : HH k (∀ j, A j) n →ₗ[k] (∀ j, HH k (A j) n) :=
    LinearMap.pi fun j => HHMap (Pi.evalAlgHom k A j) n
  let invF : (∀ j, HH k (A j) n) →ₗ[k] HH k (∀ j, A j) n :=
    ∑ j : J,
      (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
        (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.proj j)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; intro c
      funext j
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, LinearMap.id_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · refine Submodule.Quotient.induction_on _ (c j) fun z => ?_
        change HHMap (Pi.evalAlgHom k A j) n
          (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
            _ n (HH.mk k (A j) z)) = HH.mk k (A j) z
        simp only [HHMap, inducedHHMap_mk]
        congr 1; ext
        change hochschildMap (Pi.evalAlgHom k A j) n
          (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) n z.val) = z.val
        have hcomp : (hochschildMap (Pi.evalAlgHom k A j) n).comp
            (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) n) = LinearMap.id := by
          apply PiTensorProduct.ext; ext v
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
            hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod]
          congr 1; funext r
          simp [piSingleNonUnitalAlgHom, Pi.evalAlgHom_apply]
        exact LinearMap.congr_fun hcomp z.val
      · intro j' _ hne
        refine Submodule.Quotient.induction_on _ (c j') fun z => ?_
        change HHMap (Pi.evalAlgHom k A j) n
          (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j'))
            _ n (HH.mk k (A j') z)) = 0
        simp only [HHMap, inducedHHMap_mk, HH.mk_eq_zero_iff]
        have hcomp : (hochschildMap (Pi.evalAlgHom k A j) n).comp
            (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j') n) = 0 := by
          apply PiTensorProduct.ext; ext v
          have hv : (fun r => Pi.evalAlgHom k A j (piSingleNonUnitalAlgHom k A j' (v r))) =
              fun _ => (0 : A j) := by
            funext r
            simp only [piSingleNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, Pi.evalAlgHom_apply]
            exact Pi.single_eq_of_ne hne.symm (v r)
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply, hv]
          exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
        have hz0 := LinearMap.congr_fun hcomp z.val
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz0
        rw [hz0]; exact Submodule.zero_mem _
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    (by
      let e : J → (∀ j', A j') := fun j => Pi.single j 1
      have he_idem : ∀ j, e j * e j = e j := fun j => by
        funext j'; by_cases h : j' = j
        · subst h; simp [e]
        · simp [e, Pi.single_eq_of_ne h]
      have he_comm : ∀ j a, e j * a = a * e j := fun j a => by
        funext j'; by_cases h : j' = j
        · subst h; simp [e]
        · simp [e, Pi.single_eq_of_ne h]
      have he_sum : ∑ j : J, e j = 1 := by
        funext j'; simp [e]
      have hchain : ∀ m,
          (∑ j : J, (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) m).comp
            (hochschildMap (Pi.evalAlgHom k A j) m)) = centralIdemProj e m := by
        intro m
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          hochschildMap_tprod, hochschildChainMapOfNonUnital_tprod, centralIdemProj_tprod]
        refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
        funext r j'
        by_cases h : j' = j
        · subst h; simp [e, piSingleNonUnitalAlgHom, Pi.evalAlgHom_apply]
        · simp [e, piSingleNonUnitalAlgHom, Pi.single_eq_of_ne h]
      have hbd : ∀ m, (hochschildBoundary k (∀ j, A j) m).comp (centralIdemProj e (m + 1)) =
          (centralIdemProj e m).comp (hochschildBoundary k (∀ j, A j) m) := by
        intro m
        rw [← hchain (m + 1), ← hchain m]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (piSingleNonUnitalAlgHom k A j) m)
          (hochschildMap (Pi.evalAlgHom k A j) (m + 1) x)
        have h2 := LinearMap.congr_fun
          (hochschildMap_comp_boundary (Pi.evalAlgHom k A j) m) x
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2]
      have hhom := centralIdemProj_homotopic_id (k := k) e he_idem he_comm he_sum
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (∀ j, A j) m →ₗ[k] _))
        (centralIdemProj e)
        (fun _ => by simp) hbd (centralIdemHomotopy e) hhom.1 hhom.2 n
      rw [inducedHHMap_id] at heq
      rw [heq]
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        LinearMap.pi_apply]
      change (∑ j : J, inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
          _ n (HHMap (Pi.evalAlgHom k A j) n (HH.mk k _ z))) =
        inducedHHMap (centralIdemProj e) hbd n (HH.mk k _ z)
      simp only [HHMap, inducedHHMap_mk]
      change (∑ j : J, (Submodule.mkQ _) _) = (Submodule.mkQ _) _
      rw [← map_sum (Submodule.mkQ _)]
      congr 1; ext
      simp only [Submodule.coe_sum]
      have hz := LinearMap.congr_fun (hchain n) z.val
      simpa [LinearMap.sum_apply, LinearMap.comp_apply] using hz)

/-- Non-unital inclusion `a ↦ (a, 0)` into a binary product `A × B`. -/
def prodInlNonUnitalAlgHom (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    A →ₙₐ[k] A × B where
  toFun a := (a, 0)
  map_zero' := rfl
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_smul' _ _ := by simp

/-- Non-unital inclusion `b ↦ (0, b)` into a binary product `A × B`. -/
def prodInrNonUnitalAlgHom (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    B →ₙₐ[k] A × B where
  toFun b := (0, b)
  map_zero' := rfl
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_smul' _ _ := by simp

/-- Binary product additivity of Hochschild homology:
`HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def HHProdEquiv (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] (n : ℕ) :
    HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n :=
  let toF : HH k (A × B) n →ₗ[k] HH k A n × HH k B n :=
    (HHMap (AlgHom.fst k A B) n).prod (HHMap (AlgHom.snd k A B) n)
  let invF : HH k A n × HH k B n →ₗ[k] HH k (A × B) n :=
    (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B))
      (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.fst k _ _) +
    (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B))
      (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.snd k _ _)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; rintro ⟨qa, qb⟩
      refine Submodule.Quotient.induction_on _ qa fun za => ?_
      refine Submodule.Quotient.induction_on _ qb fun zb => ?_
      have hfl : (hochschildMap (AlgHom.fst k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n) = LinearMap.id := by
        apply PiTensorProduct.ext; ext v; simp [prodInlNonUnitalAlgHom]
      have hsr : (hochschildMap (AlgHom.snd k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n) = LinearMap.id := by
        apply PiTensorProduct.ext; ext v; simp [prodInrNonUnitalAlgHom]
      have hfr : (hochschildMap (AlgHom.fst k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n) = 0 := by
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply,
          prodInrNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, AlgHom.fst_apply]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
      have hsl : (hochschildMap (AlgHom.snd k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n) = 0 := by
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply,
          prodInlNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, AlgHom.snd_apply]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.prod_apply, LinearMap.id_apply, map_add]
      ext
      · change HHMap (AlgHom.fst k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
              (HH.mk k A za)) +
          HHMap (AlgHom.fst k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
              (HH.mk k B zb)) = HH.mk k A za
        simp only [HHMap, inducedHHMap_mk]
        have h1 : hochschildMap (AlgHom.fst k A B) n
            (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n za.val) = za.val :=
          LinearMap.congr_fun hfl za.val
        have h2 : hochschildMap (AlgHom.fst k A B) n
            (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n zb.val) = 0 :=
          LinearMap.congr_fun hfr zb.val
        rw [← add_zero (HH.mk k A za)]
        exact congrArg₂ (· + ·) (HH.mk_eq_of_val_eq k A h1)
          (HH.mk_eq_zero_of_val_eq_zero k A h2)
      · change HHMap (AlgHom.snd k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
              (HH.mk k A za)) +
          HHMap (AlgHom.snd k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
              (HH.mk k B zb)) = HH.mk k B zb
        simp only [HHMap, inducedHHMap_mk]
        have h1 : hochschildMap (AlgHom.snd k A B) n
            (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n za.val) = 0 :=
          LinearMap.congr_fun hsl za.val
        have h2 : hochschildMap (AlgHom.snd k A B) n
            (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n zb.val) = zb.val :=
          LinearMap.congr_fun hsr zb.val
        rw [← zero_add (HH.mk k B zb)]
        exact congrArg₂ (· + ·) (HH.mk_eq_zero_of_val_eq_zero k B h1)
          (HH.mk_eq_of_val_eq k B h2))
    (by
      let e : Bool → A × B := fun b => if b then (0, 1) else (1, 0)
      have he_idem : ∀ b, e b * e b = e b := by rintro (_ | _) <;> simp [e]
      have he_comm : ∀ b x, e b * x = x * e b := by rintro (_ | _) ⟨a, b⟩ <;> simp [e]
      have he_sum : ∑ b : Bool, e b = 1 := by simp [e]
      have hchain : ∀ m,
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) m).comp
            (hochschildMap (AlgHom.fst k A B) m) +
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) m).comp
            (hochschildMap (AlgHom.snd k A B) m) = centralIdemProj e m := by
        intro m
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
          hochschildMap_tprod, hochschildChainMapOfNonUnital_tprod, centralIdemProj_tprod,
          Fintype.sum_bool, add_comm]
        congr 1
        · congr 1; funext r; ext <;> simp [e, prodInlNonUnitalAlgHom]
        · congr 1; funext r; ext <;> simp [e, prodInrNonUnitalAlgHom]
      have hbd : ∀ m, (hochschildBoundary k (A × B) m).comp (centralIdemProj e (m + 1)) =
          (centralIdemProj e m).comp (hochschildBoundary k (A × B) m) := by
        intro m
        rw [← hchain (m + 1), ← hchain m]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        have h1 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (prodInlNonUnitalAlgHom k A B) m)
          (hochschildMap (AlgHom.fst k A B) (m + 1) x)
        have h2 := LinearMap.congr_fun (hochschildMap_comp_boundary (AlgHom.fst k A B) m) x
        have h3 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (prodInrNonUnitalAlgHom k A B) m)
          (hochschildMap (AlgHom.snd k A B) (m + 1) x)
        have h4 := LinearMap.congr_fun (hochschildMap_comp_boundary (AlgHom.snd k A B) m) x
        simp only [LinearMap.comp_apply] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      have hhom := centralIdemProj_homotopic_id (k := k) e he_idem he_comm he_sum
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (A × B) m →ₗ[k] _))
        (centralIdemProj e)
        (fun _ => by simp) hbd (centralIdemHomotopy e) hhom.1 hhom.2 n
      rw [inducedHHMap_id] at heq
      rw [heq]
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.prod_apply]
      change inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
            (HHMap (AlgHom.fst k A B) n (HH.mk k _ z)) +
          inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
            (HHMap (AlgHom.snd k A B) n (HH.mk k _ z)) =
        inducedHHMap (centralIdemProj e) hbd n (HH.mk k _ z)
      simp only [HHMap, inducedHHMap_mk]
      change (Submodule.mkQ _) _ + (Submodule.mkQ _) _ = (Submodule.mkQ _) _
      rw [← map_add (Submodule.mkQ _)]
      congr 1; ext
      have hz := LinearMap.congr_fun (hchain n) z.val
      simpa [LinearMap.add_apply, LinearMap.comp_apply] using hz)

end ProductSplitting

/-! ### Ground Ring Hochschild Homology `HH k k n` -/

section BaseRing

variable (k : Type*) [CommRing k]

/-- For the ground ring `k`, `HochschildChain k k n ≃ₗ[k] k` via `tprod v ↦ ∏ i, v i`. -/
def baseChainEquiv (n : ℕ) : HochschildChain k k n ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (liftMultilinear (MultilinearMap.mkPiAlgebraFin k (n + 1) k))
    (LinearMap.smulRight LinearMap.id (PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k))))
    (by
      apply LinearMap.ext; intro c
      simp [MultilinearMap.mkPiAlgebraFin_apply])
    (by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        liftMultilinear_tprod, LinearMap.smulRight_apply, MultilinearMap.mkPiAlgebraFin_apply]
      have hv : PiTensorProduct.tprod k v =
          (List.ofFn v).prod • PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
        rw [List.prod_ofFn]
        have hmul : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → k),
            PiTensorProduct.tprod k (fun i => if i ∈ s then w i else 1) =
              (∏ i ∈ s, w i) • PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
          intro s
          induction s using Finset.induction with
          | empty => intro w; simp
          | insert a s ha ih =>
            intro w
            have hupd : (fun i => if i ∈ insert a s then w i else 1) =
                Function.update (fun i => if i ∈ s then w i else 1) a (w a • (1 : k)) := by
              funext i
              by_cases hia : i = a
              · subst hia; simp
              · simp [hia]
            rw [hupd, (PiTensorProduct.tprod k).map_update_smul]
            have hupd1 : Function.update (fun i => if i ∈ s then w i else 1) a 1 =
                fun i => if i ∈ s then w i else 1 := by
              funext i
              by_cases hia : i = a
              · subst hia; simp [ha]
              · simp [Function.update_of_ne hia]
            rw [hupd1, ih w, smul_smul, Finset.prod_insert ha]
            rfl
        simpa using hmul Finset.univ v
      exact hv.symm)

theorem alternating_sum_fin (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : k) ^ i.val) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [Fin.sum_univ_two]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · have hnm : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
      have hpow : (-1 : k) ^ (m + 2) = 1 := by
        obtain ⟨t, rfl⟩ := hm
        rw [show t + t + 2 = 2 * (t + 1) by omega, pow_mul]
        have hsq : (-1 : k) ^ 2 = 1 := by ring
        rw [hsq, one_pow]
      simp [hm, hnm, hpow]
    · have hnm : Even (m + 1) := by rwa [Nat.even_add_one]
      have hpow : (-1 : k) ^ (m + 2) = -1 := by
        have hodd : Odd m := Nat.not_even_iff_odd.mp hm
        obtain ⟨t, rfl⟩ := hodd
        rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]
        have hsq : (-1 : k) ^ 2 = 1 := by ring
        rw [hsq, one_pow, one_mul]
      simp [hm, hnm, hpow]

theorem hochschildBoundary_base_tprod_one (n : ℕ) :
    hochschildBoundary k k n (PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k))) =
      (if Even n then (0 : k) else 1) •
        PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
  rw [hochschildBoundary_apply]
  have hface : ∀ i : Fin (n + 2),
      faceMap k k i (PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k))) =
        PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    intro i
    rw [faceMap_tprod]
    congr 1; funext r
    by_cases hi : i.val < n + 1
    · rcases lt_trichotomy r.val i.val with h | h | h
      · rw [faceFun_lt_of_lt k hi _ h]
      · rw [faceFun_lt_of_eq k hi _ h, one_mul]
      · rw [faceFun_lt_of_gt k hi _ h]
    · by_cases hr0 : r.val = 0
      · rw [faceFun_last_zero k hi _ hr0, one_mul]
      · rw [faceFun_last_pos k hi _ hr0]
  simp_rw [hface]
  have hsum_smul : ∀ (s : Finset (Fin (n + 2))) (x : HochschildChain k k n),
      (∑ i ∈ s, ((-1 : k) ^ i.val) • x) = (∑ i ∈ s, (-1 : k) ^ i.val) • x := by
    intro s x
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]
  rw [hsum_smul, alternating_sum_fin]

theorem hochschildBoundary_base_eq (n : ℕ) (x : HochschildChain k k (n + 1)) :
    baseChainEquiv k n (hochschildBoundary k k n x) =
      (if Even n then 0 else 1) * baseChainEquiv k (n + 1) x := by
  have hx : x = baseChainEquiv k (n + 1) x •
      PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k)) := by
    have := (baseChainEquiv k (n + 1)).symm_apply_apply x
    simpa [baseChainEquiv] using this.symm
  conv_lhs => rw [hx]
  rw [map_smul, map_smul, hochschildBoundary_base_tprod_one, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : baseChainEquiv k n (PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k))) = 1 := by
    simp [baseChainEquiv, MultilinearMap.mkPiAlgebraFin_apply]
  rw [h1, mul_one, mul_comm]

/-- Degree-0 Hochschild homology of the ground ring `k` is canonically `k`. -/
def hochschildHomologyBaseZero : HH k k 0 ≃ₗ[k] k :=
  (HHZeroEquiv k k).trans <|
    (Submodule.quotEquivOfEq (commutatorSpan k k) ⊥ (by
      rw [commutatorSpan, Submodule.span_eq_bot]
      rintro _ ⟨a, b, rfl⟩
      rw [mul_comm, sub_self])).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- Positive-degree Hochschild homology of the ground ring `k` vanishes. -/
theorem hochschildHomology_base_succ (n : ℕ) : Subsingleton (HH k k (n + 1)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ fun z₁ => ?_
  refine Submodule.Quotient.induction_on _ q₂ fun z₂ => ?_
  change HH.mk k k z₁ = HH.mk k k z₂
  rw [HH.mk_eq_mk_iff]
  by_cases hn : Even n
  · -- n even ⇒ n + 1 odd ⇒ b (n + 1) is surjective
    have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
    refine ⟨(baseChainEquiv k (n + 2)).symm (baseChainEquiv k (n + 1) (z₁.val - z₂.val)), ?_⟩
    apply (baseChainEquiv k (n + 1)).injective
    rw [hochschildBoundary_base_eq, ite_eq_right_iff.mpr (fun h => absurd h hn1), one_mul,
      LinearEquiv.apply_symm_apply]
  · -- n odd ⇒ b n is injective ⇒ Z (n + 1) = ⊥
    have hz : ∀ z : hochschildCycles k k (n + 1), z.val = 0 := fun z => by
      apply (baseChainEquiv k (n + 1)).injective
      have h0 : hochschildBoundary k k n z.val = 0 := z.property
      have h := hochschildBoundary_base_eq k n z.val
      rw [h0, map_zero, ite_eq_right_iff.mpr (fun h => absurd h hn), one_mul] at h
      simpa using h.symm
    rw [hz z₁, hz z₂, sub_self]
    exact Submodule.zero_mem _

end BaseRing

end ExoticS4.Hochschild.MatrixMorita
