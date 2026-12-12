/-
Dennis–Igusa Morita invariance of Hochschild homology for matrix algebras `M_ι(A)`
(Paper X §4, Loday §1.2.4).
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The ordinary Hochschild chain complex

Given an associative algebra over a commutative ring, define its Hochschild
chains, faces, differential and homology. The subsequent matrix-algebra Morita
comparison uses this explicit tensor model. The Hochschild chains appearing in
X 1754–1768 motivate the algebraic construction; their geometric identification
is not established here. See Loday, *Cyclic Homology*, §1.1.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

/-! ### Helper utilities for `Fin` and `PiTensorProduct` -/

/-- Cyclic successor in `Fin (n + 1)`: sends `r < n` to `r + 1` and `n` to `0`. -/
def cycSucc {n : ℕ} (r : Fin (n + 1)) : Fin (n + 1) :=
  if h : r.val + 1 < n + 1 then ⟨r.val + 1, h⟩ else 0

@[simp]
theorem cycSucc_val_of_lt {n : ℕ} {r : Fin (n + 1)} (hr : r.val < n) :
    (cycSucc r).val = r.val + 1 := by
  simp [cycSucc, hr]

@[simp]
theorem cycSucc_last (n : ℕ) : cycSucc (Fin.last n) = 0 := by
  simp [cycSucc]

/-- Build a `MultilinearMap` landing in `PiTensorProduct k N` whenever updating slot `p`
affects a single target slot `q` linearly. -/
def mkMultilinear {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [d₁ : DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (@Function.update _ _ d₁ m p z) = Function.update (F m) q (L z)) :
    (∀ i, M i) →ₘₗ[k] PiTensorProduct k N where
  toFun m := PiTensorProduct.tprod k (F m)
  map_update_add' := fun {instDec} m p x y => by
    have hupd : ∀ z, @Function.update _ _ instDec m p z = @Function.update _ _ d₁ m p z :=
      fun z => by congr 1; exact Subsingleton.elim _ _
    obtain ⟨q, L, hL⟩ := hlin m p
    rw [hupd (x + y), hupd x, hupd y, hL (x + y), hL x, hL y, map_add,
      (PiTensorProduct.tprod k).map_update_add]
  map_update_smul' := fun {instDec} m p c x => by
    have hupd : ∀ z, @Function.update _ _ instDec m p z = @Function.update _ _ d₁ m p z :=
      fun z => by congr 1; exact Subsingleton.elim _ _
    obtain ⟨q, L, hL⟩ := hlin m p
    rw [hupd (c • x), hupd x, hL (c • x), hL x, map_smul,
      (PiTensorProduct.tprod k).map_update_smul]

@[simp]
theorem mkMultilinear_apply {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z))
    (m : ∀ i, M i) :
    mkMultilinear F hlin m = PiTensorProduct.tprod k (F m) := rfl

/-- Lift a `k`-multilinear map to a `k`-linear map out of `PiTensorProduct k`. -/
def liftMultilinear {k : Type*} [CommRing k] {ι : Type*}
    {M : ι → Type*} {E : Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [AddCommMonoid E] [Module k E]
    (φ : (∀ i, M i) →ₘₗ[k] E) :
    PiTensorProduct k M →ₗ[k] E :=
  PiTensorProduct.lift (S := k) φ

@[simp]
theorem liftMultilinear_tprod {k : Type*} [CommRing k] {ι : Type*}
    {M : ι → Type*} {E : Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [AddCommMonoid E] [Module k E]
    (φ : (∀ i, M i) →ₘₗ[k] E) (v : ∀ i, M i) :
    liftMultilinear φ (PiTensorProduct.tprod k v) = φ v :=
  PiTensorProduct.lift.tprod v

/-- Construct and lift a slot-linear multilinear map to `PiTensorProduct`. -/
def liftMkMultilinear {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z)) :
    PiTensorProduct k M →ₗ[k] PiTensorProduct k N :=
  liftMultilinear (mkMultilinear F hlin)

@[simp]
theorem liftMkMultilinear_tprod {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z))
    (v : ∀ i, M i) :
    liftMkMultilinear F hlin (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (F v) :=
  (liftMultilinear_tprod (mkMultilinear F hlin) v).trans (mkMultilinear_apply F hlin v)

/-! ### Section 1: Hochschild Chain Complex and Homology -/

section Complex

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-- The degree-`n` Hochschild chain module `A^{⊗(n+1)}` over `k`. -/
abbrev HochschildChain (n : ℕ) : Type _ :=
  PiTensorProduct k (fun _ : Fin (n + 1) => A)

/-- Action of the `i`-th Hochschild face map on a pure tuple `v : Fin (n + 2) → A`. -/
def faceFun {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 2) → A) : Fin (n + 1) → A :=
  if hi : i.val < n + 1 then
    fun r =>
      if r.val < i.val then v r.castSucc
      else if r.val = i.val then v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩
      else v r.succ
  else
    fun r =>
      if r.val = 0 then v (Fin.last (n + 1)) * v 0
      else v r.castSucc

theorem faceFun_lt_of_lt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val < i.val) :
    faceFun A i v r = v r.castSucc := by
  simp [faceFun, hi, hr]

theorem faceFun_lt_of_eq {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val = i.val) :
    faceFun A i v r = v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
  simp [faceFun, hi, hr]

theorem faceFun_lt_of_gt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : i.val < r.val) :
    faceFun A i v r = v r.succ := by
  have h1 : ¬ r.val < i.val := by omega
  have h2 : r.val ≠ i.val := by omega
  simp [faceFun, hi, h1, h2]

theorem faceFun_last_zero {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val = 0) :
    faceFun A i v r = v (Fin.last (n + 1)) * v 0 := by
  simp [faceFun, hi, hr]

theorem faceFun_last_pos {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val ≠ 0) :
    faceFun A i v r = v r.castSucc := by
  simp [faceFun, hi, hr]

/-- The `i`-th Hochschild face map as a multilinear map. -/
def faceMapMultilinear {n : ℕ} (i : Fin (n + 2)) :
    (Fin (n + 2) → A) →ₘₗ[k] HochschildChain k A n :=
  mkMultilinear (faceFun A i) fun m p => by
    by_cases hi : i.val < n + 1
    · by_cases h1 : p.val < i.val
      · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun z => ?_⟩
        funext r
        rcases lt_trichotomy r.val i.val with hri | hri | hri
        · rw [faceFun_lt_of_lt A hi _ hri]
          by_cases hrp : r = ⟨p.val, by omega⟩
          · have hcs : r.castSucc = p := Fin.ext (by
              have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
            rw [hcs, hrp]; simp
          · have hcs : r.castSucc ≠ p := fun h =>
              hrp (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; exact this))
            simp [hrp, hcs, faceFun_lt_of_lt A hi _ hri]
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hrp,
            faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hp1, Function.update_of_ne hp2]
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hsp : r.succ ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrp,
            faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsp]
      · by_cases h2 : p.val = i.val
        · refine ⟨⟨i.val, hi⟩, LinearMap.mulRight k (m ⟨i.val + 1, by omega⟩), fun z => ?_⟩
          funext r
          rcases lt_trichotomy r.val i.val with hri | hri | hri
          · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hcs : r.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
              faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
          · have hreq : r = ⟨i.val, hi⟩ := Fin.ext hri
            have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) = p := Fin.ext h2.symm
            have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_eq A hi _ hri]
            simp [hreq, hp1, hp2]
          · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hsne : r.succ ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrne,
              faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsne]
        · by_cases h3 : p.val = i.val + 1
          · refine ⟨⟨i.val, hi⟩, LinearMap.mulLeft k (m ⟨i.val, by omega⟩), fun z => ?_⟩
            funext r
            rcases lt_trichotomy r.val i.val with hri | hri | hri
            · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hcs : r.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
            · have hreq : r = ⟨i.val, hi⟩ := Fin.ext hri
              have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = p := Fin.ext h3.symm
              rw [faceFun_lt_of_eq A hi _ hri]
              simp [hreq, hp1, hp2]
            · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hsne : r.succ ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsne]
          · refine ⟨⟨p.val - 1, by omega⟩, LinearMap.id, fun z => ?_⟩
            funext r
            rcases lt_trichotomy r.val i.val with hri | hri | hri
            · have hrne : r ≠ ⟨p.val - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hcs : r.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
            · have hrne : r ≠ ⟨p.val - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hp1, Function.update_of_ne hp2]
            · rw [faceFun_lt_of_gt A hi _ hri]
              by_cases hrp : r = ⟨p.val - 1, by omega⟩
              · have hseq : r.succ = p := Fin.ext (by
                  have := congrArg Fin.val hrp; dsimp at this ⊢; omega)
                rw [hseq, hrp]; simp
              · have hsne : r.succ ≠ p := fun h => hrp (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this ⊢; omega))
                simp [hrp, hsne, faceFun_lt_of_gt A hi _ hri]
    · by_cases h0 : p.val = 0
      · refine ⟨0, LinearMap.mulLeft k (m (Fin.last (n + 1))), fun z => ?_⟩
        funext r
        by_cases hr0 : r.val = 0
        · have hreq : r = 0 := Fin.ext hr0
          have hp0 : (0 : Fin (n + 2)) = p := Fin.ext h0.symm
          have hpl : Fin.last (n + 1) ≠ p := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [faceFun_last_zero A hi _ hr0, hreq, Function.update_self, hp0,
            Function.update_of_ne hpl, Function.update_self]
          rfl
        · have hrne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
          have hcs : r.castSucc ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_last_pos A hi _ hr0, Function.update_of_ne hrne,
            faceFun_last_pos A hi _ hr0, Function.update_of_ne hcs]
      · by_cases hl : p.val = n + 1
        · refine ⟨0, LinearMap.mulRight k (m 0), fun z => ?_⟩
          funext r
          by_cases hr0 : r.val = 0
          · have hreq : r = 0 := Fin.ext hr0
            have hp0 : (0 : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hpl : Fin.last (n + 1) = p := Fin.ext (by simp [hl])
            rw [faceFun_last_zero A hi _ hr0, hreq, Function.update_self, hpl,
              Function.update_self, Function.update_of_ne hp0]
            rfl
          · have hrne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
            have hcs : r.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_last_pos A hi _ hr0, Function.update_of_ne hrne,
              faceFun_last_pos A hi _ hr0, Function.update_of_ne hcs]
        · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun z => ?_⟩
          funext r
          by_cases hr0 : r.val = 0
          · have hrne : r ≠ ⟨p.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp0 : (0 : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hpl : Fin.last (n + 1) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [faceFun_last_zero A hi _ hr0, Function.update_of_ne hrne,
              faceFun_last_zero A hi _ hr0, Function.update_of_ne hpl, Function.update_of_ne hp0]
          · rw [faceFun_last_pos A hi _ hr0]
            by_cases hrp : r = ⟨p.val, by omega⟩
            · have hcs : r.castSucc = p := Fin.ext (by
                have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
              rw [hcs, hrp]; simp
            · have hcs : r.castSucc ≠ p := fun h => hrp (Fin.ext (by
                have := congrArg Fin.val h; dsimp at this ⊢; exact this))
              simp [hrp, hcs, faceFun_last_pos A hi _ hr0]

/-- The `i`-th Hochschild face map `d_i : C_{n+1}(A) →ₗ[k] C_n(A)`. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  liftMultilinear (faceMapMultilinear k A i)

@[simp]
theorem faceMap_tprod {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 2) → A) :
    faceMap k A i (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (faceFun A i v) := by
  exact (liftMultilinear_tprod (faceMapMultilinear k A i) v).trans
    (mkMultilinear_apply (faceFun A i) _ v)

/-- Simplicial identity on pure tuples: `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem faceFun_comp {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (v : Fin (n + 3) → A) :
    faceFun A i (faceFun A j v) =
      faceFun A ⟨j.val - 1, by omega⟩ (faceFun A i.castSucc v) := by
  funext r
  by_cases hj : j.val < n + 2
  · have hi : i.val < n + 1 := by omega
    have hi' : i.castSucc.val < n + 2 := by simp only [Fin.val_castSucc]; omega
    have hj' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val < n + 1 := by dsimp; omega
    rcases lt_trichotomy r.val i.val with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi _ hri,
        faceFun_lt_of_lt A hj _ (by simp only [Fin.val_castSucc]; omega),
        faceFun_lt_of_lt A hj' _ (by dsimp; omega),
        faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
    · rw [faceFun_lt_of_eq A hi _ hri, faceFun_lt_of_lt A hj _ (by dsimp; omega)]
      by_cases hji : j.val = i.val + 1
      · rw [faceFun_lt_of_eq A hj _ (by dsimp; omega),
          faceFun_lt_of_eq A hj' _ (by dsimp; omega),
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega), mul_assoc]
        exact congrArg₂ (· * ·) (congrArg v (Fin.ext rfl))
          (congrArg₂ (· * ·) (congrArg v (Fin.ext (by dsimp; omega)))
            (congrArg v (Fin.ext (by dsimp; omega))))
      · rw [faceFun_lt_of_lt A hj _ (by dsimp; omega),
          faceFun_lt_of_lt A hj' _ (by dsimp; omega),
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        congr 1
    · rw [faceFun_lt_of_gt A hi _ hri]
      rcases lt_trichotomy r.val (j.val - 1) with hrj | hrj | hrj
      · rw [faceFun_lt_of_lt A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_lt A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        exact congrArg v (Fin.ext (by simp))
      · rw [faceFun_lt_of_eq A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_eq A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        congr 1 <;> exact congrArg v (Fin.ext (by simp; omega))
      · rw [faceFun_lt_of_gt A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_gt A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
  · have hj_eq : j.val = n + 2 := by omega
    have hj' : ¬ (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val < n + 1 := by dsimp; omega
    have hi' : i.castSucc.val < n + 2 := by simp only [Fin.val_castSucc]; omega
    by_cases hi : i.val < n + 1
    · rcases lt_trichotomy r.val i.val with hri | hri | hri
      · rw [faceFun_lt_of_lt A hi _ hri]
        by_cases hr0 : r.val = 0
        · have h0lt : (0 : Fin (n + 2)).val < i.castSucc.val := by
            simp only [Fin.val_zero, Fin.val_castSucc]; omega
          rw [faceFun_last_zero A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
            faceFun_last_zero A hj' _ hr0,
            faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
            faceFun_lt_of_lt A hi' _ h0lt]
          exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by simp [Fin.last])))
            (congrArg v (Fin.ext (by simp)))
        · rw [faceFun_last_pos A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
            faceFun_last_pos A hj' _ hr0,
            faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
      · rw [faceFun_lt_of_eq A hi _ hri]
        by_cases hr0 : r.val = 0
        · have h0eq : (0 : Fin (n + 2)).val = i.castSucc.val := by
            simp only [Fin.val_zero, Fin.val_castSucc]; omega
          rw [faceFun_last_zero A hj _ (by dsimp; omega),
            faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_zero A hj' _ hr0,
            faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
            faceFun_lt_of_eq A hi' _ h0eq, mul_assoc]
          exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by simp [Fin.last])))
            (congrArg₂ (· * ·)
              (congrArg v (Fin.ext (by simp only [Fin.val_zero, Fin.val_castSucc]; omega)))
              (congrArg v (Fin.ext (by simp only [Fin.val_castSucc]))))
        · rw [faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_pos A hj' _ hr0,
            faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega)]
          congr 1
      · rw [faceFun_lt_of_gt A hi _ hri]
        have hr0 : r.val ≠ 0 := by omega
        rw [faceFun_last_pos A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_last_pos A hj' _ hr0,
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        exact congrArg v (Fin.ext (by simp))
    · have hi_eq : i.val = n + 1 := by omega
      by_cases hr0 : r.val = 0
      · have h0lt : (0 : Fin (n + 2)).val < i.castSucc.val := by
          simp only [Fin.val_zero, Fin.val_castSucc]; omega
        rw [faceFun_last_zero A hi _ hr0,
          faceFun_last_pos A hj _ (by simp only [Fin.val_last]; omega),
          faceFun_last_zero A hj _ (by simp only [Fin.val_zero]),
          faceFun_last_zero A hj' _ hr0,
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
          faceFun_lt_of_lt A hi' _ h0lt, mul_assoc]
        exact congrArg₂ (· * ·)
          (congrArg v (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)))
          (congrArg₂ (· * ·)
            (congrArg v (Fin.ext (by simp only [Fin.val_last, Fin.val_castSucc]; omega)))
            (congrArg v (Fin.ext (by simp))))
      · rw [faceFun_last_pos A hi _ hr0,
          faceFun_last_pos A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
          faceFun_last_pos A hj' _ hr0,
          faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]

/-- Simplicial identity for Hochschild face maps: `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem face_comp_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) :
    (faceMap k A i).comp (faceMap k A j) =
      (faceMap k A ⟨j.val - 1, by omega⟩).comp (faceMap k A i.castSucc) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, faceMap_tprod]
  rw [faceFun_comp A i j hij v]

/-- The Hochschild boundary map `b_n = ∑_{i=0}^{n+1} (-1)^i d_i : C_{n+1}(A) →ₗ[k] C_n(A)`. -/
def hochschildBoundary (n : ℕ) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) • faceMap k A i

theorem hochschildBoundary_apply (n : ℕ) (x : HochschildChain k A (n + 1)) :
    hochschildBoundary k A n x = ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) • faceMap k A i x := by
  simp [hochschildBoundary, LinearMap.sum_apply]

/-- The Hochschild boundary squares to zero: `b_n ∘ b_{n+1} = 0`. -/
theorem hochschildBoundary_comp_hochschildBoundary (n : ℕ) :
    (hochschildBoundary k A n).comp (hochschildBoundary k A (n + 1)) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hochschildBoundary_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  have hmul : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)),
      ((-1 : k) ^ j.val * (-1 : k) ^ i.val) = ((-1 : k) ^ i.val * (-1 : k) ^ j.val) :=
    fun i j => mul_comm _ _
  simp_rw [hmul]
  let S := (Finset.univ : Finset (Fin (n + 2) × Fin (n + 3)))
  let T : Fin (n + 2) × Fin (n + 3) → HochschildChain k A n :=
    fun p => (((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) • faceMap k A p.1 (faceMap k A p.2 x))
  change ∑ p ∈ S, T p = 0
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.val < p.2.val) T]
  have hbij :
      ∑ p ∈ S.filter (fun p => p.1.val < p.2.val), T p =
      ∑ p ∈ S.filter (fun p => ¬ p.1.val < p.2.val), - T p := by
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩, p.1.castSucc))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Fin.ext_iff, Fin.val_castSucc] at h1 h2
      ext <;> omega
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨q.2.val, by omega⟩, q.1.succ), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      · ext <;> simp
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hf := LinearMap.congr_fun (face_comp_face k A p.1 p.2 hp) x
      simp only [LinearMap.comp_apply] at hf
      simp only [T, hf, ← neg_smul]
      congr 1
      have hpos : 1 ≤ p.2.val := by omega
      have hpow : (-1 : k) ^ p.2.val = - ((-1 : k) ^ (p.2.val - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
      rw [hpow]
      simp only [Fin.val_castSucc]
      ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- Degree-`n` Hochschild cycles `Z_n(A)`. -/
def hochschildCycles : (n : ℕ) → Submodule k (HochschildChain k A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (hochschildBoundary k A n)

/-- Degree-`n` Hochschild boundaries `B_n(A)`. -/
def hochschildBoundaries (n : ℕ) : Submodule k (HochschildChain k A n) :=
  LinearMap.range (hochschildBoundary k A n)

/-- Every Hochschild boundary is a Hochschild cycle. -/
theorem hochschildBoundaries_le_cycles (n : ℕ) :
    hochschildBoundaries k A n ≤ hochschildCycles k A n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    change hochschildBoundary k A m (hochschildBoundary k A (m + 1) x) = 0
    have h := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary k A m) x
    simpa [LinearMap.comp_apply] using h

/-- Degree-`n` Hochschild homology `HH_n(A) = Z_n(A) ⧸ B_n(A)`. -/
abbrev HH (n : ℕ) : Type _ :=
  (hochschildCycles k A n) ⧸
    (hochschildBoundaries k A n).comap (hochschildCycles k A n).subtype

/-- Homology class of a Hochschild cycle. -/
def HH.mk {n : ℕ} (z : hochschildCycles k A n) : HH k A n :=
  Submodule.Quotient.mk z

theorem HH.mk_eq_mk_iff {n : ℕ} (z₁ z₂ : hochschildCycles k A n) :
    HH.mk k A z₁ = HH.mk k A z₂ ↔
      (z₁ : HochschildChain k A n) - (z₂ : HochschildChain k A n) ∈
        hochschildBoundaries k A n := by
  simp only [HH.mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_sub]

theorem HH.mk_eq_zero_iff {n : ℕ} (z : hochschildCycles k A n) :
    HH.mk k A z = 0 ↔ (z : HochschildChain k A n) ∈ hochschildBoundaries k A n := by
  simp only [HH.mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

theorem HH.mk_eq_of_val_eq {n : ℕ} {z₁ z₂ : hochschildCycles k A n}
    (h : z₁.val = z₂.val) : HH.mk k A z₁ = HH.mk k A z₂ :=
  congrArg (HH.mk k A) (Subtype.ext h)

theorem HH.mk_eq_zero_of_val_eq_zero {n : ℕ} {z : hochschildCycles k A n}
    (h : z.val = 0) : HH.mk k A z = 0 := by
  rw [HH.mk_eq_zero_iff, h]; exact Submodule.zero_mem _


end Complex

end ExoticS4.Hochschild.MatrixMorita
