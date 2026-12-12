/-
Self-contained Hochschild chain complex and homology over `PiTensorProduct` for associative
`k`-algebras, with chain maps and homotopy invariance (Loday, Cyclic Homology, §1.1–1.2).
-/
module

public import ExoticS4.Lib.Homological.Hochschild.TriangularAlgebra

/-!
# Hochschild Chain Complex and Homology for Associative Algebras

Defines `HHChain`, `faceMap`, `hhBoundary` (`b ∘ b = 0`), `HH k R n`, `HHChainMap`, and
chain-homotopy invariance on homology, used in the proof of Loday Theorem 1.2.15.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 2: Self-Contained Hochschild Chain Complex & Homology -/

/-- Degree-`n` Hochschild chain module `R^{⊗ (n + 1)}` over `k`. -/
abbrev HHChain (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R] (n : ℕ) :
    Type (max u v) :=
  PiTensorProduct k (fun _ : Fin (n + 1) => R)

section HochschildComplex

/-- Underlying tuple operation for the `i`-th Hochschild face map `d_i : C_{n+1}(R) → C_n(R)`. -/
def faceTuple (R : Type v) [Ring R] (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R) :
    Fin (n + 1) → R :=
  if i.val < n + 1 then
    fun j =>
      if j.val < i.val then x (Fin.castSucc j)
      else if j.val = i.val then x (Fin.castSucc j) * x j.succ
      else x j.succ
  else
    fun j =>
      if j.val = 0 then x (Fin.last (n + 1)) * x 0
      else x (Fin.castSucc j)

variable (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R]

/-- Updating a single coordinate in `faceTuple` updates one output coordinate via a linear map. -/
theorem exists_faceTuple_update (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R)
    (p : Fin (n + 2)) [inst : DecidableEq (Fin (n + 2))] :
    ∃ (q : Fin (n + 1)) (L : R →ₗ[k] R),
      ∀ w : R, faceTuple R n i (Function.update x p w) =
        Function.update (faceTuple R n i x) q (L w) := by
  have hdec : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
  subst hdec
  by_cases hi : i.val < n + 1
  · by_cases hp1 : p.val < i.val
    · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun w => funext fun j => ?_⟩
      by_cases hjq : j = ⟨p.val, by omega⟩
      · subst hjq
        have hcast : (⟨p.val, by omega⟩ : Fin (n + 1)).castSucc = p := Fin.ext rfl
        simp only [faceTuple, hi, hp1, ↓reduceIte, Function.update_self, LinearMap.id_apply, hcast]
      · have hne1 : j.castSucc ≠ p := fun h => hjq (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Function.update_of_ne hjq]
        simp only [faceTuple, hi, ↓reduceIte]
        by_cases hlt : j.val < i.val
        · simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
        · have hne2 : j.succ ≠ p := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          by_cases heq : j.val = i.val
          · simp only [heq, ↓reduceIte, Function.update_of_ne hne1, Function.update_of_ne hne2]
          · simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
    · by_cases hp2 : p.val = i.val
      · let q : Fin (n + 1) := ⟨i.val, hi⟩
        refine ⟨q, LinearMap.mulRight k (x q.succ), fun w => funext fun j => ?_⟩
        by_cases hjq : j = q
        · subst hjq
          have hcast : q.castSucc = p := Fin.ext hp2.symm
          have hne : q.succ ≠ p := fun h => by
            have := congrArg Fin.val h; simp [q] at this; omega
          simp only [faceTuple, hi, q, lt_irrefl, ↓reduceIte, Function.update_self,
            LinearMap.mulRight_apply]
          change Function.update x p w q.castSucc * Function.update x p w q.succ = w * x q.succ
          rw [hcast, Function.update_self, Function.update_of_ne hne]
        · rw [Function.update_of_ne hjq]
          simp only [faceTuple, hi, ↓reduceIte]
          have hne1 : j.castSucc ≠ p := fun h => hjq (Fin.ext (by
            have := congrArg Fin.val h; simp [q] at *; omega))
          by_cases hlt : j.val < i.val
          · simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
          · by_cases heq : j.val = i.val
            · exact absurd (Fin.ext heq) hjq
            · have hne2 : j.succ ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
      · by_cases hp3 : p.val = i.val + 1
        · let q : Fin (n + 1) := ⟨i.val, hi⟩
          refine ⟨q, LinearMap.mulLeft k (x q.castSucc), fun w => funext fun j => ?_⟩
          by_cases hjq : j = q
          · subst hjq
            have hsucc : q.succ = p := Fin.ext hp3.symm
            have hne : q.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; simp [q] at this; omega
            simp only [faceTuple, hi, q, lt_irrefl, ↓reduceIte, Function.update_self,
              LinearMap.mulLeft_apply]
            change Function.update x p w q.castSucc * Function.update x p w q.succ =
              x q.castSucc * w
            rw [hsucc, Function.update_self, Function.update_of_ne hne]
          · rw [Function.update_of_ne hjq]
            simp only [faceTuple, hi, ↓reduceIte]
            by_cases hlt : j.val < i.val
            · have hne1 : j.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
            · by_cases heq : j.val = i.val
              · exact absurd (Fin.ext heq) hjq
              · have hne2 : j.succ ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
        · let q : Fin (n + 1) := ⟨p.val - 1, by omega⟩
          refine ⟨q, LinearMap.id, fun w => funext fun j => ?_⟩
          by_cases hjq : j = q
          · subst hjq
            have h1 : ¬ (q.val < i.val) := by simp [q]; omega
            have h2 : q.val ≠ i.val := by simp [q]; omega
            have hsucc : q.succ = p := Fin.ext (by simp [q]; omega)
            simp only [faceTuple, hi, h1, h2, ↓reduceIte, Function.update_self, LinearMap.id_apply,
              hsucc]
          · rw [Function.update_of_ne hjq]
            simp only [faceTuple, hi, ↓reduceIte]
            have hne2 : j.succ ≠ p := fun h => hjq (Fin.ext (by
              have := congrArg Fin.val h; simp [q] at *; omega))
            by_cases hlt : j.val < i.val
            · have hne1 : j.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp only [hlt, ↓reduceIte, Function.update_of_ne hne1]
            · by_cases heq : j.val = i.val
              · have hne1 : j.castSucc ≠ p := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                simp only [heq, ↓reduceIte, Function.update_of_ne hne1,
                  Function.update_of_ne hne2]
              · simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne2]
  · by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, LinearMap.mulLeft k (x (Fin.last (n + 1))), fun w => funext fun j => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        have hne : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := fun h => by
          have := congrArg Fin.val h; simp at this
        simp only [faceTuple, hi, Fin.val_zero, ↓reduceIte, Function.update_self,
          LinearMap.mulLeft_apply, Function.update_of_ne hne]
      · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hne : j.castSucc ≠ (0 : Fin (n + 2)) := fun h =>
          hjv (by simpa using congrArg Fin.val h)
        rw [Function.update_of_ne hj0]
        simp only [faceTuple, hi, hjv, ↓reduceIte, Function.update_of_ne hne]
    · by_cases hplast : p = Fin.last (n + 1)
      · subst hplast
        refine ⟨0, LinearMap.mulRight k (x 0), fun w => funext fun j => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h => by
            have := congrArg Fin.val h; simp at this
          simp only [faceTuple, hi, Fin.val_zero, ↓reduceIte, Function.update_self,
            LinearMap.mulRight_apply, Function.update_of_ne hne]
        · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hne : j.castSucc ≠ Fin.last (n + 1) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hj0]
          simp only [faceTuple, hi, hjv, ↓reduceIte, Function.update_of_ne hne]
      · let q : Fin (n + 1) := ⟨p.val, by
          have : p.val ≠ n + 1 := fun h => hplast (Fin.ext h)
          omega⟩
        refine ⟨q, LinearMap.id, fun w => funext fun j => ?_⟩
        by_cases hjq : j = q
        · subst hjq
          have hqv : q.val ≠ 0 := fun h => hp0 (Fin.ext h)
          have hcast : q.castSucc = p := Fin.ext rfl
          simp only [faceTuple, hi, hqv, ↓reduceIte, Function.update_self, LinearMap.id_apply,
            hcast]
        · rw [Function.update_of_ne hjq]
          simp only [faceTuple, hi, ↓reduceIte]
          by_cases hj0 : j.val = 0
          · have hne0 : (0 : Fin (n + 2)) ≠ p := fun h => hp0 h.symm
            have hnel : Fin.last (n + 1) ≠ p := fun h => hplast h.symm
            simp only [hj0, ↓reduceIte, Function.update_of_ne hne0, Function.update_of_ne hnel]
          · have hne1 : j.castSucc ≠ p := fun h =>
              hjq (Fin.ext (by simpa using congrArg Fin.val h))
            simp only [hj0, ↓reduceIte, Function.update_of_ne hne1]

/-- The `i`-th Hochschild face map `d_i : HHChain k R (n + 1) →ₗ[k] HHChain k R n`. -/
def faceMap (n : ℕ) (i : Fin (n + 2)) : HHChain k R (n + 1) →ₗ[k] HHChain k R n :=
  PiTensorProduct.lift
    { toFun := fun x => tprod k (faceTuple R n i x)
      map_update_add' := fun x p u v => by
        obtain ⟨q, L, hL⟩ := exists_faceTuple_update k R n i x p
        rw [hL, hL, hL, map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun x p c u => by
        obtain ⟨q, L, hL⟩ := exists_faceTuple_update k R n i x p
        rw [hL, hL, map_smul, MultilinearMap.map_update_smul] }

@[simp] theorem faceMap_tprod (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 2) → R) :
    faceMap k R n i (tprod k x) = tprod k (faceTuple R n i x) := by
  simp [faceMap]

/-- Simplicial identity `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem faceTuple_faceTuple (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) (x : Fin (n + 3) → R) :
    faceTuple R n i (faceTuple R (n + 1) j x) =
      faceTuple R n ⟨j.val - 1, by omega⟩ (faceTuple R (n + 1) i.castSucc x) := by
  funext r
  by_cases hj : j.val < n + 2
  · have hi1 : i.val < n + 1 := by omega
    have hi2 : i.val < n + 2 := by omega
    have hj1 : j.val - 1 < n + 1 := by omega
    simp only [faceTuple, Fin.val_castSucc, Fin.val_succ, hi1, hi2, hj, hj1, ↓reduceIte]
    by_cases hri : r.val < i.val
    · have h1 : r.val < j.val - 1 := by omega
      have h2 : r.val < j.val := by omega
      simp only [hri, h1, h2, ↓reduceIte]
    · by_cases hrieq : r.val = i.val
      · by_cases hjis : j.val = i.val + 1
        · have h1 : ¬ (r.val < j.val - 1) := by omega
          have h3 : r.val < j.val := by omega
          have h4 : ¬ (r.val + 1 < j.val) := by omega
          have h6 : ¬ (r.val + 1 < i.val) := by omega
          have h7 : r.val + 1 ≠ i.val := by omega
          simp only [hri, h1, h3, h4, h6, h7, ↓reduceIte]
          simp only [hrieq, hjis, Nat.add_sub_cancel, ↓reduceIte]
          rw [mul_assoc, Fin.succ_castSucc]
        · have h1 : r.val < j.val - 1 := by omega
          have h2 : r.val < j.val := by omega
          have h3 : r.val + 1 < j.val := by omega
          simp only [hri, h1, h2, h3, ↓reduceIte]
          simp only [hrieq, ↓reduceIte]
          congr 1
      · by_cases hrj : r.val < j.val - 1
        · have h1 : r.val + 1 < j.val := by omega
          simp only [hri, hrieq, hrj, h1, ↓reduceIte]
          exact congrArg x (Fin.ext (by simp))
        · by_cases hrjeq : r.val = j.val - 1
          · have h1 : ¬ (r.val + 1 < j.val) := by omega
            have h3 : ¬ (r.val + 1 < i.val) := by omega
            have h4 : r.val + 1 ≠ i.val := by omega
            have hjr : j.val - 1 + 1 = j.val := by omega
            simp only [hri, hrieq, hrj, h1, h3, h4, ↓reduceIte]
            simp only [hrjeq, hjr, ↓reduceIte, Fin.succ_castSucc]
          · have h1 : ¬ (r.val + 1 < j.val) := by omega
            have h2 : r.val + 1 ≠ j.val := by omega
            have h3 : ¬ (r.val + 1 < i.val) := by omega
            have h4 : r.val + 1 ≠ i.val := by omega
            simp only [hri, hrieq, hrj, hrjeq, h1, h2, h3, h4, ↓reduceIte]
  · have hjval : j.val = n + 2 := by omega
    have hj1 : ¬ (j.val - 1 < n + 1) := by omega
    have hi2 : i.val < n + 2 := by omega
    by_cases hi1 : i.val < n + 1
    · simp only [faceTuple, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero,
        hi1, hi2, hj, hj1, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · by_cases hi0 : i.val = 0
        · have h1 : ¬ (r.val < i.val) := by omega
          have h3 : r.val + 1 ≠ 0 := by omega
          have h4 : ¬ (n + 1 < i.val) := by omega
          have h5 : n + 1 ≠ i.val := by omega
          have h6 : ¬ (0 < i.val) := by omega
          have h7 : (0 : ℕ) = i.val := by omega
          simp only [h1, h3, h4, h5, h6, ↓reduceIte]
          simp only [hr0, h7, ↓reduceIte]
          rw [mul_assoc]
          congr 1
          congr 1
          exact congrArg x (Fin.ext (by simp [hr0]))
        · have h1 : r.val < i.val := by omega
          have h2 : ¬ (n + 1 < i.val) := by omega
          have h3 : n + 1 ≠ i.val := by omega
          have h4 : 0 < i.val := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          simp only [hr0, ↓reduceIte]
          congr 1
      · by_cases hri : r.val < i.val
        · simp only [hr0, hri, ↓reduceIte]
        · by_cases hrieq : r.val = i.val
          · have h1 : r.val + 1 ≠ 0 := by omega
            simp only [hr0, hri, h1, ↓reduceIte]
            simp only [hrieq, ↓reduceIte]
            congr 1
          · have h1 : r.val + 1 ≠ 0 := by omega
            simp only [hr0, hri, hrieq, h1, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp))
    · have hival : i.val = n + 1 := by omega
      simp only [faceTuple, Fin.val_castSucc, Fin.val_last, Fin.val_zero,
        hi1, hi2, hj, hj1, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · have h1 : n + 1 ≠ 0 := by omega
        have h2 : ¬ (n + 1 < i.val) := by omega
        have h3 : n + 1 = i.val := by omega
        have h4 : 0 < i.val := by omega
        simp only [h1, h2, h4, ↓reduceIte]
        simp only [hr0, h3, ↓reduceIte]
        rw [mul_assoc]
        congr 1
      · have h1 : r.val < i.val := by omega
        simp only [hr0, h1, ↓reduceIte]

theorem faceMap_comp_faceMap (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) :
    (faceMap k R n i).comp (faceMap k R (n + 1) j) =
      (faceMap k R n ⟨j.val - 1, by omega⟩).comp (faceMap k R (n + 1) i.castSucc) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, faceMap_tprod]
  rw [faceTuple_faceTuple R n i j hij x]

/-- The Hochschild boundary `b_n = ∑ i, (-1)^i • d_i : HHChain k R (n + 1) →ₗ[k] HHChain k R n`. -/
def hhBoundary (n : ℕ) : HHChain k R (n + 1) →ₗ[k] HHChain k R n :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • faceMap k R n i

theorem hhBoundary_apply (n : ℕ) (x : HHChain k R (n + 1)) :
    hhBoundary k R n x = ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • faceMap k R n i x := by
  simp [hhBoundary, LinearMap.sum_apply]

/-- `b_n ∘ b_{n+1} = 0` via the simplicial identities. -/
theorem hhBoundary_comp_hhBoundary (n : ℕ) :
    (hhBoundary k R n).comp (hhBoundary k R (n + 1)) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hhBoundary_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let S : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ
  have hS : (Finset.univ : Finset (Fin (n + 2))) ×ˢ (Finset.univ : Finset (Fin (n + 3))) = S :=
    Finset.univ_product_univ
  rw [hS]
  let Slt := S.filter (fun p => p.fst.val < p.snd.val)
  let Sge := S.filter (fun p => ¬ p.fst.val < p.snd.val)
  have hsplit : ∑ p ∈ S, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
      faceMap k R n p.fst (faceMap k R (n + 1) p.snd x) =
      (∑ p ∈ Slt, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) +
      (∑ p ∈ Sge, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.fst.val < p.snd.val) _).symm
  rw [hsplit]
  suffices hbij :
      ∑ p ∈ Slt, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x) =
      -(∑ p ∈ Sge, ((-1 : k) ^ (p.snd : ℕ) * (-1 : k) ^ (p.fst : ℕ)) •
        faceMap k R n p.fst (faceMap k R (n + 1) p.snd x)) by
    rw [hbij, neg_add_cancel]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp => (⟨p.snd.val - 1, by
        have := (Finset.mem_filter.mp hp).right; omega⟩, p.fst.castSucc))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.fst.val < p.snd.val := (Finset.mem_filter.mp hp).right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.fst.val < p₁.snd.val := (Finset.mem_filter.mp hp₁).right
    have h2 : p₂.fst.val < p₂.snd.val := (Finset.mem_filter.mp hp₂).right
    have ha := congrArg (fun q => q.fst.val) heq
    have hb := congrArg (fun q => q.snd.val) heq
    simp at ha hb
    ext <;> omega
  · intro q hq
    have hge : ¬ q.fst.val < q.snd.val := (Finset.mem_filter.mp hq).right
    refine ⟨(⟨q.snd.val, by omega⟩, q.fst.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp; omega⟩, ?_⟩
    ext <;> simp
  · intro p hp
    have hlt : p.fst.val < p.snd.val := (Finset.mem_filter.mp hp).right
    have hcomp := LinearMap.congr_fun (faceMap_comp_faceMap k R n p.fst p.snd hlt) x
    simp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, ← neg_smul]
    congr 1
    have hp2 : p.snd.val = (p.snd.val - 1) + 1 := by omega
    have hpow : (-1 : k) ^ (p.snd : ℕ) = (-1 : k) ^ ((p.snd.val - 1) + 1) :=
      congrArg (fun t => (-1 : k) ^ t) hp2
    dsimp only
    simp only [Fin.val_castSucc]
    rw [hpow, pow_succ]
    ring

/-- Hochschild cycles in degree `n`: `⊤` in degree `0`, `ker (hhBoundary n)` in degree `n + 1`. -/
def hhCycles : (n : ℕ) → Submodule k (HHChain k R n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (hhBoundary k R n)

/-- Hochschild boundaries in degree `n`: `range (hhBoundary n)`. -/
def hhBoundaries (n : ℕ) : Submodule k (HHChain k R n) :=
  LinearMap.range (hhBoundary k R n)

theorem hhBoundaries_le_hhCycles (n : ℕ) : hhBoundaries k R n ≤ hhCycles k R n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    change hhBoundary k R m (hhBoundary k R (m + 1) x) = 0
    have h := LinearMap.congr_fun (hhBoundary_comp_hhBoundary k R m) x
    simpa using h

/-- Hochschild boundaries viewed as a submodule of Hochschild cycles. -/
def hhBoundariesInCycles (n : ℕ) : Submodule k (hhCycles k R n) :=
  (hhBoundaries k R n).comap (hhCycles k R n).subtype

/-- Degree-`n` Hochschild homology `HH_n(R) = Z_n(R) / B_n(R)`. -/
abbrev HH (n : ℕ) : Type (max u v) :=
  hhCycles k R n ⧸ hhBoundariesInCycles k R n

end HochschildComplex

section ChainMapsAndHomotopy

variable {k : Type u} [CommRing k]
variable {R : Type v} {S : Type w} {U : Type*}
variable [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring U] [Algebra k U]

/-- A chain map between Hochschild chain complexes over `k`. -/
structure HHChainMap (k : Type u) (R : Type v) (S : Type w)
    [CommRing k] [Ring R] [Algebra k R] [Ring S] [Algebra k S] where
  /-- Degree-`n` component map. -/
  f : ∀ n : ℕ, HHChain k R n →ₗ[k] HHChain k S n
  /-- Commutation with Hochschild boundary. -/
  comm : ∀ n : ℕ, (hhBoundary k S n).comp (f (n + 1)) = (f n).comp (hhBoundary k R n)

@[ext] theorem HHChainMap.ext {φ ψ : HHChainMap k R S} (h : ∀ n, φ.f n = ψ.f n) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  exact funext h

/-- Identity Hochschild chain map. -/
def HHChainMap.id (k : Type u) (R : Type v) [CommRing k] [Ring R] [Algebra k R] :
    HHChainMap k R R where
  f _ := LinearMap.id
  comm _ := rfl

/-- Composition of Hochschild chain maps. -/
def HHChainMap.comp (g : HHChainMap k S U) (f : HHChainMap k R S) : HHChainMap k R U where
  f n := (g.f n).comp (f.f n)
  comm n := by
    rw [← LinearMap.comp_assoc, g.comm n, LinearMap.comp_assoc, f.comm n, ← LinearMap.comp_assoc]

/-- Sum of two Hochschild chain maps. -/
def HHChainMap.add (f g : HHChainMap k R S) : HHChainMap k R S where
  f n := f.f n + g.f n
  comm n := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    have hf := LinearMap.congr_fun (f.comm n) x
    have hg := LinearMap.congr_fun (g.comm n) x
    simp only [LinearMap.comp_apply] at hf hg
    rw [hf, hg]

/-- A Hochschild chain map preserves cycles. -/
def hhCyclesMap (φ : HHChainMap k R S) (n : ℕ) :
    hhCycles k R n →ₗ[k] hhCycles k S n :=
  LinearMap.codRestrict (hhCycles k S n) ((φ.f n).comp (hhCycles k R n).subtype) fun z => by
    cases n with
    | zero => trivial
    | succ m =>
      change hhBoundary k S m (φ.f (m + 1) z.val) = 0
      have h := LinearMap.congr_fun (φ.comm m) z.val
      simp only [LinearMap.comp_apply] at h
      rw [h]
      have hz : hhBoundary k R m z.val = 0 := z.property
      rw [hz, map_zero]

/-- Induced map on degree-`n` Hochschild homology from a chain map. -/
def hhHomologyOfChainMap (φ : HHChainMap k R S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  Submodule.mapQ (hhBoundariesInCycles k R n) (hhBoundariesInCycles k S n) (hhCyclesMap φ n)
    (by
      rintro z ⟨x, hx⟩
      change φ.f n z.val ∈ hhBoundaries k S n
      refine ⟨φ.f (n + 1) x, ?_⟩
      have h := LinearMap.congr_fun (φ.comm n) x
      simp only [LinearMap.comp_apply] at h
      rw [h]
      exact congrArg (φ.f n) hx)

@[simp] theorem hhHomologyOfChainMap_mk (φ : HHChainMap k R S) (n : ℕ) (z : hhCycles k R n) :
    hhHomologyOfChainMap φ n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (hhCyclesMap φ n z) := rfl

theorem hhHomologyOfChainMap_id (n : ℕ) :
    hhHomologyOfChainMap (HHChainMap.id k R) n = LinearMap.id := by
  ext z; rfl

theorem hhHomologyOfChainMap_comp (ψ : HHChainMap k S U) (φ : HHChainMap k R S) (n : ℕ) :
    hhHomologyOfChainMap (ψ.comp φ) n =
      (hhHomologyOfChainMap ψ n).comp (hhHomologyOfChainMap φ n) := by
  ext z; rfl

theorem hhHomologyOfChainMap_add (φ ψ : HHChainMap k R S) (n : ℕ) :
    hhHomologyOfChainMap (φ.add ψ) n =
      hhHomologyOfChainMap φ n + hhHomologyOfChainMap ψ n := by
  ext z
  change Submodule.Quotient.mk (hhCyclesMap (φ.add ψ) n z) =
    Submodule.Quotient.mk (hhCyclesMap φ n z) + Submodule.Quotient.mk (hhCyclesMap ψ n z)
  rw [← Submodule.Quotient.mk_add]
  rfl

/-- Chain-homotopic Hochschild chain maps induce the same map on `HH k _ n`. -/
theorem hhHomologyOfChainMap_eq_of_homotopy (φ ψ : HHChainMap k R S)
    (h : ∀ n : ℕ, HHChain k R n →ₗ[k] HHChain k S (n + 1))
    (hzero : (hhBoundary k S 0).comp (h 0) = φ.f 0 - ψ.f 0)
    (hsucc : ∀ n : ℕ,
      (hhBoundary k S (n + 1)).comp (h (n + 1)) + (h n).comp (hhBoundary k R n) =
        φ.f (n + 1) - ψ.f (n + 1))
    (n : ℕ) :
    hhHomologyOfChainMap φ n = hhHomologyOfChainMap ψ n := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hhHomologyOfChainMap_mk,
    Submodule.Quotient.eq]
  change (φ.f n z.val - ψ.f n z.val) ∈ hhBoundaries k S n
  cases n with
  | zero =>
    refine ⟨h 0 z.val, ?_⟩
    have h0 := LinearMap.congr_fun hzero z.val
    simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h0
  | succ m =>
    refine ⟨h (m + 1) z.val, ?_⟩
    have hm := LinearMap.congr_fun (hsucc m) z.val
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hm
    have hz : hhBoundary k R m z.val = 0 := z.property
    rw [hz, map_zero, add_zero] at hm
    exact hm

/-- Hochschild chain map induced by a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) : HHChain k R n →ₗ[k] HHChain k S n :=
  PiTensorProduct.map (fun _ => f.toLinearMap)

@[simp] theorem hhMapNonUnital_tprod (f : R →ₙₐ[k] S) (n : ℕ) (x : Fin (n + 1) → R) :
    hhMapNonUnital f n (tprod k x) = tprod k (fun i => f (x i)) := by
  simp [hhMapNonUnital]

theorem faceMap_comp_hhMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) (i : Fin (n + 2)) :
    (faceMap k S n i).comp (hhMapNonUnital f (n + 1)) =
      (hhMapNonUnital f n).comp (faceMap k R n i) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hhMapNonUnital_tprod,
    faceMap_tprod]
  congr 1
  funext j
  by_cases hi : i.val < n + 1
  · simp only [faceTuple, hi, ↓reduceIte]
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte]
    · by_cases heq : j.val = i.val
      · simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte, map_mul]
      · simp only [hlt, heq, ↓reduceIte]
  · simp only [faceTuple, hi, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, map_mul]
    · simp only [hj0, ↓reduceIte]

/-- `HHChainMap` induced by a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhChainMapNonUnital (f : R →ₙₐ[k] S) : HHChainMap k R S where
  f := hhMapNonUnital f
  comm n := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, hhBoundary_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h := LinearMap.congr_fun (faceMap_comp_hhMapNonUnital f n i) x
    simpa [LinearMap.comp_apply] using h

/-- Induced map on `HH k _ n` from a non-unital `k`-algebra homomorphism `f : R →ₙₐ[k] S`. -/
def hhHomologyMapNonUnital (f : R →ₙₐ[k] S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  hhHomologyOfChainMap (hhChainMapNonUnital f) n

/-- Hochschild chain map induced by a unital `k`-algebra homomorphism `f : R →ₐ[k] S`. -/
def hhMap (f : R →ₐ[k] S) (n : ℕ) : HHChain k R n →ₗ[k] HHChain k S n :=
  hhMapNonUnital f.toNonUnitalAlgHom n

@[simp] theorem hhMap_tprod (f : R →ₐ[k] S) (n : ℕ) (x : Fin (n + 1) → R) :
    hhMap f n (tprod k x) = tprod k (fun i => f (x i)) :=
  hhMapNonUnital_tprod f.toNonUnitalAlgHom n x

/-- `HHChainMap` induced by a unital `k`-algebra homomorphism `f : R →ₐ[k] S`. -/
def hhChainMap (f : R →ₐ[k] S) : HHChainMap k R S :=
  hhChainMapNonUnital f.toNonUnitalAlgHom

/-- Functorial map on Hochschild homology induced by `f : R →ₐ[k] S`. -/
def hhHomologyMap (f : R →ₐ[k] S) (n : ℕ) : HH k R n →ₗ[k] HH k S n :=
  hhHomologyOfChainMap (hhChainMap f) n

theorem hhMap_id (n : ℕ) : hhMap (AlgHom.id k R) n = LinearMap.id := by
  apply PiTensorProduct.ext
  ext x
  simp [hhMap]

theorem hhMap_comp (g : S →ₐ[k] U) (f : R →ₐ[k] S) (n : ℕ) :
    hhMap (g.comp f) n = (hhMap g n).comp (hhMap f n) := by
  apply PiTensorProduct.ext
  ext x
  simp [hhMap]

theorem hhMapNonUnital_zero (n : ℕ) :
    hhMapNonUnital (0 : R →ₙₐ[k] S) n = 0 := by
  apply PiTensorProduct.ext; ext x
  simp only [LinearMap.compMultilinearMap_apply, hhMapNonUnital_tprod, LinearMap.zero_apply]
  exact MultilinearMap.map_coord_zero (tprod k) 0 rfl

theorem hhHomologyMapNonUnital_zero (n : ℕ) :
    hhHomologyMapNonUnital (0 : R →ₙₐ[k] S) n = 0 := by
  ext z
  change Submodule.Quotient.mk (hhCyclesMap (hhChainMapNonUnital (0 : R →ₙₐ[k] S)) n z) = 0
  have hz : hhCyclesMap (hhChainMapNonUnital (0 : R →ₙₐ[k] S)) n z = 0 := by
    apply Subtype.ext
    change hhMapNonUnital (0 : R →ₙₐ[k] S) n z.val = 0
    rw [hhMapNonUnital_zero]; rfl
  rw [hz, Submodule.Quotient.mk_zero]

theorem hhHomologyMap_id (n : ℕ) : hhHomologyMap (AlgHom.id k R) n = LinearMap.id := by
  have h : hhChainMap (AlgHom.id k R) = HHChainMap.id k R :=
    HHChainMap.ext (hhMap_id (k := k) (R := R))
  rw [hhHomologyMap, h, hhHomologyOfChainMap_id]

theorem hhHomologyMap_comp (g : S →ₐ[k] U) (f : R →ₐ[k] S) (n : ℕ) :
    hhHomologyMap (g.comp f) n = (hhHomologyMap g n).comp (hhHomologyMap f n) := by
  have h : hhChainMap (g.comp f) = (hhChainMap g).comp (hhChainMap f) :=
    HHChainMap.ext (hhMap_comp g f)
  rw [hhHomologyMap, h, hhHomologyOfChainMap_comp]; rfl

theorem hhHomologyMapNonUnital_comp (g : S →ₙₐ[k] U) (f : R →ₙₐ[k] S) (n : ℕ) :
    hhHomologyMapNonUnital (g.comp f) n =
      (hhHomologyMapNonUnital g n).comp (hhHomologyMapNonUnital f n) := by
  have h : hhChainMapNonUnital (g.comp f) =
      (hhChainMapNonUnital g).comp (hhChainMapNonUnital f) :=
    HHChainMap.ext fun m => by
      apply PiTensorProduct.ext; ext x
      simp [HHChainMap.comp, hhChainMapNonUnital, hhMapNonUnital]
  rw [hhHomologyMapNonUnital, h, hhHomologyOfChainMap_comp]; rfl

/-- Hochschild homology equivalence induced by a `k`-algebra isomorphism `e : R ≃ₐ[k] S`. -/
def hhHomologyEquiv (e : R ≃ₐ[k] S) (n : ℕ) : HH k R n ≃ₗ[k] HH k S n :=
  LinearEquiv.ofLinearMap (hhHomologyMap e.toAlgHom n) (hhHomologyMap e.symm.toAlgHom n)
    (by rw [← hhHomologyMap_comp, AlgEquiv.comp_symm, hhHomologyMap_id])
    (by rw [← hhHomologyMap_comp, AlgEquiv.symm_comp, hhHomologyMap_id])

@[simp] theorem hhHomologyEquiv_apply (e : R ≃ₐ[k] S) (n : ℕ) (x : HH k R n) :
    hhHomologyEquiv e n x = hhHomologyMap e.toAlgHom n x := rfl

@[simp] theorem hhHomologyEquiv_symm_apply (e : R ≃ₐ[k] S) (n : ℕ) (x : HH k S n) :
    (hhHomologyEquiv e n).symm x = hhHomologyMap e.symm.toAlgHom n x := rfl

end ChainMapsAndHomotopy

end ExoticS4.Hochschild.TriangularSplitting
