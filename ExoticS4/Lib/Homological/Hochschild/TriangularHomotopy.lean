/-
Loday's explicit contracting homotopy on the non-pure Peirce sectors of `HHChain k (TriMat A B M)`
(Loday, Cyclic Homology, Thm. 1.2.15).
-/
module

public import ExoticS4.Lib.Homological.Hochschild.TriangularSectors

/-!
# Explicit Contracting Homotopy for Upper-Triangular Hochschild Chains

Constructs `sectorHomotopy`, `triangularHomotopy`, and `fullTriangularHomotopy` inserting `eB` at
the first `(eB, eA)` cyclic jump, contracting `id - (hhMap diagIncl) ∘ (hhMap diagProj)`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 4: Loday's Explicit Contracting Homotopy -/

section InsertAt

/-- Insert an element `e : R` immediately after position `m` in a tuple of length `n + 1`. -/
def insertTuple {R : Type v} (n : ℕ) (m : Fin (n + 1)) (e : R) (x : Fin (n + 1) → R) :
    Fin (n + 2) → R :=
  fun r =>
    if h1 : r.val ≤ m.val then x ⟨r.val, by omega⟩
    else if r.val = m.val + 1 then e
    else x ⟨r.val - 1, by omega⟩

theorem insertTuple_update {R : Type v} (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (p : Fin (n + 1)) (w : R) [inst : DecidableEq (Fin (n + 1))] :
    insertTuple n m e (Function.update x p w) =
      Function.update (insertTuple n m e x)
        (if p.val ≤ m.val then Fin.castSucc p else p.succ) w := by
  have hdec : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
  subst hdec
  funext r
  let q : Fin (n + 2) := if p.val ≤ m.val then Fin.castSucc p else p.succ
  change insertTuple n m e (Function.update x p w) r = Function.update (insertTuple n m e x) q w r
  by_cases hrq : r = q
  · subst hrq
    rw [Function.update_self]
    by_cases hpm : p.val ≤ m.val
    · have hq : q = Fin.castSucc p := by simp [q, hpm]
      rw [hq]
      simp only [insertTuple, Fin.val_castSucc, hpm, ↓reduceDIte]
      have hp : (⟨p.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext rfl
      rw [hp, Function.update_self]
    · have hq : q = p.succ := by simp [q, hpm]
      rw [hq]
      have h1 : ¬ (p.succ.val ≤ m.val) := by simp; omega
      have h2 : p.succ.val ≠ m.val + 1 := by simp; omega
      simp only [insertTuple, h1, h2, ↓reduceDIte, ↓reduceIte]
      have hp : (⟨p.succ.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by simp)
      rw [hp, Function.update_self]
  · rw [Function.update_of_ne hrq]
    simp only [insertTuple]
    by_cases h1 : r.val ≤ m.val
    · simp only [h1, ↓reduceDIte]
      have hne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := by
        intro heq
        have hrv : r.val = p.val := congrArg Fin.val heq
        have hpm : p.val ≤ m.val := by omega
        apply hrq
        ext; simp [q, hpm, hrv]
      rw [Function.update_of_ne hne]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : r.val = m.val + 1
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        have hne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := by
          intro heq
          have hrv : r.val - 1 = p.val := congrArg Fin.val heq
          have hpm : ¬ p.val ≤ m.val := by omega
          apply hrq
          ext; simp [q, hpm]; omega
        rw [Function.update_of_ne hne]

variable {k : Type u} {R : Type v} [CommRing k] [Ring R] [Algebra k R]

/-- Linear map inserting `e : R` immediately after position `m` in `HHChain k R n`. -/
def insertAt (n : ℕ) (m : Fin (n + 1)) (e : R) :
    HHChain k R n →ₗ[k] HHChain k R (n + 1) :=
  PiTensorProduct.lift
    { toFun := fun x => tprod k (insertTuple n m e x)
      map_update_add' := fun x p u v => by
        rw [insertTuple_update, insertTuple_update, insertTuple_update,
          MultilinearMap.map_update_add]
      map_update_smul' := fun x p c u => by
        rw [insertTuple_update, insertTuple_update, MultilinearMap.map_update_smul] }

@[simp] theorem insertAt_tprod (n : ℕ) (m : Fin (n + 1)) (e : R) (x : Fin (n + 1) → R) :
    insertAt (k := k) n m e (tprod k x) = tprod k (insertTuple n m e x) := by
  simp [insertAt]

theorem faceTuple_insertTuple_eq (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (hxe : x m * e = x m) :
    faceTuple R n m.castSucc (insertTuple n m e x) = x := by
  funext r
  have hm : m.val < n + 1 := m.isLt
  simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hm, ↓reduceIte]
  by_cases hlt : r.val < m.val
  · have hle : r.val ≤ m.val := le_of_lt hlt
    simp only [hlt, hle, ↓reduceIte, ↓reduceDIte]
  · by_cases heq : r.val = m.val
    · have hrm : r = m := Fin.ext heq
      subst hrm
      have h1 : r.val ≤ r.val := le_refl _
      have h2 : ¬ (r.val + 1 ≤ r.val) := by omega
      simp only [lt_irrefl, h1, h2, ↓reduceIte, ↓reduceDIte]
      exact hxe
    · have h1 : ¬ (r.val + 1 ≤ m.val) := by omega
      have h2 : r.val + 1 ≠ m.val + 1 := by omega
      simp only [hlt, heq, h1, h2, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))

theorem faceMap_insertAt_succ_eq_zero (n : ℕ) (m : Fin (n + 1)) (e : R)
    (x : Fin (n + 1) → R) (hex : e * x (nextFin m) = 0) :
    faceMap k R n m.succ (insertAt (k := k) n m e (tprod k x)) = 0 := by
  rw [insertAt_tprod, faceMap_tprod]
  by_cases hm : m.val < n
  · have hms : m.val + 1 < n + 1 := by omega
    let q : Fin (n + 1) := ⟨m.val + 1, by omega⟩
    refine MultilinearMap.map_coord_zero (tprod k) q ?_
    have h1 : ¬ (m.val + 1 ≤ m.val) := by omega
    have h2 : ¬ (m.val + 1 + 1 ≤ m.val) := by omega
    have h3 : m.val + 1 + 1 ≠ m.val + 1 := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, q, hms, lt_irrefl,
      h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨m.val + 1 + 1 - 1, by omega⟩ : Fin (n + 1)) = nextFin m := by
      ext; simp [nextFin_lt hm]
    rw [hidx]; exact hex
  · have hmlast : m = Fin.last n := Fin.ext (by simp; omega)
    subst hmlast
    have hms : ¬ (n + 1 < n + 1) := lt_irrefl _
    refine MultilinearMap.map_coord_zero (tprod k) 0 ?_
    have h1 : ¬ (n + 1 ≤ n) := by omega
    have h2 : 0 ≤ n := Nat.zero_le _
    simp only [faceTuple, insertTuple, Fin.val_succ, Fin.val_last, Fin.val_zero, hms, h1, h2,
      ↓reduceIte, ↓reduceDIte]
    have hidx : (⟨0, by omega⟩ : Fin (n + 1)) = nextFin (Fin.last n) := by
      rw [nextFin_last]; rfl
    rw [hidx]; exact hex

theorem faceTuple_insertTuple_lt (n : ℕ) (m j : Fin (n + 2)) (e : R)
    (hjm : j.val < m.val) (x : Fin (n + 2) → R) :
    faceTuple R (n + 1) j.castSucc (insertTuple (n + 1) m e x) =
      insertTuple n ⟨m.val - 1, by omega⟩ e (faceTuple R n j x) := by
  funext r
  have hj1 : j.val < n + 1 := by omega
  have hj2 : j.val < n + 2 := by omega
  simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceIte]
  by_cases hr1 : r.val < j.val
  · have hrle : r.val ≤ m.val - 1 := by omega
    have hrc : r.val ≤ m.val := by omega
    simp only [hr1, hrle, hrc, ↓reduceIte, ↓reduceDIte]
    rfl
  · by_cases hr2 : r.val = j.val
    · have hrle : r.val ≤ m.val - 1 := by omega
      have hrc : r.val ≤ m.val := by omega
      have hrs : r.val + 1 ≤ m.val := by omega
      simp only [hr1, hrle, hrc, hrs, ↓reduceIte, ↓reduceDIte]
      simp only [hr2, ↓reduceIte]
      rfl
    · by_cases hrm1 : r.val ≤ m.val - 1
      · have hrs : r.val + 1 ≤ m.val := by omega
        simp only [hr1, hr2, hrm1, hrs, ↓reduceIte, ↓reduceDIte]
        rfl
      · by_cases hrm2 : r.val = (m.val - 1) + 1
        · have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
          have hrs2 : r.val + 1 = m.val + 1 := by omega
          simp only [hr1, hr2, hrm1, hrs1, ↓reduceIte, ↓reduceDIte]
          simp only [hrs2, ↓reduceIte]
          simp only [hrm2, ↓reduceIte]
        · have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
          have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
          have hngt : ¬ (r.val - 1 < j.val) := by omega
          have hneq : r.val - 1 ≠ j.val := by omega
          simp only [hr1, hr2, hrm1, hrm2, hrs1, hrs2, hngt, hneq, ↓reduceIte, ↓reduceDIte]
          exact congrArg x (Fin.ext (by dsimp; omega))

theorem faceTuple_insertTuple_gt (n : ℕ) (m j : Fin (n + 2)) (e : R)
    (hmj : m.val < j.val) (x : Fin (n + 2) → R) :
    faceTuple R (n + 1) j.succ (insertTuple (n + 1) m e x) =
      insertTuple n ⟨m.val, by omega⟩ e (faceTuple R n j x) := by
  funext r
  by_cases hj1 : j.val < n + 1
  · have hj2 : j.val + 1 < n + 2 := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceIte]
    by_cases hrm : r.val ≤ m.val
    · have hlt1 : r.val < j.val + 1 := by omega
      have hlt2 : r.val < j.val := by omega
      simp only [hrm, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
      rfl
    · by_cases hrm1 : r.val = m.val + 1
      · have hlt1 : r.val < j.val + 1 := by omega
        simp only [hrm, hlt1, ↓reduceIte, ↓reduceDIte]
        simp only [hrm1, ↓reduceIte]
      · by_cases hr1 : r.val < j.val + 1
        · have hr1' : r.val - 1 < j.val := by omega
          simp only [hrm, hrm1, hr1, hr1', ↓reduceIte, ↓reduceDIte]
          rfl
        · by_cases hr2 : r.val = j.val + 1
          · have hr1' : ¬ (r.val - 1 < j.val) := by omega
            have hr2' : r.val - 1 = j.val := by omega
            have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
            have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
            simp only [hrm, hrm1, hr1, hr1', hrs1, hrs2, ↓reduceIte, ↓reduceDIte]
            simp only [hr2', ↓reduceIte]
            simp only [hr2, ↓reduceIte]
            congr 1
          · have hr1' : ¬ (r.val - 1 < j.val) := by omega
            have hr2' : r.val - 1 ≠ j.val := by omega
            have hrs1 : ¬ (r.val + 1 ≤ m.val) := by omega
            have hrs2 : r.val + 1 ≠ m.val + 1 := by omega
            simp only [hrm, hrm1, hr1, hr2, hr1', hr2', hrs1, hrs2, ↓reduceIte, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp; omega))
  · have hjval : j.val = n + 1 := by omega
    have hj2 : ¬ (j.val + 1 < n + 2) := by omega
    simp only [faceTuple, insertTuple, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero,
      hj1, hj2, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have h0m : 0 ≤ m.val := Nat.zero_le _
      have hl1 : ¬ (n + 2 ≤ m.val) := by omega
      have hl2 : n + 2 ≠ m.val + 1 := by omega
      simp only [hr0, h0m, hl1, hl2, ↓reduceIte, ↓reduceDIte]
      congr 1
    · by_cases hrm : r.val ≤ m.val
      · simp only [hr0, hrm, ↓reduceIte, ↓reduceDIte]
        rfl
      · by_cases hrm1 : r.val = m.val + 1
        · simp only [hr0, hrm, ↓reduceIte, ↓reduceDIte]
          simp only [hrm1, ↓reduceIte]
        · have hr10 : r.val - 1 ≠ 0 := by omega
          simp only [hr0, hrm, hrm1, hr10, ↓reduceIte, ↓reduceDIte]
          rfl

theorem faceMap_comp_insertAt_lt (n : ℕ) (m j : Fin (n + 2)) (e : R) (hjm : j.val < m.val) :
    (faceMap k R (n + 1) j.castSucc).comp (insertAt (k := k) (n + 1) m e) =
      (insertAt (k := k) n ⟨m.val - 1, by omega⟩ e).comp (faceMap k R n j) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertAt_tprod,
    faceMap_tprod]
  rw [faceTuple_insertTuple_lt n m j e hjm x]

theorem faceMap_comp_insertAt_gt (n : ℕ) (m j : Fin (n + 2)) (e : R) (hmj : m.val < j.val) :
    (faceMap k R (n + 1) j.succ).comp (insertAt (k := k) (n + 1) m e) =
      (insertAt (k := k) n ⟨m.val, by omega⟩ e).comp (faceMap k R n j) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insertAt_tprod,
    faceMap_tprod]
  rw [faceTuple_insertTuple_gt n m j e hmj x]

end InsertAt

section SectorHomotopy

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- Sector projection on `HHChain k (TriMat A B M) n` for a sector word `w`. -/
def sectorProj {n : ℕ} (w : Fin (n + 1) → Sector) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) n :=
  PiTensorProduct.map (fun i => Sector.proj (k := k) (w i))

@[simp] theorem sectorProj_tprod {n : ℕ} (w : Fin (n + 1) → Sector)
    (x : Fin (n + 1) → TriMat A B M) :
    sectorProj (k := k) w (tprod k x) = tprod k (fun i => Sector.proj (k := k) (w i) (x i)) := by
  simp [sectorProj]

theorem sectorProj_comp_sectorProj {n : ℕ} (w₁ w₂ : Fin (n + 1) → Sector) :
    (sectorProj (k := k) (A := A) (B := B) (M := M) w₁).comp (sectorProj w₂) =
      if w₁ = w₂ then sectorProj w₁ else 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod]
  by_cases h : w₁ = w₂
  · subst h
    simp only [↓reduceIte, sectorProj_tprod]
    congr 1; funext i
    rw [Sector.proj_proj]; simp
  · simp only [h, ↓reduceIte, LinearMap.zero_apply]
    have hne : ∃ i, w₁ i ≠ w₂ i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine MultilinearMap.map_coord_zero (tprod k) i ?_
    rw [Sector.proj_proj]; simp [hi]

theorem sum_sectorProj (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w =
      LinearMap.id := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.id_apply,
    sectorProj_tprod]
  have hsum := MultilinearMap.map_sum_finset (tprod k)
    (fun i c => Sector.proj (k := k) c (x i))
    (fun _ : Fin (n + 1) => (Finset.univ : Finset Sector))
  rw [Fintype.piFinset_univ] at hsum
  rw [← hsum]
  congr 1; funext i
  exact Sector.sum_proj (k := k) (x i)

theorem faceMap_sectorProj_mismatch {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hneq : (w j).rightIdem ≠ (w (nextFin j)).leftIdem) :
    (faceMap k (TriMat A B M) n j).comp (sectorProj w) = 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod,
    faceMap_tprod, LinearMap.zero_apply]
  by_cases hj : j.val < n + 1
  · let q : Fin (n + 1) := ⟨j.val, hj⟩
    refine MultilinearMap.map_coord_zero (tprod k) q ?_
    simp only [faceTuple, hj, ↓reduceIte, q, lt_irrefl]
    have hcast : Fin.castSucc q = j := Fin.ext rfl
    have hsucc : q.succ = nextFin j := by ext; simp [q, nextFin_lt hj]
    rw [hcast, hsucc]
    exact Sector.proj_mul_proj_eq_zero (k := k) hneq _ _
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    refine MultilinearMap.map_coord_zero (tprod k) 0 ?_
    simp only [faceTuple, hj, Fin.val_zero, ↓reduceIte]
    rw [← hjlast, ← hnext]
    exact Sector.proj_mul_proj_eq_zero (k := k) hneq _ _

theorem sectorProj_faceMap_sectorProj_match {n : ℕ} (w : Fin (n + 2) → Sector)
    (w' : Fin (n + 1) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    (sectorProj (k := k) (A := A) (B := B) (M := M) w').comp
      ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) =
      if w' = mergeWord w j then (faceMap k (TriMat A B M) n j).comp (sectorProj w) else 0 := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sectorProj_tprod,
    faceMap_tprod]
  have hslot : ∀ r : Fin (n + 1),
      Sector.proj (k := k) (w' r)
        (faceTuple (TriMat A B M) n j (fun i => Sector.proj (k := k) (w i) (x i)) r) =
      if w' r = mergeWord w j r then
        faceTuple (TriMat A B M) n j (fun i => Sector.proj (k := k) (w i) (x i)) r
      else 0 := by
    intro r
    by_cases hj : j.val < n + 1
    · simp only [faceTuple, mergeWord, hj, ↓reduceIte]
      by_cases hlt : r.val < j.val
      · simp only [hlt, ↓reduceIte]
        rw [Sector.proj_proj]
        split_ifs with heq
        · rw [heq]
        · rfl
      · by_cases heq : r.val = j.val
        · simp only [hlt, ↓reduceIte]
          simp only [heq, ↓reduceIte]
          have hcast : Fin.castSucc r = j := Fin.ext heq
          have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
          exact Sector.proj_mul_proj_mem (k := k) (by rwa [hcast, hsucc]) _ _
        · simp only [hlt, heq, ↓reduceIte]
          rw [Sector.proj_proj]
          split_ifs with heq'
          · rw [heq']
          · rfl
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      simp only [faceTuple, mergeWord, hj, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        exact Sector.proj_mul_proj_mem (k := k) (by rwa [← hjlast, ← hnext]) _ _
      · simp only [hr0, ↓reduceIte]
        rw [Sector.proj_proj]
        split_ifs with heq'
        · rw [heq']
        · rfl
  by_cases h : w' = mergeWord w j
  · subst h
    simp only [↓reduceIte, LinearMap.comp_apply, sectorProj_tprod, faceMap_tprod]
    congr 1; funext r
    rw [hslot r]; simp
  · simp only [h, ↓reduceIte, LinearMap.zero_apply]
    have hne : ∃ r, w' r ≠ mergeWord w j r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨r, hr⟩ := hne
    refine MultilinearMap.map_coord_zero (tprod k) r ?_
    rw [hslot r]; simp [hr]

/-- Unified explicit sector contracting homotopy for a family of non-pure predicates `P`. -/
def sectorHomotopy (P : ∀ n : ℕ, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)] (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  ∑ w : Fin (n + 1) → Sector,
    if h : P n w ∧ ∃ i, isJump w i then
      ((-1 : k) ^ (firstJump w h.right : ℕ)) •
        (insertAt (k := k) n (firstJump w h.right) TriMat.eB).comp (sectorProj w)
    else 0

theorem sectorHomotopy_comp_sectorProj (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)] (n : ℕ) (w : Fin (n + 1) → Sector) :
    (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp (sectorProj w) =
      if h : P n w ∧ ∃ i, isJump w i then
        ((-1 : k) ^ (firstJump w h.right : ℕ)) •
          (insertAt (k := k) n (firstJump w h.right) TriMat.eB).comp (sectorProj w)
      else 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, sectorHomotopy, LinearMap.sum_apply]
  rw [Finset.sum_eq_single w]
  · split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      have hpp := LinearMap.congr_fun (sectorProj_comp_sectorProj (k := k) (A := A) (B := B)
        (M := M) w w) x
      simp only [LinearMap.comp_apply, ↓reduceIte] at hpp
      rw [hpp]
    · simp
  · intro w' _ hne
    split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      have hpp := LinearMap.congr_fun (sectorProj_comp_sectorProj (k := k) (A := A) (B := B)
        (M := M) w' w) x
      simp only [LinearMap.comp_apply, hne, ↓reduceIte, LinearMap.zero_apply] at hpp
      rw [hpp, map_zero, smul_zero]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ w) hmem

/-- Master contraction theorem at degree `0` for any non-pure sector predicate `P`. -/
theorem sectorHomotopy_contract_zero (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)]
    (hnp : ∀ n w, P n w → ¬ IsPure w) :
    (hhBoundary k (TriMat A B M) 0).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P 0) =
      ∑ w : Fin 1 → Sector, if P 0 w then sectorProj w else 0 := by
  have hcomp : ∀ w : Fin 1 → Sector,
      ((hhBoundary k (TriMat A B M) 0).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P 0)).comp (sectorProj w) =
      if P 0 w then sectorProj w else 0 := by
    intro w
    rw [LinearMap.comp_assoc, sectorHomotopy_comp_sectorProj]
    by_cases hPw : P 0 w
    · have hex : ∃ i, isJump w i := exists_isJump_of_not_isPure (hnp 0 w hPw)
      simp only [hPw, hex, and_self, ↓reduceDIte, ↓reduceIte]
      have hm0 : firstJump w hex = 0 := Fin.ext (by omega)
      have hjump : isJump w 0 := by
        have h := firstJump_isJump hex
        rwa [hm0] at h
      apply PiTensorProduct.ext; ext x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        hhBoundary_apply, sectorProj_tprod, hm0, Fin.val_zero, pow_zero, one_smul]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have h0 : faceMap k (TriMat A B M) 0 0
          (insertAt (k := k) 0 0 TriMat.eB
            (tprod k (fun i => Sector.proj (k := k) (w i) (x i)))) =
          tprod k (fun i => Sector.proj (k := k) (w i) (x i)) := by
        rw [insertAt_tprod, faceMap_tprod]
        congr 1
        exact faceTuple_insertTuple_eq 0 0 TriMat.eB _
          (Sector.proj_mul_eB (k := k) hjump.left (x 0))
      have h1 : faceMap k (TriMat A B M) 0 1
          (insertAt (k := k) 0 0 TriMat.eB
            (tprod k (fun i => Sector.proj (k := k) (w i) (x i)))) = 0 :=
        faceMap_insertAt_succ_eq_zero 0 0 TriMat.eB _
          (Sector.eB_mul_proj (k := k) hjump.right (x (nextFin 0)))
      rw [h0, h1, neg_zero, add_zero]
    · simp only [hPw, false_and, ↓reduceDIte, ↓reduceIte, LinearMap.comp_zero]
  calc
    (hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)
        = ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp LinearMap.id := rfl
    _ = ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp
          (∑ w : Fin 1 → Sector, sectorProj w) := by rw [sum_sectorProj]
    _ = ∑ w : Fin 1 → Sector,
          ((hhBoundary k (TriMat A B M) 0).comp (sectorHomotopy P 0)).comp (sectorProj w) := by
          apply LinearMap.ext; intro x; simp [LinearMap.sum_apply, map_sum]
    _ = ∑ w : Fin 1 → Sector, if P 0 w then sectorProj w else 0 :=
          Finset.sum_congr rfl fun w _ => hcomp w

/-- Split a sum over `Fin (n + 3)` at `m.castSucc` and `m.succ` for `m : Fin (n + 2)`. -/
private theorem fin_sum_split_at {G : Type*} [AddCommGroup G] (n : ℕ) (m : Fin (n + 2))
    (f : Fin (n + 3) → G) :
    ∑ i : Fin (n + 3), f i =
      f m.castSucc + f m.succ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
        if j.val < m.val then f j.castSucc else f j.succ := by
  have hne : m.castSucc ≠ m.succ := fun h => by
    have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
  rw [← add_assoc]
  congr 1
  refine Finset.sum_bij
    (fun i hi =>
      if hlt : i.val < m.val then ⟨i.val, by omega⟩
      else ⟨i.val - 1, by omega⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    have h1 : i ≠ m.succ := (Finset.mem_erase.mp hi).left
    have h2 : i ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).right).left
    have hv1 : i.val ≠ m.val + 1 := fun he => h1 (Fin.ext he)
    have hv2 : i.val ≠ m.val := fun he => h2 (Fin.ext he)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs with hlt <;> intro he <;> have := congrArg Fin.val he <;> simp at this <;> omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have h11 : i₁.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi₁).left (Fin.ext he)
    have h12 : i₁.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi₁).right).left (Fin.ext he)
    have h21 : i₂.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi₂).left (Fin.ext he)
    have h22 : i₂.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).right).left (Fin.ext he)
    have hv := congrArg Fin.val heq
    split_ifs at hv <;> simp at hv <;> ext <;> omega
  · intro j hj
    have hjm : j ≠ m := (Finset.mem_filter.mp hj).right
    have hv : j.val ≠ m.val := fun he => hjm (Fin.ext he)
    by_cases hlt : j.val < m.val
    · refine ⟨j.castSucc, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro he; have := congrArg Fin.val he; simp at this; omega
        · intro he; have := congrArg Fin.val he; simp at this; omega
      · simp [hlt]
    · refine ⟨j.succ, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro he; have := congrArg Fin.val he; simp at this; omega
        · intro he; have := congrArg Fin.val he; simp at this; omega
      · have hnot : ¬ (j.val + 1 < m.val) := by omega
        ext; simp [hnot]
  · intro i hi
    have h1 : i.val ≠ m.val + 1 := fun he => (Finset.mem_erase.mp hi).left (Fin.ext he)
    have h2 : i.val ≠ m.val := fun he =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).right).left (Fin.ext he)
    by_cases hlt : i.val < m.val
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      exact congrArg f (Fin.ext rfl)
    · have hnot : ¬ (i.val - 1 < m.val) := by omega
      simp only [hlt, hnot, ↓reduceDIte, ↓reduceIte]
      exact congrArg f (Fin.ext (by simp; omega))

private theorem sectorHomotopy_comp_faceMap_sectorProj
    (P : ∀ n, (Fin (n + 1) → Sector) → Prop) [∀ n w, Decidable (P n w)]
    (n : ℕ) (w : Fin (n + 2) → Sector) (j : Fin (n + 2)) :
    (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
      ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) =
    if (w j).rightIdem = (w (nextFin j)).leftIdem then
      if h' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r then
        ((-1 : k) ^ (firstJump (mergeWord w j) h'.right : ℕ)) •
          (insertAt (k := k) n (firstJump (mergeWord w j) h'.right) TriMat.eB).comp
            ((faceMap k (TriMat A B M) n j).comp (sectorProj w))
      else 0
    else 0 := by
  by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
  · simp only [hmatch, ↓reduceIte]
    have hproj : (faceMap k (TriMat A B M) n j).comp (sectorProj w) =
        (sectorProj (mergeWord w j)).comp
          ((faceMap k (TriMat A B M) n j).comp (sectorProj w)) := by
      rw [sectorProj_faceMap_sectorProj_match w (mergeWord w j) j hmatch]; simp
    rw [hproj, ← LinearMap.comp_assoc, sectorHomotopy_comp_sectorProj]
    split_ifs with h'
    · rw [LinearMap.smul_comp, LinearMap.comp_assoc, ← hproj]
    · rw [LinearMap.zero_comp]
  · simp only [hmatch, ↓reduceIte, faceMap_sectorProj_mismatch w j hmatch, LinearMap.comp_zero]

/-- Master contraction theorem at degree `n + 1` for any face-closed non-pure predicate `P`. -/
theorem sectorHomotopy_contract_succ (P : ∀ n, (Fin (n + 1) → Sector) → Prop)
    [∀ n w, Decidable (P n w)]
    (hnp : ∀ n w, P n w → ¬ IsPure w)
    (hclosed : ∀ n (w : Fin (n + 2) → Sector) (j : Fin (n + 2)),
      (w j).rightIdem = (w (nextFin j)).leftIdem → (P (n + 1) w ↔ P n (mergeWord w j)))
    (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P (n + 1)) +
      (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
        (hhBoundary k (TriMat A B M) n) =
      ∑ w : Fin (n + 2) → Sector, if P (n + 1) w then sectorProj w else 0 := by
  let lhs : HHChain k (TriMat A B M) (n + 1) →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
    (hhBoundary k (TriMat A B M) (n + 1)).comp (sectorHomotopy P (n + 1)) +
      (sectorHomotopy P n).comp (hhBoundary k (TriMat A B M) n)
  have hcomp : ∀ w : Fin (n + 2) → Sector,
      lhs.comp (sectorProj w) = if P (n + 1) w then sectorProj w else 0 := by
    intro w
    have hsec_hb := sectorHomotopy_comp_faceMap_sectorProj
      (k := k) (A := A) (B := B) (M := M) P n w
    by_cases hPw : P (n + 1) w
    · have hex : ∃ i, isJump w i := exists_isJump_of_not_isPure (hnp (n + 1) w hPw)
      let m := firstJump w hex
      have hjump : isJump w m := firstJump_isJump hex
      simp only [hPw, ↓reduceIte]
      apply PiTensorProduct.ext; ext x
      simp only [lhs, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearMap.add_apply]
      have h1 : (hhBoundary k (TriMat A B M) (n + 1))
            (sectorHomotopy P (n + 1) (sectorProj w (tprod k x))) =
          ∑ i : Fin (n + 3), ((-1 : k) ^ ((m : ℕ) + (i : ℕ))) •
            faceMap k (TriMat A B M) (n + 1) i
              (insertAt (k := k) (n + 1) m TriMat.eB (sectorProj w (tprod k x))) := by
        have hs := LinearMap.congr_fun (sectorHomotopy_comp_sectorProj (k := k) (A := A) (B := B)
          (M := M) P (n + 1) w) (tprod k x)
        have hcond : P (n + 1) w ∧ ∃ i, isJump w i := ⟨hPw, hex⟩
        simp only [LinearMap.comp_apply, hcond, and_self, ↓reduceDIte, LinearMap.smul_apply] at hs
        rw [hs, map_smul, hhBoundary_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← pow_add]
      have h2 : sectorHomotopy P n (hhBoundary k (TriMat A B M) n (sectorProj w (tprod k x))) =
          ∑ j : Fin (n + 2), ((-1 : k) ^ (j : ℕ)) •
            sectorHomotopy P n (faceMap k (TriMat A B M) n j (sectorProj w (tprod k x))) := by
        rw [hhBoundary_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
      rw [h1, h2]
      let f : Fin (n + 3) → HHChain k (TriMat A B M) (n + 1) := fun i =>
        ((-1 : k) ^ ((m : ℕ) + (i : ℕ))) •
          faceMap k (TriMat A B M) (n + 1) i
            (insertAt (k := k) (n + 1) m TriMat.eB (sectorProj w (tprod k x)))
      let g : Fin (n + 2) → HHChain k (TriMat A B M) (n + 1) := fun j =>
        ((-1 : k) ^ (j : ℕ)) •
          sectorHomotopy P n (faceMap k (TriMat A B M) n j (sectorProj w (tprod k x)))
      change (∑ i : Fin (n + 3), f i) + (∑ j : Fin (n + 2), g j) = sectorProj w (tprod k x)
      have hfm : f m.castSucc = sectorProj w (tprod k x) := by
        simp only [f, Fin.val_castSucc, sectorProj_tprod, insertAt_tprod, faceMap_tprod]
        have hsign : (-1 : k) ^ ((m : ℕ) + (m : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hsign, one_smul]
        congr 1
        exact faceTuple_insertTuple_eq (n + 1) m TriMat.eB _
          (Sector.proj_mul_eB (k := k) hjump.left (x m))
      have hfms : f m.succ = 0 := by
        simp only [f, sectorProj_tprod]
        rw [faceMap_insertAt_succ_eq_zero (n + 1) m TriMat.eB _
          (Sector.eB_mul_proj (k := k) hjump.right (x (nextFin m))), smul_zero]
      have hgm : g m = 0 := by
        simp only [g]
        have hmis : (w m).rightIdem ≠ (w (nextFin m)).leftIdem := by
          rw [hjump.left, hjump.right]; decide
        have hf0 := LinearMap.congr_fun (faceMap_sectorProj_mismatch (k := k) w m hmis) (tprod k x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
        rw [hf0, map_zero, smul_zero]
      have hcancel_lt : ∀ j : Fin (n + 2), j.val < m.val → f j.castSucc + g j = 0 := by
        intro j hjm
        have hlt_comm := LinearMap.congr_fun
          (faceMap_comp_insertAt_lt (k := k) n m j TriMat.eB hjm) (sectorProj w (tprod k x))
        simp only [LinearMap.comp_apply] at hlt_comm
        have hgj := LinearMap.congr_fun (hsec_hb j) (tprod k x)
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hPw' : P n (mergeWord w j) := (hclosed n w j hmatch).mp hPw
          have hex' : ∃ r, isJump (mergeWord w j) r :=
            exists_isJump_of_not_isPure (hnp n (mergeWord w j) hPw')
          have hfj : firstJump (mergeWord w j) hex' = ⟨m.val - 1, by omega⟩ :=
            Fin.ext (firstJump_mergeWord_of_lt hex hmatch hjm hex')
          have hcond' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r := ⟨hPw', hex'⟩
          simp only [hmatch, hcond', and_self, ↓reduceIte, ↓reduceDIte, LinearMap.smul_apply,
            LinearMap.comp_apply, hfj] at hgj
          simp only [f, g, hlt_comm, hgj, smul_smul, Fin.val_castSucc]
          rw [← add_smul]
          have hsign : (-1 : k) ^ ((m : ℕ) + (j : ℕ)) +
              (-1 : k) ^ (j : ℕ) * (-1 : k) ^ ((m : ℕ) - 1) = 0 := by
            have hm1 : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
            have hpow : (-1 : k) ^ (m : ℕ) = (-1 : k) ^ (((m : ℕ) - 1) + 1) :=
              congrArg (fun t => (-1 : k) ^ t) hm1
            rw [pow_add, hpow, pow_succ]
            ring
          rw [hsign, zero_smul]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          have hf0 := LinearMap.congr_fun
            (faceMap_sectorProj_mismatch (k := k) w j hmatch) (tprod k x)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
          simp only [f, g, hlt_comm, hf0, map_zero, smul_zero, add_zero]
      have hcancel_gt : ∀ j : Fin (n + 2), m.val < j.val → f j.succ + g j = 0 := by
        intro j hmj
        have hgt_comm := LinearMap.congr_fun
          (faceMap_comp_insertAt_gt (k := k) n m j TriMat.eB hmj) (sectorProj w (tprod k x))
        simp only [LinearMap.comp_apply] at hgt_comm
        have hgj := LinearMap.congr_fun (hsec_hb j) (tprod k x)
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hPw' : P n (mergeWord w j) := (hclosed n w j hmatch).mp hPw
          have hex' : ∃ r, isJump (mergeWord w j) r :=
            exists_isJump_of_not_isPure (hnp n (mergeWord w j) hPw')
          have hfj : firstJump (mergeWord w j) hex' = ⟨m.val, by omega⟩ :=
            Fin.ext (firstJump_mergeWord_of_gt hex hmatch hmj hex')
          have hcond' : P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r := ⟨hPw', hex'⟩
          simp only [hmatch, hcond', and_self, ↓reduceIte, ↓reduceDIte, LinearMap.smul_apply,
            LinearMap.comp_apply, hfj] at hgj
          simp only [f, g, hgt_comm, hgj, smul_smul, Fin.val_succ]
          rw [← add_smul]
          have hsign : (-1 : k) ^ ((m : ℕ) + ((j : ℕ) + 1)) +
              (-1 : k) ^ (j : ℕ) * (-1 : k) ^ (m : ℕ) = 0 := by
            rw [← add_assoc, pow_succ, pow_add]
            ring
          rw [hsign, zero_smul]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          have hf0 := LinearMap.congr_fun
            (faceMap_sectorProj_mismatch (k := k) w j hmatch) (tprod k x)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hf0
          simp only [f, g, hgt_comm, hf0, map_zero, smul_zero, add_zero]
      have hsum_f : ∑ i : Fin (n + 3), f i =
          f m.castSucc + f m.succ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
            if j.val < m.val then f j.castSucc else f j.succ :=
        fin_sum_split_at n m f
      have hsum_g : ∑ j : Fin (n + 2), g j =
          g m + ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m), g j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp
      rw [hsum_f, hsum_g, hfm, hfms, hgm, add_zero, zero_add, add_assoc, ← Finset.sum_add_distrib]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) => j ≠ m),
          ((if j.val < m.val then f j.castSucc else f j.succ) + g j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ m := (Finset.mem_filter.mp hj).right
        by_cases hlt : j.val < m.val
        · simp only [hlt, ↓reduceIte]; exact hcancel_lt j hlt
        · have hgt : m.val < j.val := by
            have : j.val ≠ m.val := fun he => hne (Fin.ext he)
            omega
          simp only [hlt, ↓reduceIte]; exact hcancel_gt j hgt
      rw [hzero, add_zero]
    · simp only [hPw, ↓reduceIte]
      have h1 : (sectorHomotopy (k := k) (A := A) (B := B) (M := M) P (n + 1)).comp
          (sectorProj w) = 0 := by
        rw [sectorHomotopy_comp_sectorProj]
        have hcond : ¬ (P (n + 1) w ∧ ∃ i, isJump w i) := fun h => hPw h.left
        simp only [hcond, ↓reduceDIte]
      have h2 : ((sectorHomotopy (k := k) (A := A) (B := B) (M := M) P n).comp
          (hhBoundary k (TriMat A B M) n)).comp (sectorProj w) = 0 := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hhBoundary_apply, map_sum,
          map_smul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hgj := LinearMap.congr_fun (hsec_hb j) x
        simp only [LinearMap.comp_apply] at hgj
        by_cases hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem
        · have hnotP : ¬ P n (mergeWord w j) := fun h' => hPw ((hclosed n w j hmatch).mpr h')
          have hcond' : ¬ (P n (mergeWord w j) ∧ ∃ r, isJump (mergeWord w j) r) :=
            fun h => hnotP h.left
          simp only [hmatch, hcond', ↓reduceIte, ↓reduceDIte, LinearMap.zero_apply] at hgj
          rw [hgj, smul_zero]
        · simp only [hmatch, ↓reduceIte, LinearMap.zero_apply] at hgj
          rw [hgj, smul_zero]
      change ((hhBoundary k (TriMat A B M) (n + 1)).comp (sectorHomotopy P (n + 1)) +
        (sectorHomotopy P n).comp (hhBoundary k (TriMat A B M) n)).comp (sectorProj w) = 0
      rw [LinearMap.add_comp, LinearMap.comp_assoc, h1, LinearMap.comp_zero, h2, add_zero]
  calc
    lhs = lhs.comp LinearMap.id := rfl
    _ = lhs.comp (∑ w : Fin (n + 2) → Sector, sectorProj w) := by rw [sum_sectorProj]
    _ = ∑ w : Fin (n + 2) → Sector, lhs.comp (sectorProj w) := by
          apply LinearMap.ext; intro x; simp [LinearMap.sum_apply, map_sum]
    _ = ∑ w : Fin (n + 2) → Sector, if P (n + 1) w then sectorProj w else 0 :=
          Finset.sum_congr rfl fun w _ => hcomp w

/-- Loday's explicit chain homotopy killing all off-diagonal (`M`) Hochschild chains. -/
def triangularHomotopy (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  sectorHomotopy (k := k) (A := A) (B := B) (M := M) (fun _ w => HasAB w) n

theorem sum_sectorProj_not_hasAB (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n).comp
      (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    hhMap_tprod]
  let Sdiag : Finset Sector := {.aa, .bb}
  have hsum := MultilinearMap.map_sum_finset (tprod k)
    (fun i c => Sector.proj (k := k) c (x i))
    (fun _ : Fin (n + 1) => Sdiag)
  have hdiag : (fun i : Fin (n + 1) => ∑ c ∈ Sdiag, Sector.proj (k := k) c (x i)) =
      fun i => TriMat.diagIncl (k := k) (M := M) (TriMat.diagProj (k := k) (x i)) := by
    funext i
    ext <;> simp [Sdiag]
  rw [hdiag] at hsum
  rw [hsum]
  have hite : ∀ w : Fin (n + 1) → Sector,
      (if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) (tprod k x) =
        if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w (tprod k x) else 0 := by
    intro w; split_ifs <;> rfl
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun w _ => by simp
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Sdiag,
    Finset.mem_insert, Finset.mem_singleton, HasAB, not_exists]
  constructor
  · intro h i
    cases hw : w i <;> simp_all
  · intro h i hi
    rcases h i with haa | hbb
    · exact Sector.noConfusion (hi.symm.trans haa)
    · exact Sector.noConfusion (hi.symm.trans hbb)

theorem sum_sectorProj_hasAB (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    LinearMap.id -
      (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) n) := by
  have hadd : (∑ w : Fin (n + 1) → Sector,
      if HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) +
      (∑ w : Fin (n + 1) → Sector,
      if ¬ HasAB w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
      LinearMap.id := by
    rw [← Finset.sum_add_distrib]
    trans ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w
    · refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    · exact sum_sectorProj n
  rw [sum_sectorProj_not_hasAB] at hadd
  exact eq_sub_of_add_eq hadd

/-- Loday §1.2.15 contraction identity in degree `0`:
`b_0 ∘ triangularHomotopy_0 = id - (hhMap diagIncl)_0 ∘ (hhMap diagProj)_0`. -/
theorem triangularHomotopy_contract_zero :
    (hhBoundary k (TriMat A B M) 0).comp
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M) 0) =
      LinearMap.id -
        (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) 0) := by
  rw [triangularHomotopy, sectorHomotopy_contract_zero _ (fun _ _ => not_isPure_of_hasAB),
    sum_sectorProj_hasAB]

/-- Loday §1.2.15 contraction identity in degree `n + 1`:
`b_{n+1} ∘ triangularHomotopy_{n+1} + triangularHomotopy_n ∘ b_n = id - diagIncl_* ∘ diagProj_*`. -/
theorem triangularHomotopy_contract (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (triangularHomotopy (k := k) (A := A) (B := B) (M := M) (n + 1)) +
      (triangularHomotopy (k := k) (A := A) (B := B) (M := M) n).comp
        (hhBoundary k (TriMat A B M) n) =
      LinearMap.id -
        (hhMap (TriMat.diagIncl (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.diagProj (k := k) (A := A) (B := B) (M := M)) (n + 1)) := by
  rw [triangularHomotopy, triangularHomotopy,
    sectorHomotopy_contract_succ _ (fun _ _ => not_isPure_of_hasAB)
      (fun _ w j hmatch => (mergeWord_hasAB_iff w j hmatch).symm),
    sum_sectorProj_hasAB]

/-- Full triangular homotopy killing both off-diagonal (`M`) and mixed `(A, B)` chains. -/
def fullTriangularHomotopy (n : ℕ) :
    HHChain k (TriMat A B M) n →ₗ[k] HHChain k (TriMat A B M) (n + 1) :=
  sectorHomotopy (k := k) (A := A) (B := B) (M := M) (fun _ w => ¬ IsPure w) n

theorem sectorProj_const_aa (n : ℕ) :
    sectorProj (k := k) (A := A) (B := B) (M := M) (fun _ : Fin (n + 1) => Sector.aa) =
      (hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp [sectorProj, hhMapNonUnital, hhMap]

theorem sectorProj_const_bb (n : ℕ) :
    sectorProj (k := k) (A := A) (B := B) (M := M) (fun _ : Fin (n + 1) => Sector.bb) =
      (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n) := by
  apply PiTensorProduct.ext; ext x
  simp [sectorProj, hhMapNonUnital, hhMap]

theorem sum_sectorProj_not_isPure (n : ℕ) :
    ∑ w : Fin (n + 1) → Sector,
      (if ¬ IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
    LinearMap.id -
      ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) n) +
       (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) n).comp
        (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) n)) := by
  let waa : Fin (n + 1) → Sector := fun _ => .aa
  let wbb : Fin (n + 1) → Sector := fun _ => .bb
  have hne : waa ≠ wbb := fun h => Sector.noConfusion (congrFun h 0)
  have hadd : (∑ w : Fin (n + 1) → Sector,
      if ¬ IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) +
      (sectorProj waa + sectorProj wbb) = LinearMap.id := by
    have hpure : ∑ w : Fin (n + 1) → Sector,
        (if IsPure w then sectorProj (k := k) (A := A) (B := B) (M := M) w else 0) =
        sectorProj waa + sectorProj wbb := by
      rw [← Finset.sum_filter]
      have hset : Finset.univ.filter (IsPure (n := n)) = {waa, wbb} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, IsPure]
        constructor
        · rintro (h | h)
          · exact Or.inl (funext h)
          · exact Or.inr (funext h)
        · rintro (rfl | rfl)
          · exact Or.inl (fun _ => rfl)
          · exact Or.inr (fun _ => rfl)
      rw [hset, Finset.sum_pair hne]
    rw [← hpure, ← Finset.sum_add_distrib]
    trans ∑ w : Fin (n + 1) → Sector, sectorProj (k := k) (A := A) (B := B) (M := M) w
    · refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    · exact sum_sectorProj n
  rw [sectorProj_const_aa, sectorProj_const_bb] at hadd
  exact eq_sub_of_add_eq hadd

theorem fullTriangularHomotopy_contract_zero :
    (hhBoundary k (TriMat A B M) 0).comp
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) 0) =
      LinearMap.id -
        ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) 0) +
         (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) 0).comp
          (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) 0)) := by
  rw [fullTriangularHomotopy, sectorHomotopy_contract_zero _ (fun _ _ h => h),
    sum_sectorProj_not_isPure]

theorem fullTriangularHomotopy_contract (n : ℕ) :
    (hhBoundary k (TriMat A B M) (n + 1)).comp
        (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) (n + 1)) +
      (fullTriangularHomotopy (k := k) (A := A) (B := B) (M := M) n).comp
        (hhBoundary k (TriMat A B M) n) =
      LinearMap.id -
        ((hhMapNonUnital (TriMat.inclA (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.projA (k := k) (A := A) (B := B) (M := M)) (n + 1)) +
         (hhMapNonUnital (TriMat.inclB (k := k) (A := A) (B := B) (M := M)) (n + 1)).comp
          (hhMap (TriMat.projB (k := k) (A := A) (B := B) (M := M)) (n + 1))) := by
  rw [fullTriangularHomotopy, fullTriangularHomotopy,
    sectorHomotopy_contract_succ _ (fun _ _ h => h)
      (fun _ w j hmatch => not_congr (mergeWord_isPure_iff w j hmatch).symm),
    sum_sectorProj_not_isPure]

end SectorHomotopy

end ExoticS4.Hochschild.TriangularSplitting
