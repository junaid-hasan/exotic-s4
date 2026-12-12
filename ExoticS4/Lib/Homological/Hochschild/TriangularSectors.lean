/-
Peirce sector decomposition (`aa`, `ab`, `bb`) and cyclic jump combinatorics on Hochschild chains
of `TriMat A B M` (Loday, Cyclic Homology, Thm. 1.2.15).
-/
module

public import ExoticS4.Lib.Homological.Hochschild.AlgebraHochschild

/-!
# Peirce Sector Decomposition and Cyclic Jump Combinatorics

Decomposes `HHChain k (TriMat A B M) n` into Peirce sectors (`aa`, `ab`, `bb`) and establishes
the cyclic jump combinatorics controlling face maps on non-pure sector words.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.TriangularSplitting

open scoped BigOperators
open PiTensorProduct

universe u uA uB uM v w

/-! ### Part 3: Sector Decomposition & Cyclic Jump Combinatorics -/

/-- The three Peirce sectors `eA · eA`, `eA · eB`, `eB · eB` of `TriMat A B M`. -/
inductive Sector : Type
  | aa
  | ab
  | bb
  deriving DecidableEq

namespace Sector

instance : Fintype Sector where
  elems := {.aa, .ab, .bb}
  complete c := by cases c <;> simp

/-- Left corner idempotent of a sector (`false` = `eA`, `true` = `eB`). -/
def leftIdem : Sector → Bool
  | .aa => false
  | .ab => false
  | .bb => true

/-- Right corner idempotent of a sector (`false` = `eA`, `true` = `eB`). -/
def rightIdem : Sector → Bool
  | .aa => false
  | .ab => true
  | .bb => true

/-- Product of two composable sectors (`c₁.rightIdem = c₂.leftIdem`). -/
def merge : Sector → Sector → Sector
  | .aa, .aa => .aa
  | .aa, .ab => .ab
  | .ab, .bb => .ab
  | .bb, .bb => .bb
  | _, _ => .aa

@[simp] theorem merge_leftIdem {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    (merge c₁ c₂).leftIdem = c₁.leftIdem := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

@[simp] theorem merge_rightIdem {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    (merge c₁ c₂).rightIdem = c₂.rightIdem := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_aa_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .aa ↔ c₁ = .aa ∧ c₂ = .aa := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_bb_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .bb ↔ c₁ = .bb ∧ c₂ = .bb := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem merge_eq_ab_iff {c₁ c₂ : Sector} (h : c₁.rightIdem = c₂.leftIdem) :
    merge c₁ c₂ = .ab ↔ c₁ = .ab ∨ c₂ = .ab := by
  cases c₁ <;> cases c₂ <;> simp_all [leftIdem, rightIdem, merge]

theorem eq_bb_of_leftIdem_true {c : Sector} (h : c.leftIdem = true) : c = .bb := by
  cases c <;> simp_all [leftIdem]

theorem rightIdem_true_of_ne_aa {c : Sector} (h : c ≠ .aa) : c.rightIdem = true := by
  cases c <;> simp_all [rightIdem]

section Projection

variable {k : Type u} [CommRing k]
variable {A : Type uA} {B : Type uB} {M : Type uM}
variable [Ring A] [Ring B] [AddCommGroup M]
variable [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
variable [Algebra k A] [Algebra k B] [Module k M]
variable [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M]

/-- The `k`-linear Pierce projection of `TriMat A B M` onto a sector. -/
def proj (c : Sector) : TriMat A B M →ₗ[k] TriMat A B M where
  toFun x := match c with
    | .aa => ⟨x.tl, 0, 0⟩
    | .ab => ⟨0, x.tr, 0⟩
    | .bb => ⟨0, 0, x.br⟩
  map_add' x y := by cases c <;> ext <;> simp
  map_smul' r x := by cases c <;> ext <;> simp

@[simp] theorem proj_aa (x : TriMat A B M) :
    proj (k := k) .aa x = ⟨x.tl, 0, 0⟩ := rfl
@[simp] theorem proj_ab (x : TriMat A B M) :
    proj (k := k) .ab x = ⟨0, x.tr, 0⟩ := rfl
@[simp] theorem proj_bb (x : TriMat A B M) :
    proj (k := k) .bb x = ⟨0, 0, x.br⟩ := rfl

theorem sum_proj (x : TriMat A B M) : ∑ c : Sector, proj (k := k) c x = x := by
  have h : (Finset.univ : Finset Sector) = {.aa, .ab, .bb} := rfl
  rw [h]
  ext <;> simp [proj]

theorem proj_proj (c₁ c₂ : Sector) (x : TriMat A B M) :
    proj (k := k) c₁ (proj (k := k) c₂ x) = if c₁ = c₂ then proj (k := k) c₁ x else 0 := by
  cases c₁ <;> cases c₂ <;> ext <;> simp

theorem proj_mul_eB {c : Sector} (hc : c.rightIdem = true) (x : TriMat A B M) :
    proj (k := k) c x * TriMat.eB = proj (k := k) c x := by
  cases c
  · exact absurd hc (by decide)
  · ext <;> simp [TriMat.eB]
  · ext <;> simp [TriMat.eB]

theorem eB_mul_proj {c : Sector} (hc : c.leftIdem = false) (x : TriMat A B M) :
    TriMat.eB * proj (k := k) c x = 0 := by
  cases c
  · ext <;> simp [TriMat.eB]
  · ext <;> simp [TriMat.eB]
  · exact absurd hc (by decide)

theorem proj_mul_proj_eq_zero {c₁ c₂ : Sector} (h : c₁.rightIdem ≠ c₂.leftIdem)
    (x y : TriMat A B M) :
    proj (k := k) c₁ x * proj (k := k) c₂ y = 0 := by
  cases c₁ <;> cases c₂
  · exact absurd rfl h
  · exact absurd rfl h
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp
  · exact absurd rfl h
  · ext <;> simp
  · ext <;> simp
  · exact absurd rfl h

theorem proj_mul_proj_mem {c₁ c₂ c' : Sector} (h : c₁.rightIdem = c₂.leftIdem)
    (x y : TriMat A B M) :
    proj (k := k) c' (proj (k := k) c₁ x * proj (k := k) c₂ y) =
      if c' = merge c₁ c₂ then proj (k := k) c₁ x * proj (k := k) c₂ y else 0 := by
  cases c₁ <;> cases c₂
  · cases c' <;> (ext <;> simp [merge])
  · cases c' <;> (ext <;> simp [merge])
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases c' <;> (ext <;> simp [merge])
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases c' <;> (ext <;> simp [merge])

end Projection

end Sector

/-- Cyclic successor on `Fin (n + 1)`. -/
def nextFin {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem nextFin_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    (nextFin i).val = i.val + 1 := by
  simp [nextFin, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]

theorem nextFin_last (n : ℕ) : nextFin (Fin.last n) = 0 := by
  ext
  simp [nextFin]

/-- An index `i` is an `(eB, eA)` cyclic jump of `w` if `w i` ends at `eB` and `w (nextFin i)`
starts at `eA`. -/
def isJump {n : ℕ} (w : Fin (n + 1) → Sector) (i : Fin (n + 1)) : Prop :=
  (w i).rightIdem = true ∧ (w (nextFin i)).leftIdem = false

instance {n : ℕ} (w : Fin (n + 1) → Sector) (i : Fin (n + 1)) : Decidable (isJump w i) := by
  unfold isJump; infer_instance

/-- A sector word is pure if all entries are `.aa` or all entries are `.bb`. -/
def IsPure {n : ℕ} (w : Fin (n + 1) → Sector) : Prop :=
  (∀ i, w i = .aa) ∨ (∀ i, w i = .bb)

instance {n : ℕ} (w : Fin (n + 1) → Sector) : Decidable (IsPure w) := by
  unfold IsPure; infer_instance

/-- Every non-pure sector word has at least one `(eB, eA)` cyclic jump. -/
theorem exists_isJump_of_not_isPure {n : ℕ} {w : Fin (n + 1) → Sector} (hnp : ¬ IsPure w) :
    ∃ i : Fin (n + 1), isJump w i := by
  by_contra hnone
  push Not at hnone
  have hnot_aa : ¬ ∀ i, w i = .aa := fun h => hnp (Or.inl h)
  push Not at hnot_aa
  obtain ⟨i₀, hi₀⟩ := hnot_aa
  have hstep : ∀ i : Fin (n + 1), (w i).rightIdem = true → w (nextFin i) = .bb := by
    intro i hi
    have hno := hnone i
    unfold isJump at hno
    have hleft : (w (nextFin i)).leftIdem = true := by
      cases h : (w (nextFin i)).leftIdem
      · exact absurd ⟨hi, h⟩ hno
      · rfl
    exact Sector.eq_bb_of_leftIdem_true hleft
  have hwalk : ∀ d : ℕ, 1 ≤ d →
      w ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = .bb := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        exact hstep i₀ (Sector.rightIdem_true_of_ne_aa hi₀)
      · have hprev := ih (by omega)
        have hright : (w ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩).rightIdem =
            true := by rw [hprev]; rfl
        have hnext := hstep ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ hright
        have heq : nextFin ⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
            ⟨(i₀.val + (d + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
          ext
          simp only [nextFin, Nat.mod_add_mod, ← Nat.add_assoc]
        rwa [heq] at hnext
  apply hnp
  refine Or.inr fun j => ?_
  let d := n + 1 + j.val - i₀.val
  have hd1 : 1 ≤ d := by omega
  have hmod : (i₀.val + d) % (n + 1) = j.val := by
    have hsum : i₀.val + d = n + 1 + j.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  have hw := hwalk d hd1
  have hfin : (⟨(i₀.val + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = j :=
    Fin.ext hmod
  rwa [hfin] at hw

/-- The smallest `(eB, eA)` cyclic jump of a sector word with at least one jump. -/
def firstJump {n : ℕ} (w : Fin (n + 1) → Sector) (h : ∃ i, isJump w i) : Fin (n + 1) :=
  Finset.min' (Finset.univ.filter (isJump w)) (by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

theorem firstJump_isJump {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i) :
    isJump w (firstJump w h) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).right

theorem firstJump_le {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i)
    {i : Fin (n + 1)} (hi : isJump w i) :
    firstJump w h ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem firstJump_eq_of {n : ℕ} {w : Fin (n + 1) → Sector} (h : ∃ i, isJump w i)
    (m : Fin (n + 1)) (hm : isJump w m) (hmin : ∀ i, isJump w i → m ≤ i) :
    firstJump w h = m :=
  le_antisymm (firstJump_le h hm) (hmin (firstJump w h) (firstJump_isJump h))

/-- Merged sector word obtained by applying the `j`-th face map to `w : Fin (n + 2) → Sector`. -/
def mergeWord {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2)) : Fin (n + 1) → Sector :=
  if j.val < n + 1 then
    fun r =>
      if r.val < j.val then w (Fin.castSucc r)
      else if r.val = j.val then Sector.merge (w (Fin.castSucc r)) (w r.succ)
      else w r.succ
  else
    fun r =>
      if r.val = 0 then Sector.merge (w (Fin.last (n + 1))) (w 0)
      else w (Fin.castSucc r)

theorem mergeWord_leftIdem_eq {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    (mergeWord w j r).leftIdem =
      if j.val < n + 1 then
        if r.val ≤ j.val then (w (Fin.castSucc r)).leftIdem else (w r.succ).leftIdem
      else
        if r.val = 0 then (w (Fin.last (n + 1))).leftIdem else (w (Fin.castSucc r)).leftIdem := by
  by_cases hj : j.val < n + 1
  · simp only [mergeWord, hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · have hle : r.val ≤ j.val := le_of_lt hlt
      simp only [hlt, hle, ↓reduceIte]
    · by_cases heq : r.val = j.val
      · have hle : r.val ≤ j.val := le_of_eq heq
        have hcast : Fin.castSucc r = j := Fin.ext heq
        have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
        simp only [hlt, hle, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        exact Sector.merge_leftIdem (by rwa [hcast, hsucc])
      · have hle : ¬ r.val ≤ j.val := by omega
        simp only [hlt, heq, hle, ↓reduceIte]
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    simp only [mergeWord, hj, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]
      exact Sector.merge_leftIdem (by rwa [← hjlast, ← hnext])
    · simp only [hr0, ↓reduceIte]

theorem mergeWord_rightIdem_eq {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    (mergeWord w j r).rightIdem =
      if j.val < n + 1 then
        if r.val < j.val then (w (Fin.castSucc r)).rightIdem else (w r.succ).rightIdem
      else
        (w (Fin.castSucc r)).rightIdem := by
  by_cases hj : j.val < n + 1
  · simp only [mergeWord, hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · simp only [hlt, ↓reduceIte]
    · by_cases heq : r.val = j.val
      · have hcast : Fin.castSucc r = j := Fin.ext heq
        have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
        simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        exact Sector.merge_rightIdem (by rwa [hcast, hsucc])
      · simp only [hlt, heq, ↓reduceIte]
  · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
    simp only [mergeWord, hj, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have hr : r = 0 := Fin.ext hr0
      subst hr
      simp only [Fin.val_zero, ↓reduceIte]
      exact Sector.merge_rightIdem (by rwa [← hjlast, ← hnext])
    · simp only [hr0, ↓reduceIte]

/-- Key jump tracking: `isJump (mergeWord w j) r` corresponds to `isJump w` skipping `j`. -/
theorem isJump_mergeWord_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (r : Fin (n + 1)) :
    isJump (mergeWord w j) r ↔
      if r.val < j.val then isJump w (Fin.castSucc r)
      else isJump w r.succ := by
  unfold isJump
  rw [mergeWord_rightIdem_eq w j hmatch r, mergeWord_leftIdem_eq w j hmatch (nextFin r)]
  by_cases hj : j.val < n + 1
  · simp only [hj, ↓reduceIte]
    by_cases hlt : r.val < j.val
    · have hrlt : r.val < n := by omega
      have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrlt
      have hle : (nextFin r).val ≤ j.val := by omega
      have hcast_next : Fin.castSucc (nextFin r) = nextFin (Fin.castSucc r) := by
        ext; simp [hnr, nextFin_lt (by simp : (Fin.castSucc r).val < n + 1)]
      simp only [hlt, hle, ↓reduceIte, hcast_next]
    · simp only [hlt, ↓reduceIte]
      by_cases hrn : r.val < n
      · have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrn
        have hnotle : ¬ (nextFin r).val ≤ j.val := by omega
        have hsucc_next : (nextFin r).succ = nextFin r.succ := by
          ext; simp [hnr, nextFin_lt (by simp; omega : r.succ.val < n + 1)]
        simp only [hnotle, ↓reduceIte, hsucc_next]
      · have hrlast : r = Fin.last n := Fin.ext (by simp; omega)
        subst hrlast
        have hnr : nextFin (Fin.last n) = 0 := nextFin_last n
        have hle : (nextFin (Fin.last n)).val ≤ j.val := by simp [hnr]
        have hcast0 : Fin.castSucc (nextFin (Fin.last n)) = nextFin (Fin.last n).succ := by
          ext
          simp only [hnr, Fin.val_castSucc, Fin.val_zero]
          have h1 : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [h1, nextFin_last]; rfl
        simp only [hle, ↓reduceIte, hcast0]
  · have hjval : j.val = n + 1 := by omega
    have hrlt : r.val < j.val := by omega
    simp only [hj, hrlt, ↓reduceIte]
    by_cases hrn : r.val < n
    · have hnr : (nextFin r).val = r.val + 1 := nextFin_lt hrn
      have hnr0 : (nextFin r).val ≠ 0 := by omega
      have hcast_next : Fin.castSucc (nextFin r) = nextFin (Fin.castSucc r) := by
        ext; simp [hnr, nextFin_lt (by simp : (Fin.castSucc r).val < n + 1)]
      simp only [hnr0, ↓reduceIte, hcast_next]
    · have hrlast : r = Fin.last n := Fin.ext (by simp; omega)
      subst hrlast
      have hnr : nextFin (Fin.last n) = 0 := nextFin_last n
      have hnext_cast : nextFin (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) := by
        ext; simp [nextFin_lt (by simp : (Fin.castSucc (Fin.last n)).val < n + 1)]
      simp only [hnr, Fin.val_zero, ↓reduceIte, hnext_cast]

theorem firstJump_mergeWord_of_lt {n : ℕ} {w : Fin (n + 2) → Sector} (h : ∃ i, isJump w i)
    {j : Fin (n + 2)} (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem)
    (hjm : j.val < (firstJump w h).val) (h' : ∃ r, isJump (mergeWord w j) r) :
    (firstJump (mergeWord w j) h').val = (firstJump w h).val - 1 := by
  let m := firstJump w h
  let m' : Fin (n + 1) := ⟨m.val - 1, by omega⟩
  suffices firstJump (mergeWord w j) h' = m' by rw [this]
  apply firstJump_eq_of h' m'
  · rw [isJump_mergeWord_iff w j hmatch m']
    have hnotlt : ¬ m'.val < j.val := by simp [m']; omega
    have hsucc : m'.succ = m := Fin.ext (by simp [m']; omega)
    simp only [hnotlt, ↓reduceIte, hsucc]
    exact firstJump_isJump h
  · intro r hr
    rw [isJump_mergeWord_iff w j hmatch r] at hr
    by_cases hrj : r.val < j.val
    · simp only [hrj, ↓reduceIte] at hr
      have hle := firstJump_le h hr
      exact absurd (lt_of_lt_of_le (by simpa using hrj) (le_of_lt hjm)) (not_lt.mpr hle)
    · simp only [hrj, ↓reduceIte] at hr
      have hle := firstJump_le h hr
      change m'.val ≤ r.val
      simp only [m']
      have : m.val ≤ r.val + 1 := hle
      omega

theorem firstJump_mergeWord_of_gt {n : ℕ} {w : Fin (n + 2) → Sector} (h : ∃ i, isJump w i)
    {j : Fin (n + 2)} (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem)
    (hmj : (firstJump w h).val < j.val) (h' : ∃ r, isJump (mergeWord w j) r) :
    (firstJump (mergeWord w j) h').val = (firstJump w h).val := by
  let m := firstJump w h
  let m' : Fin (n + 1) := ⟨m.val, by omega⟩
  suffices firstJump (mergeWord w j) h' = m' by rw [this]
  apply firstJump_eq_of h' m'
  · rw [isJump_mergeWord_iff w j hmatch m']
    have hlt : m'.val < j.val := hmj
    have hcast : Fin.castSucc m' = m := Fin.ext rfl
    simp only [hlt, ↓reduceIte, hcast]
    exact firstJump_isJump h
  · intro r hr
    rw [isJump_mergeWord_iff w j hmatch r] at hr
    by_cases hrj : r.val < j.val
    · simp only [hrj, ↓reduceIte] at hr
      exact firstJump_le h hr
    · simp only [hrj, ↓reduceIte] at hr
      change m'.val ≤ r.val
      simp only [m']
      omega

/-- Predicate for words containing at least one `.ab` (off-diagonal `M`) sector. -/
def HasAB {n : ℕ} (w : Fin (n + 1) → Sector) : Prop :=
  ∃ i : Fin (n + 1), w i = .ab

instance {n : ℕ} (w : Fin (n + 1) → Sector) : Decidable (HasAB w) := by
  unfold HasAB; infer_instance

theorem not_isPure_of_hasAB {n : ℕ} {w : Fin (n + 1) → Sector} (h : HasAB w) : ¬ IsPure w := by
  obtain ⟨i, hi⟩ := h
  rintro (haa | hbb)
  · exact Sector.noConfusion (hi.symm.trans (haa i))
  · exact Sector.noConfusion (hi.symm.trans (hbb i))

private theorem mergeWord_forall_eq_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) (c : Sector)
    (hmerge : ∀ c₁ c₂ : Sector, c₁.rightIdem = c₂.leftIdem →
      (Sector.merge c₁ c₂ = c ↔ c₁ = c ∧ c₂ = c))
    (hself : Sector.merge c c = c) :
    (∀ r, mergeWord w j r = c) ↔ (∀ i, w i = c) := by
  constructor
  · intro h i
    by_cases hj : j.val < n + 1
    · by_cases hij : i.val < j.val
      · have hr := h ⟨i.val, by omega⟩
        simp only [mergeWord, hj, hij, ↓reduceIte] at hr
        exact hr
      · by_cases hieq : i.val = j.val
        · have hr := h ⟨j.val, hj⟩
          simp only [mergeWord, hj, lt_irrefl, ↓reduceIte] at hr
          have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
          have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
            ext; simp [nextFin_lt hj]
          have hpair := (hmerge _ _ (by rwa [hcast, hsucc])).mp hr
          have hi : i = Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) := Fin.ext hieq
          rw [hi]; exact hpair.left
        · by_cases hisucc : i.val = j.val + 1
          · have hr := h ⟨j.val, hj⟩
            simp only [mergeWord, hj, lt_irrefl, ↓reduceIte] at hr
            have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
            have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
              ext; simp [nextFin_lt hj]
            have hpair := (hmerge _ _ (by rwa [hcast, hsucc])).mp hr
            have hi : i = (⟨j.val, hj⟩ : Fin (n + 1)).succ := Fin.ext hisucc
            rw [hi]; exact hpair.right
          · have hr := h ⟨i.val - 1, by omega⟩
            have h1 : ¬ (i.val - 1 < j.val) := by omega
            have h2 : ¬ (i.val - 1 = j.val) := by omega
            simp only [mergeWord, hj, h1, h2, ↓reduceIte] at hr
            have hi : (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ = i := Fin.ext (by simp; omega)
            rwa [hi] at hr
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      by_cases hi0 : i = 0
      · subst hi0
        have hr := h 0
        simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte] at hr
        exact ((hmerge _ _ (by rwa [← hjlast, ← hnext])).mp hr).right
      · by_cases hilast : i = Fin.last (n + 1)
        · subst hilast
          have hr := h 0
          simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte] at hr
          exact ((hmerge _ _ (by rwa [← hjlast, ← hnext])).mp hr).left
        · have hr := h ⟨i.val, by
            have : i.val ≠ n + 1 := fun he => hilast (Fin.ext he)
            omega⟩
          have hi0' : i.val ≠ 0 := fun he => hi0 (Fin.ext he)
          simp only [mergeWord, hj, hi0', ↓reduceIte] at hr
          exact hr
  · intro h r
    by_cases hj : j.val < n + 1
    · simp only [mergeWord, hj, ↓reduceIte]
      split_ifs <;> simp [h, hself]
    · simp only [mergeWord, hj, ↓reduceIte]
      split_ifs <;> simp [h, hself]

theorem mergeWord_isPure_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    IsPure (mergeWord w j) ↔ IsPure w :=
  or_congr
    (mergeWord_forall_eq_iff w j hmatch .aa (fun _ _ h => Sector.merge_eq_aa_iff h) rfl)
    (mergeWord_forall_eq_iff w j hmatch .bb (fun _ _ h => Sector.merge_eq_bb_iff h) rfl)

theorem mergeWord_hasAB_iff {n : ℕ} (w : Fin (n + 2) → Sector) (j : Fin (n + 2))
    (hmatch : (w j).rightIdem = (w (nextFin j)).leftIdem) :
    HasAB (mergeWord w j) ↔ HasAB w := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hj : j.val < n + 1
    · simp only [mergeWord, hj, ↓reduceIte] at hr
      by_cases hlt : r.val < j.val
      · simp only [hlt, ↓reduceIte] at hr; exact ⟨Fin.castSucc r, hr⟩
      · by_cases heq : r.val = j.val
        · simp only [hlt, ↓reduceIte] at hr
          simp only [heq, ↓reduceIte] at hr
          have hcast : Fin.castSucc r = j := Fin.ext heq
          have hsucc : r.succ = nextFin j := by ext; simp [nextFin_lt hj, heq]
          rcases (Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])).mp hr with h1 | h2
          · exact ⟨Fin.castSucc r, h1⟩
          · exact ⟨r.succ, h2⟩
        · simp only [hlt, heq, ↓reduceIte] at hr; exact ⟨r.succ, hr⟩
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      simp only [mergeWord, hj, ↓reduceIte] at hr
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte] at hr
        rcases (Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])).mp hr with h1 | h2
        · exact ⟨Fin.last (n + 1), h1⟩
        · exact ⟨0, h2⟩
      · simp only [hr0, ↓reduceIte] at hr; exact ⟨Fin.castSucc r, hr⟩
  · rintro ⟨i, hi⟩
    by_cases hj : j.val < n + 1
    · by_cases hij : i.val < j.val
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [mergeWord, hj, hij, ↓reduceIte]; exact hi
      · by_cases hieq : i.val = j.val
        · refine ⟨⟨j.val, hj⟩, ?_⟩
          simp only [mergeWord, hj, lt_irrefl, ↓reduceIte]
          have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
          have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
            ext; simp [nextFin_lt hj]
          rw [Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])]
          left
          have : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = i := Fin.ext hieq.symm
          rwa [this]
        · by_cases hisucc : i.val = j.val + 1
          · refine ⟨⟨j.val, hj⟩, ?_⟩
            simp only [mergeWord, hj, lt_irrefl, ↓reduceIte]
            have hcast : Fin.castSucc (⟨j.val, hj⟩ : Fin (n + 1)) = j := Fin.ext rfl
            have hsucc : (⟨j.val, hj⟩ : Fin (n + 1)).succ = nextFin j := by
              ext; simp [nextFin_lt hj]
            rw [Sector.merge_eq_ab_iff (by rwa [hcast, hsucc])]
            right
            have : (⟨j.val, hj⟩ : Fin (n + 1)).succ = i := Fin.ext hisucc.symm
            rwa [this]
          · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have h1 : ¬ (i.val - 1 < j.val) := by omega
            have h2 : ¬ (i.val - 1 = j.val) := by omega
            simp only [mergeWord, hj, h1, h2, ↓reduceIte]
            have : (⟨i.val - 1, by omega⟩ : Fin (n + 1)).succ = i := Fin.ext (by simp; omega)
            rwa [this]
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
      have hnext : nextFin j = 0 := by rw [hjlast, nextFin_last]
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨0, ?_⟩
        simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte]
        rw [Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])]
        exact Or.inr hi
      · by_cases hilast : i = Fin.last (n + 1)
        · subst hilast
          refine ⟨0, ?_⟩
          simp only [mergeWord, hj, Fin.val_zero, ↓reduceIte]
          rw [Sector.merge_eq_ab_iff (by rwa [← hjlast, ← hnext])]
          exact Or.inl hi
        · refine ⟨⟨i.val, by
            have : i.val ≠ n + 1 := fun he => hilast (Fin.ext he)
            omega⟩, ?_⟩
          have hi0' : i.val ≠ 0 := fun he => hi0 (Fin.ext he)
          simp only [mergeWord, hj, hi0', ↓reduceIte]
          exact hi


end ExoticS4.Hochschild.TriangularSplitting
