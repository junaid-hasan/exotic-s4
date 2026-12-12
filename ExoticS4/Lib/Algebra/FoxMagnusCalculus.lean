/-
Magnus expansion `FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ`, syllable normal form,
and Magnus's residual nilpotence theorem for arbitrary free groups.
-/
module

public import ExoticS4.Lib.Algebra.TruncatedFreeAlgebra

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Magnus Expansion and Residual Nilpotence of Free Groups

Continuing `ExoticS4.Lib.Algebra.TruncatedFreeAlgebra` (and publicly re-exporting the Fox
calculus, Lyndon–Fox resolution, and Alexander polynomial library): proves `magnusHom`,
`magnus_injective_on_words`, `lowerCentralSeries_le_ker_magnusHom`, and
`freeGroup_residually_nilpotent`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FoxMagnusCalculus

section MagnusExpansion

open TruncatedFreeAlg
open scoped commutatorElement

variable {α : Type*}

/-- The **Magnus homomorphism** `FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ`, sending each
generator `FreeGroup.of i` to the unit `1 + X_i`. -/
def magnusHom (d : ℕ) : FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ :=
  FreeGroup.lift (magnusUnit d)

@[simp]
theorem magnusHom_of (d : ℕ) (i : α) :
    ((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d) =
      1 + gen i := by
  simp [magnusHom, magnusUnit]

/-- Every element in the image of `magnusHom d` lies in the first congruence subgroup
`magnusFiltration ℤ α d 1` (i.e. has constant term `1`). -/
theorem magnusHom_mem_filtration_one (d : ℕ) (g : FreeGroup α) :
    magnusHom d g ∈ magnusFiltration ℤ α d 1 := by
  induction g using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | of i =>
    change HasOrderGe
      (((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d) - 1) 1
    rw [magnusHom_of, add_sub_cancel_left]
    classical
    intro w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hw)
    subst hw0
    simp [gen]
  | inv_of i ih =>
    rw [map_inv]
    exact Subgroup.inv_mem _ ih
  | mul x y ihx ihy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ ihx ihy

theorem coeff_magnusHom_nil (d : ℕ) (hd : 0 < d) (g : FreeGroup α) :
    ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [] = 1 := by
  have hmem := magnusHom_mem_filtration_one d g
  have h0 := hmem [] (by simp)
  rw [coeff_sub, coeff_one] at h0
  simp only [true_and, hd, ↓reduceIte, sub_eq_zero] at h0
  exact h0

/-- The degree-`1` coefficient `g ↦ coeff (magnusHom d g) [i]` is additive on `FreeGroup α`. -/
theorem coeff_magnusHom_singleton_mul (d : ℕ) (hd : 1 < d)
    (g h : FreeGroup α) (i : α) :
    ((magnusHom d (g * h) : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] =
      ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] +
      ((magnusHom d h : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] := by
  rw [map_mul, Units.val_mul, coeff_mul _ _ (by simpa using hd), List.length_singleton,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [coeff_magnusHom_nil d (by omega), add_comm]

theorem coeff_magnusHom_of_zpow_singleton (d : ℕ) (hd : 1 < d)
    (i : α) (n : ℤ) :
    ((magnusHom d (FreeGroup.of i ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff [i] = n := by
  classical
  let hhom : FreeGroup α →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd
        (((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i])
      map_one' := by
        simp [coeff_one]
      map_mul' := fun g h => by
        rw [coeff_magnusHom_singleton_mul d hd g h i, ofAdd_add] }
  have hz := map_zpow hhom (FreeGroup.of i) n
  have hi : hhom (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
    change Multiplicative.ofAdd
      (((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff [i]) = Multiplicative.ofAdd (1 : ℤ)
    rw [magnusHom_of, coeff_add, coeff_one]
    simp [gen, hd]
  rw [hi] at hz
  have hz' := congrArg Multiplicative.toAdd hz
  simpa [hhom] using hz'

/-- Every word in the support of `magnusHom d (FreeGroup.of a ^ n)` consists solely of the
letter `a`. -/
theorem coeff_magnusHom_of_zpow_eq_zero_of_mem_ne (d : ℕ) (a : α) (n : ℤ)
    {w : List α} (hw : ∃ b ∈ w, b ≠ a) :
    ((magnusHom d (FreeGroup.of a ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff w = 0 := by
  classical
  have hclosed : ∀ (x y : TruncatedFreeAlg ℤ α d),
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → x.coeff u = 0) →
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → y.coeff u = 0) →
      ∀ u : List α, (∃ b ∈ u, b ≠ a) → (x * y).coeff u = 0 := by
    intro x y hx hy u hu
    by_cases hud : u.length < d
    · rw [coeff_mul x y hud]
      apply Finset.sum_eq_zero
      intro k _
      rcases hu with ⟨b, hbu, hba⟩
      rw [← List.take_append_drop k u, List.mem_append] at hbu
      rcases hbu with hleft | hright
      · rw [hx _ ⟨b, hleft, hba⟩, zero_mul]
      · rw [hy _ ⟨b, hright, hba⟩, mul_zero]
    · exact coeff_eq_zero_of_le _ (Nat.le_of_not_lt hud)
  have h1 : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      (1 : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u ⟨b, hbu, _⟩
    have hne : u ≠ [] := by rintro rfl; simp at hbu
    simp [coeff_one, hne]
  have hpos : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      ((magnusUnit d a : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u ⟨b, hbu, hba⟩
    change (1 + gen (R := ℤ) (d := d) a).coeff u = 0
    rw [coeff_add, h1 u ⟨b, hbu, hba⟩, zero_add]
    have hne : u ≠ [a] := by
      rintro rfl
      rw [List.mem_singleton] at hbu
      exact hba hbu
    simp [gen, hne]
  have hneg : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      (((magnusUnit d a)⁻¹ : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u hu
    change (∑ k ∈ Finset.range d, (-gen (R := ℤ) (d := d) a) ^ k).coeff u = 0
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [neg_pow, gen_pow]
    have hneg1 : (-1 : TruncatedFreeAlg ℤ α d) = single [] (-1) := by
      apply ext_coeff
      intro v
      rw [coeff_neg, coeff_one, coeff_single]
      by_cases hv : v = [] ∧ 0 < d <;> simp [hv]
    have hpow_neg1 : ∀ m : ℕ, (-1 : TruncatedFreeAlg ℤ α d) ^ m = single [] ((-1 : ℤ) ^ m) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ, ihm, hneg1, single_mul_single, List.nil_append, pow_succ]
    have hmul_c : ((-1 : TruncatedFreeAlg ℤ α d) ^ k * single (List.replicate k a) 1).coeff u =
        (-1 : ℤ) ^ k * (single (d := d) (List.replicate k a) (1 : ℤ)).coeff u := by
      rw [hpow_neg1 k, single_mul_single, List.nil_append, coeff_single, coeff_single]
      split_ifs <;> simp
    rw [hmul_c]
    rcases hu with ⟨b, hbu, hba⟩
    have hne : u ≠ List.replicate k a := by
      rintro rfl
      exact hba (List.eq_of_mem_replicate hbu)
    simp [hne]
  have hpow : ∀ (x : TruncatedFreeAlg ℤ α d),
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → x.coeff u = 0) →
      ∀ (k : ℕ) (u : List α), (∃ b ∈ u, b ≠ a) → (x ^ k).coeff u = 0 := by
    intro x hx k
    induction k with
    | zero => exact h1
    | succ m ihm =>
      intro u hu
      rw [pow_succ]
      exact hclosed _ _ ihm hx u hu
  rw [map_zpow]
  have hunit : magnusHom d (FreeGroup.of a) = magnusUnit d a := by
    simp [magnusHom]
  rw [hunit]
  cases n with
  | ofNat k =>
    simpa using hpow _ hpos k w hw
  | negSucc k =>
    simpa [zpow_negSucc] using hpow _ hneg (k + 1) w hw

/-! #### Syllable decomposition of elements of `FreeGroup α` -/

/-- A list of syllables `(a, n) : α × ℤ` is in valid syllable form if every exponent `n` is
nonzero and adjacent syllables have distinct generators. -/
def IsSyllableForm (S : List (α × ℤ)) : Prop :=
  (∀ p ∈ S, p.2 ≠ 0) ∧ (S.map Prod.fst).IsChain (· ≠ ·)

/-- Evaluate a syllable list `[(a_1, n_1), …, (a_r, n_r)]` in `FreeGroup α` as
`of a_1 ^ n_1 * ⋯ * of a_r ^ n_r`. -/
def evalSyllables : List (α × ℤ) → FreeGroup α
  | [] => 1
  | (a, n) :: S => FreeGroup.of a ^ n * evalSyllables S

/-- Prepend a syllable `(a, n)` to a valid syllable list, merging or cancelling if the head has
the same generator `a`. -/
def consSyllable [DecidableEq α] (a : α) (n : ℤ) : List (α × ℤ) → List (α × ℤ)
  | S =>
    if n = 0 then S
    else
      match S with
      | [] => [(a, n)]
      | (b, m) :: rest =>
        if a = b then
          if n + m = 0 then rest else (a, n + m) :: rest
        else
          (a, n) :: (b, m) :: rest

theorem evalSyllables_consSyllable [DecidableEq α] (a : α) (n : ℤ) (S : List (α × ℤ)) :
    evalSyllables (consSyllable a n S) = FreeGroup.of a ^ n * evalSyllables S := by
  unfold consSyllable
  split_ifs with hn
  · subst hn; simp
  · cases S with
    | nil => simp [evalSyllables]
    | cons hd rest =>
      rcases hd with ⟨b, m⟩
      dsimp only
      split_ifs with hab hnm
      · subst hab
        simp only [evalSyllables, ← mul_assoc, ← zpow_add, hnm, zpow_zero, one_mul]
      · subst hab
        simp only [evalSyllables, ← mul_assoc, ← zpow_add]
      · simp [evalSyllables]

theorem isSyllableForm_consSyllable [DecidableEq α] (a : α) (n : ℤ) {S : List (α × ℤ)}
    (hS : IsSyllableForm S) : IsSyllableForm (consSyllable a n S) := by
  unfold consSyllable
  split_ifs with hn
  · exact hS
  · cases S with
    | nil =>
      refine ⟨fun p hp => ?_, by simp⟩
      simp only [List.mem_singleton] at hp
      subst hp
      exact hn
    | cons hd rest =>
      rcases hd with ⟨b, m⟩
      dsimp only
      split_ifs with hab hnm
      · refine ⟨fun p hp => hS.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        exact hS.2.tail
      · subst hab
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hnm
          · exact hS.1 p (List.mem_cons_of_mem _ hp')
        · exact hS.2
      · refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hn
          · exact hS.1 p hp'
        · simpa [List.isChain_cons_cons] using And.intro hab hS.2

/-- Convert any word `L : List (α × Bool)` into a valid syllable list representing
`FreeGroup.mk L`. -/
def toSyllables [DecidableEq α] : List (α × Bool) → List (α × ℤ)
  | [] => []
  | (a, b) :: L => consSyllable a (if b then 1 else -1) (toSyllables L)

theorem evalSyllables_toSyllables [DecidableEq α] (L : List (α × Bool)) :
    evalSyllables (toSyllables L) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [toSyllables, evalSyllables_consSyllable, ih]
    cases b with
    | true =>
      change FreeGroup.of a ^ (1 : ℤ) * FreeGroup.mk tl = FreeGroup.mk ((a, true) :: tl)
      rw [zpow_one]
      rfl
    | false =>
      change FreeGroup.of a ^ (-1 : ℤ) * FreeGroup.mk tl = FreeGroup.mk ((a, false) :: tl)
      rw [zpow_neg_one]
      rfl

theorem isSyllableForm_toSyllables [DecidableEq α] (L : List (α × Bool)) :
    IsSyllableForm (toSyllables L) := by
  induction L with
  | nil => simp [IsSyllableForm, toSyllables]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    exact isSyllableForm_consSyllable a _ ih

theorem length_toSyllables_le [DecidableEq α] (L : List (α × Bool)) :
    (toSyllables L).length ≤ L.length := by
  induction L with
  | nil => simp [toSyllables]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [toSyllables, List.length_cons]
    have hstep : ∀ (x : α) (n : ℤ) (S : List (α × ℤ)),
        (consSyllable x n S).length ≤ S.length + 1 := by
      intro x n S
      cases S with
      | nil =>
        unfold consSyllable
        dsimp only
        split_ifs <;> simp
      | cons hd' rest =>
        rcases hd' with ⟨y, m⟩
        unfold consSyllable
        dsimp only
        split_ifs
        · simp
        · simp; omega
        · simp
        · simp
    exact le_trans (hstep a _ _) (Nat.add_le_add_right ih 1)

private theorem isChain_take {u : List α} (hu : u.IsChain (· ≠ ·)) (i : ℕ) :
    (u.take i).IsChain (· ≠ ·) :=
  hu.prefix (List.take_prefix i u)

/-- A stutter-free word (`u.IsChain (· ≠ ·)`) of length `≥ 2` always contains a letter different
from any fixed `a : α`. -/
private theorem exists_mem_ne_of_isChain_of_two_le {u : List α} (hu : u.IsChain (· ≠ ·))
    (hlen : 2 ≤ u.length) (a : α) : ∃ b ∈ u, b ≠ a := by
  cases u with
  | nil => simp at hlen
  | cons x tl =>
    cases tl with
    | nil => simp at hlen
    | cons y rest =>
      have hxy : x ≠ y := (List.isChain_cons_cons.mp hu).1
      by_cases hx : x = a
      · refine ⟨y, by simp, ?_⟩
        intro hy
        exact hxy (hx.trans hy.symm)
      · exact ⟨x, by simp, hx⟩

/-- For any stutter-free word `u` that is NOT a sublist of `S.map Prod.fst`, the `u`-coefficient
of `magnusHom d (evalSyllables S)` vanishes. -/
theorem coeff_magnusHom_evalSyllables_eq_zero_of_not_sublist (d : ℕ)
    (S : List (α × ℤ)) {u : List α} (hu_chain : u.IsChain (· ≠ ·)) (hu_len : u.length < d)
    (hnot : ¬ List.Sublist u (S.map Prod.fst)) :
    ((magnusHom d (evalSyllables S) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff u = 0 := by
  induction S generalizing u with
  | nil =>
    have hne : u ≠ [] := by
      rintro rfl
      exact hnot List.Sublist.slnil
    simp [evalSyllables, coeff_one, hne]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    simp only [evalSyllables, map_mul, Units.val_mul]
    rw [coeff_mul _ _ hu_len]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    match i with
    | 0 =>
      have hnot_tl : ¬ List.Sublist u (tl.map Prod.fst) := fun h => hnot (List.Sublist.cons a h)
      simp [ih hu_chain hu_len hnot_tl]
    | 1 =>
      cases u with
      | nil =>
        exfalso
        exact hnot (List.nil_sublist _)
      | cons x rest =>
        by_cases hxa : x = a
        · subst hxa
          have hnot_rest : ¬ List.Sublist rest (tl.map Prod.fst) :=
            fun h => hnot (List.Sublist.cons_cons x h)
          have hrest_chain : rest.IsChain (· ≠ ·) := hu_chain.tail
          have hrest_len : rest.length < d := by
            simp only [List.length_cons] at hu_len
            omega
          rw [List.drop_succ_cons, List.drop_zero,
            ih hrest_chain hrest_len hnot_rest, mul_zero]
        · have hzero :
              ((magnusHom d (FreeGroup.of a ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
                TruncatedFreeAlg ℤ α d).coeff [x] = 0 :=
            coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n ⟨x, by simp, hxa⟩
          rw [List.take_succ_cons, List.take_zero, hzero, zero_mul]
    | k + 2 =>
      have htake_len : 2 ≤ (u.take (k + 2)).length := by
        rw [List.length_take]
        omega
      have hex := exists_mem_ne_of_isChain_of_two_le (isChain_take hu_chain (k + 2)) htake_len a
      rw [coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n hex, zero_mul]

/-- **Exact top-syllable Magnus coefficient**: for any syllable list `S` whose generator sequence
`S.map Prod.fst` is stutter-free and has length `< d`, the coefficient of `S.map Prod.fst` in
`magnusHom d (evalSyllables S)` is exactly the product of the syllable exponents
`(S.map Prod.snd).prod`. -/
theorem coeff_magnusHom_evalSyllables_self (d : ℕ) (S : List (α × ℤ))
    (hchain : (S.map Prod.fst).IsChain (· ≠ ·)) (hlen : S.length < d) :
    ((magnusHom d (evalSyllables S) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff (S.map Prod.fst) = (S.map Prod.snd).prod := by
  induction S with
  | nil =>
    have hd : 0 < d := by simpa using hlen
    simp [evalSyllables, hd]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    simp only [evalSyllables, map_mul, Units.val_mul, List.map_cons, List.prod_cons]
    have hchain' : (a :: tl.map Prod.fst).IsChain (· ≠ ·) := hchain
    have hu_len : (a :: tl.map Prod.fst).length < d := by
      simpa using hlen
    rw [coeff_mul _ _ hu_len]
    have h1_mem : 1 ∈ Finset.range ((a :: tl.map Prod.fst).length + 1) := by
      rw [Finset.mem_range]
      simp
    rw [Finset.sum_eq_single 1]
    · have hd1 : 1 < d := by
        simp only [List.length_cons] at hlen
        omega
      have htl_len : tl.length < d := by
        simp only [List.length_cons] at hlen
        omega
      rw [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        coeff_magnusHom_of_zpow_singleton d hd1 a n, ih hchain.tail htl_len]
    · intro i hi hne1
      rw [Finset.mem_range] at hi
      match i with
      | 0 =>
        have hnot : ¬ List.Sublist (a :: tl.map Prod.fst) (tl.map Prod.fst) := by
          intro hsub
          have hle := hsub.length_le
          simp at hle
        rw [List.drop_zero,
          coeff_magnusHom_evalSyllables_eq_zero_of_not_sublist d tl hchain' hu_len hnot, mul_zero]
      | 1 => exact absurd rfl hne1
      | k + 2 =>
        have htake_len : 2 ≤ ((a :: tl.map Prod.fst).take (k + 2)).length := by
          rw [List.length_take]
          omega
        have hex := exists_mem_ne_of_isChain_of_two_le (isChain_take hchain' (k + 2)) htake_len a
        rw [coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n hex, zero_mul]
    · intro hnot
      exact absurd h1_mem hnot

private theorem int_list_prod_ne_zero : ∀ {L : List ℤ}, (∀ x ∈ L, x ≠ 0) → L.prod ≠ 0
  | [], _ => one_ne_zero
  | a :: tl, h =>
    mul_ne_zero (h a (by simp)) (int_list_prod_ne_zero fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Magnus detection of nontrivial words**: for any `g ≠ 1` in `FreeGroup α`, letting
`S = toSyllables (FreeGroup.toWord g)` (of length `r ≥ 1`), the Magnus homomorphism at truncation
degree `d > r` (in particular at `d = r + 1` or `d = (FreeGroup.toWord g).length + 1`) maps `g`
to a nontrivial unit whose `S.map Prod.fst` coefficient equals `(S.map Prod.snd).prod ≠ 0`. -/
theorem magnus_injective_on_words [DecidableEq α] {g : FreeGroup α} (hg : g ≠ 1) :
    let S := toSyllables (FreeGroup.toWord g)
    S ≠ [] ∧
      ∀ d : ℕ, S.length < d →
        ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
            (S.map Prod.fst) = (S.map Prod.snd).prod ∧
        (S.map Prod.snd).prod ≠ 0 ∧
        magnusHom d g ≠ 1 := by
  intro S
  have hvalid : IsSyllableForm S := isSyllableForm_toSyllables _
  have heval : evalSyllables S = g := by
    rw [evalSyllables_toSyllables, FreeGroup.mk_toWord]
  have hne : S ≠ [] := by
    intro hnil
    apply hg
    rw [← heval, hnil]
    rfl
  refine ⟨hne, fun d hd => ?_⟩
  have hcoeff :
      ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
          (S.map Prod.fst) = (S.map Prod.snd).prod := by
    rw [← heval]
    exact coeff_magnusHom_evalSyllables_self d S hvalid.2 hd
  have hprod_ne : (S.map Prod.snd).prod ≠ 0 := by
    apply int_list_prod_ne_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact hvalid.1 p hp
  have hmag_ne : magnusHom d g ≠ 1 := by
    intro h1
    have hc1 :
        ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
            (S.map Prod.fst) = 0 := by
      rw [h1, Units.val_one, coeff_one]
      have hmap_ne : S.map Prod.fst ≠ [] := by simpa using hne
      simp [hmap_ne]
    exact hprod_ne (hcoeff.symm.trans hc1)
  exact ⟨hcoeff, hprod_ne, hmag_ne⟩

/-! #### Lower Central Series and Magnus's Residual Nilpotence Theorem -/

/-- The `n`-th term of the lower central series of `FreeGroup α` maps into the `(n + 1)`-th
Magnus congruence subgroup. -/
theorem magnusHom_lowerCentralSeries_mem (d n : ℕ) {g : FreeGroup α}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) :
    magnusHom d g ∈ magnusFiltration ℤ α d (n + 1) := by
  induction n generalizing g with
  | zero => exact magnusHom_mem_filtration_one d g
  | succ n ih =>
    have hle :
        (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries (n + 1) ≤
          (magnusFiltration ℤ α d (n + 2)).comap (magnusHom d) := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro h hh k _
      change magnusHom d ⁅h, k⁆ ∈ magnusFiltration ℤ α d (n + 2)
      rw [map_commutatorElement]
      exact commutator_magnusFiltration_le (n + 1) 1
        (Subgroup.commutator_mem_commutator (ih hh) (magnusHom_mem_filtration_one d k))
    exact hle hg

/-- For `d ≥ 1`, the `(d - 1)`-th term of the lower central series of `FreeGroup α` is contained
in `ker (magnusHom d)`. -/
theorem lowerCentralSeries_le_ker_magnusHom (n : ℕ) :
    (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n ≤ (magnusHom (α := α) (n + 1)).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  have hmem := magnusHom_lowerCentralSeries_mem (n + 1) n hg
  have hzero : ((magnusHom (n + 1) g : (TruncatedFreeAlg ℤ α (n + 1))ˣ) :
      TruncatedFreeAlg ℤ α (n + 1)) - 1 = 0 :=
    HasOrderGe.eq_zero_of_ge hmem
  exact Units.ext (sub_eq_zero.mp hzero)

/-- **Magnus's Residual Nilpotence Theorem**: the intersection of the lower central series of any
free group `FreeGroup α` is trivial (`⨅ n, lowerCentralSeries ⊤ n = ⊥`). -/
theorem freeGroup_residually_nilpotent :
    (⨅ n : ℕ, (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨_, hdet⟩ := magnus_injective_on_words hne
  set r := (toSyllables (FreeGroup.toWord g)).length
  have hmag_ne : magnusHom (r + 1) g ≠ 1 := (hdet (r + 1) (Nat.lt_succ_self r)).2.2
  have hg_r : g ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries r :=
    Subgroup.mem_iInf.mp hg r
  have hker : g ∈ (magnusHom (α := α) (r + 1)).ker :=
    lowerCentralSeries_le_ker_magnusHom r hg_r
  exact hmag_ne hker

/-- Every lower-central-series quotient `G ⧸ lowerCentralSeries ⊤ n` is nilpotent. -/
theorem quotient_lowerCentralSeries_isNilpotent (G : Type*) [Group G] (n : ℕ) :
    Group.IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n)
  have htop : (⊤ : Subgroup G).map π = ⊤ :=
    Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)
  rw [← htop, ← Subgroup.map_lowerCentralSeries]
  rw [eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hg

/-- Residual nilpotence in quotient form: every nontrivial element `g ≠ 1` of `FreeGroup α`
survives nontrivially in a finite-step nilpotent quotient
`FreeGroup α ⧸ lowerCentralSeries ⊤ n`. -/
theorem exists_nilpotent_quotient_ne_one {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ n : ℕ,
      Group.IsNilpotent (FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) ∧
      (QuotientGroup.mk g :
        FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) ≠ 1 := by
  have hnot : g ∉ ⨅ n : ℕ, (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n := by
    rw [freeGroup_residually_nilpotent, Subgroup.mem_bot]
    exact hg
  rw [Subgroup.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  refine ⟨n, quotient_lowerCentralSeries_isNilpotent (FreeGroup α) n, ?_⟩
  intro h1
  exact hn ((QuotientGroup.eq_one_iff g).mp h1)

end MagnusExpansion

end ExoticS4.FoxMagnusCalculus
