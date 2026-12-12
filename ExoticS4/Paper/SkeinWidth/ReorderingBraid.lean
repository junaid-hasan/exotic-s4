/-
Paper F, Theorem 7.1: a reordering of ends costs a quadratic number of crossings.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.BlueEndpointBraid
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Reordering ends by a braid of quadratic crossing number (F l.4321–4323)

In the proof of Theorem F:7.1 (F l.4321–4323) the exterior tangle of a four-ball entry is
cabled, and "any reordering of the `O(n)` ends can also be achieved by a braid of at most
quadratic crossing number".

This file proves the combinatorial content of this sentence: every permutation of `n + 1` ends
is the endpoint permutation (`BraidLetter.endpointPermutation`) of a braid word with at most
`n (n + 1) / 2` crossings (`BraidLetter.exists_endpointPermutation_eq_of_length_le`). The
crossing signs play no role; the word may use positive crossings throughout. The proof is
bubble sort: the end that has to arrive in slot `k` is carried there by at most `k` adjacent
crossings (`BraidLetter.exists_endpointPermutation_apply_eq`), and the remaining permutation
fixes slot `k` and all later slots.
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle.BraidLetter

open Equiv

variable {n : ℕ}

/-- The empty braid word does not move the ends. -/
@[simp]
theorem endpointPermutation_nil : endpointPermutation ([] : List (BraidLetter (Fin n))) = 1 :=
  rfl

/-- Appending a crossing at the end of a word exchanges the two ends in its slots after the
earlier crossings have acted. -/
theorem endpointPermutation_append_singleton (w : List (BraidLetter (Fin n)))
    (a : BraidLetter (Fin n)) :
    endpointPermutation (w ++ [a]) = swap a.1.castSucc a.1.succ * endpointPermutation w := by
  rw [endpointPermutation_append]
  simp [endpointPermutation]

/-- Given an end in slot `p ≤ k`, it is carried to slot `k` by `k - p` positive crossings, which fix
every slot after `k` (proof of Theorem F:7.1, F l.4321–4323). -/
theorem exists_endpointPermutation_apply_eq (k : ℕ) (hk : k ≤ n) (p : Fin (n + 1))
    (hp : p.val ≤ k) :
    ∃ w : List (BraidLetter (Fin n)), (∀ a ∈ w, a.2 = true) ∧ w.length ≤ k - p.val ∧
      (endpointPermutation w p).val = k ∧
      ∀ i : Fin (n + 1), k < i.val → endpointPermutation w i = i := by
  induction k with
  | zero =>
    refine ⟨[], by simp, by simp, by simpa using hp, fun i _ => rfl⟩
  | succ k ih =>
    rcases Nat.lt_or_ge k p.val with hpk | hpk
    · refine ⟨[], by simp, by simp, by simp; omega, fun i _ => rfl⟩
    obtain ⟨w, hpos, hlen, hwp, hfix⟩ := ih (by omega) hpk
    let a : BraidLetter (Fin n) := (⟨k, by omega⟩, true)
    refine ⟨w ++ [a], fun b hb => ?_, by simp; omega, ?_, fun i hi => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hpos b hb
      · rw [List.mem_singleton.1 hb]
    · have hw : endpointPermutation w p = a.1.castSucc := Fin.ext hwp
      rw [endpointPermutation_append_singleton, Perm.mul_apply, hw, swap_apply_left]
      rfl
    · rw [endpointPermutation_append_singleton, Perm.mul_apply, hfix i (by omega)]
      refine swap_apply_of_ne_of_ne ?_ ?_ <;>
      · intro h
        have := congrArg Fin.val h
        simp [a] at this
        omega

/-- Given a permutation of `n + 1` ends fixing every slot from `k` on, it is the
endpoint permutation of a braid word with at most `k (k - 1) / 2` positive crossings (proof of Theorem F:7.1,
F l.4321–4323). -/
theorem exists_endpointPermutation_eq_of_fixed (k : ℕ) (hk : k ≤ n + 1)
    (σ : Perm (Fin (n + 1))) (hσ : ∀ i : Fin (n + 1), k ≤ i.val → σ i = i) :
    ∃ w : List (BraidLetter (Fin n)), (∀ a ∈ w, a.2 = true) ∧ w.length ≤ k * (k - 1) / 2 ∧
      endpointPermutation w = σ := by
  induction k generalizing σ with
  | zero =>
    refine ⟨[], by simp, by simp, ?_⟩
    ext i
    simp [hσ i (Nat.zero_le _)]
  | succ k ih =>
    let K : Fin (n + 1) := ⟨k, by omega⟩
    set p := σ.symm K with hp_def
    have hσp : σ p = K := σ.apply_symm_apply K
    have hp : p.val ≤ k := by
      by_contra h
      have hpp : σ p = p := hσ p (by omega)
      have : p = K := hpp.symm.trans hσp
      have := congrArg Fin.val this
      simp [K] at this
      omega
    obtain ⟨w₁, hpos₁, hlen₁, hw₁p, hfix₁⟩ := exists_endpointPermutation_apply_eq k (by omega) p hp
    have hw₁p' : endpointPermutation w₁ p = K := Fin.ext hw₁p
    obtain ⟨w₂, hpos₂, hlen₂, hw₂⟩ := ih (by omega) (σ * (endpointPermutation w₁)⁻¹) (fun i hi => by
      rcases Nat.lt_or_ge k i.val with hik | hik
      · have h1 : (endpointPermutation w₁)⁻¹ i = i := by
          rw [Perm.inv_eq_iff_eq, hfix₁ i hik]
        rw [Perm.mul_apply, h1, hσ i hik]
      · have hiK : i = K := Fin.ext (by simp [K]; omega)
        have h1 : (endpointPermutation w₁)⁻¹ i = p := by
          rw [Perm.inv_eq_iff_eq, hw₁p', hiK]
        rw [Perm.mul_apply, h1, hσp, hiK])
    refine ⟨w₁ ++ w₂, fun a ha => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact hpos₁ a ha
      · exact hpos₂ a ha
    · rw [List.length_append, Nat.triangle_succ]
      omega
    · rw [endpointPermutation_append, hw₂, inv_mul_cancel_right]

/-- **Reordering ends.** Every permutation of `n + 1` ends is realized by a braid word with at
most `n (n + 1) / 2` crossings, all of which may be positive (proof of Theorem F:7.1,
F l.4321–4323: "any reordering of the `O(n)` ends can also be achieved by a braid of at most
quadratic crossing number"). -/
theorem exists_endpointPermutation_eq_of_length_le (σ : Perm (Fin (n + 1))) :
    ∃ w : List (BraidLetter (Fin n)), (∀ a ∈ w, a.2 = true) ∧ w.length ≤ n * (n + 1) / 2 ∧
      endpointPermutation w = σ := by
  obtain ⟨w, hpos, hlen, hw⟩ :=
    exists_endpointPermutation_eq_of_fixed (n + 1) le_rfl σ (fun i hi => absurd i.isLt (by omega))
  refine ⟨w, hpos, ?_, hw⟩
  rwa [Nat.add_sub_cancel, Nat.mul_comm] at hlen

end ExoticS4.Gl2.Tangle.BraidLetter
