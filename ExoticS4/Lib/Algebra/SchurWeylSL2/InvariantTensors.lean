module

public import ExoticS4.Lib.Algebra.SchurWeylSL2.Matchings

/-!
# Invariant tensors indexed by noncrossing matchings

Given the standard two-dimensional representation, these are ordinary algebraic
results about its tensor powers. They provide matching and representation-theoretic
calculations relevant to X 1748–1768; no geometric comparison is asserted.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 3: Matching Tensors, `sl₂`-Invariance, Integral Linear Independence, and Basis -/

section MatchingTensors

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- The `sl₂`-invariant symplectic form `ω` on `V = k²` (`false ↦ v₊`, `true ↦ v₋`):
`ω(v₊, v₋) = 1`, `ω(v₋, v₊) = -1`, `ω(v₊, v₊) = ω(v₋, v₋) = 0`. -/
def arcCoeff (x y : Bool) : k :=
  if x = false ∧ y = true then 1
  else if x = true ∧ y = false then -1
  else 0

/-- The parity sign `flipSign false = 1`, `flipSign true = -1`. -/
def flipSign (x : Bool) : k :=
  if x then -1 else 1

@[simp] theorem arcCoeff_false_true : arcCoeff k false true = 1 := rfl
@[simp] theorem arcCoeff_true_false : arcCoeff k true false = -1 := rfl
@[simp] theorem arcCoeff_self (x : Bool) : arcCoeff k x x = 0 := by cases x <;> simp [arcCoeff]

theorem arcCoeff_swap (x y : Bool) : arcCoeff k y x = -arcCoeff k x y := by
  cases x <;> cases y <;> simp [arcCoeff]

theorem arcCoeff_not_right (x : Bool) : arcCoeff k x (!x) = flipSign k x := by
  cases x <;> simp [arcCoeff, flipSign]

@[simp] theorem flipSign_false : flipSign k false = 1 := rfl
@[simp] theorem flipSign_true : flipSign k true = -1 := rfl

@[simp]
theorem flipSign_mul_self (x : Bool) : flipSign k x * flipSign k x = 1 := by
  cases x <;> simp [flipSign]

theorem flipSign_not (x : Bool) : flipSign k (!x) = -flipSign k x := by
  cases x <;> simp [flipSign]

/-- The `sl₂`-invariant tensor associated to a noncrossing matching `M : NoncrossingMatching m`:
the product of `e_false ⊗ e_true - e_true ⊗ e_false` along all even-to-odd oriented arcs
`(2 * i, M.partner (2 * i))`. -/
def matchingTensor {m : ℕ} (M : NoncrossingMatching m) : TensorPower k (2 * m) :=
  fun w => ∏ i : Fin m, arcCoeff k (w (evenIdx i)) (w (M.partner (evenIdx i)))

theorem matchingTensor_eq_zero_of_eq {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    {j : Fin (2 * m)} (hj : w j = w (M.partner j)) :
    matchingTensor k M w = 0 := by
  obtain ⟨s, rfl⟩ := M.arcSplitEquiv.surjective j
  cases s with
  | inl i =>
    refine Finset.prod_eq_zero (mem_univ i) ?_
    change w (evenIdx i) = w (M.partner (evenIdx i)) at hj
    rw [← hj, arcCoeff_self]
  | inr i =>
    refine Finset.prod_eq_zero (mem_univ i) ?_
    change w (M.partner (evenIdx i)) = w (M.partner (M.partner (evenIdx i))) at hj
    rw [M.partner_partner] at hj
    rw [hj, arcCoeff_self]

theorem matchingTensor_ne_zero_compat {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    (hw : matchingTensor k M w ≠ 0) (j : Fin (2 * m)) :
    w (M.partner j) = !(w j) := by
  cases h1 : w j <;> cases h2 : w (M.partner j)
  · exact absurd (matchingTensor_eq_zero_of_eq k M (h1.trans h2.symm)) hw
  · rfl
  · rfl
  · exact absurd (matchingTensor_eq_zero_of_eq k M (h1.trans h2.symm)) hw

theorem matchingTensor_compat_eq_prod_flipSign {m : ℕ} (M : NoncrossingMatching m)
    {w : Fin (2 * m) → Bool} (hw : ∀ j, w (M.partner j) = !(w j)) :
    matchingTensor k M w = ∏ i : Fin m, flipSign k (w (evenIdx i)) := by
  unfold matchingTensor
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw (evenIdx i), arcCoeff_not_right]

theorem matchingTensor_leadingWord_mul_self {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M (leadingWord M) * matchingTensor k M (leadingWord M) = 1 := by
  rw [matchingTensor_compat_eq_prod_flipSign k M (leadingWord_partner M),
    ← Finset.prod_mul_distrib]
  simp [flipSign_mul_self]

/-- Every `matchingTensor k M` lies in the weight-`0` subspace `weightSpace k (2 * m) m`. -/
theorem matchingTensor_mem_weightSpace {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M ∈ weightSpace k (2 * m) m := by
  intro w hw
  by_contra hne
  have hcompat := matchingTensor_ne_zero_compat k M hne
  have hneg : negCount w = m := by
    unfold negCount
    have hcard : (univ.filter fun j : Fin (2 * m) => w j = true).card =
        (univ.filter fun s : Fin m ⊕ Fin m => w (M.arcSplitEquiv s) = true).card := by
      refine Finset.card_bij (fun j _ => M.arcSplitEquiv.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        simpa using hj
      · intro x _ y _ hxy; exact M.arcSplitEquiv.symm.injective hxy
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact ⟨M.arcSplitEquiv s, hs, M.arcSplitEquiv.symm_apply_apply s⟩
    rw [hcard]
    have hbij : (univ.filter fun s : Fin m ⊕ Fin m => w (M.arcSplitEquiv s) = true).card =
        (univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun s _ => Sum.elim id id s) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ => congr 1
          | inr i₂ =>
            dsimp at heq; subst heq
            change w (evenIdx i₁) = true at hs₁
            change w (M.partner (evenIdx i₁)) = true at hs₂
            rw [hcompat, hs₁] at hs₂; exact absurd hs₂ Bool.false_ne_true
        | inr i₁ =>
          cases s₂ with
          | inl i₂ =>
            dsimp at heq; subst heq
            change w (M.partner (evenIdx i₁)) = true at hs₁
            change w (evenIdx i₁) = true at hs₂
            rw [hcompat, hs₂] at hs₁; exact absurd hs₁ Bool.false_ne_true
          | inr i₂ => congr 1
      · intro i _
        cases hi : w (evenIdx i)
        · refine ⟨Sum.inr i, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          change w (M.partner (evenIdx i)) = true
          rw [hcompat, hi]; rfl
        · refine ⟨Sum.inl i, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          exact hi
    rw [hbij, card_univ, Fintype.card_fin]
  exact hw hneg

/-- Every `matchingTensor k M` is annihilated by the raising operator `opE`. -/
theorem opE_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opE k (2 * m) (matchingTensor k M) = 0 := by
  ext u
  rw [opE_apply, Pi.zero_apply, ← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (if u (evenIdx i) = false then matchingTensor k M (Function.update u (evenIdx i) true)
      else 0) +
    (if u (M.partner (evenIdx i)) = false then
      matchingTensor k M (Function.update u (M.partner (evenIdx i)) true) else 0) = 0
  have hother : ∀ (a : Fin (2 * m)) (ha : a = evenIdx i ∨ a = M.partner (evenIdx i)),
      matchingTensor k M (Function.update u a true) =
        arcCoeff k (Function.update u a true (evenIdx i))
          (Function.update u a true (M.partner (evenIdx i))) *
        ∏ j ∈ univ.erase i, arcCoeff k (u (evenIdx j)) (u (M.partner (evenIdx j))) := by
    intro a ha
    unfold matchingTensor
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne1 : evenIdx j ≠ a := by
      rcases ha with rfl | rfl
      · exact fun h => hji (evenIdx_injective m h)
      · exact evenIdx_ne_partner_evenIdx M j i
    have hne2 : M.partner (evenIdx j) ≠ a := by
      rcases ha with rfl | rfl
      · exact (evenIdx_ne_partner_evenIdx M i j).symm
      · exact fun h => hji (evenIdx_injective m (M.partner_injective h))
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hne_pair : evenIdx i ≠ M.partner (evenIdx i) := (M.no_fixed (evenIdx i)).symm
  cases h1 : u (evenIdx i) <;> cases h2 : u (M.partner (evenIdx i))
  · simp only [↓reduceIte]
    rw [hother _ (Or.inl rfl), hother _ (Or.inr rfl),
      Function.update_self, Function.update_of_ne hne_pair.symm,
      Function.update_of_ne hne_pair, Function.update_self, h1, h2]
    simp
  · simp only [↓reduceIte, Bool.true_eq_false, add_zero]
    rw [hother _ (Or.inl rfl), Function.update_self, Function.update_of_ne hne_pair.symm, h2]
    simp
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
    rw [hother _ (Or.inr rfl), Function.update_of_ne hne_pair, Function.update_self, h1]
    simp
  · simp

/-- Every `matchingTensor k M` is annihilated by the lowering operator `opF`. -/
theorem opF_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opF k (2 * m) (matchingTensor k M) = 0 := by
  ext u
  rw [opF_apply, Pi.zero_apply, ← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (if u (evenIdx i) = true then matchingTensor k M (Function.update u (evenIdx i) false)
      else 0) +
    (if u (M.partner (evenIdx i)) = true then
      matchingTensor k M (Function.update u (M.partner (evenIdx i)) false) else 0) = 0
  have hother : ∀ (a : Fin (2 * m)) (ha : a = evenIdx i ∨ a = M.partner (evenIdx i)),
      matchingTensor k M (Function.update u a false) =
        arcCoeff k (Function.update u a false (evenIdx i))
          (Function.update u a false (M.partner (evenIdx i))) *
        ∏ j ∈ univ.erase i, arcCoeff k (u (evenIdx j)) (u (M.partner (evenIdx j))) := by
    intro a ha
    unfold matchingTensor
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne1 : evenIdx j ≠ a := by
      rcases ha with rfl | rfl
      · exact fun h => hji (evenIdx_injective m h)
      · exact evenIdx_ne_partner_evenIdx M j i
    have hne2 : M.partner (evenIdx j) ≠ a := by
      rcases ha with rfl | rfl
      · exact (evenIdx_ne_partner_evenIdx M i j).symm
      · exact fun h => hji (evenIdx_injective m (M.partner_injective h))
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hne_pair : evenIdx i ≠ M.partner (evenIdx i) := (M.no_fixed (evenIdx i)).symm
  cases h1 : u (evenIdx i) <;> cases h2 : u (M.partner (evenIdx i))
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hother _ (Or.inr rfl), Function.update_of_ne hne_pair, Function.update_self, h1]
    simp
  · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    rw [hother _ (Or.inl rfl), Function.update_self, Function.update_of_ne hne_pair.symm, h2]
    simp
  · simp only [↓reduceIte]
    rw [hother _ (Or.inl rfl), hother _ (Or.inr rfl),
      Function.update_self, Function.update_of_ne hne_pair.symm,
      Function.update_of_ne hne_pair, Function.update_self, h1, h2]
    simp

/-- Every `matchingTensor k M` is annihilated by the Cartan operator `opH`. -/
theorem opH_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opH k (2 * m) (matchingTensor k M) = 0 := by
  rw [opH_apply_of_mem_weightSpace k (matchingTensor_mem_weightSpace k M)]
  have h0 : ((2 * m : ℕ) : ℤ) - 2 * (m : ℤ) = 0 := by omega
  rw [h0, Int.cast_zero, zero_smul]

/-- Every noncrossing matching tensor is an `sl₂`-invariant over any commutative ring `k`. -/
theorem mem_invariants_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M ∈ sl2Invariants k (2 * m) :=
  (mem_sl2Invariants k).mpr
    ⟨opE_matchingTensor k M, opF_matchingTensor k M, opH_matchingTensor k M⟩

/-- **Integral Linear Independence of Noncrossing Matching Tensors**: over ANY commutative ring
`k`, the family `matchingTensor k : NoncrossingMatching m → TensorPower k (2 * m)` is linearly
independent, proved via `wordWeight` triangularity on leading Dyck words. -/
theorem matchingTensor_leadingWord_linearIndependent (m : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching m => matchingTensor k M) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hS_ne : (univ.filter fun M : NoncrossingMatching m => c M ≠ 0).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hne
    intro M
    by_contra hM
    have : M ∈ univ.filter fun M : NoncrossingMatching m => c M ≠ 0 := by simp [hM]
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ :=
    Finset.exists_max_image (univ.filter fun M : NoncrossingMatching m => c M ≠ 0)
      (fun M => wordWeight (leadingWord M)) hS_ne
  have hM₀_ne : c M₀ ≠ 0 := (mem_filter.mp hM₀_mem).2
  have heval := congr_fun hc (leadingWord M₀)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single M₀] at heval
  · have hmul := congrArg (· * matchingTensor k M₀ (leadingWord M₀)) heval
    rw [mul_assoc, matchingTensor_leadingWord_mul_self k M₀, mul_one, zero_mul] at hmul
    exact hM₀_ne hmul
  · intro M _ hMM₀
    by_cases hcM : c M = 0
    · rw [hcM, zero_mul]
    · have hM_mem : M ∈ univ.filter fun M : NoncrossingMatching m => c M ≠ 0 := by simp [hcM]
      have hle_max : wordWeight (leadingWord M) ≤ wordWeight (leadingWord M₀) := hM₀_max M hM_mem
      have hzero : matchingTensor k M (leadingWord M₀) = 0 := by
        by_contra hnz
        have hcompat := matchingTensor_ne_zero_compat k M hnz
        have ⟨hle_w, heq_iff⟩ := wordWeight_le_leadingWord M hcompat
        have hweq : wordWeight (leadingWord M₀) = wordWeight (leadingWord M) :=
          le_antisymm hle_w hle_max
        have hlweq : leadingWord M₀ = leadingWord M := heq_iff.mp hweq
        exact hMM₀ (leadingWord_injective m hlweq).symm
      rw [hzero, mul_zero]
  · intro hnot; exact absurd (mem_univ M₀) hnot

/-- `matchingTensor k M` bundled as an element of `sl2Invariants k (2 * m)`. -/
def matchingTensorInv {m : ℕ} (M : NoncrossingMatching m) : sl2Invariants k (2 * m) :=
  ⟨matchingTensor k M, mem_invariants_matchingTensor k M⟩

theorem matchingTensorInv_linearIndependent (m : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching m => matchingTensorInv k M) := by
  refine LinearIndependent.of_comp (sl2Invariants k (2 * m)).subtype ?_
  exact matchingTensor_leadingWord_linearIndependent k m

/-- **First Fundamental Theorem of `sl₂`-Invariant Theory**: over any characteristic-zero field
`K`, the noncrossing matching tensors form an explicit basis of `sl2Invariants K (2 * m)`. -/
def sl2InvBasisNoncrossingMatching {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    Module.Basis (NoncrossingMatching m) K (sl2Invariants K (2 * m)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (matchingTensorInv_linearIndependent K m)
    (by
      rw [NoncrossingMatching.card_noncrossingMatching, sl2Invariants,
        finrank_sl2Invariants_eq_catalan m])

@[simp]
theorem sl2InvBasisNoncrossingMatching_apply {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (M : NoncrossingMatching m) :
    (sl2InvBasisNoncrossingMatching (K := K) m M : TensorPower K (2 * m)) =
      matchingTensor K M := by
  simp [sl2InvBasisNoncrossingMatching, matchingTensorInv]

end MatchingTensors

end ExoticS4.SchurWeylSL2
