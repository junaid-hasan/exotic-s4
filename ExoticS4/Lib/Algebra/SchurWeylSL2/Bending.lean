module

public import ExoticS4.Lib.Algebra.SchurWeylSL2.InvariantTensors

/-!
# Equivariant identification of endomorphisms and invariant tensors

Given the standard two-dimensional representation, these are ordinary algebraic
results about its tensor powers. They provide matching and representation-theoretic
calculations relevant to X 1748–1768; no geometric comparison is asserted.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 4: `sl₂`-Equivariant Bending Isomorphism & Planar Tangle Diagrams -/

section Bending

open NoncrossingMatching

/-- Bottom boundary index `i ↦ i` in `Fin (2 * n)` (`0 ≤ i < n`). -/
def botIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Top boundary index `i ↦ 2 * n - 1 - i` in `Fin (2 * n)` (reversed for planarity). -/
def topIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.val, by omega⟩

@[simp] theorem botIdx_val {n : ℕ} (i : Fin n) : (botIdx i).val = i.val := rfl
@[simp] theorem topIdx_val {n : ℕ} (i : Fin n) : (topIdx i).val = 2 * n - 1 - i.val := rfl

theorem botIdx_injective (n : ℕ) : Function.Injective (botIdx (n := n)) := fun _ _ h =>
  Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h)

theorem topIdx_injective (n : ℕ) : Function.Injective (topIdx (n := n)) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem botIdx_ne_topIdx {n : ℕ} (i j : Fin n) : botIdx i ≠ topIdx j := fun h => by
  have := congrArg Fin.val h; simp at this; omega

/-- Splitting `Fin (2 * n)` into bottom (`0, ..., n - 1`) and top (`2n - 1, ..., n`). -/
def bendSplitEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun s := match s with
    | Sum.inl i => botIdx i
    | Sum.inr i => topIdx i
  invFun j :=
    if h : j.val < n then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨2 * n - 1 - j.val, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [botIdx, i.isLt]
    | inr i =>
      have h : ¬ (2 * n - 1 - i.val < n) := by omega
      simp only [topIdx_val, h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv j := by
    by_cases h : j.val < n
    · simp [h, botIdx]
    · simp only [h, ↓reduceDIte]
      ext; dsimp [topIdx]; omega

/-- Bottom (input) word extracted from `w : Fin (2 * n) → Bool` via the symplectic dual flip. -/
def botWord {n : ℕ} (w : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => !(w (botIdx i))

/-- Top (output) word extracted from `w : Fin (2 * n) → Bool` in reversed planar order. -/
def topWord {n : ℕ} (w : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => w (topIdx i)

/-- Reassemble a boundary word `Fin (2 * n) → Bool` from bottom input `b` and top output `a`. -/
def unbendWord {n : ℕ} (b a : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.val < n then !(b ⟨j.val, h⟩) else a ⟨2 * n - 1 - j.val, by omega⟩

@[simp]
theorem unbendWord_botIdx {n : ℕ} (b a : Fin n → Bool) (i : Fin n) :
    unbendWord b a (botIdx i) = !(b i) := by
  simp [unbendWord, botIdx, i.isLt]

@[simp]
theorem unbendWord_topIdx {n : ℕ} (b a : Fin n → Bool) (i : Fin n) :
    unbendWord b a (topIdx i) = a i := by
  have h : ¬ (2 * n - 1 - i.val < n) := by omega
  simp only [unbendWord, topIdx_val, h, ↓reduceDIte]
  congr 1; ext; dsimp; omega

@[simp]
theorem botWord_unbendWord {n : ℕ} (b a : Fin n → Bool) :
    botWord (unbendWord b a) = b := by
  ext i; simp [botWord]

@[simp]
theorem topWord_unbendWord {n : ℕ} (b a : Fin n → Bool) :
    topWord (unbendWord b a) = a := by
  ext i; simp [topWord]

@[simp]
theorem unbendWord_botWord_topWord {n : ℕ} (w : Fin (2 * n) → Bool) :
    unbendWord (botWord w) (topWord w) = w := by
  ext j
  by_cases h : j.val < n
  · simp [unbendWord, botWord, botIdx, h]
  · simp only [unbendWord, topWord, topIdx, h, ↓reduceDIte]
    congr 1; ext; dsimp; omega

variable (k : Type*) [CommRing k]

/-- The `sl₂`-equivariant bending isomorphism
`End_k(V^{⊗ n}) ≃ₗ[k] V^{⊗ 2n}` induced by the symplectic form `ω : V* ≃ V`. -/
def bendEquiv (n : ℕ) : Module.End k (TensorPower k n) ≃ₗ[k] TensorPower k (2 * n) where
  toFun T w :=
    (∏ i : Fin n, flipSign k (w (botIdx i))) * T (Pi.single (botWord w) 1) (topWord w)
  invFun v :=
    { toFun := fun f a =>
        ∑ b : Fin n → Bool, (∏ i : Fin n, flipSign k (!b i)) * v (unbendWord b a) * f b
      map_add' := fun f g => funext fun a => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => funext fun a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring }
  map_add' S T := funext fun w => by
    simp only [LinearMap.add_apply, Pi.add_apply, mul_add]
  map_smul' r T := funext fun w => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv T := by
    apply end_ext
    intro f a
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hf : f = ∑ b : Fin n → Bool, f b • Pi.single b (1 : k) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hf]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [unbendWord_botIdx, botWord_unbendWord, topWord_unbendWord]
    have hprod : (∏ i : Fin n, flipSign k (!b i)) * (∏ i : Fin n, flipSign k (!b i)) = 1 := by
      rw [← Finset.prod_mul_distrib]; simp [flipSign_mul_self]
    calc
      (∏ i : Fin n, flipSign k (!b i)) *
          ((∏ i : Fin n, flipSign k (!b i)) * T (Pi.single b 1) a) * f b
          = ((∏ i : Fin n, flipSign k (!b i)) * (∏ i : Fin n, flipSign k (!b i))) *
              (f b * T (Pi.single b 1) a) := by ring
      _ = f b * T (Pi.single b 1) a := by rw [hprod, one_mul]
  right_inv v := by
    funext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (botWord w)]
    · rw [Pi.single_eq_same, mul_one, unbendWord_botWord_topWord]
      have hsign : (∏ i : Fin n, flipSign k (w (botIdx i))) *
          (∏ i : Fin n, flipSign k (!(botWord w i))) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [botWord, flipSign_mul_self]
      rw [← mul_assoc, hsign, one_mul]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (mem_univ _) h

theorem bendEquiv_apply {n : ℕ} (T : Module.End k (TensorPower k n)) (w : Fin (2 * n) → Bool) :
    bendEquiv k n T w =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * T (Pi.single (botWord w) 1) (topWord w) :=
  rfl

private theorem opE_single {n : ℕ} (b : Fin n → Bool) :
    opE k n (Pi.single b (1 : k)) =
      ∑ i : Fin n, if b i = true then Pi.single (Function.update b i false) (1 : k) else 0 := by
  ext u
  rw [opE_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (fun f : TensorPower k n => f u), Pi.zero_apply]
  by_cases h1 : u i = false <;> by_cases h2 : b i = true
  · simp only [h1, h2, ↓reduceIte, Pi.single_apply]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · have hj := congrFun h j; simpa [hji] using hj
    · subst h
      ext j
      by_cases hji : j = i
      · subst hji; simp [h2]
      · simp [hji]
  · simp only [h1, h2, ↓reduceIte]
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h2 hi.symm
  · simp only [h1, h2, ↓reduceIte]
    symm
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h1 hi
  · simp [h1, h2]

private theorem opF_single {n : ℕ} (b : Fin n → Bool) :
    opF k n (Pi.single b (1 : k)) =
      ∑ i : Fin n, if b i = false then Pi.single (Function.update b i true) (1 : k) else 0 := by
  ext u
  rw [opF_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (fun f : TensorPower k n => f u), Pi.zero_apply]
  by_cases h1 : u i = true <;> by_cases h2 : b i = false
  · simp only [h1, h2, ↓reduceIte, Pi.single_apply]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · have hj := congrFun h j; simpa [hji] using hj
    · subst h
      ext j
      by_cases hji : j = i
      · subst hji; simp [h2]
      · simp [hji]
  · simp only [h1, h2, ↓reduceIte]
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h2 hi.symm
  · simp only [h1, h2, ↓reduceIte]
    symm
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h1 hi
  · simp [h1, h2]

private theorem opH_single {n : ℕ} (b : Fin n → Bool) :
    opH k n (Pi.single b (1 : k)) =
      (((n : ℤ) - 2 * (negCount b : ℤ) : ℤ) : k) • Pi.single b (1 : k) := by
  ext u
  rw [opH_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private theorem prod_flipSign_update_botIdx {n : ℕ} (w : Fin (2 * n) → Bool) (i : Fin n)
    (c : Bool) (hc : c = !(w (botIdx i))) :
    (∏ j : Fin n, flipSign k (Function.update w (botIdx i) c (botIdx j))) =
      -(∏ j : Fin n, flipSign k (w (botIdx j))) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
    Function.update_self, hc, flipSign_not, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : botIdx j ≠ botIdx i := fun h => (Finset.mem_erase.mp hj).1 (botIdx_injective n h)
  rw [Function.update_of_ne hne]

/-- `bendEquiv` intertwines `opE` with the commutator `[opE, -]`. -/
theorem opE_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opE k (2 * n) (bendEquiv k n T) = bendEquiv k n (opE k n * T - T * opE k n) := by
  ext w
  rw [opE_apply, ← Equiv.sum_comp (bendSplitEquiv n), Fintype.sum_sum_type, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, mul_sub]
  have htop : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inr i)) = false then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inr i)) true) else 0) =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * opE k n (T (Pi.single (botWord w) 1))
        (topWord w) := by
    rw [opE_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (topIdx i) = false then
        bendEquiv k n T (Function.update w (topIdx i) true) else 0) =
      (∏ j : Fin n, flipSign k (w (botIdx j))) *
        (if topWord w i = false then
          T (Pi.single (botWord w) 1) (Function.update (topWord w) i true) else 0)
    by_cases hi : w (topIdx i) = false
    · have hi' : topWord w i = false := hi
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      have hbot_upd : ∀ j : Fin n, Function.update w (topIdx i) true (botIdx j) = w (botIdx j) :=
        fun j => Function.update_of_ne (botIdx_ne_topIdx j i) true w
      have hbw : botWord (Function.update w (topIdx i) true) = botWord w := by
        ext j; simp [botWord, hbot_upd]
      have htw : topWord (Function.update w (topIdx i) true) =
          Function.update (topWord w) i true := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [topWord]
        · have hne : topIdx j ≠ topIdx i := fun h => hji (topIdx_injective n h)
          simp [topWord, hji, hne]
      simp only [hbot_upd, hbw, htw]
    · have hi' : ¬ topWord w i = false := hi
      simp [hi, hi']
  have hbot : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inl i)) = false then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inl i)) true) else 0) =
      -((∏ i : Fin n, flipSign k (w (botIdx i))) *
        T (opE k n (Pi.single (botWord w) 1)) (topWord w)) := by
    rw [opE_single, map_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (botIdx i) = false then
        bendEquiv k n T (Function.update w (botIdx i) true) else 0) =
      -((∏ j : Fin n, flipSign k (w (botIdx j))) *
        (T (if botWord w i = true then Pi.single (Function.update (botWord w) i false) 1 else 0)
          (topWord w)))
    by_cases hi : w (botIdx i) = false
    · have hi' : botWord w i = true := by simp [botWord, hi]
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      rw [prod_flipSign_update_botIdx k w i true (by simp [hi])]
      have hbw : botWord (Function.update w (botIdx i) true) =
          Function.update (botWord w) i false := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [botWord]
        · have hne : botIdx j ≠ botIdx i := fun h => hji (botIdx_injective n h)
          simp [botWord, hji, hne]
      have htw : topWord (Function.update w (botIdx i) true) = topWord w := by
        ext j; simp [topWord, Function.update_of_ne (botIdx_ne_topIdx i j).symm]
      rw [hbw, htw, neg_mul]
    · have hi' : ¬ botWord w i = true := by simp [botWord, hi]
      simp [hi, hi']
  rw [htop, hbot, add_comm, sub_eq_add_neg]

/-- `bendEquiv` intertwines `opF` with the commutator `[opF, -]`. -/
theorem opF_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opF k (2 * n) (bendEquiv k n T) = bendEquiv k n (opF k n * T - T * opF k n) := by
  ext w
  rw [opF_apply, ← Equiv.sum_comp (bendSplitEquiv n), Fintype.sum_sum_type, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, mul_sub]
  have htop : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inr i)) = true then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inr i)) false) else 0) =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * opF k n (T (Pi.single (botWord w) 1))
        (topWord w) := by
    rw [opF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (topIdx i) = true then
        bendEquiv k n T (Function.update w (topIdx i) false) else 0) =
      (∏ j : Fin n, flipSign k (w (botIdx j))) *
        (if topWord w i = true then
          T (Pi.single (botWord w) 1) (Function.update (topWord w) i false) else 0)
    by_cases hi : w (topIdx i) = true
    · have hi' : topWord w i = true := hi
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      have hbot_upd : ∀ j : Fin n, Function.update w (topIdx i) false (botIdx j) = w (botIdx j) :=
        fun j => Function.update_of_ne (botIdx_ne_topIdx j i) false w
      have hbw : botWord (Function.update w (topIdx i) false) = botWord w := by
        ext j; simp [botWord, hbot_upd]
      have htw : topWord (Function.update w (topIdx i) false) =
          Function.update (topWord w) i false := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [topWord]
        · have hne : topIdx j ≠ topIdx i := fun h => hji (topIdx_injective n h)
          simp [topWord, hji, hne]
      simp only [hbot_upd, hbw, htw]
    · have hi' : ¬ topWord w i = true := hi
      simp [hi, hi']
  have hbot : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inl i)) = true then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inl i)) false) else 0) =
      -((∏ i : Fin n, flipSign k (w (botIdx i))) *
        T (opF k n (Pi.single (botWord w) 1)) (topWord w)) := by
    rw [opF_single, map_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (botIdx i) = true then
        bendEquiv k n T (Function.update w (botIdx i) false) else 0) =
      -((∏ j : Fin n, flipSign k (w (botIdx j))) *
        (T (if botWord w i = false then Pi.single (Function.update (botWord w) i true) 1 else 0)
          (topWord w)))
    by_cases hi : w (botIdx i) = true
    · have hi' : botWord w i = false := by simp [botWord, hi]
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      rw [prod_flipSign_update_botIdx k w i false (by simp [hi])]
      have hbw : botWord (Function.update w (botIdx i) false) =
          Function.update (botWord w) i true := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [botWord]
        · have hne : botIdx j ≠ botIdx i := fun h => hji (botIdx_injective n h)
          simp [botWord, hji, hne]
      have htw : topWord (Function.update w (botIdx i) false) = topWord w := by
        ext j; simp [topWord, Function.update_of_ne (botIdx_ne_topIdx i j).symm]
      rw [hbw, htw, neg_mul]
    · have hi' : ¬ botWord w i = false := by simp [botWord, hi]
      simp [hi, hi']
  rw [htop, hbot, add_comm, sub_eq_add_neg]

/-- `bendEquiv` intertwines `opH` with the commutator `[opH, -]`. -/
theorem opH_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opH k (2 * n) (bendEquiv k n T) = bendEquiv k n (opH k n * T - T * opH k n) := by
  ext w
  rw [opH_apply, bendEquiv_apply, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, opH_apply, opH_single,
    map_smul, Pi.smul_apply, smul_eq_mul]
  have hcnt : negCount w + negCount (botWord w) = n + negCount (topWord w) := by
    unfold negCount
    have hsplit : (univ.filter fun j : Fin (2 * n) => w j = true).card =
        (univ.filter fun i : Fin n => w (botIdx i) = true).card +
          (univ.filter fun i : Fin n => w (topIdx i) = true).card := by
      have hbij : (univ.filter fun j : Fin (2 * n) => w j = true).card =
          (univ.filter fun s : Fin n ⊕ Fin n => w (bendSplitEquiv n s) = true).card := by
        refine Finset.card_bij (fun j _ => (bendSplitEquiv n).symm j) ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; simpa using hj
        · intro _ _ _ _ h; exact (bendSplitEquiv n).symm.injective h
        · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
          exact ⟨bendSplitEquiv n s, hs, (bendSplitEquiv n).symm_apply_apply s⟩
      rw [hbij]
      let sL : Finset (Fin n ⊕ Fin n) := (univ.filter fun i : Fin n => w (botIdx i) = true).map
        ⟨Sum.inl, Sum.inl_injective⟩
      let sR : Finset (Fin n ⊕ Fin n) := (univ.filter fun i : Fin n => w (topIdx i) = true).map
        ⟨Sum.inr, Sum.inr_injective⟩
      have hdisj : Disjoint sL sR := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        simp only [sL, sR, mem_map, Function.Embedding.coeFn_mk] at hxL hxR
        rcases hxL with ⟨_, _, rfl⟩
        rcases hxR with ⟨_, _, h⟩
        simp at h
      have hunion : (univ.filter fun s : Fin n ⊕ Fin n => w (bendSplitEquiv n s) = true) =
          sL ∪ sR := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_union, sL, sR, mem_map,
          Function.Embedding.coeFn_mk]
        cases s with
        | inl i => simp [bendSplitEquiv]
        | inr i => simp [bendSplitEquiv]
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hcompl : (univ.filter fun i : Fin n => w (botIdx i) = true).card +
        (univ.filter fun i : Fin n => botWord w i = true).card = n := by
      have hdisj : Disjoint (univ.filter fun i : Fin n => w (botIdx i) = true)
          (univ.filter fun i : Fin n => botWord w i = true) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; simp [botWord, h1] at h2
      have hunion : (univ.filter fun i : Fin n => w (botIdx i) = true) ∪
          (univ.filter fun i : Fin n => botWord w i = true) = univ := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, botWord]
        cases h : w (botIdx i) <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have htop_eq : (univ.filter fun i : Fin n => w (topIdx i) = true).card =
        (univ.filter fun i : Fin n => topWord w i = true).card := rfl
    omega
  have hscalar : (((2 * n : ℕ) : ℤ) - 2 * (negCount w : ℤ) : ℤ) =
      ((n : ℤ) - 2 * (negCount (topWord w) : ℤ)) - ((n : ℤ) - 2 * (negCount (botWord w) : ℤ)) := by
    omega
  rw [hscalar, Int.cast_sub]
  ring

/-- `T` lies in `sl2EndSubalgebra k n` if and only if `bendEquiv k n T` is an `sl₂`-invariant. -/
theorem mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants {n : ℕ}
    (T : Module.End k (TensorPower k n)) :
    T ∈ sl2EndSubalgebra k n ↔ bendEquiv k n T ∈ sl2Invariants k (2 * n) := by
  rw [mem_sl2EndSubalgebra, mem_sl2Invariants, opE_bendEquiv, opF_bendEquiv, opH_bendEquiv]
  have hiff : ∀ X : Module.End k (TensorPower k n),
      T * X = X * T ↔ bendEquiv k n (X * T - T * X) = 0 := fun X => by
    rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero, eq_comm]
  rw [hiff, hiff, hiff]

/-- Linear equivalence between the `sl₂`-commutant `sl2EndSubalgebra k n` and the invariant space
`sl2Invariants k (2 * n)`. -/
def sl2EndEquivInvariants (n : ℕ) :
    sl2EndSubalgebra k n ≃ₗ[k] sl2Invariants k (2 * n) where
  toFun T := ⟨bendEquiv k n T.val,
    (mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants k T.val).mp T.property⟩
  invFun v := ⟨(bendEquiv k n).symm v.val,
    (mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants k _).mpr (by simp [v.property])⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add (bendEquiv k n) _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul (bendEquiv k n) _ _
  left_inv T := by apply Subtype.ext; exact (bendEquiv k n).symm_apply_apply T.val
  right_inv v := by apply Subtype.ext; exact (bendEquiv k n).apply_symm_apply v.val

/-- Over any characteristic-zero field `K`, `dim_K End_{sl₂}(V^{⊗ n}) = catalan n`. -/
theorem finrank_sl2EndSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (sl2EndSubalgebra K n) = catalan n := by
  rw [(sl2EndEquivInvariants K n).finrank_eq, sl2Invariants, finrank_sl2Invariants_eq_catalan n]

/-- The planar tangle diagram operator `End_k(V^{⊗ n})` corresponding to a noncrossing matching
`M : NoncrossingMatching n` via the inverse bending equivalence. -/
def tangleDiagramOp {n : ℕ} (M : NoncrossingMatching n) : Module.End k (TensorPower k n) :=
  (bendEquiv k n).symm (matchingTensor k M)

@[simp]
theorem bendEquiv_tangleDiagramOp {n : ℕ} (M : NoncrossingMatching n) :
    bendEquiv k n (tangleDiagramOp k M) = matchingTensor k M :=
  (bendEquiv k n).apply_symm_apply _

theorem tangleDiagramOp_mem_sl2EndSubalgebra {n : ℕ} (M : NoncrossingMatching n) :
    tangleDiagramOp k M ∈ sl2EndSubalgebra k n := by
  rw [mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants, bendEquiv_tangleDiagramOp]
  exact mem_invariants_matchingTensor k M

/-- `tangleDiagramOp k M` bundled as an element of `sl2EndSubalgebra k n`. -/
def tangleDiagramOpSub {n : ℕ} (M : NoncrossingMatching n) : sl2EndSubalgebra k n :=
  ⟨tangleDiagramOp k M, tangleDiagramOp_mem_sl2EndSubalgebra k M⟩

/-- Over any commutative ring `k`, the planar tangle diagram operators are linearly independent. -/
theorem tangleDiagramOp_linearIndependent (n : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching n => tangleDiagramOp k M) :=
  (matchingTensor_leadingWord_linearIndependent k n).map' (bendEquiv k n).symm.toLinearMap
    (bendEquiv k n).symm.ker

/-- Over any characteristic-zero field `K`, the planar tangle diagram operators form an explicit
basis of `sl2EndSubalgebra K n`. -/
def sl2EndBasisTangleDiagramOp {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.Basis (NoncrossingMatching n) K (sl2EndSubalgebra K n) :=
  (sl2InvBasisNoncrossingMatching (K := K) n).map (sl2EndEquivInvariants K n).symm

@[simp]
theorem sl2EndBasisTangleDiagramOp_apply {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (M : NoncrossingMatching n) :
    ((sl2EndBasisTangleDiagramOp (K := K) n M : sl2EndSubalgebra K n) :
        Module.End K (TensorPower K n)) = tangleDiagramOp K M := by
  simp [sl2EndBasisTangleDiagramOp, sl2EndEquivInvariants, tangleDiagramOp]

end Bending

end ExoticS4.SchurWeylSL2
