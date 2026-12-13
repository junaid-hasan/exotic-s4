/-
Higher-degree Lie-ideal error bounds for `bch` and `bchComm` via the universal BCH polynomial
in `TruncFree N α`.
-/
module

public import ExoticS4.Lib.Algebra.TruncatedUniversalBCH

/-!
# Lie-Ideal Filtration Bounds for `bch` and `bchComm`

Continuing `ExoticS4.Lib.Algebra.TruncatedUniversalBCH`: proves Lie-ideal and commutator
filtration estimates for `bch` and `bchComm` used in the Malcev lower central series theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

section FreeAlgebraHopfDynkin

open TensorProduct

variable {α : Type*}

/-- Helper: every element of `idealPow (truncAugIdeal N α) k` lifts to an element of
`degGeIdeal k α`. -/
private theorem exists_rep_degGeIdeal_of_mem_idealPow_truncAugIdeal (N k : ℕ)
    {y : TruncFree N α} (hy : y ∈ idealPow (truncAugIdeal N α) k) :
    ∃ p ∈ degGeIdeal k α, truncMk N α p = y := by
  have hsurj : ∀ z ∈ truncAugIdeal N α, ∃ p ∈ augIdeal α, truncMk N α p = z := by
    intro z hz
    induction hz using TwoSidedIdeal.span_induction with
    | mem w hw => rcases hw with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    | zero => exact ⟨0, TwoSidedIdeal.zero_mem _, map_zero _⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨p, hp, rfl⟩; rcases hv with ⟨q, hq, rfl⟩
      exact ⟨p + q, TwoSidedIdeal.add_mem _ hp hq, map_add _ p q⟩
    | neg u _ hu => rcases hu with ⟨p, hp, rfl⟩; exact ⟨-p, TwoSidedIdeal.neg_mem _ hp, map_neg _ p⟩
    | left_absorb r u _ hu =>
      rcases hu with ⟨p, hp, rfl⟩; obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨r₀ * p, TwoSidedIdeal.mul_mem_left _ r₀ p hp, map_mul _ r₀ p⟩
    | right_absorb r u _ hu =>
      rcases hu with ⟨p, hp, rfl⟩; obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨p * r₀, TwoSidedIdeal.mul_mem_right _ p r₀ hp, map_mul _ p r₀⟩
  rw [idealPow_eq_span_listProd (truncAugIdeal N α) k] at hy
  induction hy using TwoSidedIdeal.span_induction with
  | mem z hz =>
    rcases hz with ⟨l, hl, hmem, rfl⟩
    have hlift : ∀ (l : List (TruncFree N α)), (∀ w ∈ l, w ∈ truncAugIdeal N α) →
        ∃ l₀ : List (FreeAlgebra ℚ α), l₀.length = l.length ∧
          (∀ p ∈ l₀, p ∈ augIdeal α) ∧ l₀.map (truncMk N α) = l := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
      | cons w l ih =>
        intro h
        obtain ⟨p, hp, rfl⟩ := hsurj w (h w List.mem_cons_self)
        obtain ⟨l₀, hlen, hmem₀, hmap⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
        refine ⟨p :: l₀, by simp [hlen], ?_, by simp [hmap]⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hmem₀ q hq'
    obtain ⟨l₀, hlen, hmem₀, rfl⟩ := hlift l hmem
    refine ⟨l₀.prod, ?_, map_list_prod (truncMk N α) l₀⟩
    apply idealPow_augIdeal_le_degGeIdeal k α
    rw [← hl, ← hlen]
    exact listProd_mem_idealPow hmem₀
  | zero => exact ⟨0, TwoSidedIdeal.zero_mem _, map_zero _⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨p, hp, rfl⟩; rcases hv with ⟨q, hq, rfl⟩
    exact ⟨p + q, TwoSidedIdeal.add_mem _ hp hq, map_add _ p q⟩
  | neg u _ hu =>
    rcases hu with ⟨p, hp, rfl⟩
    exact ⟨-p, TwoSidedIdeal.neg_mem _ hp, map_neg _ p⟩
  | left_absorb r u _ hu =>
    rcases hu with ⟨p, hp, rfl⟩; obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
    exact ⟨r₀ * p, TwoSidedIdeal.mul_mem_left _ r₀ p hp, map_mul _ r₀ p⟩
  | right_absorb r u _ hu =>
    rcases hu with ⟨p, hp, rfl⟩; obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
    exact ⟨p * r₀, TwoSidedIdeal.mul_mem_right _ p r₀ hp, map_mul _ p r₀⟩

private theorem homogPart_comp_projLt {m k : ℕ} (hmk : m < k) :
    (homogPart m).comp (projLt k) = homogPart (α := α) m := by
  refine freeLinearMap_ext_wordMonomial fun w => ?_
  simp only [LinearMap.comp_apply, projLt_wordMonomial, homogPart_wordMonomial]
  split_ifs with h1 h2
  · simp [h2]
  · simp [h2]
  · omega
  · simp

private theorem homogPart_truncSec_eq_zero_of_mem_idealPow {N k m : ℕ} (hmk : m < k) (hkN : k ≤ N)
    {y : TruncFree N α} (hy : y ∈ idealPow (truncAugIdeal N α) k) :
    homogPart m (truncSec N α y) = 0 := by
  obtain ⟨p, hp, rfl⟩ := exists_rep_degGeIdeal_of_mem_idealPow_truncAugIdeal N k hy
  rw [truncSec_truncMk]
  have h1 := LinearMap.congr_fun (homogPart_comp_projLt (α := α) (lt_of_lt_of_le hmk hkN)) p
  have h2 := LinearMap.congr_fun (homogPart_comp_projLt (α := α) hmk) p
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, ← h2, mem_degGeIdeal.mp hp, map_zero]

/-- Degree-1 homogeneous component of `universalBCH N` is `ι 0 + ι 1` (for `N ≥ 2`). -/
theorem homogPart_one_universalBCH {N : ℕ} (hN : 2 ≤ N) :
    homogPart 1 (universalBCH N) = FreeAlgebra.ι ℚ 0 + FreeAlgebra.ι ℚ 1 := by
  have hmod : bch (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0))
      (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) -
      (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0) + truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) ∈
      idealPow (truncAugIdeal N (Fin 2)) 2 :=
    bch_mod_pow_two (isNilpotentIdeal_truncAugIdeal N (Fin 2))
      (truncMk_ι_mem_truncAugIdeal N 0) (truncMk_ι_mem_truncAugIdeal N 1)
  have h0 := homogPart_truncSec_eq_zero_of_mem_idealPow (by omega : 1 < 2) hN hmod
  rw [map_sub, map_sub, map_add, map_add, ← universalBCH, truncSec_truncMk, truncSec_truncMk] at h0
  have hι : ∀ i : Fin 2, homogPart 1 (projLt N (FreeAlgebra.ι ℚ i)) = FreeAlgebra.ι ℚ i := by
    intro i
    have h1N : 1 < N := by omega
    rw [← wordMonomial_of i, projLt_wordMonomial, wordLen_of]
    simp only [h1N, ↓reduceIte]
    rw [homogPart_wordMonomial, wordLen_of]
    simp
  rw [hι 0, hι 1, sub_eq_zero] at h0
  exact h0

/-- Degree-1 homogeneous component of `universalBCHComm N` is `0` (for `N ≥ 3`). -/
theorem homogPart_one_universalBCHComm {N : ℕ} (hN : 3 ≤ N) :
    homogPart 1 (universalBCHComm N) = 0 := by
  have hmod : bchComm (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0))
      (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) -
      ⁅truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0), truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)⁆ ∈
      idealPow (truncAugIdeal N (Fin 2)) 3 :=
    bchComm_mod_pow_three (isNilpotentIdeal_truncAugIdeal N (Fin 2))
      (truncMk_ι_mem_truncAugIdeal N 0) (truncMk_ι_mem_truncAugIdeal N 1)
  have h0 := homogPart_truncSec_eq_zero_of_mem_idealPow (by omega : 1 < 3) hN hmod
  have hbr : ⁅truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0), truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)⁆ =
      truncMk N (Fin 2) ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ := by
    simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]
  rw [hbr, map_sub, map_sub, ← universalBCHComm, truncSec_truncMk] at h0
  have hbr1 : homogPart 1
      (projLt N ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆) = 0 := by
    rw [LieRing.of_associative_ring_bracket, ← wordMonomial_of (0 : Fin 2),
      ← wordMonomial_of (1 : Fin 2), ← wordMonomial_mul, ← wordMonomial_mul,
      map_sub, projLt_wordMonomial, projLt_wordMonomial, wordLen_mul, wordLen_mul,
      wordLen_of, wordLen_of]
    have hlt : 1 + 1 < N := by omega
    simp only [hlt, ↓reduceIte, map_sub, homogPart_wordMonomial, wordLen_mul, wordLen_of]
    simp
  rw [hbr1, sub_zero] at h0
  exact h0

/-- Degree-2 homogeneous component of `universalBCHComm N` is `⁅ι 0, ι 1⁆` (for `N ≥ 3`). -/
theorem homogPart_two_universalBCHComm {N : ℕ} (hN : 3 ≤ N) :
    homogPart 2 (universalBCHComm N) =
      ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ := by
  have hmod : bchComm (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0))
      (truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)) -
      ⁅truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0), truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)⁆ ∈
      idealPow (truncAugIdeal N (Fin 2)) 3 :=
    bchComm_mod_pow_three (isNilpotentIdeal_truncAugIdeal N (Fin 2))
      (truncMk_ι_mem_truncAugIdeal N 0) (truncMk_ι_mem_truncAugIdeal N 1)
  have h0 := homogPart_truncSec_eq_zero_of_mem_idealPow (by omega : 2 < 3) hN hmod
  have hbr : ⁅truncMk N (Fin 2) (FreeAlgebra.ι ℚ 0), truncMk N (Fin 2) (FreeAlgebra.ι ℚ 1)⁆ =
      truncMk N (Fin 2) ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ := by
    simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]
  rw [hbr, map_sub, map_sub, ← universalBCHComm, truncSec_truncMk] at h0
  have hbr2 : homogPart 2
      (projLt N ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆) =
      ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ := by
    rw [LieRing.of_associative_ring_bracket, ← wordMonomial_of (0 : Fin 2),
      ← wordMonomial_of (1 : Fin 2), ← wordMonomial_mul, ← wordMonomial_mul,
      map_sub, projLt_wordMonomial, projLt_wordMonomial, wordLen_mul, wordLen_mul,
      wordLen_of, wordLen_of]
    have hlt : 1 + 1 < N := by omega
    simp only [hlt, ↓reduceIte, map_sub, homogPart_wordMonomial, wordLen_mul, wordLen_of]
  rw [hbr2, sub_eq_zero] at h0
  exact h0

/-- Homogeneous polynomial expansion of `bch (t • x) (t • y)` in `t : ℚ`. -/
theorem bch_smul_eq_sum_homog {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (t : ℚ) :
    bch (t • x) (t • y) =
      ∑ m ∈ Ico 1 N, t ^ m • FreeAlgebra.lift ℚ ![x, y] (homogPart m (universalBCH N)) := by
  rw [← eval_universalBCH hN (smul_mem_twoSidedIdeal t hx) (smul_mem_twoSidedIdeal t hy)]
  have hf : ![t • x, t • y] = fun i : Fin 2 => t • ![x, y] i := by
    ext i; fin_cases i <;> rfl
  rw [hf]
  have h0 : homogPart 0 (universalBCH N) = 0 := by
    have hc := counit_eq_zero_of_isPrimitive (isPrimitive_universalBCH N)
    rw [counitAlgHom_eq_wordCoeff_one] at hc
    rw [eq_sum_wordMonomial (universalBCH N), map_sum]
    refine sum_eq_zero fun w _ => ?_
    rw [map_smul, homogPart_wordMonomial]
    split_ifs with hw
    · have hw1 : w = 1 := by
        rw [← FreeMonoid.ofList_toList w, List.eq_nil_of_length_eq_zero hw]; rfl
      rw [hw1, hc, zero_smul]
    · rw [smul_zero]
  conv_lhs => rw [← projLt_universalBCH N, projLt_eq_sum_homogPart]
  rw [map_sum]
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos N), h0, map_zero, zero_add]
    refine sum_congr rfl fun m _ => lift_smul_homogPart t ![x, y] m (universalBCH (N + 1))

/-- Homogeneous polynomial expansion of `bchComm (t • x) (t • y)` in `t : ℚ`. -/
theorem bchComm_smul_eq_sum_homog {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥) (h3 : 3 ≤ N)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (t : ℚ) :
    bchComm (t • x) (t • y) = t ^ 2 • ⁅x, y⁆ +
      ∑ m ∈ Ico 3 N, t ^ m • FreeAlgebra.lift ℚ ![x, y] (homogPart m (universalBCHComm N)) := by
  rw [← eval_universalBCHComm hN (smul_mem_twoSidedIdeal t hx) (smul_mem_twoSidedIdeal t hy)]
  have hf : ![t • x, t • y] = fun i : Fin 2 => t • ![x, y] i := by
    ext i; fin_cases i <;> rfl
  rw [hf]
  have h0 : homogPart 0 (universalBCHComm N) = 0 := by
    have hc := counit_eq_zero_of_isPrimitive (isPrimitive_universalBCHComm N)
    rw [counitAlgHom_eq_wordCoeff_one] at hc
    rw [eq_sum_wordMonomial (universalBCHComm N), map_sum]
    refine sum_eq_zero fun w _ => ?_
    rw [map_smul, homogPart_wordMonomial]
    split_ifs with hw
    · have hw1 : w = 1 := by
        rw [← FreeMonoid.ofList_toList w, List.eq_nil_of_length_eq_zero hw]; rfl
      rw [hw1, hc, zero_smul]
    · rw [smul_zero]
  conv_lhs => rw [← projLt_universalBCHComm N, projLt_eq_sum_homogPart]
  rw [map_sum, ← sum_range_add_sum_Ico _ h3]
  have h012 : ∑ m ∈ range 3,
      FreeAlgebra.lift ℚ (fun i : Fin 2 => t • ![x, y] i) (homogPart m (universalBCHComm N)) =
      t ^ 2 • ⁅x, y⁆ := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, h0, map_zero,
      homogPart_one_universalBCHComm h3, homogPart_two_universalBCHComm h3]
    rw [← homogPart_two_universalBCHComm h3, lift_smul_homogPart,
      homogPart_two_universalBCHComm h3]
    simp [LieRing.of_associative_ring_bracket]
  rw [h012]
  congr 1
  refine sum_congr rfl fun m _ => lift_smul_homogPart t ![x, y] m (universalBCHComm N)

/-- Evaluation of any left-nested word bracket of length `≥ 2` in `x ∈ L` and `y ∈ J` (where `J`
is a Lie ideal of `L`) lands in `⁅⊤, J⁆`; and if length `≥ 3`, it lands in `⁅⊤, ⁅⊤, J⁆⁆`. -/
private theorem eval_leftWordBracket_mem_lieIdeal {A : Type*} [Ring A] [Algebra ℚ A]
    (L : LieSubalgebra ℚ A) (J : LieIdeal ℚ L)
    {x : L} {y : L} (hy : y ∈ J) (l : List (Fin 2)) :
    (2 ≤ l.length →
      ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
        (z : A) = FreeAlgebra.lift ℚ ![(x : A), (y : A)] (leftWordBracket l)) ∧
    (3 ≤ l.length →
      ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
        (z : A) = FreeAlgebra.lift ℚ ![(x : A), (y : A)] (leftWordBracket l)) := by
  let ev := FreeAlgebra.lift ℚ ![(x : A), (y : A)]
  have hbase : ∀ (a b : Fin 2), ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
      (z : A) = ev (leftWordBracket [a, b]) := by
    intro a b
    fin_cases a <;> fin_cases b
    · refine ⟨0, zero_mem _, ?_⟩
      simp [leftWordBracket, ev, LieRing.of_associative_ring_bracket]
    · refine ⟨⁅x, y⁆, LieSubmodule.lie_mem_lie trivial hy, ?_⟩
      simp [leftWordBracket, ev, LieRing.of_associative_ring_bracket]
    · refine ⟨-⁅x, y⁆, neg_mem (LieSubmodule.lie_mem_lie trivial hy), ?_⟩
      simp [leftWordBracket, ev, LieRing.of_associative_ring_bracket]
    · refine ⟨0, zero_mem _, ?_⟩
      simp [leftWordBracket, ev, LieRing.of_associative_ring_bracket]
  have hstep : ∀ (K : LieIdeal ℚ L) (l : List (Fin 2)) (hl : l ≠ []) (a : Fin 2),
      (∃ z : L, z ∈ K ∧ (z : A) = ev (leftWordBracket l)) →
      ∃ w : L, w ∈ ⁅(⊤ : LieIdeal ℚ L), K⁆ ∧ (w : A) = ev (leftWordBracket (l ++ [a])) := by
    rintro K l hl a ⟨z, hz, heqz⟩
    rw [leftWordBracket_append_singleton hl, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul, ← heqz]
    fin_cases a
    · refine ⟨-⁅x, z⁆, neg_mem (LieSubmodule.lie_mem_lie trivial hz), ?_⟩
      simp [ev, LieRing.of_associative_ring_bracket]
    · refine ⟨-⁅y, z⁆, neg_mem (LieSubmodule.lie_mem_lie trivial hz), ?_⟩
      simp [ev, LieRing.of_associative_ring_bracket]
  constructor
  · intro hlen
    induction l using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l a ih =>
      by_cases hl2 : 2 ≤ l.length
      · obtain ⟨z, hz, heqz⟩ := ih hl2
        have hlne : l ≠ [] := fun h => by simp [h] at hl2
        obtain ⟨w, hw, heqw⟩ := hstep ⁅(⊤ : LieIdeal ℚ L), J⁆ l hlne a ⟨z, hz, heqz⟩
        exact ⟨w, LieSubmodule.lie_le_right _ _ hw, heqw⟩
      · have hl1 : l.length = 1 := by simp at hlen; omega
        rcases l with _ | ⟨b, _ | _⟩ <;> simp at hl1
        exact hbase b a
  · intro hlen
    induction l using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l a ih =>
      by_cases hl3 : 3 ≤ l.length
      · obtain ⟨z, hz, heqz⟩ := ih hl3
        have hlne : l ≠ [] := fun h => by simp [h] at hl3
        obtain ⟨w, hw, heqw⟩ := hstep ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ l hlne a
          ⟨z, hz, heqz⟩
        exact ⟨w, LieSubmodule.lie_le_right _ _ hw, heqw⟩
      · have hl2 : l.length = 2 := by simp at hlen; omega
        rcases l with _ | ⟨b, _ | ⟨c, _ | _⟩⟩ <;> simp at hl2
        exact hstep ⁅(⊤ : LieIdeal ℚ L), J⁆ [b, c] (List.cons_ne_nil _ _) a (hbase b c)

/-- **Lie-ideal refinement of BCH**: if `L ≤ I` is a `ℚ`-Lie subalgebra, `J` is a Lie ideal of `L`,
`x ∈ L`, and `y ∈ J`, then `bch x y - (x + y)` lies in `⁅⊤, J⁆`. -/
theorem bch_sub_add_mem_lieIdeal {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ A) (hLI : ∀ z : L, (z : A) ∈ I)
    (J : LieIdeal ℚ L) (x : L) {y : L} (hy : y ∈ J) :
    ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧ (z : A) = bch (x : A) (y : A) - ((x : A) + (y : A)) := by
  rcases hI with ⟨N, hN⟩
  have hN' : idealPow I (max N 2) = ⊥ :=
    le_bot_iff.mp ((idealPow_anti I (le_max_left N 2)).trans (le_of_eq hN))
  set M := max N 2
  have h2M : 2 ≤ M := le_max_right N 2
  rw [bch_eq_dynkin_sum hN' (hLI x) (hLI y)]
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2) h2M]
  have hdeg1 : ∑ m ∈ Ico (1 : ℕ) 2, (m : ℚ)⁻¹ •
      FreeAlgebra.lift ℚ ![(x : A), (y : A)]
        (leftDynkinBracket (homogPart m (universalBCH M))) = (x : A) + (y : A) := by
    have h12 : Ico 1 2 = {1} := by decide
    rw [h12, sum_singleton, homogPart_one_universalBCH h2M]
    have hι : ∀ i : Fin 2, leftDynkinBracket (FreeAlgebra.ι ℚ i) = FreeAlgebra.ι ℚ i := by
      intro i
      rw [← wordMonomial_of i, leftDynkinBracket_wordMonomial, FreeMonoid.toList_of,
        wordMonomial_of]
      rfl
    rw [map_add, hι 0, hι 1, map_add]
    simp
  rw [hdeg1, add_sub_cancel_left]
  -- Each summand for `m ≥ 2` is a linear combination of `leftWordBracket l` (`l.length = m ≥ 2`).
  have hterm : ∀ m ∈ Ico 2 M, ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
      (z : A) = (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
        (leftDynkinBracket (homogPart m (universalBCH M))) := by
    intro m hm
    have hm2 : 2 ≤ m := (mem_Ico.mp hm).1
    rw [eq_sum_wordMonomial (universalBCH M), map_sum, map_sum, map_sum]
    suffices ∀ s : Finset (FreeMonoid (Fin 2)), ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
        (z : A) = ∑ w ∈ s, FreeAlgebra.lift ℚ ![(x : A), (y : A)]
          (leftDynkinBracket (homogPart m (wordCoeff w (universalBCH M) • wordMonomial w))) by
      obtain ⟨z, hz, heq⟩ := this _
      refine ⟨(m : ℚ)⁻¹ • z, SMulMemClass.smul_mem _ hz, ?_⟩
      rw [← heq]
      rfl
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert w s hw ih =>
      obtain ⟨z₁, hz₁, heq₁⟩ := ih
      rw [sum_insert hw, ← heq₁]
      simp only [map_smul, homogPart_wordMonomial]
      split_ifs with hlen
      · rw [leftDynkinBracket_wordMonomial]
        have hlen2 : 2 ≤ (FreeMonoid.toList w).length := by unfold wordLen at hlen; omega
        obtain ⟨z₂, hz₂, heq₂⟩ :=
          (eval_leftWordBracket_mem_lieIdeal L J hy (FreeMonoid.toList w)).1 hlen2
        refine ⟨wordCoeff w (universalBCH M) • z₂ + z₁,
          add_mem (SMulMemClass.smul_mem _ hz₂) hz₁, ?_⟩
        rw [← heq₂]
        rfl
      · exact ⟨z₁, hz₁, by simp⟩
  classical
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
      (z : A) = (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
        (leftDynkinBracket (homogPart m (universalBCH M)))) →
      ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), J⁆ ∧
        (z : A) = ∑ m ∈ s, (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
          (leftDynkinBracket (homogPart m (universalBCH M))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, zero_mem _, by simp⟩
    | insert a s ha ih =>
      intro h
      obtain ⟨z₁, hz₁, heq₁⟩ := h a (mem_insert_self a s)
      obtain ⟨z₂, hz₂, heq₂⟩ := ih fun m hm => h m (mem_insert_of_mem hm)
      refine ⟨z₁ + z₂, add_mem hz₁ hz₂, ?_⟩
      rw [sum_insert ha, ← heq₁, ← heq₂]
      rfl
  exact hsum (Ico 2 M) hterm

/-- **Double-bracket Lie-ideal refinement of `bchComm`**: if `L ≤ I` is a `ℚ`-Lie subalgebra,
`J` is a Lie ideal of `L`, `x ∈ L`, and `y ∈ J`, then `bchComm x y - ⁅x, y⁆` lies in
`⁅⊤, ⁅⊤, J⁆⁆`. -/
theorem bchComm_sub_lie_mem_doubleBracket {A : Type*} [Ring A] [Algebra ℚ A]
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ A) (hLI : ∀ z : L, (z : A) ∈ I)
    (J : LieIdeal ℚ L) (x : L) {y : L} (hy : y ∈ J) :
    ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
      (z : A) = bchComm (x : A) (y : A) - ⁅(x : A), (y : A)⁆ := by
  rcases hI with ⟨N, hN⟩
  have hN' : idealPow I (max N 3) = ⊥ :=
    le_bot_iff.mp ((idealPow_anti I (le_max_left N 3)).trans (le_of_eq hN))
  set M := max N 3
  have h3M : 3 ≤ M := le_max_right N 3
  rw [bchComm_eq_dynkin_sum hN' (hLI x) (hLI y)]
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 3) h3M]
  have hdeg12 : ∑ m ∈ Ico (1 : ℕ) 3, (m : ℚ)⁻¹ •
      FreeAlgebra.lift ℚ ![(x : A), (y : A)]
        (leftDynkinBracket (homogPart m (universalBCHComm M))) = ⁅(x : A), (y : A)⁆ := by
    have h13 : Ico 1 3 = {1, 2} := by decide
    rw [h13, sum_insert (by decide), sum_singleton, homogPart_one_universalBCHComm h3M,
      homogPart_two_universalBCHComm h3M, map_zero, map_zero, smul_zero, zero_add]
    have hbr_dyn : leftDynkinBracket ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ =
        (2 : ℚ) • ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ := by
      have hprim : IsPrimitive ⁅FreeAlgebra.ι ℚ (0 : Fin 2), FreeAlgebra.ι ℚ (1 : Fin 2)⁆ :=
        isPrimitive_lie (isPrimitive_ι 0) (isPrimitive_ι 1)
      rw [leftDynkinBracket_eq_degOp_of_isPrimitive hprim, degOp_lie, degOp_ι, degOp_ι,
        ← two_smul ℚ]
    rw [hbr_dyn, map_smul, smul_smul]
    norm_num
    simp [LieRing.of_associative_ring_bracket]
  rw [hdeg12, add_sub_cancel_left]
  have hterm : ∀ m ∈ Ico 3 M, ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
      (z : A) = (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
        (leftDynkinBracket (homogPart m (universalBCHComm M))) := by
    intro m hm
    have hm3 : 3 ≤ m := (mem_Ico.mp hm).1
    rw [eq_sum_wordMonomial (universalBCHComm M), map_sum, map_sum, map_sum]
    suffices ∀ s : Finset (FreeMonoid (Fin 2)),
        ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
          (z : A) = ∑ w ∈ s, FreeAlgebra.lift ℚ ![(x : A), (y : A)]
            (leftDynkinBracket (homogPart m (wordCoeff w (universalBCHComm M) • wordMonomial w))) by
      obtain ⟨z, hz, heq⟩ := this _
      refine ⟨(m : ℚ)⁻¹ • z, SMulMemClass.smul_mem _ hz, ?_⟩
      rw [← heq]
      rfl
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert w s hw ih =>
      obtain ⟨z₁, hz₁, heq₁⟩ := ih
      rw [sum_insert hw, ← heq₁]
      simp only [map_smul, homogPart_wordMonomial]
      split_ifs with hlen
      · rw [leftDynkinBracket_wordMonomial]
        have hlen3 : 3 ≤ (FreeMonoid.toList w).length := by unfold wordLen at hlen; omega
        obtain ⟨z₂, hz₂, heq₂⟩ :=
          (eval_leftWordBracket_mem_lieIdeal L J hy (FreeMonoid.toList w)).2 hlen3
        refine ⟨wordCoeff w (universalBCHComm M) • z₂ + z₁,
          add_mem (SMulMemClass.smul_mem _ hz₂) hz₁, ?_⟩
        rw [← heq₂]
        rfl
      · exact ⟨z₁, hz₁, by simp⟩
  classical
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s,
      ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
        (z : A) = (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
          (leftDynkinBracket (homogPart m (universalBCHComm M)))) →
      ∃ z : L, z ∈ ⁅(⊤ : LieIdeal ℚ L), ⁅(⊤ : LieIdeal ℚ L), J⁆⁆ ∧
        (z : A) = ∑ m ∈ s, (m : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![(x : A), (y : A)]
          (leftDynkinBracket (homogPart m (universalBCHComm M))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, zero_mem _, by simp⟩
    | insert a s ha ih =>
      intro h
      obtain ⟨z₁, hz₁, heq₁⟩ := h a (mem_insert_self a s)
      obtain ⟨z₂, hz₂, heq₂⟩ := ih fun m hm => h m (mem_insert_of_mem hm)
      refine ⟨z₁ + z₂, add_mem hz₁ hz₂, ?_⟩
      rw [sum_insert ha, ← heq₁, ← heq₂]
      rfl
  exact hsum (Ico 3 M) hterm

end FreeAlgebraHopfDynkin

end ExoticS4.NilpotentBCHMalcev
