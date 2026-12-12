/-
Truncated free associative algebra `TruncatedFreeAlg R α d` with ring structure and commutator
filtration, used for the Magnus expansion of free groups.
-/
module

public import ExoticS4.Lib.Algebra.LyndonFoxAlexander

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Truncated Free Associative Algebra and Commutator Filtration

Continuing `ExoticS4.Lib.Algebra.LyndonFoxAlexander`: constructs `TruncatedFreeAlg R α d`,
its ring structure, units `1 + X_i`, and commutator filtration estimates.
-/

@[expose] public noncomputable section

namespace ExoticS4.FoxMagnusCalculus

/-! ### Part 4: Magnus Expansion and Residual Nilpotence of Free Groups -/

section TruncatedFreeAlg

/-- The truncated noncommutative polynomial algebra `R⟨⟨α⟩⟩ / (deg ≥ d)`, represented as
finitely supported functions `{w : List α // w.length < d} →₀ R` with concatenation multiplication
dropping words of length `≥ d`. -/
structure TruncatedFreeAlg (R : Type*) (α : Type*) (d : ℕ) [Semiring R] where
  /-- The underlying finitely supported function on words of length `< d`. -/
  toFinsupp : {w : List α // w.length < d} →₀ R

namespace TruncatedFreeAlg

variable {R : Type*} {α : Type*} {d : ℕ}

section RingStructure

variable [Ring R]

@[ext]
theorem ext {x y : TruncatedFreeAlg R α d} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x
  cases y
  congr

/-- Extract the coefficient of an arbitrary word `w : List α` (returning `0` if `w.length ≥ d`). -/
def coeff (x : TruncatedFreeAlg R α d) (w : List α) : R :=
  if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0

theorem coeff_eq_zero_of_le (x : TruncatedFreeAlg R α d) {w : List α} (hw : d ≤ w.length) :
    x.coeff w = 0 := by
  simp [coeff, Nat.not_lt.mpr hw]

theorem ext_coeff {x y : TruncatedFreeAlg R α d} (h : ∀ w : List α, x.coeff w = y.coeff w) :
    x = y := by
  apply ext
  ext ⟨w, hw⟩
  have := h w
  simpa [coeff, hw] using this

/-- Basis monomial `c · w` (returning `0` if `w.length ≥ d`). -/
def single (w : List α) (c : R) : TruncatedFreeAlg R α d :=
  ⟨if h : w.length < d then Finsupp.single ⟨w, h⟩ c else 0⟩

@[simp]
theorem coeff_single [DecidableEq α] (w u : List α) (c : R) :
    (single (d := d) w c).coeff u = if u = w ∧ w.length < d then c else 0 := by
  unfold single coeff
  by_cases hu : u.length < d
  · by_cases hw : w.length < d
    · simp only [hu, hw, ↓reduceDIte, Finsupp.single_apply, Subtype.mk.injEq, and_true]
      by_cases h : w = u
      · subst h; simp
      · have h' : u ≠ w := Ne.symm h
        simp [h, h']
    · simp [hu, hw]
  · have hnot : ¬ (u = w ∧ w.length < d) := by
      rintro ⟨rfl, hw⟩
      exact hu hw
    simp [hu, hnot]

instance : AddCommGroup (TruncatedFreeAlg R α d) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n x := ext <| by
    change ((n.succ : ℕ) : ℤ) • x.toFinsupp = (n : ℤ) • x.toFinsupp + x.toFinsupp
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := ext <| by
    change Int.negSucc n • x.toFinsupp = -(((n.succ : ℕ) : ℤ) • x.toFinsupp)
    rw [Int.negSucc_eq, neg_smul]
    rfl

@[simp]
theorem coeff_zero (w : List α) : (0 : TruncatedFreeAlg R α d).coeff w = 0 := by
  change (if h : w.length < d then (0 : {w : List α // w.length < d} →₀ R) ⟨w, h⟩ else 0) = 0
  simp

@[simp]
theorem coeff_add (x y : TruncatedFreeAlg R α d) (w : List α) :
    (x + y).coeff w = x.coeff w + y.coeff w := by
  change (if h : w.length < d then (x.toFinsupp + y.toFinsupp) ⟨w, h⟩ else 0) =
    (if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0) +
    (if h : w.length < d then y.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

@[simp]
theorem coeff_neg (x : TruncatedFreeAlg R α d) (w : List α) :
    (-x).coeff w = -x.coeff w := by
  change (if h : w.length < d then (-x.toFinsupp) ⟨w, h⟩ else 0) =
    -(if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

@[simp]
theorem coeff_sub (x y : TruncatedFreeAlg R α d) (w : List α) :
    (x - y).coeff w = x.coeff w - y.coeff w := by
  change (if h : w.length < d then (x.toFinsupp - y.toFinsupp) ⟨w, h⟩ else 0) =
    (if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0) -
    (if h : w.length < d then y.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

/-- Product of two single truncated monomials, dropping terms of length `≥ d`. -/
def mulTerm (w₁ w₂ : {w : List α // w.length < d}) (c₁ c₂ : R) :
    {w : List α // w.length < d} →₀ R :=
  if h : (w₁.val ++ w₂.val).length < d then
    Finsupp.single ⟨w₁.val ++ w₂.val, h⟩ (c₁ * c₂)
  else 0

/-- Multiplication by word concatenation, dropping terms of length `≥ d`. -/
def mul (x y : TruncatedFreeAlg R α d) : TruncatedFreeAlg R α d :=
  ⟨x.toFinsupp.sum fun w₁ c₁ => y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂⟩

/-- Multiplicative unit `1 = single [] 1` (or `0` when `d = 0`). -/
def one : TruncatedFreeAlg R α d :=
  single [] 1

theorem mul_single_single (w₁ w₂ : List α) (c₁ c₂ : R) :
    mul (single (d := d) w₁ c₁) (single (d := d) w₂ c₂) =
      single (d := d) (w₁ ++ w₂) (c₁ * c₂) := by
  apply ext
  unfold mul single mulTerm
  by_cases h1 : w₁.length < d
  · by_cases h2 : w₂.length < d
    · simp only [h1, h2, ↓reduceDIte]
      rw [Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by split_ifs <;> simp)]
    · have h12 : ¬ (w₁ ++ w₂).length < d := by
        rw [List.length_append]
        omega
      simp only [h1, h2, h12, ↓reduceDIte]
      simp
  · have h12 : ¬ (w₁ ++ w₂).length < d := by
      rw [List.length_append]
      omega
    simp only [h1, h12, ↓reduceDIte]
    simp

theorem mul_zero_right (x : TruncatedFreeAlg R α d) : mul x 0 = 0 := by
  apply ext
  unfold mul
  change x.toFinsupp.sum (fun w₁ c₁ =>
      (0 : {w : List α // w.length < d} →₀ R).sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) = 0
  simp

theorem zero_mul_left (y : TruncatedFreeAlg R α d) : mul 0 y = 0 := by
  apply ext
  unfold mul
  change (0 : {w : List α // w.length < d} →₀ R).sum (fun w₁ c₁ =>
      y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) = 0
  simp

theorem mul_add_right (x y z : TruncatedFreeAlg R α d) :
    mul x (y + z) = mul x y + mul x z := by
  apply ext
  unfold mul
  change x.toFinsupp.sum (fun w₁ c₁ =>
      (y.toFinsupp + z.toFinsupp).sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) =
    x.toFinsupp.sum (fun w₁ c₁ => y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) +
    x.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by unfold mulTerm; split_ifs <;> simp)
    (fun _ _ _ => by unfold mulTerm; split_ifs <;> simp [mul_add, Finsupp.single_add])]

theorem add_mul_left (x y z : TruncatedFreeAlg R α d) :
    mul (x + y) z = mul x z + mul y z := by
  apply ext
  unfold mul
  change (x.toFinsupp + y.toFinsupp).sum (fun w₁ c₁ =>
      z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) =
    x.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) +
    y.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂)
  rw [Finsupp.sum_add_index']
  · intro _
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro _ _
    unfold mulTerm
    dsimp only
    split_ifs <;> simp
  · intro _ _ _
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ => ?_
    unfold mulTerm
    split_ifs <;> simp [add_mul, Finsupp.single_add]

theorem induction_on {P : TruncatedFreeAlg R α d → Prop}
    (h0 : P 0)
    (hsingle : ∀ (w : List α) (c : R), P (single w c))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (x : TruncatedFreeAlg R α d) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f₁ f₂ ih₁ ih₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ ih₁ ih₂
  | single w c =>
    have hEq : (⟨Finsupp.single w c⟩ : TruncatedFreeAlg R α d) = single w.val c := by
      apply ext
      simp [single, w.property]
    rw [hEq]
    exact hsingle w.val c

instance : Ring (TruncatedFreeAlg R α d) where
  mul := mul
  one := one
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    induction x using induction_on with
    | h0 => simp only [zero_mul_left]
    | hadd x₁ x₂ ih₁ ih₂ => simp only [add_mul_left, ih₁, ih₂]
    | hsingle w₁ c₁ =>
      induction y using induction_on with
      | h0 => simp only [mul_zero_right, zero_mul_left]
      | hadd y₁ y₂ ih₁ ih₂ => simp only [mul_add_right, add_mul_left, ih₁, ih₂]
      | hsingle w₂ c₂ =>
        induction z using induction_on with
        | h0 => simp only [mul_zero_right]
        | hadd z₁ z₂ ih₁ ih₂ => simp only [mul_add_right, ih₁, ih₂]
        | hsingle w₃ c₃ =>
          simp only [mul_single_single, List.append_assoc, mul_assoc]
  one_mul x := by
    change mul one x = x
    induction x using induction_on with
    | h0 => exact mul_zero_right _
    | hadd x₁ x₂ ih₁ ih₂ => simp only [mul_add_right, ih₁, ih₂]
    | hsingle w c =>
      change mul (single [] 1) (single w c) = single w c
      rw [mul_single_single, List.nil_append, one_mul]
  mul_one x := by
    change mul x one = x
    induction x using induction_on with
    | h0 => exact zero_mul_left _
    | hadd x₁ x₂ ih₁ ih₂ => simp only [add_mul_left, ih₁, ih₂]
    | hsingle w c =>
      change mul (single w c) (single [] 1) = single w c
      rw [mul_single_single, List.append_nil, mul_one]
  left_distrib := mul_add_right
  right_distrib := add_mul_left
  zero_mul := zero_mul_left
  mul_zero := mul_zero_right

@[simp]
theorem single_mul_single (w₁ w₂ : List α) (c₁ c₂ : R) :
    single (d := d) w₁ c₁ * single (d := d) w₂ c₂ = single (d := d) (w₁ ++ w₂) (c₁ * c₂) :=
  mul_single_single w₁ w₂ c₁ c₂

@[simp]
theorem coeff_one (w : List α) :
    (1 : TruncatedFreeAlg R α d).coeff w = if w = [] ∧ 0 < d then 1 else 0 := by
  classical
  change (single (d := d) [] (1 : R)).coeff w = _
  simp

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TruncatedFreeAlg R α d) (w : List α) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Convolution formula for coefficients of a product** in `TruncatedFreeAlg R α d`:
for `w.length < d`,
`coeff (x * y) w = ∑ i ∈ Finset.range (w.length + 1), coeff x (w.take i) * coeff y (w.drop i)`. -/
theorem coeff_mul (x y : TruncatedFreeAlg R α d) {w : List α}
    (hw : w.length < d) :
    (x * y).coeff w =
      ∑ i ∈ Finset.range (w.length + 1), x.coeff (w.take i) * y.coeff (w.drop i) := by
  classical
  induction x using induction_on with
  | h0 => simp
  | hadd x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul, coeff_add, ih₁, ih₂, Finset.sum_add_distrib]
  | hsingle u c₁ =>
    induction y using induction_on with
    | h0 => simp
    | hadd y₁ y₂ ih₁ ih₂ =>
      simp only [mul_add, coeff_add, ih₁, ih₂, Finset.sum_add_distrib]
    | hsingle v c₂ =>
      rw [single_mul_single, coeff_single]
      by_cases huv : w = u ++ v
      · subst huv
        have hu : u.length < d := by
          rw [List.length_append] at hw
          omega
        have hv : v.length < d := by
          rw [List.length_append] at hw
          omega
        simp only [hw, and_true, ↓reduceIte]
        have hu_mem : u.length ∈ Finset.range ((u ++ v).length + 1) := by
          rw [Finset.mem_range, List.length_append]
          omega
        rw [Finset.sum_eq_single u.length]
        · simp [hu, hv]
        · intro i hi hne
          rw [coeff_single]
          have htake_ne : (u ++ v).take i ≠ u := by
            intro hEq
            have hlen := congrArg List.length hEq
            rw [List.length_take] at hlen
            rw [Finset.mem_range] at hi
            omega
          simp [htake_ne]
        · intro hnot
          exact absurd hu_mem hnot
      · simp only [huv, false_and, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_single, coeff_single]
        by_cases h1 : w.take i = u ∧ u.length < d
        · by_cases h2 : w.drop i = v ∧ v.length < d
          · exfalso
            apply huv
            rw [← List.take_append_drop i w, h1.1, h2.1]
          · simp [h2]
        · simp [h1]

/-- Generator monomial `X_i = single [i] 1` in `TruncatedFreeAlg R α d`. -/
def gen (i : α) : TruncatedFreeAlg R α d :=
  single [i] 1

theorem gen_pow (i : α) (k : ℕ) :
    (gen (R := R) (d := d) i) ^ k = single (List.replicate k i) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, gen, single_mul_single, one_mul, List.replicate_succ']

theorem gen_pow_eq_zero (i : α) {k : ℕ} (hk : d ≤ k) :
    (gen (R := R) (d := d) i) ^ k = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [gen_pow, coeff_zero, coeff_single]
  have hnot : ¬ k < d := Nat.not_lt.mpr hk
  simp [hnot]

private theorem geom_sum_telescope {A : Type*} [Ring A] (x : A) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) - ∑ k ∈ Finset.range n, x ^ (k + 1) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm, ih]
    abel

/-- The Magnus unit `1 + X_i ∈ (TruncatedFreeAlg R α d)ˣ`, with exact geometric-series inverse
`∑_{k < d} (-X_i)^k`. -/
def magnusUnit (d : ℕ) (i : α) : (TruncatedFreeAlg R α d)ˣ where
  val := 1 + gen i
  inv := ∑ k ∈ Finset.range d, (-gen i) ^ k
  val_inv := by
    have hmul : (1 + gen (R := R) (d := d) i) * (∑ k ∈ Finset.range d, (-gen i) ^ k) =
        1 - (-gen i) ^ d := by
      have hcomm : 1 + gen (R := R) (d := d) i = 1 - (-gen i) := by rw [sub_neg_eq_add]
      rw [hcomm, sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          ∑ x ∈ Finset.range d, (-gen (R := R) (d := d) i) * (-gen i) ^ x =
            ∑ x ∈ Finset.range d, (-gen i) ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => (pow_succ' _ _).symm
      rw [hshift]
      exact geom_sum_telescope (-gen i) d
    rw [hmul, neg_pow, gen_pow_eq_zero i le_rfl, mul_zero, sub_zero]
  inv_val := by
    have hmul : (∑ k ∈ Finset.range d, (-gen (R := R) (d := d) i) ^ k) * (1 + gen i) =
        1 - (-gen i) ^ d := by
      have hcomm : 1 + gen (R := R) (d := d) i = 1 - (-gen i) := by rw [sub_neg_eq_add]
      rw [hcomm, mul_sub, mul_one, Finset.sum_mul]
      have hshift :
          ∑ x ∈ Finset.range d, (-gen (R := R) (d := d) i) ^ x * (-gen i) =
            ∑ x ∈ Finset.range d, (-gen i) ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => (pow_succ _ _).symm
      rw [hshift]
      exact geom_sum_telescope (-gen i) d
    rw [hmul, neg_pow, gen_pow_eq_zero i le_rfl, mul_zero, sub_zero]

/-- Degree-`k` order filtration predicate: all coefficients of words of length `< k` vanish. -/
def HasOrderGe (x : TruncatedFreeAlg R α d) (k : ℕ) : Prop :=
  ∀ w : List α, w.length < k → x.coeff w = 0

theorem HasOrderGe.zero (k : ℕ) : HasOrderGe (0 : TruncatedFreeAlg R α d) k :=
  fun _ _ => coeff_zero _

theorem HasOrderGe.zero_order (x : TruncatedFreeAlg R α d) : HasOrderGe x 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem HasOrderGe.mono {x : TruncatedFreeAlg R α d} {k₁ k₂ : ℕ}
    (h : HasOrderGe x k₂) (hle : k₁ ≤ k₂) : HasOrderGe x k₁ :=
  fun w hw => h w (lt_of_lt_of_le hw hle)

theorem HasOrderGe.add {x y : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) (hy : HasOrderGe y k) : HasOrderGe (x + y) k := by
  intro w hw
  rw [coeff_add, hx w hw, hy w hw, add_zero]

theorem HasOrderGe.neg {x : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) : HasOrderGe (-x) k := by
  intro w hw
  rw [coeff_neg, hx w hw, neg_zero]

theorem HasOrderGe.sub {x y : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) (hy : HasOrderGe y k) : HasOrderGe (x - y) k := by
  intro w hw
  rw [coeff_sub, hx w hw, hy w hw, sub_zero]

theorem HasOrderGe.mul {x y : TruncatedFreeAlg R α d} {p q : ℕ}
    (hx : HasOrderGe x p) (hy : HasOrderGe y q) : HasOrderGe (x * y) (p + q) := by
  intro w hw
  by_cases hwd : w.length < d
  · rw [coeff_mul x y hwd]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hlen : (w.take i).length + (w.drop i).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    by_cases hp : (w.take i).length < p
    · rw [hx _ hp, zero_mul]
    · have hq : (w.drop i).length < q := by omega
      rw [hy _ hq, mul_zero]
  · exact coeff_eq_zero_of_le _ (Nat.le_of_not_lt hwd)

theorem HasOrderGe.eq_zero_of_ge {x : TruncatedFreeAlg R α d} (hx : HasOrderGe x d) :
    x = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_zero]
  by_cases hw : w.length < d
  · exact hx w hw
  · exact coeff_eq_zero_of_le x (Nat.le_of_not_lt hw)

/-- The `k`-th Magnus congruence subgroup `{u ∈ Aˣ | HasOrderGe (u - 1) k}`. -/
def magnusFiltration (R : Type*) (α : Type*) (d k : ℕ) [Ring R] :
    Subgroup (TruncatedFreeAlg R α d)ˣ where
  carrier := {u | HasOrderGe ((u : TruncatedFreeAlg R α d) - 1) k}
  one_mem' := by
    change HasOrderGe ((1 : TruncatedFreeAlg R α d) - 1) k
    rw [sub_self]
    exact HasOrderGe.zero k
  mul_mem' {u v} hu hv := by
    have hid : ((u * v : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        ((u : TruncatedFreeAlg R α d) - 1) * ((v : TruncatedFreeAlg R α d) - 1) +
        ((u : TruncatedFreeAlg R α d) - 1) +
        ((v : TruncatedFreeAlg R α d) - 1) := by
      simp only [Units.val_mul, sub_mul, mul_sub, one_mul, mul_one]
      abel
    change HasOrderGe (((u * v : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1) k
    rw [hid]
    exact (((hu.mul hv).mono (Nat.le_add_right k k)).add hu).add hv
  inv_mem' {u} hu := by
    have hid : ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        -(((u : TruncatedFreeAlg R α d) - 1) * ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _)) := by
      rw [sub_mul, one_mul, Units.mul_inv, neg_sub]
    change HasOrderGe (((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1) k
    rw [hid]
    exact (hu.mul (HasOrderGe.zero_order _)).neg

section CommutatorFiltration

open scoped commutatorElement

/-- Commutators strictly add filtration degrees:
`[F_p, F_q] ≤ F_{p + q}` in `(TruncatedFreeAlg R α d)ˣ`. -/
theorem commutator_magnusFiltration_le (p q : ℕ) :
    ⁅magnusFiltration R α d p, magnusFiltration R α d q⁆ ≤ magnusFiltration R α d (p + q) := by
  rw [Subgroup.commutator_le]
  intro u hu v hv
  change HasOrderGe ((⁅u, v⁆ : (TruncatedFreeAlg R α d)ˣ) - 1 : TruncatedFreeAlg R α d) (p + q)
  have hid :
      ((⁅u, v⁆ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        (((u : _) - 1) * ((v : _) - 1) - ((v : _) - 1) * ((u : _) - 1)) *
          ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _) *
          ((v⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _) := by
    have hcomm :
        (((u : TruncatedFreeAlg R α d) - 1) * ((v : _) - 1) -
          ((v : _) - 1) * ((u : _) - 1)) =
        (u : _) * (v : _) - (v : _) * (u : _) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hcomm, sub_mul, sub_mul, mul_assoc (v : TruncatedFreeAlg R α d) (u : _) _,
      Units.mul_inv, mul_one, Units.mul_inv, commutatorElement_def, Units.val_mul,
      Units.val_mul, Units.val_mul]
  rw [hid]
  have h1 : HasOrderGe (((u : TruncatedFreeAlg R α d) - 1) *
      ((v : TruncatedFreeAlg R α d) - 1)) (p + q) :=
    hu.mul hv
  have h2 : HasOrderGe (((v : TruncatedFreeAlg R α d) - 1) *
      ((u : TruncatedFreeAlg R α d) - 1)) (p + q) := by
    rw [add_comm]
    exact hv.mul hu
  have h3 := (h1.sub h2).mul (HasOrderGe.zero_order ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _))
  simpa using h3.mul (HasOrderGe.zero_order ((v⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _))

end CommutatorFiltration

end RingStructure

end TruncatedFreeAlg

end TruncatedFreeAlg

end ExoticS4.FoxMagnusCalculus
