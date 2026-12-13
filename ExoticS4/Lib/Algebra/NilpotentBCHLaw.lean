/-
Adjoint exponential identity `Ad(exp x) = exp(ad x)`, unipotent subgroup `1 + I`,
Baker–Campbell–Hausdorff group law `bch`, and explicit BCH formulas up to degree 4.
-/
module

public import ExoticS4.Lib.Algebra.NilpotentExpLog

/-!
# Adjoint Exponential Identity, Unipotent Subgroups, and BCH Group Law

Continuing `ExoticS4.Lib.Algebra.NilpotentExpLog`: proves `conj_nilExp_eq_adExp`, constructs
`UnipotentSubgroup`, proves the BCH group laws (`bch_assoc`, `bch_conj`), and derives explicit
degree-4 and Heisenberg BCH formulas.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

/-! #### Adjoint exponential identity `Ad(exp x) = exp(ad x)` -/

section AdjointExp

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The adjoint linear operator `adMap x a = x * a - a * x` on a `ℚ`-algebra `A`. -/
def adMap (x : A) : Module.End ℚ A :=
  LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x

@[simp]
theorem adMap_apply (x a : A) : adMap x a = x * a - a * x := rfl

theorem adMap_eq_bracket (x a : A) : adMap x a = ⁅x, a⁆ := rfl

theorem adMap_pow_eq_iterate (x : A) (k : ℕ) (a : A) :
    (adMap x ^ k) a = (adMap x)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

theorem mulLeft_pow_apply (x : A) (k : ℕ) (a : A) :
    (LinearMap.mulLeft ℚ x ^ k) a = x ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

theorem mulRight_pow_apply (x : A) (k : ℕ) (a : A) :
    (LinearMap.mulRight ℚ x ^ k) a = a * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, pow_succ, mul_assoc]

theorem neg_mulRight_pow_apply (x : A) (k : ℕ) (a : A) :
    ((-LinearMap.mulRight ℚ x) ^ k) a = a * (-x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, LinearMap.mulRight_apply,
      pow_succ, mul_neg, mul_assoc, mul_neg]

theorem commute_mulLeft_mulRight (x : A) :
    Commute (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ x) := by
  ext a
  simp [mul_assoc]

theorem isNilpotent_mulLeft {x : A} (hx : IsNilpotent x) :
    IsNilpotent (LinearMap.mulLeft ℚ x) := by
  rcases hx with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  ext a
  rw [mulLeft_pow_apply, hN, zero_mul, LinearMap.zero_apply]

theorem isNilpotent_mulRight {x : A} (hx : IsNilpotent x) :
    IsNilpotent (LinearMap.mulRight ℚ x) := by
  rcases hx with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  ext a
  rw [mulRight_pow_apply, hN, mul_zero, LinearMap.zero_apply]

theorem adMap_pow_eq_zero {x : A} {N : ℕ} (hx : x ^ N = 0) :
    adMap x ^ (2 * N) = 0 := by
  have hL : LinearMap.mulLeft ℚ x ^ N = 0 := by
    ext a
    rw [mulLeft_pow_apply, hx, zero_mul, LinearMap.zero_apply]
  have hR : (-LinearMap.mulRight ℚ x) ^ N = 0 := by
    ext a
    rw [neg_mulRight_pow_apply, neg_pow, hx, mul_zero, mul_zero, LinearMap.zero_apply]
  have hc : Commute (LinearMap.mulLeft ℚ x) (-LinearMap.mulRight ℚ x) :=
    (commute_mulLeft_mulRight x).neg_right
  have hadd : adMap x = LinearMap.mulLeft ℚ x + (-LinearMap.mulRight ℚ x) := sub_eq_add_neg _ _
  rw [hadd]
  exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hc hL hR (by omega)

theorem isNilpotent_adMap {x : A} (hx : IsNilpotent x) :
    IsNilpotent (adMap x) := by
  rcases hx with ⟨N, hN⟩
  exact ⟨2 * N, adMap_pow_eq_zero hN⟩

theorem nilExp_mulLeft_apply {x : A} (hx : IsNilpotent x) (a : A) :
    nilExp (LinearMap.mulLeft ℚ x) a = nilExp x * a := by
  rcases hx with ⟨N, hN⟩
  have hL : LinearMap.mulLeft ℚ x ^ N = 0 := by
    ext b
    rw [mulLeft_pow_apply, hN, zero_mul, LinearMap.zero_apply]
  rw [nilExp_eq_sum hL, nilExp_eq_sum hN, LinearMap.sum_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, mulLeft_pow_apply, smul_mul_assoc]

theorem nilExp_neg_mulRight_apply {x : A} (hx : IsNilpotent x) (a : A) :
    nilExp (-LinearMap.mulRight ℚ x) a = a * nilExp (-x) := by
  rcases hx with ⟨N, hN⟩
  have hnegN : (-x) ^ N = 0 := by rw [neg_pow, hN, mul_zero]
  have hR : (-LinearMap.mulRight ℚ x) ^ N = 0 := by
    ext b
    rw [neg_mulRight_pow_apply, hnegN, mul_zero, LinearMap.zero_apply]
  rw [nilExp_eq_sum hR, nilExp_eq_sum hnegN, LinearMap.sum_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, neg_mulRight_pow_apply, mul_smul_comm]

/-- Adjoint exponential identity in operator form:
`nilExp (adMap x) a = nilExp x * a * nilExp (-x)`. -/
theorem nilExp_adMap_eq_conj {x : A} (hx : IsNilpotent x) (a : A) :
    nilExp (adMap x) a = nilExp x * a * nilExp (-x) := by
  have hL : IsNilpotent (LinearMap.mulLeft ℚ x) := isNilpotent_mulLeft hx
  have hR : IsNilpotent (-LinearMap.mulRight ℚ x) := (isNilpotent_mulRight hx).neg
  have hc : Commute (LinearMap.mulLeft ℚ x) (-LinearMap.mulRight ℚ x) :=
    (commute_mulLeft_mulRight x).neg_right
  have hadd : adMap x = LinearMap.mulLeft ℚ x + (-LinearMap.mulRight ℚ x) := sub_eq_add_neg _ _
  rw [hadd, nilExp_add_of_commute hc hL hR, mul_apply_eq_comp,
    nilExp_neg_mulRight_apply hx, nilExp_mulLeft_apply hx, mul_assoc]

/-- Adjoint exponential identity as an explicit finite series:
`nilExp x * a * nilExp (-x) = ∑ k < M, (k!)⁻¹ • (adMap x)^[k] a` whenever `(adMap x)^M = 0`. -/
theorem conj_nilExp_eq_adExp {x : A} (hx : IsNilpotent x) {M : ℕ} (hM : adMap x ^ M = 0) (a : A) :
    nilExp x * a * nilExp (-x) = ∑ k ∈ range M, (k.factorial : ℚ)⁻¹ • (adMap x)^[k] a := by
  rw [← nilExp_adMap_eq_conj hx a, nilExp_eq_sum hM, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, adMap_pow_eq_iterate]

theorem adMap_iterate_mem_idealPow {I : TwoSidedIdeal A} {x a : A}
    (hx : x ∈ I) {m : ℕ} (ha : a ∈ idealPow I m) (k : ℕ) :
    (adMap x)^[k] a ∈ idealPow I (k + m) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', adMap_eq_bracket]
    have h := lie_mem_idealPow (m := 1) (n := k + m) (by simpa using hx) ih
    rwa [show 1 + (k + m) = k + 1 + m by omega] at h

/-- When `x, a ∈ I` and `idealPow I N = ⊥`, `nilExp x * a * nilExp (-x)` truncates at `N`. -/
theorem conj_nilExp_eq_adExp_of_mem {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {x a : A} (hx : x ∈ I) (ha : a ∈ I) :
    nilExp x * a * nilExp (-x) = ∑ k ∈ range N, (k.factorial : ℚ)⁻¹ • (adMap x)^[k] a := by
  have hxnil : IsNilpotent x := ⟨N, pow_eq_zero_of_mem hN hx⟩
  rw [conj_nilExp_eq_adExp hxnil (adMap_pow_eq_zero (pow_eq_zero_of_mem hN hx)) a]
  rw [← sum_range_add_sum_Ico _ (by omega : N ≤ 2 * N)]
  suffices ∑ k ∈ Ico N (2 * N), (k.factorial : ℚ)⁻¹ • (adMap x)^[k] a = 0 by rw [this, add_zero]
  refine sum_eq_zero fun k hk => ?_
  have hmem : (adMap x)^[k] a ∈ idealPow I (k + 1) :=
    adMap_iterate_mem_idealPow hx (by simpa using ha) k
  have hle : idealPow I (k + 1) ≤ idealPow I N :=
    idealPow_anti I (by have := (mem_Ico.mp hk).1; omega)
  rw [eq_zero_of_mem_idealPow_eq_bot hN (hle hmem), smul_zero]

end AdjointExp

/-! #### Unipotent subgroup `1 + I`, bijection `I ≃ UnipotentSubgroup I`, and unique divisibility -/

section UnipotentSubgroup

variable {A : Type*} [Ring A]

/-- The unipotent subgroup `1 + I ≤ Aˣ` associated to a nilpotent two-sided ideal `I`. -/
def UnipotentSubgroup (I : TwoSidedIdeal A) (_hI : IsNilpotentIdeal I) : Subgroup Aˣ where
  carrier := {u : Aˣ | (u : A) - 1 ∈ I}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have h : ((u * v : Aˣ) : A) - 1 = ((u : A) - 1) * (v : A) + ((v : A) - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    change ((u * v : Aˣ) : A) - 1 ∈ I
    rw [h]
    exact I.add_mem (I.mul_mem_right _ _ hu) hv
  inv_mem' {u} hu := by
    have h : ((u⁻¹ : Aˣ) : A) - 1 = - (((u⁻¹ : Aˣ) : A) * ((u : A) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]
      abel
    change ((u⁻¹ : Aˣ) : A) - 1 ∈ I
    rw [h]
    exact I.neg_mem (I.mul_mem_left _ _ hu)

@[simp]
theorem mem_unipotentSubgroup {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} {u : Aˣ} :
    u ∈ UnipotentSubgroup I hI ↔ (u : A) - 1 ∈ I := Iff.rfl

variable [Algebra ℚ A]

theorem nilExpUnit_mem_unipotentSubgroup {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x : A} (hx : x ∈ I) :
    nilExpUnit x (isNilpotent_of_mem hI hx) ∈ UnipotentSubgroup I hI :=
  nilExp_sub_one_mem hI hx

/-- For `y ∈ I`, `1 + y` is a unipotent unit in `UnipotentSubgroup I hI`. -/
def oneAddUnipotent {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) (y : toLieIdeal I) :
    UnipotentSubgroup I hI :=
  ⟨⟨1 + (y : A), nilExp (-nilLog (y : A)),
    by
      have hy := isNilpotent_of_mem hI y.property
      rw [← nilExp_nilLog hy, nilExp_mul_neg (isNilpotent_nilLog hy)],
    by
      have hy := isNilpotent_of_mem hI y.property
      rw [← nilExp_nilLog hy, nilExp_neg_mul (isNilpotent_nilLog hy)]⟩,
    by
      change (1 + (y : A)) - 1 ∈ I
      rw [add_sub_cancel_left]
      exact y.property⟩

/-- The exponential bijection `nilExpEquiv : toLieIdeal I ≃ UnipotentSubgroup I hI`. -/
def nilExpEquiv (I : TwoSidedIdeal A) (hI : IsNilpotentIdeal I) :
    toLieIdeal I ≃ UnipotentSubgroup I hI where
  toFun x := ⟨nilExpUnit x.val (isNilpotent_of_mem hI x.property),
    nilExpUnit_mem_unipotentSubgroup hI x.property⟩
  invFun u := ⟨nilLog ((u.val : A) - 1), nilLog_mem hI u.property⟩
  left_inv x := by
    ext
    exact nilLog_nilExp (isNilpotent_of_mem hI x.property)
  right_inv u := by
    ext
    change nilExp (nilLog ((u.val : A) - 1)) = (u.val : A)
    rw [nilExp_nilLog (isNilpotent_of_mem hI u.property), add_sub_cancel]

@[simp]
theorem nilExpEquiv_val {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} (x : toLieIdeal I) :
    (((nilExpEquiv I hI x : UnipotentSubgroup I hI) : Aˣ) : A) = nilExp (x : A) := rfl

@[simp]
theorem nilExpEquiv_symm_val {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (u : UnipotentSubgroup I hI) :
    (((nilExpEquiv I hI).symm u : toLieIdeal I) : A) = nilLog (((u : Aˣ) : A) - 1) := rfl

@[simp]
theorem nilExpEquiv_zero {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} :
    nilExpEquiv I hI 0 = 1 := by
  ext
  simp

@[simp]
theorem nilExpEquiv_symm_one {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} :
    (nilExpEquiv I hI).symm 1 = 0 := by
  ext
  simp

@[simp]
theorem nilExpEquiv_neg {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} (x : toLieIdeal I) :
    nilExpEquiv I hI (-x) = (nilExpEquiv I hI x)⁻¹ := by
  ext
  change nilExp (-(x : A)) = (((nilExpUnit x.val (isNilpotent_of_mem hI x.property))⁻¹ : Aˣ) : A)
  rw [nilExpUnit_inv_val]

@[simp]
theorem nilExpEquiv_symm_inv {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (u : UnipotentSubgroup I hI) :
    (nilExpEquiv I hI).symm u⁻¹ = - (nilExpEquiv I hI).symm u := by
  apply (nilExpEquiv I hI).injective
  simp

/-- Rational power `g ^ q = exp(q • log(g))` in `UnipotentSubgroup I hI`. -/
def qpow {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (q : ℚ) (g : UnipotentSubgroup I hI) : UnipotentSubgroup I hI :=
  nilExpEquiv I hI (q • (nilExpEquiv I hI).symm g)

@[simp]
theorem qpow_zero {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} (g : UnipotentSubgroup I hI) :
    qpow 0 g = 1 := by
  simp [qpow]

@[simp]
theorem qpow_one {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} (g : UnipotentSubgroup I hI) :
    qpow 1 g = g := by
  simp [qpow]

@[simp]
theorem qpow_one_right {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} (q : ℚ) :
    qpow q (1 : UnipotentSubgroup I hI) = 1 := by
  simp [qpow]

theorem qpow_neg {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (q : ℚ) (g : UnipotentSubgroup I hI) :
    qpow (-q) g = (qpow q g)⁻¹ := by
  simp [qpow, neg_smul]

theorem qpow_add {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (q₁ q₂ : ℚ) (g : UnipotentSubgroup I hI) :
    qpow (q₁ + q₂) g = qpow q₁ g * qpow q₂ g := by
  ext
  simp only [qpow, Subgroup.coe_mul, Units.val_mul, nilExpEquiv_val, coe_toLieIdeal_smul]
  exact nilExp_smul_add (isNilpotent_of_mem hI ((nilExpEquiv I hI).symm g).property) q₁ q₂

theorem qpow_mul {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (q₁ q₂ : ℚ) (g : UnipotentSubgroup I hI) :
    qpow (q₁ * q₂) g = qpow q₁ (qpow q₂ g) := by
  simp [qpow, mul_smul]

theorem qpow_natCast {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (n : ℕ) (g : UnipotentSubgroup I hI) :
    qpow (n : ℚ) g = g ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, qpow_add, ih, qpow_one, pow_succ]

theorem qpow_intCast {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (n : ℤ) (g : UnipotentSubgroup I hI) :
    qpow (n : ℚ) g = g ^ n := by
  cases n with
  | ofNat m => simpa using qpow_natCast m g
  | negSucc m =>
    rw [Int.cast_negSucc, zpow_negSucc, qpow_neg]
    congr 1
    simpa [Nat.cast_succ] using qpow_natCast (m + 1) g

/-- `UnipotentSubgroup I hI` is uniquely divisible: every element has a unique `n`-th root
for every `n ≠ 0`. -/
theorem unipotentSubgroup_uniquely_divisible {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (g : UnipotentSubgroup I hI) {n : ℕ} (hn : n ≠ 0) :
    ∃! h : UnipotentSubgroup I hI, h ^ n = g := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨qpow (n : ℚ)⁻¹ g, ?_, ?_⟩
  · change (qpow (n : ℚ)⁻¹ g) ^ n = g
    rw [← qpow_natCast, ← qpow_mul, mul_inv_cancel₀ hn', qpow_one]
  · intro h hh
    change h ^ n = g at hh
    rw [← hh, ← qpow_natCast, ← qpow_mul, inv_mul_cancel₀ hn', qpow_one]

/-- `UnipotentSubgroup I hI` is torsion-free: `g ^ n = 1` with `n ≠ 0` implies `g = 1`. -/
theorem unipotentSubgroup_torsion_free {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    {g : UnipotentSubgroup I hI} {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) : g = 1 :=
  (unipotentSubgroup_uniquely_divisible (1 : UnipotentSubgroup I hI) hn).unique hg (one_pow n)

end UnipotentSubgroup

/-! ### Section 2: Baker–Campbell–Hausdorff group law (`bch`) and explicit degree-4 formula -/

section BCHGroupLaw

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The Baker–Campbell–Hausdorff product `bch x y = log(exp(x) * exp(y))` in a `ℚ`-algebra. -/
def bch (x y : A) : A :=
  nilLog (nilExp x * nilExp y - 1)

/-- The BCH group commutator `bchComm x y = bch (bch x y) (bch (-x) (-y))`. -/
def bchComm (x y : A) : A :=
  bch (bch x y) (bch (-x) (-y))

theorem nilExp_mul_nilExp_sub_one_mem {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    nilExp x * nilExp y - 1 ∈ I := by
  have h1 : nilExp x - 1 ∈ I := nilExp_sub_one_mem hI hx
  have h2 : nilExp y - 1 ∈ I := nilExp_sub_one_mem hI hy
  have heq : nilExp x * nilExp y - 1 = (nilExp x - 1) * nilExp y + (nilExp y - 1) := by
    rw [sub_mul, one_mul, sub_add_sub_cancel]
  rw [heq]
  exact I.add_mem (I.mul_mem_right _ _ h1) h2

theorem bch_mem {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y ∈ I :=
  nilLog_mem hI (nilExp_mul_nilExp_sub_one_mem hI hx hy)

theorem nilExp_bch {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    nilExp (bch x y) = nilExp x * nilExp y := by
  unfold bch
  have hnil := isNilpotent_of_mem hI (nilExp_mul_nilExp_sub_one_mem hI hx hy)
  rw [nilExp_nilLog hnil, add_sub_cancel]

theorem map_bch {B : Type*} [Ring B] [Algebra ℚ B] (ψ : A →ₐ[ℚ] B)
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    ψ (bch x y) = bch (ψ x) (ψ y) := by
  unfold bch
  have hnil := isNilpotent_of_mem hI (nilExp_mul_nilExp_sub_one_mem hI hx hy)
  rw [map_nilLog ψ hnil, map_sub, map_mul, map_one,
    map_nilExp ψ (isNilpotent_of_mem hI hx), map_nilExp ψ (isNilpotent_of_mem hI hy)]

theorem bch_zero_left {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x : A} (hx : x ∈ I) :
    bch 0 x = x := by
  unfold bch
  rw [nilExp_zero, one_mul, nilLog_nilExp (isNilpotent_of_mem hI hx)]

theorem bch_zero_right {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x : A} (hx : x ∈ I) :
    bch x 0 = x := by
  unfold bch
  rw [nilExp_zero, mul_one, nilLog_nilExp (isNilpotent_of_mem hI hx)]

theorem bch_neg_left {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x : A} (hx : x ∈ I) :
    bch (-x) x = 0 := by
  unfold bch
  rw [nilExp_neg_mul (isNilpotent_of_mem hI hx), sub_self, nilLog_zero]

theorem bch_neg_right {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x : A} (hx : x ∈ I) :
    bch x (-x) = 0 := by
  unfold bch
  rw [nilExp_mul_neg (isNilpotent_of_mem hI hx), sub_self, nilLog_zero]

theorem bch_assoc {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y z : A} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    bch (bch x y) z = bch x (bch y z) := by
  have hxy : bch x y ∈ I := bch_mem hI hx hy
  have hyz : bch y z ∈ I := bch_mem hI hy hz
  refine nilExp_injective_on_nilpotent
    (isNilpotent_of_mem hI (bch_mem hI hxy hz))
    (isNilpotent_of_mem hI (bch_mem hI hx hyz)) ?_
  rw [nilExp_bch hI hxy hz, nilExp_bch hI hx hy, nilExp_bch hI hx hyz, nilExp_bch hI hy hz,
    mul_assoc]

theorem bch_commute {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) (hxy : Commute x y) :
    bch x y = x + y := by
  refine nilExp_injective_on_nilpotent
    (isNilpotent_of_mem hI (bch_mem hI hx hy))
    (isNilpotent_of_mem hI (I.add_mem hx hy)) ?_
  rw [nilExp_bch hI hx hy,
    nilExp_add_of_commute hxy (isNilpotent_of_mem hI hx) (isNilpotent_of_mem hI hy)]

theorem bch_smul_add {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x : A} (hx : x ∈ I) (q₁ q₂ : ℚ) :
    bch (q₁ • x) (q₂ • x) = (q₁ + q₂) • x := by
  rw [add_smul]
  refine bch_commute hI (smul_mem_twoSidedIdeal q₁ hx) (smul_mem_twoSidedIdeal q₂ hx) ?_
  exact (Commute.refl x).smul_left q₁ |>.smul_right q₂

theorem bch_neg_eq {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    -bch x y = bch (-y) (-x) := by
  have hxy : bch x y ∈ I := bch_mem hI hx hy
  have hnx : -x ∈ I := I.neg_mem hx
  have hny : -y ∈ I := I.neg_mem hy
  refine nilExp_injective_on_nilpotent
    (isNilpotent_of_mem hI (I.neg_mem hxy))
    (isNilpotent_of_mem hI (bch_mem hI hny hnx)) ?_
  have h1 : nilExp (bch x y) * nilExp (-bch x y) = 1 :=
    nilExp_mul_neg (isNilpotent_of_mem hI hxy)
  have h2 : nilExp (bch x y) * nilExp (bch (-y) (-x)) = 1 := by
    rw [nilExp_bch hI hx hy, nilExp_bch hI hny hnx, mul_assoc,
      ← mul_assoc (nilExp y), nilExp_mul_neg (isNilpotent_of_mem hI hy), one_mul,
      nilExp_mul_neg (isNilpotent_of_mem hI hx)]
  have hmul : nilExp (-bch x y) = nilExp (bch (-y) (-x)) := by
    have hL := congr_arg (nilExp (-bch x y) * ·) (h1.trans h2.symm)
    simp only [← mul_assoc, nilExp_neg_mul (isNilpotent_of_mem hI hxy), one_mul] at hL
    exact hL
  exact hmul

/-- Conjugation in the BCH group equals the adjoint exponential action:
`bch (bch x y) (-x) = nilExp (adMap x) y = nilExp x * y * nilExp (-x)`. -/
theorem bch_conj {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch (bch x y) (-x) = nilExp (adMap x) y := by
  have hnx : -x ∈ I := I.neg_mem hx
  have hxy : bch x y ∈ I := bch_mem hI hx hy
  have hconj_mem : nilExp x * y * nilExp (-x) ∈ I :=
    I.mul_mem_right _ _ (I.mul_mem_left _ _ hy)
  rw [nilExp_adMap_eq_conj (isNilpotent_of_mem hI hx) y]
  refine nilExp_injective_on_nilpotent
    (isNilpotent_of_mem hI (bch_mem hI hxy hnx))
    (isNilpotent_of_mem hI hconj_mem) ?_
  rw [nilExp_bch hI hxy hnx, nilExp_bch hI hx hy]
  let u := nilExpUnit x (isNilpotent_of_mem hI hx)
  exact nilExp_conj u (isNilpotent_of_mem hI hy)

theorem bch_conj_eq_mul {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch (bch x y) (-x) = nilExp x * y * nilExp (-x) := by
  rw [bch_conj hI hx hy, nilExp_adMap_eq_conj (isNilpotent_of_mem hI hx) y]

theorem bch_commute_iff {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y = bch y x ↔ Commute (nilExp x) (nilExp y) := by
  constructor
  · intro h
    rw [Commute, SemiconjBy, ← nilExp_bch hI hx hy, ← nilExp_bch hI hy hx, h]
  · intro h
    refine nilExp_injective_on_nilpotent
      (isNilpotent_of_mem hI (bch_mem hI hx hy))
      (isNilpotent_of_mem hI (bch_mem hI hy hx)) ?_
    rw [nilExp_bch hI hx hy, nilExp_bch hI hy hx, h.eq]

theorem bchComm_mem {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bchComm x y ∈ I :=
  bch_mem hI (bch_mem hI hx hy) (bch_mem hI (I.neg_mem hx) (I.neg_mem hy))

theorem nilExp_bchComm {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    nilExp (bchComm x y) = nilExp x * nilExp y * nilExp (-x) * nilExp (-y) := by
  unfold bchComm
  rw [nilExp_bch hI (bch_mem hI hx hy) (bch_mem hI (I.neg_mem hx) (I.neg_mem hy)),
    nilExp_bch hI hx hy, nilExp_bch hI (I.neg_mem hx) (I.neg_mem hy), ← mul_assoc]

theorem bchComm_eq_bch_conj {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bchComm x y = bch (nilExp (adMap x) y) (-y) := by
  unfold bchComm
  rw [← bch_assoc hI (bch_mem hI hx hy) (I.neg_mem hx) (I.neg_mem hy), bch_conj hI hx hy]

theorem bchComm_zero_left {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {y : A} (hy : y ∈ I) : bchComm 0 y = 0 := by
  unfold bchComm
  rw [neg_zero, bch_zero_left hI hy, bch_zero_left hI (I.neg_mem hy), bch_neg_right hI hy]

theorem bchComm_zero_right {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x : A} (hx : x ∈ I) : bchComm x 0 = 0 := by
  unfold bchComm
  rw [neg_zero, bch_zero_right hI hx, bch_zero_right hI (I.neg_mem hx), bch_neg_right hI hx]

theorem bchComm_self {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x : A} (hx : x ∈ I) : bchComm x x = 0 := by
  unfold bchComm
  rw [bch_assoc hI hx hx (bch_mem hI (I.neg_mem hx) (I.neg_mem hx)),
    ← bch_assoc hI hx (I.neg_mem hx) (I.neg_mem hx), bch_neg_right hI hx,
    bch_zero_left hI (I.neg_mem hx), bch_neg_right hI hx]

theorem bchComm_neg_eq {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    -bchComm x y = bchComm y x := by
  unfold bchComm
  rw [bch_neg_eq hI (bch_mem hI hx hy) (bch_mem hI (I.neg_mem hx) (I.neg_mem hy)),
    bch_neg_eq hI (I.neg_mem hx) (I.neg_mem hy), bch_neg_eq hI hx hy, neg_neg, neg_neg]

theorem map_bchComm {B : Type*} [Ring B] [Algebra ℚ B] (ψ : A →ₐ[ℚ] B)
    {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    ψ (bchComm x y) = bchComm (ψ x) (ψ y) := by
  unfold bchComm
  rw [map_bch ψ hI (bch_mem hI hx hy) (bch_mem hI (I.neg_mem hx) (I.neg_mem hy)),
    map_bch ψ hI hx hy, map_bch ψ hI (I.neg_mem hx) (I.neg_mem hy), map_neg, map_neg]

/-! #### Explicit BCH formulas up to degree 4 -/

/-- Degree-2 (Heisenberg) Baker–Campbell–Hausdorff Lie polynomial: `x + y + (1/2)•[x, y]`. -/
def bchPoly2 (x y : A) : A :=
  x + y + (1 / 2 : ℚ) • ⁅x, y⁆

/-- Degree-3 Baker–Campbell–Hausdorff Lie polynomial:
`x + y + (1/2)•[x, y] + (1/12)•([x, [x, y]] - [y, [x, y]])`. -/
def bchPoly3 (x y : A) : A :=
  bchPoly2 x y + (1 / 12 : ℚ) • (⁅x, ⁅x, y⁆⁆ - ⁅y, ⁅x, y⁆⁆)

/-- Degree-4 Baker–Campbell–Hausdorff Lie polynomial:
`x + y + (1/2)•[x, y] + (1/12)•([x, [x, y]] - [y, [x, y]]) - (1/24)•[y, [x, [x, y]]]`. -/
def bchPoly4 (x y : A) : A :=
  bchPoly3 x y - (1 / 24 : ℚ) • ⁅y, ⁅x, ⁅x, y⁆⁆⁆

theorem map_bchPoly4 {B : Type*} [Ring B] [Algebra ℚ B] (ψ : A →ₐ[ℚ] B) (x y : A) :
    ψ (bchPoly4 x y) = bchPoly4 (ψ x) (ψ y) := by
  simp only [bchPoly4, bchPoly3, bchPoly2, LieRing.of_associative_ring_bracket,
    map_add, map_sub, map_smul, map_mul]

omit [Algebra ℚ A] in
private theorem mul_eq_zero_of_idealPow_five {I : TwoSidedIdeal A} (h5 : idealPow I 5 = ⊥)
    {m n : ℕ} (hmn : 5 ≤ m + n) {a b : A} (ha : a ∈ idealPow I m) (hb : b ∈ idealPow I n) :
    a * b = 0 :=
  eq_zero_of_mem_idealPow_eq_bot h5 (idealPow_anti I hmn (mul_mem_idealPow ha hb))

/-- Exact degree-4 Baker–Campbell–Hausdorff formula when `idealPow I 5 = ⊥`:
`bch x y = x + y + (1/2)•[x, y] + (1/12)•([x, [x, y]] - [y, [x, y]]) - (1/24)•[y, [x, [x, y]]]`.
-/
theorem bch_eq_bchPoly4 {I : TwoSidedIdeal A} (h5 : idealPow I 5 = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y = bchPoly4 x y := by
  have hI : IsNilpotentIdeal I := ⟨5, h5⟩
  have hx5 : x ^ 5 = 0 := pow_eq_zero_of_mem h5 hx
  have hy5 : y ^ 5 = 0 := pow_eq_zero_of_mem h5 hy
  have hx1 : x ∈ idealPow I 1 := by simpa using hx
  have hy1 : y ∈ idealPow I 1 := by simpa using hy
  have hx2 : x ^ 2 ∈ idealPow I 2 := pow_mem_idealPow hx 2
  have hy2 : y ^ 2 ∈ idealPow I 2 := pow_mem_idealPow hy 2
  have hx3 : x ^ 3 ∈ idealPow I 3 := pow_mem_idealPow hx 3
  have hy3 : y ^ 3 ∈ idealPow I 3 := pow_mem_idealPow hy 3
  have hx4 : x ^ 4 ∈ idealPow I 4 := pow_mem_idealPow hx 4
  have hy4 : y ^ 4 ∈ idealPow I 4 := pow_mem_idealPow hy 4
  -- Expand `nilExp x` and `nilExp y` up to degree 4
  have hexpX : nilExp x = 1 + x + (1 / 2 : ℚ) • x ^ 2 + (1 / 6 : ℚ) • x ^ 3 +
      (1 / 24 : ℚ) • x ^ 4 := by
    rw [nilExp_eq_sum hx5]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.factorial]
    norm_num
  have hexpY : nilExp y = 1 + y + (1 / 2 : ℚ) • y ^ 2 + (1 / 6 : ℚ) • y ^ 3 +
      (1 / 24 : ℚ) • y ^ 4 := by
    rw [nilExp_eq_sum hy5]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
      Nat.factorial]
    norm_num
  -- Define homogeneous parts `z₁, z₂, z₃, z₄` of `z = nilExp x * nilExp y - 1`
  set z₁ : A := x + y
  set z₂ : A := (1 / 2 : ℚ) • x ^ 2 + x * y + (1 / 2 : ℚ) • y ^ 2
  set z₃ : A := (1 / 6 : ℚ) • x ^ 3 + (1 / 2 : ℚ) • (x ^ 2 * y) +
      (1 / 2 : ℚ) • (x * y ^ 2) + (1 / 6 : ℚ) • y ^ 3
  set z₄ : A := (1 / 24 : ℚ) • x ^ 4 + (1 / 6 : ℚ) • (x ^ 3 * y) +
      (1 / 4 : ℚ) • (x ^ 2 * y ^ 2) + (1 / 6 : ℚ) • (x * y ^ 3) + (1 / 24 : ℚ) • y ^ 4
  have hz1 : z₁ ∈ idealPow I 1 := TwoSidedIdeal.add_mem _ hx1 hy1
  have hz2 : z₂ ∈ idealPow I 2 :=
    TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ (smul_mem_twoSidedIdeal _ hx2)
      (mul_mem_idealPow hx1 hy1)) (smul_mem_twoSidedIdeal _ hy2)
  have hz3 : z₃ ∈ idealPow I 3 :=
    TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _
      (smul_mem_twoSidedIdeal _ hx3) (smul_mem_twoSidedIdeal _ (mul_mem_idealPow hx2 hy1)))
      (smul_mem_twoSidedIdeal _ (mul_mem_idealPow hx1 hy2))) (smul_mem_twoSidedIdeal _ hy3)
  have hz4 : z₄ ∈ idealPow I 4 :=
    TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _
      (TwoSidedIdeal.add_mem _ (smul_mem_twoSidedIdeal _ hx4)
        (smul_mem_twoSidedIdeal _ (mul_mem_idealPow hx3 hy1)))
      (smul_mem_twoSidedIdeal _ (mul_mem_idealPow hx2 hy2)))
      (smul_mem_twoSidedIdeal _ (mul_mem_idealPow hx1 hy3))) (smul_mem_twoSidedIdeal _ hy4)
  -- Vanishing of products of total degree ≥ 5
  have h14 : x * y ^ 4 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx1 hy4
  have h23 : x ^ 2 * y ^ 3 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx2 hy3
  have h24 : x ^ 2 * y ^ 4 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx2 hy4
  have h32 : x ^ 3 * y ^ 2 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx3 hy2
  have h33 : x ^ 3 * y ^ 3 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx3 hy3
  have h34 : x ^ 3 * y ^ 4 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx3 hy4
  have h41 : x ^ 4 * y = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx4 hy1
  have h42 : x ^ 4 * y ^ 2 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx4 hy2
  have h43 : x ^ 4 * y ^ 3 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx4 hy3
  have h44 : x ^ 4 * y ^ 4 = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hx4 hy4
  set z : A := nilExp x * nilExp y - 1
  have hz_eq : z = z₁ + z₂ + z₃ + z₄ := by
    change nilExp x * nilExp y - 1 = z₁ + z₂ + z₃ + z₄
    rw [hexpX, hexpY]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      h14, h23, h24, h32, h33, h34, h41, h42, h43, h44, smul_zero, add_zero]
    simp only [z₁, z₂, z₃, z₄]
    module
  have hzI : z ∈ I := nilExp_mul_nilExp_sub_one_mem hI hx hy
  have hz5 : z ^ 5 = 0 := pow_eq_zero_of_mem h5 hzI
  -- Compute `z^2`, `z^3`, `z^4` modulo degree 5
  have hz14 : z₁ * z₄ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz1 hz4
  have hz41 : z₄ * z₁ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz4 hz1
  have hz23 : z₂ * z₃ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz2 hz3
  have hz32 : z₃ * z₂ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz3 hz2
  have hz24 : z₂ * z₄ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz2 hz4
  have hz42 : z₄ * z₂ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz4 hz2
  have hz33 : z₃ * z₃ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz3 hz3
  have hz34 : z₃ * z₄ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz3 hz4
  have hz43 : z₄ * z₃ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz4 hz3
  have hz44 : z₄ * z₄ = 0 := mul_eq_zero_of_idealPow_five h5 (by omega) hz4 hz4
  have hz_sq : z ^ 2 = z₁ * z₁ + (z₁ * z₂ + z₂ * z₁) + (z₁ * z₃ + z₂ * z₂ + z₃ * z₁) := by
    rw [pow_two, hz_eq]
    simp only [mul_add, add_mul, hz14, hz41, hz23, hz32, hz24, hz42, hz33, hz34, hz43, hz44,
      add_zero]
    abel
  have hz11 : z₁ * z₁ ∈ idealPow I 2 := mul_mem_idealPow hz1 hz1
  have hz12 : z₁ * z₂ ∈ idealPow I 3 := mul_mem_idealPow hz1 hz2
  have hz21 : z₂ * z₁ ∈ idealPow I 3 := mul_mem_idealPow hz2 hz1
  have hz13 : z₁ * z₃ ∈ idealPow I 4 := mul_mem_idealPow hz1 hz3
  have hz22 : z₂ * z₂ ∈ idealPow I 4 := mul_mem_idealPow hz2 hz2
  have hz31 : z₃ * z₁ ∈ idealPow I 4 := mul_mem_idealPow hz3 hz1
  have hsq_z1 : (z₁ * z₃ + z₂ * z₂ + z₃ * z₁) * z₁ = 0 :=
    mul_eq_zero_of_idealPow_five h5 (by omega)
      (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ hz13 hz22) hz31) hz1
  have hsq_z2 : (z₁ * z₂ + z₂ * z₁ + (z₁ * z₃ + z₂ * z₂ + z₃ * z₁)) * z₂ = 0 :=
    mul_eq_zero_of_idealPow_five h5 (by omega)
      (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ hz12 hz21)
        (idealPow_anti I (by omega : 3 ≤ 4)
          (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ hz13 hz22) hz31))) hz2
  have hsq_z34 : z ^ 2 * (z₃ + z₄) = 0 := by
    have hsq_mem : z ^ 2 ∈ idealPow I 2 := pow_mem_idealPow hzI 2
    have h34_mem : z₃ + z₄ ∈ idealPow I 3 :=
      TwoSidedIdeal.add_mem _ hz3 (idealPow_anti I (by omega : 3 ≤ 4) hz4)
    exact mul_eq_zero_of_idealPow_five h5 (by omega) hsq_mem h34_mem
  have hz_cu : z ^ 3 = z₁ * z₁ * z₁ + z₁ * z₁ * z₂ + z₁ * z₂ * z₁ + z₂ * z₁ * z₁ := by
    have hsplit : z = z₁ + z₂ + (z₃ + z₄) := by rw [hz_eq]; abel
    calc z ^ 3 = z ^ 2 * z := pow_succ z 2
      _ = z ^ 2 * (z₁ + z₂) + z ^ 2 * (z₃ + z₄) := by rw [hsplit, mul_add]
      _ = z ^ 2 * z₁ + z ^ 2 * z₂ := by rw [hsq_z34, add_zero, mul_add]
      _ = (z₁ * z₁ * z₁ + (z₁ * z₂ + z₂ * z₁) * z₁ + (z₁ * z₃ + z₂ * z₂ + z₃ * z₁) * z₁) +
          (z₁ * z₁ * z₂ + (z₁ * z₂ + z₂ * z₁ + (z₁ * z₃ + z₂ * z₂ + z₃ * z₁)) * z₂) := by
        rw [hz_sq]
        simp only [add_mul, add_assoc]
      _ = z₁ * z₁ * z₁ + z₁ * z₁ * z₂ + z₁ * z₂ * z₁ + z₂ * z₁ * z₁ := by
        rw [hsq_z1, hsq_z2]
        simp only [add_mul, add_zero]
        abel
  have hz_fo : z ^ 4 = z₁ * z₁ * z₁ * z₁ := by
    have hcu_mem : z ^ 3 ∈ idealPow I 3 := pow_mem_idealPow hzI 3
    have h234_mem : z₂ + z₃ + z₄ ∈ idealPow I 2 :=
      TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ hz2
        (idealPow_anti I (by omega : 2 ≤ 3) hz3)) (idealPow_anti I (by omega : 2 ≤ 4) hz4)
    have hcu_rest : z ^ 3 * (z₂ + z₃ + z₄) = 0 :=
      mul_eq_zero_of_idealPow_five h5 (by omega) hcu_mem h234_mem
    have hdeg4 : (z₁ * z₁ * z₂ + z₁ * z₂ * z₁ + z₂ * z₁ * z₁) * z₁ = 0 := by
      refine mul_eq_zero_of_idealPow_five h5 (m := 4) (n := 1) (by omega) ?_ hz1
      exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _
        (mul_mem_idealPow hz11 hz2) (mul_mem_idealPow hz12 hz1)) (mul_mem_idealPow hz21 hz1)
    have hsplit : z = z₁ + (z₂ + z₃ + z₄) := by rw [hz_eq]; abel
    calc z ^ 4 = z ^ 3 * z := pow_succ z 3
      _ = z ^ 3 * z₁ + z ^ 3 * (z₂ + z₃ + z₄) := by rw [hsplit, mul_add]
      _ = z ^ 3 * z₁ := by rw [hcu_rest, add_zero]
      _ = z₁ * z₁ * z₁ * z₁ + (z₁ * z₁ * z₂ + z₁ * z₂ * z₁ + z₂ * z₁ * z₁) * z₁ := by
        rw [hz_cu]
        simp only [add_mul, add_assoc]
      _ = z₁ * z₁ * z₁ * z₁ := by rw [hdeg4, add_zero]
  -- Expand `bch x y = nilLog z = z - (1/2)•z^2 + (1/3)•z^3 - (1/4)•z^4`
  have hbch_log : bch x y = z - (1 / 2 : ℚ) • z ^ 2 + (1 / 3 : ℚ) • z ^ 3 -
      (1 / 4 : ℚ) • z ^ 4 := by
    change nilLog z = _
    rw [nilLog_eq_sum hz5]
    have hico : Ico 1 5 = {1, 2, 3, 4} := by decide
    rw [hico]
    simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, sum_singleton, pow_one]
    norm_num
    module
  rw [hbch_log, hz_sq, hz_cu, hz_fo, hz_eq]
  simp only [bchPoly4, bchPoly3, bchPoly2, LieRing.of_associative_ring_bracket,
    z₁, z₂, z₃, z₄, pow_succ, pow_zero, one_mul,
    mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_assoc]
  module

/-- Helper: image of a two-sided ideal under the quotient map `A → A ⧸ idealPow I n` has `n`-th
power equal to `⊥`. -/
private theorem idealPow_map_quotient_eq_bot (I : TwoSidedIdeal A) (n : ℕ) :
    let π := RingCon.mkₐ ℚ (idealPow I n).ringCon
    idealPow (I.map π) n = ⊥ := by
  intro π
  rw [eq_bot_iff, idealPow_eq_span_listProd (I.map π) n, TwoSidedIdeal.span_le]
  rintro z ⟨l, hl, hmem, rfl⟩
  rw [SetLike.mem_coe, mem_bot_twoSidedIdeal]
  -- Every element of `I.map π` is of the form `π a` with `a ∈ I` (since `π` is surjective).
  have hsurj : ∀ y ∈ I.map π, ∃ a ∈ I, π a = y := by
    intro y hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    | zero => exact ⟨0, I.zero_mem, map_zero π⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨a, ha, rfl⟩
      rcases hv with ⟨b, hb, rfl⟩
      exact ⟨a + b, I.add_mem ha hb, map_add π a b⟩
    | neg u _ hu =>
      rcases hu with ⟨a, ha, rfl⟩
      exact ⟨-a, I.neg_mem ha, map_neg π a⟩
    | left_absorb r u _ hu =>
      rcases hu with ⟨a, ha, rfl⟩
      obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨r₀ * a, I.mul_mem_left r₀ a ha, map_mul π r₀ a⟩
    | right_absorb r u _ hu =>
      rcases hu with ⟨a, ha, rfl⟩
      obtain ⟨r₀, rfl⟩ := Quotient.exists_rep r
      exact ⟨a * r₀, I.mul_mem_right a r₀ ha, map_mul π a r₀⟩
  have hlift : ∀ (l : List _), (∀ x ∈ l, x ∈ I.map π) →
      ∃ l₀ : List A, l₀.length = l.length ∧ (∀ a ∈ l₀, a ∈ I) ∧ l₀.map π = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
    | cons y l ih =>
      intro h
      obtain ⟨a, ha, rfl⟩ := hsurj y (h y List.mem_cons_self)
      obtain ⟨l₀, hlen, hmem₀, hmap⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      refine ⟨a :: l₀, by simp [hlen], ?_, by simp [hmap]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hmem₀ b hb'
  obtain ⟨l₀, hlen, hmem₀, rfl⟩ := hlift l hmem
  rw [← map_list_prod π]
  have hprod : l₀.prod ∈ idealPow I n := by
    rw [← hl, ← hlen]
    exact listProd_mem_idealPow hmem₀
  exact (RingCon.eq (idealPow I n).ringCon).mpr hprod

/-- Degree-4 Baker–Campbell–Hausdorff formula modulo `idealPow I 5` for any nilpotent ideal `I`:
`bch x y - (x + y + (1/2)•[x,y] + (1/12)•([x,[x,y]] - [y,[x,y]]) - (1/24)•[y,[x,[x,y]]]) ∈ I^5`.
-/
theorem bch_mod_pow_five {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y - bchPoly4 x y ∈ idealPow I 5 := by
  let π := RingCon.mkₐ ℚ (idealPow I 5).ringCon
  have h5 : idealPow (I.map π) 5 = ⊥ := idealPow_map_quotient_eq_bot I 5
  have hx' : π x ∈ I.map π := TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩
  have hy' : π y ∈ I.map π := TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩
  have heq : π (bch x y - bchPoly4 x y) = 0 := by
    rw [map_sub, map_bch π hI hx hy, map_bchPoly4 π x y, bch_eq_bchPoly4 h5 hx' hy', sub_self]
  exact (RingCon.eq (idealPow I 5).ringCon).mp heq

/-- Degree-3 Baker–Campbell–Hausdorff formula modulo `idealPow I 4`. -/
theorem bch_mod_pow_four {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y - bchPoly3 x y ∈ idealPow I 4 := by
  have h5 := idealPow_anti I (by omega : 4 ≤ 5) (bch_mod_pow_five hI hx hy)
  have hx1 : x ∈ idealPow I 1 := by simpa using hx
  have hy1 : y ∈ idealPow I 1 := by simpa using hy
  have h4 : (1 / 24 : ℚ) • ⁅y, ⁅x, ⁅x, y⁆⁆⁆ ∈ idealPow I 4 :=
    smul_mem_twoSidedIdeal _
      (lie_mem_idealPow hy1 (lie_mem_idealPow hx1 (lie_mem_idealPow hx1 hy1)))
  have heq : bch x y - bchPoly3 x y =
      (bch x y - bchPoly4 x y) - (1 / 24 : ℚ) • ⁅y, ⁅x, ⁅x, y⁆⁆⁆ := by
    simp only [bchPoly4]
    abel
  rw [heq]
  exact TwoSidedIdeal.sub_mem _ h5 h4

/-- Exact degree-3 Baker–Campbell–Hausdorff formula when `idealPow I 4 = ⊥`. -/
theorem bch_eq_bchPoly3 {I : TwoSidedIdeal A} (h4 : idealPow I 4 = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y = bchPoly3 x y :=
  sub_eq_zero.mp (eq_zero_of_mem_idealPow_eq_bot h4 (bch_mod_pow_four ⟨4, h4⟩ hx hy))

/-- Degree-2 Baker–Campbell–Hausdorff formula modulo `idealPow I 3`. -/
theorem bch_mod_pow_three {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y - bchPoly2 x y ∈ idealPow I 3 := by
  have h4 := idealPow_anti I (by omega : 3 ≤ 4) (bch_mod_pow_four hI hx hy)
  have hx1 : x ∈ idealPow I 1 := by simpa using hx
  have hy1 : y ∈ idealPow I 1 := by simpa using hy
  have h3 : (1 / 12 : ℚ) • (⁅x, ⁅x, y⁆⁆ - ⁅y, ⁅x, y⁆⁆) ∈ idealPow I 3 :=
    smul_mem_twoSidedIdeal _ (TwoSidedIdeal.sub_mem _
      (lie_mem_idealPow hx1 (lie_mem_idealPow hx1 hy1))
      (lie_mem_idealPow hy1 (lie_mem_idealPow hx1 hy1)))
  have heq : bch x y - bchPoly2 x y =
      (bch x y - bchPoly3 x y) + (1 / 12 : ℚ) • (⁅x, ⁅x, y⁆⁆ - ⁅y, ⁅x, y⁆⁆) := by
    simp only [bchPoly3]
    abel
  rw [heq]
  exact TwoSidedIdeal.add_mem _ h4 h3

/-- Exact Heisenberg Baker–Campbell–Hausdorff formula when `idealPow I 3 = ⊥`:
`bch x y = x + y + (1 / 2) • [x, y]`. -/
theorem bch_heisenberg {I : TwoSidedIdeal A} (h3 : idealPow I 3 = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y = x + y + (1 / 2 : ℚ) • ⁅x, y⁆ :=
  sub_eq_zero.mp (eq_zero_of_mem_idealPow_eq_bot h3 (bch_mod_pow_three ⟨3, h3⟩ hx hy))

/-- First-order Baker–Campbell–Hausdorff approximation: `bch x y - (x + y) ∈ idealPow I 2`. -/
theorem bch_mod_pow_two {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bch x y - (x + y) ∈ idealPow I 2 := by
  have h3 := idealPow_anti I (by omega : 2 ≤ 3) (bch_mod_pow_three hI hx hy)
  have hx1 : x ∈ idealPow I 1 := by simpa using hx
  have hy1 : y ∈ idealPow I 1 := by simpa using hy
  have h2 : (1 / 2 : ℚ) • ⁅x, y⁆ ∈ idealPow I 2 :=
    smul_mem_twoSidedIdeal _ (lie_mem_idealPow hx1 hy1)
  have heq : bch x y - (x + y) = (bch x y - bchPoly2 x y) + (1 / 2 : ℚ) • ⁅x, y⁆ := by
    simp only [bchPoly2]
    abel
  rw [heq]
  exact TwoSidedIdeal.add_mem _ h3 h2

/-- Leading-term commutator formula: `bchComm x y - ⁅x, y⁆ ∈ idealPow I 3`. -/
theorem bchComm_mod_pow_three {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bchComm x y - ⁅x, y⁆ ∈ idealPow I 3 := by
  have hnx : -x ∈ I := I.neg_mem hx
  have hny : -y ∈ I := I.neg_mem hy
  set u := bch x y
  set v := bch (-x) (-y)
  have hu : u ∈ I := bch_mem hI hx hy
  have hv : v ∈ I := bch_mem hI hnx hny
  have hu3 : u - bchPoly2 x y ∈ idealPow I 3 := bch_mod_pow_three hI hx hy
  have hv3 : v - bchPoly2 (-x) (-y) ∈ idealPow I 3 := bch_mod_pow_three hI hnx hny
  have huv3 : bch u v - bchPoly2 u v ∈ idealPow I 3 := bch_mod_pow_three hI hu hv
  have hu2 : u - (x + y) ∈ idealPow I 2 := bch_mod_pow_two hI hx hy
  have hv2 : v - (-x + -y) ∈ idealPow I 2 := bch_mod_pow_two hI hnx hny
  have hbr_uv : ⁅u, v⁆ ∈ idealPow I 3 := by
    have hx1 : x + y ∈ idealPow I 1 := by simpa using I.add_mem hx hy
    have hv1 : v ∈ idealPow I 1 := by simpa using hv
    have heq : ⁅u, v⁆ = ⁅u - (x + y), v⁆ + ⁅x + y, v - (-x + -y)⁆ := by
      have h0 : ⁅x + y, -x + -y⁆ = 0 := by
        rw [show -x + -y = -(x + y) by abel, lie_neg, lie_self, neg_zero]
      rw [sub_lie, lie_sub, h0]
      abel
    rw [heq]
    refine TwoSidedIdeal.add_mem _ ?_ ?_
    · simpa [Nat.add_comm] using lie_mem_idealPow hu2 hv1
    · exact lie_mem_idealPow hx1 hv2
  have hbr_neg : ⁅-x, -y⁆ = ⁅x, y⁆ := by rw [neg_lie, lie_neg, neg_neg]
  have hsum : bchPoly2 u v - ⁅x, y⁆ =
      (u - bchPoly2 x y) + (v - bchPoly2 (-x) (-y)) + (1 / 2 : ℚ) • ⁅u, v⁆ := by
    simp only [bchPoly2, hbr_neg]
    module
  have hdecomp : bchComm x y - ⁅x, y⁆ = (bch u v - bchPoly2 u v) + (bchPoly2 u v - ⁅x, y⁆) := by
    unfold bchComm
    abel
  rw [hdecomp, hsum]
  exact TwoSidedIdeal.add_mem _ huv3
    (TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _ hu3 hv3)
      (smul_mem_twoSidedIdeal _ hbr_uv))

/-- Exact Heisenberg commutator formula when `idealPow I 3 = ⊥`: `bchComm x y = ⁅x, y⁆`. -/
theorem bchComm_heisenberg {I : TwoSidedIdeal A} (h3 : idealPow I 3 = ⊥)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    bchComm x y = ⁅x, y⁆ :=
  sub_eq_zero.mp (eq_zero_of_mem_idealPow_eq_bot h3 (bchComm_mod_pow_three ⟨3, h3⟩ hx hy))

end BCHGroupLaw

end ExoticS4.NilpotentBCHMalcev
