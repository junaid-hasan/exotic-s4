/-
`BCHGroup`, `MalcevSubgroup`, rational polynomial coefficient extraction, and graded-polynomial
leading-coefficient extraction for divisible unipotent subgroups.
-/
module

public import ExoticS4.Lib.Algebra.BCHLieClosure

/-!
# `BCHGroup`, `MalcevSubgroup`, and Graded-Polynomial Extraction

Continuing `ExoticS4.Lib.Algebra.BCHLieClosure`: defines `BCHGroup` and `MalcevSubgroup` and
establishes graded-polynomial leading-coefficient extraction for rational-power-closed subgroups.
-/

@[expose] public noncomputable section

namespace ExoticS4.NilpotentBCHMalcev

open Finset
open scoped Nat commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 4: `BCHGroup`, `MalcevSubgroup`, and the Malcev subgroup correspondence -/

section RatPolyExtraction

/-- If a `ℚ`-polynomial function `t ↦ ∑ k < n, t^k • v k` vanishes for all `t : ℚ`, then every
coefficient `v k` (`k < n`) is `0`. -/
theorem eq_zero_of_forall_sum_pow_smul_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (n : ℕ) (v : ℕ → M) (h : ∀ t : ℚ, ∑ k ∈ range n, t ^ k • v k = 0) :
    ∀ k < n, v k = 0 := by
  induction n generalizing v with
  | zero => intro k hk; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 := h 0
      simpa using h0
    | succ m =>
      -- Forward difference `f(t + 1) - f(t) = 0` has degree `< m + 1`.
      let w : ℕ → M := fun j => ∑ k ∈ Ico (j + 1) (m + 2), (k.choose j : ℚ) • v k
      have hw : ∀ t : ℚ, ∑ j ∈ range (m + 1), t ^ j • w j = 0 := by
        intro t
        have hdiff : ∑ k ∈ range (m + 2), ((t + 1) ^ k - t ^ k) • v k = 0 := by
          simp only [sub_smul, sum_sub_distrib, h (t + 1), h t, sub_self]
        rw [← hdiff]
        have hbinom : ∀ k ∈ range (m + 2),
            ((t + 1) ^ k - t ^ k) • v k =
              ∑ j ∈ range k, (t ^ j * (k.choose j : ℚ)) • v k := by
          intro k _
          rw [add_pow, sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one,
            add_sub_cancel_right, sum_smul]
          refine sum_congr rfl fun j _ => by simp
        rw [sum_congr rfl hbinom]
        simp_rw [w, smul_sum, smul_smul]
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun (p : (j : ℕ) × ℕ) _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨j, k⟩ hjk
          simp only [mem_sigma, mem_range, mem_Ico] at hjk ⊢
          omega
        · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨k, j⟩ hkj
          simp only [mem_sigma, mem_range] at hkj
          refine ⟨⟨j, k⟩, ?_, rfl⟩
          simp only [mem_sigma, mem_range, mem_Ico]
          omega
        · intro _ _; rfl
      have htop : w m = 0 := ih w hw m (Nat.lt_succ_self m)
      have hwm : w m = ((m + 1 : ℕ) : ℚ) • v (m + 1) := by
        dsimp only [w]
        have hico : Ico (m + 1) (m + 2) = {m + 1} := Nat.Ico_succ_singleton (m + 1)
        rw [hico, sum_singleton, Nat.choose_succ_self_right]
      rw [hwm] at htop
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hvm1 : v (m + 1) = 0 := (smul_eq_zero.mp htop).resolve_left hne
      have hred : ∀ t : ℚ, ∑ k ∈ range (m + 1), t ^ k • v k = 0 := by
        intro t
        have ht := h t
        rw [sum_range_succ, hvm1, smul_zero, add_zero] at ht
        exact ht
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih v hred k hlt
      · exact hvm1

/-- If a `ℚ`-polynomial function `t ↦ ∑ k < n, t^k • v k` stays in a `ℚ`-submodule `S` for all
`t : ℚ`, then every coefficient `v k` (`k < n`) lies in `S`. -/
theorem mem_submodule_of_forall_sum_pow_smul_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) (n : ℕ) (v : ℕ → M)
    (h : ∀ t : ℚ, ∑ k ∈ range n, t ^ k • v k ∈ S) :
    ∀ k < n, v k ∈ S := by
  have hq : ∀ t : ℚ, ∑ k ∈ range n, t ^ k • S.mkQ (v k) = 0 := by
    intro t
    have hsmul : ∑ k ∈ range n, t ^ k • S.mkQ (v k) = S.mkQ (∑ k ∈ range n, t ^ k • v k) := by
      rw [map_sum]
      refine sum_congr rfl fun k _ => (map_smul S.mkQ (t ^ k) (v k)).symm
    rw [hsmul]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (h t)
  intro k hk
  have h0 := eq_zero_of_forall_sum_pow_smul_eq_zero n (fun j => S.mkQ (v j)) hq k hk
  exact (Submodule.Quotient.mk_eq_zero S).mp h0

end RatPolyExtraction

section MalcevCorrespondence

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- View a `ℚ`-Lie subalgebra `L` of `toLieIdeal I` as a `ℚ`-Lie subalgebra of `A`. -/
def lieSubalgebraToAmbient {I : TwoSidedIdeal A} (L : LieSubalgebra ℚ (toLieIdeal I)) :
    LieSubalgebra ℚ A :=
  L.map (toLieIdeal I).incl

@[simp]
theorem mem_lieSubalgebraToAmbient {I : TwoSidedIdeal A} {L : LieSubalgebra ℚ (toLieIdeal I)}
    {x : A} : x ∈ lieSubalgebraToAmbient L ↔ ∃ y : toLieIdeal I, y ∈ L ∧ (y : A) = x :=
  Iff.rfl

theorem mem_lieSubalgebraToAmbient_coe {I : TwoSidedIdeal A} {L : LieSubalgebra ℚ (toLieIdeal I)}
    {y : toLieIdeal I} : (y : A) ∈ lieSubalgebraToAmbient L ↔ y ∈ L := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    rwa [← this]
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- `bch` of two elements of a `ℚ`-Lie subalgebra `L ≤ toLieIdeal I` lies in `L`. -/
theorem bch_mem_lieSubalgebra_of_ideal {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) {x y : toLieIdeal I} (hx : x ∈ L) (hy : y ∈ L) :
    (⟨bch (x : A) (y : A), bch_mem hI x.property y.property⟩ : toLieIdeal I) ∈ L := by
  rw [← mem_lieSubalgebraToAmbient_coe]
  exact bch_mem_lieSubalgebra hI (lieSubalgebraToAmbient L) x.property y.property
    (mem_lieSubalgebraToAmbient_coe.mpr hx) (mem_lieSubalgebraToAmbient_coe.mpr hy)

/-- The Baker–Campbell–Hausdorff group `BCHGroup I hI L` on any `ℚ`-Lie subalgebra
`L ≤ toLieIdeal I`, with multiplication `bch`, identity `0`, and inverse `-x`. -/
structure BCHGroup (I : TwoSidedIdeal A) (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) where
  /-- Underlying element of the Lie subalgebra `L`. -/
  val : L

namespace BCHGroup

variable {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I} {L : LieSubalgebra ℚ (toLieIdeal I)}

@[ext]
theorem ext {x y : BCHGroup I hI L} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Underlying element in the ambient algebra `A`. -/
def toA (x : BCHGroup I hI L) : A := ((x.val : toLieIdeal I) : A)

theorem toA_injective : Function.Injective (toA (I := I) (hI := hI) (L := L)) := by
  intro x y h
  exact BCHGroup.ext (Subtype.ext (Subtype.ext h))

theorem toA_mem_ideal (x : BCHGroup I hI L) : x.toA ∈ I := x.val.val.property

theorem toA_mem_lie (x : BCHGroup I hI L) : x.val.val ∈ L := x.val.property

instance : Group (BCHGroup I hI L) where
  one := ⟨0⟩
  mul x y := ⟨⟨⟨bch x.toA y.toA, bch_mem hI x.toA_mem_ideal y.toA_mem_ideal⟩,
    bch_mem_lieSubalgebra_of_ideal hI L x.toA_mem_lie y.toA_mem_lie⟩⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := toA_injective (bch_assoc hI x.toA_mem_ideal y.toA_mem_ideal z.toA_mem_ideal)
  one_mul x := toA_injective (bch_zero_left hI x.toA_mem_ideal)
  mul_one x := toA_injective (bch_zero_right hI x.toA_mem_ideal)
  inv_mul_cancel x := toA_injective (bch_neg_left hI x.toA_mem_ideal)

@[simp]
theorem one_toA : (1 : BCHGroup I hI L).toA = 0 := rfl

@[simp]
theorem mul_toA (x y : BCHGroup I hI L) : (x * y).toA = bch x.toA y.toA := rfl

@[simp]
theorem inv_toA (x : BCHGroup I hI L) : (x⁻¹).toA = -x.toA := rfl

theorem commutatorElement_toA (x y : BCHGroup I hI L) :
    (⁅x, y⁆ : BCHGroup I hI L).toA = bchComm x.toA y.toA := by
  rw [commutatorElement_def, mul_toA, mul_toA, mul_toA, inv_toA, inv_toA]
  exact bch_assoc hI (bch_mem hI x.toA_mem_ideal y.toA_mem_ideal)
    (I.neg_mem x.toA_mem_ideal) (I.neg_mem y.toA_mem_ideal)

theorem conj_toA (x y : BCHGroup I hI L) :
    (x * y * x⁻¹).toA = nilExp (adMap x.toA) y.toA := by
  rw [mul_toA, mul_toA, inv_toA]
  exact bch_conj hI x.toA_mem_ideal y.toA_mem_ideal

theorem npow_toA (x : BCHGroup I hI L) (n : ℕ) :
    (x ^ n).toA = (n : ℚ) • x.toA := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_toA, ih, Nat.cast_succ]
    simpa [one_smul] using bch_smul_add hI x.toA_mem_ideal (n : ℚ) 1

theorem zpow_toA (x : BCHGroup I hI L) (n : ℤ) :
    (x ^ n).toA = (n : ℚ) • x.toA := by
  cases n with
  | ofNat m => simpa using npow_toA x m
  | negSucc m =>
    rw [zpow_negSucc, inv_toA, npow_toA, Int.cast_negSucc, neg_smul]

end BCHGroup

/-- The unipotent subgroup `exp(L) ≤ UnipotentSubgroup I hI` attached to a Lie subalgebra `L ≤ I`.
-/
def nilExpSubgroup {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) : Subgroup (UnipotentSubgroup I hI) where
  carrier := {u | (nilExpEquiv I hI).symm u ∈ L}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have hmul : (nilExpEquiv I hI).symm (u * v) =
        ⟨bch (((nilExpEquiv I hI).symm u : toLieIdeal I) : A)
          (((nilExpEquiv I hI).symm v : toLieIdeal I) : A),
          bch_mem hI ((nilExpEquiv I hI).symm u).property
            ((nilExpEquiv I hI).symm v).property⟩ := by
      apply (nilExpEquiv I hI).injective
      ext
      simp only [Equiv.apply_symm_apply, Subgroup.coe_mul, Units.val_mul, nilExpEquiv_val]
      rw [nilExp_bch hI ((nilExpEquiv I hI).symm u).property ((nilExpEquiv I hI).symm v).property]
      have hu' := congr_arg (fun w : UnipotentSubgroup I hI => ((w : Aˣ) : A))
        ((nilExpEquiv I hI).apply_symm_apply u)
      have hv' := congr_arg (fun w : UnipotentSubgroup I hI => ((w : Aˣ) : A))
        ((nilExpEquiv I hI).apply_symm_apply v)
      exact (congr_arg₂ (· * ·) hu' hv').symm
    change (nilExpEquiv I hI).symm (u * v) ∈ L
    rw [hmul]
    exact bch_mem_lieSubalgebra_of_ideal hI L hu hv
  inv_mem' {u} hu := by
    change (nilExpEquiv I hI).symm u⁻¹ ∈ L
    rw [nilExpEquiv_symm_inv]
    exact neg_mem hu

@[simp]
theorem mem_nilExpSubgroup {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) {u : UnipotentSubgroup I hI} :
    u ∈ nilExpSubgroup hI L ↔ (nilExpEquiv I hI).symm u ∈ L := Iff.rfl

/-- Canonical group isomorphism `BCHGroup I hI L ≃* nilExpSubgroup hI L` given by `nilExp`. -/
def bchGroupEquivUnipotent {I : TwoSidedIdeal A} (hI : IsNilpotentIdeal I)
    (L : LieSubalgebra ℚ (toLieIdeal I)) :
    BCHGroup I hI L ≃* nilExpSubgroup hI L where
  toFun x := ⟨nilExpEquiv I hI x.val.val, by simp [x.val.property]⟩
  invFun u := ⟨⟨(nilExpEquiv I hI).symm u.val, u.property⟩⟩
  left_inv x := by ext; simp
  right_inv u := by ext; simp
  map_mul' x y := by
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, nilExpEquiv_val]
    exact nilExp_bch hI x.toA_mem_ideal y.toA_mem_ideal

/-! #### Malcev subgroups (rational-power-closed / divisible unipotent subgroups) -/

/-- A Malcev subgroup of `UnipotentSubgroup I hI` is a subgroup closed under all rational powers
`qpow q` (`q ∈ ℚ`), equivalently a divisible subgroup of `UnipotentSubgroup I hI`. -/
structure MalcevSubgroup (I : TwoSidedIdeal A) (hI : IsNilpotentIdeal I)
    extends Subgroup (UnipotentSubgroup I hI) where
  /-- Closure under rational powers `g ↦ g ^ q = exp(q • log g)`. -/
  qpow_mem' : ∀ (q : ℚ) {g : UnipotentSubgroup I hI}, g ∈ carrier → qpow q g ∈ carrier

namespace MalcevSubgroup

variable {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}

instance : SetLike (MalcevSubgroup I hI) (UnipotentSubgroup I hI) where
  coe H := H.carrier
  coe_injective H₁ H₂ h := by
    cases H₁; cases H₂
    congr
    exact SetLike.coe_injective h

@[ext]
theorem ext {H₁ H₂ : MalcevSubgroup I hI} (h : ∀ g, g ∈ H₁ ↔ g ∈ H₂) : H₁ = H₂ :=
  SetLike.ext h

theorem qpow_mem (H : MalcevSubgroup I hI) (q : ℚ) {g : UnipotentSubgroup I hI} (hg : g ∈ H) :
    qpow q g ∈ H :=
  H.qpow_mem' q hg

theorem mem_toSubgroup {H : MalcevSubgroup I hI} {g : UnipotentSubgroup I hI} :
    g ∈ H.toSubgroup ↔ g ∈ H := Iff.rfl

instance : PartialOrder (MalcevSubgroup I hI) := PartialOrder.lift
  (fun H : MalcevSubgroup I hI => H.toSubgroup)
  (fun H₁ H₂ h => ext fun g => by
    dsimp only at h
    change g ∈ H₁.toSubgroup ↔ g ∈ H₂.toSubgroup
    rw [h])

theorem le_iff {H₁ H₂ : MalcevSubgroup I hI} : H₁ ≤ H₂ ↔ ∀ g, g ∈ H₁ → g ∈ H₂ := Iff.rfl

end MalcevSubgroup

/-- A subgroup `H ≤ UnipotentSubgroup I hI` is closed under all rational powers `qpow q` if and
only if it is divisible (`∀ g ∈ H, ∀ n ≠ 0, ∃ h ∈ H, h ^ n = g`). -/
theorem malcev_qpow_iff_divisible {I : TwoSidedIdeal A} {hI : IsNilpotentIdeal I}
    (H : Subgroup (UnipotentSubgroup I hI)) :
    (∀ (q : ℚ) {g : UnipotentSubgroup I hI}, g ∈ H → qpow q g ∈ H) ↔
      (∀ g ∈ H, ∀ n : ℕ, n ≠ 0 → ∃ h ∈ H, h ^ n = g) := by
  constructor
  · intro hq g hg n hn
    refine ⟨qpow (n : ℚ)⁻¹ g, hq _ hg, ?_⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← qpow_natCast, ← qpow_mul, mul_inv_cancel₀ hn', qpow_one]
  · intro hdiv q g hg
    obtain ⟨h, hh, hpow⟩ := hdiv g hg q.den q.den_ne_zero
    have hroot : h = qpow (q.den : ℚ)⁻¹ g :=
      (unipotentSubgroup_uniquely_divisible g q.den_ne_zero).unique hpow
        (by
          have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
          rw [← qpow_natCast, ← qpow_mul, mul_inv_cancel₀ hd, qpow_one])
    have hqeq : qpow q g = h ^ q.num := by
      rw [hroot, ← qpow_intCast, ← qpow_mul]
      congr 1
      rw [← div_eq_mul_inv, Rat.num_div_den q]
    rw [hqeq]
    exact H.zpow_mem hh q.num

/-! #### Graded-polynomial leading-coefficient extraction for Malcev subgroups -/

/-- Predicate that `g : ℚ → A` is a graded polynomial `∑ j ∈ Ico k N, t^j • c j` with
`c j ∈ idealPow I j`. -/
def IsGradPolyFrom (N : ℕ) (I : TwoSidedIdeal A) (k : ℕ) (g : ℚ → A) : Prop :=
  ∃ c : ℕ → A, (∀ j, c j ∈ idealPow I j) ∧ ∀ t : ℚ, g t = ∑ j ∈ Ico k N, t ^ j • c j

private theorem isGradPolyFrom_mono {N : ℕ} {I : TwoSidedIdeal A} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {g : ℚ → A} (hg : IsGradPolyFrom N I k₂ g) : IsGradPolyFrom N I k₁ g := by
  rcases hg with ⟨c, hc, hgt⟩
  refine ⟨fun j => if k₂ ≤ j then c j else 0, fun j => ?_, fun t => ?_⟩
  · dsimp only
    split_ifs
    · exact hc j
    · exact TwoSidedIdeal.zero_mem _
  · dsimp only
    rw [hgt t]
    by_cases hk2N : k₂ ≤ N
    · rw [← sum_Ico_consecutive _ h hk2N]
      have h1 : ∑ j ∈ Ico k₁ k₂, t ^ j • (if k₂ ≤ j then c j else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have hlt : ¬ k₂ ≤ j := by have := (mem_Ico.mp hj).2; omega
          simp [hlt]
      have h2 : ∑ j ∈ Ico k₂ N, t ^ j • (if k₂ ≤ j then c j else 0) =
          ∑ j ∈ Ico k₂ N, t ^ j • c j :=
        sum_congr rfl fun j hj => by simp [(mem_Ico.mp hj).1]
      rw [h1, zero_add, h2]
    · have hEmpty : Ico k₂ N = ∅ := Ico_eq_empty (by omega)
      rw [hEmpty, sum_empty]
      refine (sum_eq_zero fun j hj => ?_).symm
      have hlt : ¬ k₂ ≤ j := by have := (mem_Ico.mp hj).2; omega
      simp [hlt]

private theorem isGradPolyFrom_zero (N : ℕ) (I : TwoSidedIdeal A) (k : ℕ) :
    IsGradPolyFrom N I k (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => TwoSidedIdeal.zero_mem _, fun _ => by simp⟩

private theorem isGradPolyFrom_add {N : ℕ} {I : TwoSidedIdeal A} {k : ℕ} {g₁ g₂ : ℚ → A}
    (h₁ : IsGradPolyFrom N I k g₁) (h₂ : IsGradPolyFrom N I k g₂) :
    IsGradPolyFrom N I k (fun t => g₁ t + g₂ t) := by
  rcases h₁ with ⟨c₁, hc₁, hg₁⟩
  rcases h₂ with ⟨c₂, hc₂, hg₂⟩
  refine ⟨fun j => c₁ j + c₂ j, fun j => TwoSidedIdeal.add_mem _ (hc₁ j) (hc₂ j), fun t => ?_⟩
  dsimp only
  simp only [hg₁ t, hg₂ t, smul_add, sum_add_distrib]

private theorem isGradPolyFrom_smul {N : ℕ} {I : TwoSidedIdeal A} {k : ℕ} (q : ℚ) {g : ℚ → A}
    (hg : IsGradPolyFrom N I k g) :
    IsGradPolyFrom N I k (fun t => q • g t) := by
  rcases hg with ⟨c, hc, hgt⟩
  refine ⟨fun j => q • c j, fun j => smul_mem_twoSidedIdeal q (hc j), fun t => ?_⟩
  dsimp only
  rw [hgt t, smul_sum]
  refine sum_congr rfl fun j _ => smul_comm q (t ^ j) (c j)

private theorem isGradPolyFrom_single {N : ℕ} {I : TwoSidedIdeal A} {m : ℕ} (hmN : m < N)
    {a : A} (ha : a ∈ idealPow I m) :
    IsGradPolyFrom N I m (fun t => t ^ m • a) := by
  refine ⟨fun j => if j = m then a else 0, fun j => ?_, fun t => ?_⟩
  · dsimp only
    split_ifs with h
    · subst h; exact ha
    · exact TwoSidedIdeal.zero_mem _
  · dsimp only
    rw [sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (mem_Ico.mpr ⟨le_refl m, hmN⟩) h

private theorem isGradPolyFrom_lie {N : ℕ} {I : TwoSidedIdeal A} (hN : idealPow I N = ⊥)
    {k₁ k₂ : ℕ} {g₁ g₂ : ℚ → A}
    (h₁ : IsGradPolyFrom N I k₁ g₁) (h₂ : IsGradPolyFrom N I k₂ g₂) :
    IsGradPolyFrom N I (k₁ + k₂) (fun t => ⁅g₁ t, g₂ t⁆) := by
  rcases h₁ with ⟨c₁, hc₁, hg₁⟩
  rcases h₂ with ⟨c₂, hc₂, hg₂⟩
  let d : ℕ → A := fun j =>
    ∑ p ∈ Ico k₁ N ×ˢ Ico k₂ N with p.1 + p.2 = j, ⁅c₁ p.1, c₂ p.2⁆
  refine ⟨d, fun j => ?_, fun t => ?_⟩
  · refine sum_mem_twoSidedIdeal fun p hp => ?_
    have hsum : p.1 + p.2 = j := (mem_filter.mp hp).2
    rw [← hsum]
    exact lie_mem_idealPow (hc₁ p.1) (hc₂ p.2)
  · dsimp only
    rw [hg₁ t, hg₂ t, sum_lie]
    simp_rw [lie_sum, smul_lie, lie_smul, smul_smul, ← pow_add]
    rw [← sum_product']
    have hzero : ∑ p ∈ Ico k₁ N ×ˢ Ico k₂ N with ¬ p.1 + p.2 < N,
        t ^ (p.1 + p.2) • ⁅c₁ p.1, c₂ p.2⁆ = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hge : N ≤ p.1 + p.2 := not_lt.mp (mem_filter.mp hp).2
      have hmem : ⁅c₁ p.1, c₂ p.2⁆ ∈ idealPow I N :=
        idealPow_anti I hge (lie_mem_idealPow (hc₁ p.1) (hc₂ p.2))
      rw [eq_zero_of_mem_idealPow_eq_bot hN hmem, smul_zero]
    rw [← sum_filter_add_sum_filter_not (Ico k₁ N ×ˢ Ico k₂ N) (fun p => p.1 + p.2 < N),
      hzero, add_zero]
    have hmaps : ∀ p ∈ (Ico k₁ N ×ˢ Ico k₂ N).filter (fun p => p.1 + p.2 < N),
        p.1 + p.2 ∈ Ico (k₁ + k₂) N := by
      intro p hp
      simp only [mem_filter, mem_product, mem_Ico] at hp ⊢
      omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun j hj => ?_
    simp only [d, smul_sum]
    refine sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [mem_filter, mem_product, mem_Ico] at hj ⊢
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3⟩
    · rw [(mem_filter.mp hp).2]

/-- Helper: if `u, v` are graded polynomials starting at `m ≥ 1` whose bracket starts at `k + 1`,
then `bch (u t) (v t) - (u t + v t)` is a graded polynomial starting at `k + 1`. -/
private theorem isGradPolyFrom_bch_sub_add {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {m k : ℕ} (hm : 1 ≤ m) {u v : ℚ → A}
    (huI : ∀ t, u t ∈ I) (hvI : ∀ t, v t ∈ I)
    (hu_poly : IsGradPolyFrom N I m u) (hv_poly : IsGradPolyFrom N I m v)
    (hbr_uv : IsGradPolyFrom N I (k + 1) (fun t => ⁅u t, v t⁆)) :
    IsGradPolyFrom N I (k + 1) (fun t => bch (u t) (v t) - (u t + v t)) := by
  have hword_poly : ∀ l : List (Fin 2), 2 ≤ l.length →
      IsGradPolyFrom N I (k + 1)
        (fun t => FreeAlgebra.lift ℚ ![u t, v t] (leftWordBracket l)) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l a ih =>
      by_cases hl2 : 2 ≤ l.length
      · have hlne : l ≠ [] := fun h => by simp [h] at hl2
        have hstep : (fun t => FreeAlgebra.lift ℚ ![u t, v t] (leftWordBracket (l ++ [a]))) =
            fun t => ⁅FreeAlgebra.lift ℚ ![u t, v t] (leftWordBracket l), ![u t, v t] a⁆ := by
          ext t
          rw [leftWordBracket_append_singleton hlne, LieRing.of_associative_ring_bracket,
            map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply]
          rfl
        rw [hstep]
        have ha_poly : IsGradPolyFrom N I m (fun t => ![u t, v t] a) := by
          fin_cases a
          · exact hu_poly
          · exact hv_poly
        exact isGradPolyFrom_mono (by omega : k + 1 ≤ k + 1 + m)
          (isGradPolyFrom_lie hN (ih hl2) ha_poly)
      · have hl1 : l.length = 1 := by simp at hl; omega
        rcases l with _ | ⟨b, _ | _⟩ <;> simp at hl1
        change IsGradPolyFrom N I (k + 1)
          (fun t => FreeAlgebra.lift ℚ ![u t, v t] (leftWordBracket [b, a]))
        fin_cases b <;> fin_cases a
        · have h0 : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
              (leftWordBracket [(0 : Fin 2), 0])) = fun _ => 0 := by
            ext t; simp [leftWordBracket, LieRing.of_associative_ring_bracket]
          exact h0 ▸ isGradPolyFrom_zero N I (k + 1)
        · have h1 : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
              (leftWordBracket [(0 : Fin 2), 1])) = fun t => ⁅u t, v t⁆ := by
            ext t; simp [leftWordBracket, LieRing.of_associative_ring_bracket]
          exact h1 ▸ hbr_uv
        · have h2 : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
              (leftWordBracket [(1 : Fin 2), 0])) = fun t => (-1 : ℚ) • ⁅u t, v t⁆ := by
            ext t
            simp only [leftWordBracket, List.foldl_cons, List.foldl_nil,
              LieRing.of_associative_ring_bracket, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul,
              one_smul, neg_sub]
          exact h2 ▸ isGradPolyFrom_smul (-1) hbr_uv
        · have h0 : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
              (leftWordBracket [(1 : Fin 2), 1])) = fun _ => 0 := by
            ext t; simp [leftWordBracket, LieRing.of_associative_ring_bracket]
          exact h0 ▸ isGradPolyFrom_zero N I (k + 1)
  have hM : idealPow I (max N 2) = ⊥ :=
    le_bot_iff.mp ((idealPow_anti I (le_max_left N 2)).trans (le_of_eq hN))
  set M := max N 2
  have h2M : 2 ≤ M := le_max_right N 2
  have hfn : (fun t => bch (u t) (v t) - (u t + v t)) =
      fun t => ∑ j ∈ Ico 2 M, (j : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
        (leftDynkinBracket (homogPart j (universalBCH M))) := by
    ext t
    rw [bch_eq_dynkin_sum hM (huI t) (hvI t),
      ← sum_Ico_consecutive _ (by omega : 1 ≤ 2) h2M]
    have hdeg1 : ∑ j ∈ Ico (1 : ℕ) 2, (j : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
        (leftDynkinBracket (homogPart j (universalBCH M))) = u t + v t := by
      have h12 : Ico (1 : ℕ) 2 = {1} := by decide
      rw [h12, sum_singleton, homogPart_one_universalBCH h2M]
      have hι : ∀ i : Fin 2, leftDynkinBracket (FreeAlgebra.ι ℚ i) = FreeAlgebra.ι ℚ i := by
        intro i
        rw [← wordMonomial_of i, leftDynkinBracket_wordMonomial, FreeMonoid.toList_of,
          wordMonomial_of]
        rfl
      rw [map_add, hι 0, hι 1, map_add]
      simp
    rw [hdeg1, add_sub_cancel_left]
  rw [hfn]
  have hsum_poly : ∀ s : Finset ℕ, (∀ j ∈ s, 2 ≤ j) →
      IsGradPolyFrom N I (k + 1)
        (fun t => ∑ j ∈ s, (j : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
          (leftDynkinBracket (homogPart j (universalBCH M)))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isGradPolyFrom_zero N I (k + 1)
    | insert j s hj ihs =>
      have hj2 : 2 ≤ j := hs j (mem_insert_self j s)
      have htail := ihs fun i hi => hs i (mem_insert_of_mem hi)
      have hterm : IsGradPolyFrom N I (k + 1)
          (fun t => (j : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
            (leftDynkinBracket (homogPart j (universalBCH M)))) := by
        refine isGradPolyFrom_smul (j : ℚ)⁻¹ ?_
        have hwords : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
            (leftDynkinBracket (homogPart j (universalBCH M)))) =
            fun t => ∑ w ∈ (freeToFinsupp (universalBCH M)).support,
              FreeAlgebra.lift ℚ ![u t, v t]
                (leftDynkinBracket (homogPart j
                  (wordCoeff w (universalBCH M) • wordMonomial w))) := by
          ext t
          conv_lhs => rw [eq_sum_wordMonomial (universalBCH M)]
          rw [map_sum, map_sum, map_sum]
        rw [hwords]
        suffices ∀ sw : Finset (FreeMonoid (Fin 2)), IsGradPolyFrom N I (k + 1)
            (fun t => ∑ w ∈ sw, FreeAlgebra.lift ℚ ![u t, v t]
              (leftDynkinBracket (homogPart j
                (wordCoeff w (universalBCH M) • wordMonomial w)))) from this _
        intro sw
        induction sw using Finset.induction_on with
        | empty => simpa using isGradPolyFrom_zero N I (k + 1)
        | insert w sw hw ihsw =>
          have hsplit : (fun t => ∑ w' ∈ insert w sw, FreeAlgebra.lift ℚ ![u t, v t]
              (leftDynkinBracket (homogPart j
                (wordCoeff w' (universalBCH M) • wordMonomial w')))) =
              fun t => FreeAlgebra.lift ℚ ![u t, v t]
                (leftDynkinBracket (homogPart j
                  (wordCoeff w (universalBCH M) • wordMonomial w))) +
                ∑ w' ∈ sw, FreeAlgebra.lift ℚ ![u t, v t]
                  (leftDynkinBracket (homogPart j
                    (wordCoeff w' (universalBCH M) • wordMonomial w'))) := by
            ext t; exact sum_insert hw
          rw [hsplit]
          refine isGradPolyFrom_add ?_ ihsw
          by_cases hlen : wordLen w = j
          · have heqw : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
                (leftDynkinBracket (homogPart j
                  (wordCoeff w (universalBCH M) • wordMonomial w)))) =
                fun t => wordCoeff w (universalBCH M) •
                  FreeAlgebra.lift ℚ ![u t, v t] (leftWordBracket (FreeMonoid.toList w)) := by
              ext t
              simp [hlen]
            rw [heqw]
            have hlen2 : 2 ≤ (FreeMonoid.toList w).length := by unfold wordLen at hlen; omega
            exact isGradPolyFrom_smul _ (hword_poly _ hlen2)
          · have heq0 : (fun t => FreeAlgebra.lift ℚ ![u t, v t]
                (leftDynkinBracket (homogPart j
                  (wordCoeff w (universalBCH M) • wordMonomial w)))) = fun _ => 0 := by
              ext t; simp [hlen]
            rw [heq0]; exact isGradPolyFrom_zero N I (k + 1)
      have hsplit : (fun t => ∑ i ∈ insert j s, (i : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
          (leftDynkinBracket (homogPart i (universalBCH M)))) =
          fun t => (j : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
            (leftDynkinBracket (homogPart j (universalBCH M))) +
            ∑ i ∈ s, (i : ℚ)⁻¹ • FreeAlgebra.lift ℚ ![u t, v t]
              (leftDynkinBracket (homogPart i (universalBCH M))) := by
        ext t; exact sum_insert hj
      rw [hsplit]
      exact isGradPolyFrom_add hterm htail
  exact hsum_poly (Ico 2 M) fun j hj => (mem_Ico.mp hj).1

/-- **Exact algebraic extraction of the leading coefficient** of a graded polynomial curve inside
any `bch`-closed and `ℚ`-scale-closed subset `S ⊆ I`. -/
theorem extract_leading_coeff_mem_of_malcev {I : TwoSidedIdeal A} {N : ℕ} (hN : idealPow I N = ⊥)
    {S : Set A} (hSI : S ⊆ I) (hbch : ∀ x ∈ S, ∀ y ∈ S, bch x y ∈ S)
    (hsmul : ∀ (q : ℚ), ∀ x ∈ S, q • x ∈ S)
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k) (hkN : k ≤ N)
    {a : A} (ha : a ∈ idealPow I m) {r : ℚ → A}
    (hr : IsGradPolyFrom N I k r) (hmem : ∀ t : ℚ, t ^ m • a + r t ∈ S) :
    a ∈ S := by
  suffices ∀ d : ℕ, ∀ k : ℕ, m < k → k ≤ N → N - k = d →
      ∀ r : ℚ → A, IsGradPolyFrom N I k r → (∀ t : ℚ, t ^ m • a + r t ∈ S) → a ∈ S by
    exact this (N - k) k hmk hkN rfl r hr hmem
  intro d
  induction d with
  | zero =>
    intro k _ hkN hdiff r hr hmem
    have hk_eq : k = N := by omega
    subst hk_eq
    rcases hr with ⟨c, _, hrt⟩
    have h1 := hmem 1
    rw [hrt 1, Ico_self, sum_empty, add_zero, one_pow, one_smul] at h1
    exact h1
  | succ d ih =>
    intro k hmk hkN hdiff r hr hmem
    have hk_lt : k < N := by omega
    have hm_lt : m < N := by omega
    rcases hr with ⟨c, hc, hrt⟩
    let f : ℚ → A := fun t => t ^ m • a + r t
    have hfS : ∀ t : ℚ, f t ∈ S := hmem
    have h2_ne : (2 : ℚ) ^ k - (2 : ℚ) ^ m ≠ 0 := by
      have hlt : (2 : ℚ) ^ m < (2 : ℚ) ^ k :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hmk
      linarith
    let α : ℚ := (2 : ℚ) ^ k / ((2 : ℚ) ^ k - (2 : ℚ) ^ m)
    let β : ℚ := -1 / ((2 : ℚ) ^ k - (2 : ℚ) ^ m)
    have hαβ_m : α + β * (2 : ℚ) ^ m = 1 := by
      dsimp only [α, β]
      field_simp [h2_ne]
      ring
    have hαβ_k : α + β * (2 : ℚ) ^ k = 0 := by
      dsimp only [α, β]
      field_simp [h2_ne]
      ring
    let u : ℚ → A := fun t => α • f t
    let v : ℚ → A := fun t => β • f (2 * t)
    have huS : ∀ t, u t ∈ S := fun t => hsmul α _ (hfS t)
    have hvS : ∀ t, v t ∈ S := fun t => hsmul β _ (hfS (2 * t))
    have huvS : ∀ t, bch (u t) (v t) ∈ S := fun t => hbch _ (huS t) _ (hvS t)
    have hlin_poly : IsGradPolyFrom N I (k + 1) (fun t => u t + v t - t ^ m • a) := by
      refine ⟨fun j => (α + β * (2 : ℚ) ^ j) • c j,
        fun j => smul_mem_twoSidedIdeal _ (hc j), fun t => ?_⟩
      dsimp only
      have hdecomp : u t + v t =
          ((α + β * (2 : ℚ) ^ m) * t ^ m) • a +
            ∑ j ∈ Ico k N, ((α + β * (2 : ℚ) ^ j) * t ^ j) • c j := by
        dsimp only [u, v, f]
        rw [hrt t, hrt (2 * t), smul_add, smul_add, smul_sum, smul_sum, mul_pow]
        have hsum_eq : ∑ j ∈ Ico k N, α • (t ^ j • c j) +
            ∑ j ∈ Ico k N, β • ((2 * t) ^ j • c j) =
            ∑ j ∈ Ico k N, ((α + β * (2 : ℚ) ^ j) * t ^ j) • c j := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_pow, smul_smul, smul_smul, ← add_smul]
          congr 1
          ring
        calc α • (t ^ m • a) + ∑ j ∈ Ico k N, α • (t ^ j • c j) +
              (β • ((2 ^ m * t ^ m) • a) + ∑ j ∈ Ico k N, β • ((2 * t) ^ j • c j))
            = (α • (t ^ m • a) + β • ((2 ^ m * t ^ m) • a)) +
              (∑ j ∈ Ico k N, α • (t ^ j • c j) + ∑ j ∈ Ico k N, β • ((2 * t) ^ j • c j)) := by
              abel
          _ = ((α + β * (2 : ℚ) ^ m) * t ^ m) • a +
              ∑ j ∈ Ico k N, ((α + β * (2 : ℚ) ^ j) * t ^ j) • c j := by
              rw [hsum_eq, smul_smul, smul_smul, ← add_smul]
              congr 2
              ring
      rw [hdecomp, hαβ_m, one_mul, add_sub_cancel_left]
      rw [← sum_Ico_consecutive _ (Nat.le_succ k) hk_lt]
      have hk_term : ∑ j ∈ Ico k (k + 1), ((α + β * (2 : ℚ) ^ j) * t ^ j) • c j = 0 := by
        rw [Nat.Ico_succ_singleton, sum_singleton, hαβ_k, zero_mul, zero_smul]
      rw [hk_term, zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm (t ^ j)]
    have hu_poly : IsGradPolyFrom N I m u := by
      have h1 : IsGradPolyFrom N I m (fun t => t ^ m • a) := isGradPolyFrom_single hm_lt ha
      have h2 : IsGradPolyFrom N I m r := isGradPolyFrom_mono (Nat.le_of_lt hmk) ⟨c, hc, hrt⟩
      exact isGradPolyFrom_smul α (isGradPolyFrom_add h1 h2)
    have hv_poly : IsGradPolyFrom N I m v := by
      have h1 : IsGradPolyFrom N I m (fun t => (2 : ℚ) ^ m • (t ^ m • a)) :=
        isGradPolyFrom_smul ((2 : ℚ) ^ m) (isGradPolyFrom_single hm_lt ha)
      have h2 : IsGradPolyFrom N I m (fun t => r (2 * t)) := by
        refine isGradPolyFrom_mono (Nat.le_of_lt hmk)
          ⟨fun j => (2 : ℚ) ^ j • c j, fun j => smul_mem_twoSidedIdeal _ (hc j), fun t => ?_⟩
        dsimp only
        rw [hrt (2 * t)]
        refine sum_congr rfl fun j _ => by rw [mul_pow, smul_smul, mul_comm (2 ^ j), ← smul_smul]
      have heq : v = fun t => β • ((2 : ℚ) ^ m • (t ^ m • a) + r (2 * t)) := by
        ext t; simp [v, f, mul_pow, mul_smul]
      rw [heq]
      exact isGradPolyFrom_smul β (isGradPolyFrom_add h1 h2)
    have hbr_uv : IsGradPolyFrom N I (k + 1) (fun t => ⁅u t, v t⁆) := by
      let u' : ℚ → A := fun t => α • r t
      let v' : ℚ → A := fun t => β • r (2 * t)
      have hu' : IsGradPolyFrom N I k u' := isGradPolyFrom_smul α ⟨c, hc, hrt⟩
      have hv' : IsGradPolyFrom N I k v' := by
        refine isGradPolyFrom_smul β
          ⟨fun j => (2 : ℚ) ^ j • c j, fun j => smul_mem_twoSidedIdeal _ (hc j), fun t => ?_⟩
        dsimp only
        rw [hrt (2 * t)]
        refine sum_congr rfl fun j _ => by rw [mul_pow, smul_smul, mul_comm (2 ^ j), ← smul_smul]
      have hlead_u : IsGradPolyFrom N I m (fun t => α • (t ^ m • a)) :=
        isGradPolyFrom_smul α (isGradPolyFrom_single hm_lt ha)
      have hlead_v : IsGradPolyFrom N I m (fun t => (β * (2 : ℚ) ^ m) • (t ^ m • a)) :=
        isGradPolyFrom_smul (β * (2 : ℚ) ^ m) (isGradPolyFrom_single hm_lt ha)
      have heq : (fun t => ⁅u t, v t⁆) = fun t =>
          ⁅α • (t ^ m • a), v' t⁆ + ⁅u' t, (β * (2 : ℚ) ^ m) • (t ^ m • a)⁆ + ⁅u' t, v' t⁆ := by
        ext t
        have hu_t : u t = α • (t ^ m • a) + u' t := by simp [u, f, u', smul_add]
        have hv_t : v t = (β * (2 : ℚ) ^ m) • (t ^ m • a) + v' t := by
          simp [v, f, v', smul_add, mul_pow, mul_smul]
        rw [hu_t, hv_t, add_lie, lie_add, lie_add]
        have h0 : ⁅α • (t ^ m • a), (β * (2 : ℚ) ^ m) • (t ^ m • a)⁆ = 0 := by
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        rw [h0, zero_add, add_assoc]
      rw [heq]
      refine isGradPolyFrom_add (isGradPolyFrom_add ?_ ?_) ?_
      · exact isGradPolyFrom_mono (by omega : k + 1 ≤ m + k)
          (isGradPolyFrom_lie hN hlead_u hv')
      · exact isGradPolyFrom_mono (by omega : k + 1 ≤ k + m)
          (isGradPolyFrom_lie hN hu' hlead_v)
      · exact isGradPolyFrom_mono (by omega : k + 1 ≤ k + k)
          (isGradPolyFrom_lie hN hu' hv')
    have hrem_poly := isGradPolyFrom_bch_sub_add hN hm (fun t => hSI (huS t))
      (fun t => hSI (hvS t)) hu_poly hv_poly hbr_uv
    have hnew_poly : IsGradPolyFrom N I (k + 1) (fun t => bch (u t) (v t) - t ^ m • a) := by
      have heq : (fun t => bch (u t) (v t) - t ^ m • a) =
          fun t => (u t + v t - t ^ m • a) + (bch (u t) (v t) - (u t + v t)) := by
        ext t; abel
      rw [heq]
      exact isGradPolyFrom_add hlin_poly hrem_poly
    exact ih (k + 1) (by omega) (by omega) (by omega)
      (fun t => bch (u t) (v t) - t ^ m • a) hnew_poly (fun t => by
        rw [add_sub_cancel]; exact huvS t)


end MalcevCorrespondence

end ExoticS4.NilpotentBCHMalcev
