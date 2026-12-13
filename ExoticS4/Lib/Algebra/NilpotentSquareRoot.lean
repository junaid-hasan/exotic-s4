module

public import ExoticS4.Lib.Algebra.NilpotentSquareRoot.SquareRoot
import Mathlib.Tactic.NoncommRing

/-!
# Perturbed roots and roots of unipotent elements

Given a unit, a commuting nilpotent perturbation and invertibility of the root
exponent, construct the unique root with the prescribed nilpotent reduction.
The square-root case supplies the ring calculation in F 3441–3449. Geometric
and categorical root comparisons remain separate inputs.

The quadratic splitting is already available in `ExoticS4.Lib.Algebra.SquareSplit`.
-/

open Finset Polynomial

@[expose] public noncomputable section

namespace ExoticS4.NilpotentSquareRoot

/-! ### Section 3: Perturbed square roots (Paper F, Lemma 5.4) and general `m`-th roots -/

section PerturbationAndRoots

variable {R S : Type*} [Ring R] [Ring S]

/-- Helper: a unit commutes with its inverse. -/
private theorem commute_self_unit_inv {a : R} (ha : IsUnit a) :
    Commute a (↑ha.unit⁻¹ : R) := by
  rw [Commute, SemiconjBy, ha.mul_val_inv, ha.val_inv_mul]

/-- Given a unit `a` and a commuting nilpotent perturbation `ε`, the normalized nilpotent
perturbation `a⁻² * ε` is nilpotent. -/
theorem isNilpotent_inv_sq_mul {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) : IsNilpotent ((↑ha.unit⁻¹ : R) ^ 2 * ε) := by
  have hinv_comm : Commute (↑ha.unit⁻¹ : R) ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  exact (hinv_comm.pow_left 2).isNilpotent_mul_left hε

/-- Explicit square root of `a ^ 2 + ε` close to `a`: `b = a * nilSqrt h2 (a⁻² * ε)`. -/
def nilSqrtPerturb (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) : R :=
  a * nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)

theorem nilSqrtPerturb_commute_left (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    Commute (nilSqrtPerturb h2 ha hε hcomm) a := by
  unfold nilSqrtPerturb
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right ((commute_self_unit_inv ha).pow_right 2) hcomm
  exact Commute.mul_left (Commute.refl a) (commute_nilSqrt_of_commute h2 _ hax).symm

theorem nilSqrtPerturb_commute_right (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    Commute (nilSqrtPerturb h2 ha hε hcomm) ε := by
  unfold nilSqrtPerturb
  have hinv_comm : Commute (↑ha.unit⁻¹ : R) ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  have hex : Commute ε ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right (hinv_comm.symm.pow_right 2) (Commute.refl ε)
  exact Commute.mul_left hcomm (commute_nilSqrt_of_commute h2 _ hex).symm

theorem nilSqrtPerturb_sq (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) :
    (nilSqrtPerturb h2 ha hε hcomm) ^ 2 = a ^ 2 + ε := by
  unfold nilSqrtPerturb
  have ha_inv : Commute a (↑ha.unit⁻¹ : R) := commute_self_unit_inv ha
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right (ha_inv.pow_right 2) hcomm
  have hcs : Commute a (nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)) :=
    commute_nilSqrt_of_commute h2 _ hax
  rw [hcs.mul_pow, nilSqrt_sq, mul_add, mul_one, ← mul_assoc, ← ha_inv.mul_pow,
    ha.mul_val_inv, one_pow, one_mul]

theorem nilSqrtPerturb_sub_isNilpotent (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    IsNilpotent (nilSqrtPerturb h2 ha hε hcomm - a) := by
  unfold nilSqrtPerturb
  set s := nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)
  have heq : a * s - a = a * (s - 1) := by rw [mul_sub, mul_one]
  rw [heq]
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right ((commute_self_unit_inv ha).pow_right 2) hcomm
  have hcs : Commute a (s - 1) :=
    Commute.sub_right (commute_nilSqrt_of_commute h2 _ hax) (Commute.one_right a)
  exact hcs.isNilpotent_mul_left (nilSqrt_sub_one_isNilpotent h2 _)

theorem nilSqrtPerturb_isUnit (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    IsUnit (nilSqrtPerturb h2 ha hε hcomm) :=
  ha.mul (nilSqrt_isUnit h2 _)

/-- Paper F, Lemma 5.4 (noncommutative version): given a unit `a` and a commuting nilpotent
perturbation `ε` in a ring where `2` is a unit, there exists a UNIQUE `b` commuting with `a` and
`ε` such that `b ^ 2 = a ^ 2 + ε` and `IsNilpotent (b - a)`. -/
theorem existsUnique_sqrt_perturbation (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    ∃! b : R, Commute b a ∧ Commute b ε ∧ b ^ 2 = a ^ 2 + ε ∧ IsNilpotent (b - a) := by
  refine ⟨nilSqrtPerturb h2 ha hε hcomm,
    ⟨nilSqrtPerturb_commute_left h2 ha hε hcomm,
     nilSqrtPerturb_commute_right h2 ha hε hcomm,
     nilSqrtPerturb_sq h2 ha hε hcomm,
     nilSqrtPerturb_sub_isNilpotent h2 ha hε hcomm⟩, ?_⟩
  rintro b ⟨hba, hbε, hbsq, hbnil⟩
  set aInv : R := ↑ha.unit⁻¹
  have hbaInv : Commute b aInv :=
    (show Commute (ha.unit : R) b by simpa [IsUnit.unit_spec] using hba.symm).units_inv_left.symm
  have haInv_a : aInv * a = 1 := ha.val_inv_mul
  have ha_aInv : a * aInv = 1 := ha.mul_val_inv
  have haInv_comm : Commute aInv a := (commute_self_unit_inv ha).symm
  have haInv_ε : Commute aInv ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  set y := aInv * b
  have hy_sq : y ^ 2 = 1 + aInv ^ 2 * ε := by
    rw [hbaInv.symm.mul_pow, hbsq, mul_add, ← haInv_comm.mul_pow, haInv_a, one_pow]
  have hy_comm : Commute y (aInv ^ 2 * ε) := by
    have h1 : Commute y aInv := Commute.mul_left (Commute.refl aInv) hbaInv
    have h2' : Commute y ε := Commute.mul_left haInv_ε hbε
    exact Commute.mul_right (h1.pow_right 2) h2'
  have hy_nil : IsNilpotent (y - 1) := by
    have heq : y - 1 = aInv * (b - a) := by rw [mul_sub, haInv_a]
    rw [heq]
    have hc : Commute aInv (b - a) := Commute.sub_right hbaInv.symm haInv_comm
    exact hc.isNilpotent_mul_left hbnil
  have hy_eq : aInv * b = nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm) :=
    eq_nilSqrt_of_sq_eq h2 (isNilpotent_inv_sq_mul ha hε hcomm) hy_sq hy_comm hy_nil
  calc
    b = a * (aInv * b) := by rw [← mul_assoc, ha_aInv, one_mul]
    _ = nilSqrtPerturb h2 ha hε hcomm := by rw [hy_eq]; rfl

/-- Paper F, Lemma 5.4 (commutative version): given a unit `a` and a nilpotent perturbation `ε`
in a commutative ring where `2` is a unit, there exists a UNIQUE `b` such that `b ^ 2 = a ^ 2 + ε`
and `IsNilpotent (b - a)`. -/
theorem existsUnique_sqrt_perturbation_comm {C : Type*} [CommRing C] (h2 : IsUnit (2 : C))
    {a ε : C} (ha : IsUnit a) (hε : IsNilpotent ε) :
    ∃! b : C, b ^ 2 = a ^ 2 + ε ∧ IsNilpotent (b - a) := by
  obtain ⟨b, ⟨_, _, hbsq, hbnil⟩, huniq⟩ :=
    existsUnique_sqrt_perturbation h2 ha hε (Commute.all a ε)
  exact ⟨b, ⟨hbsq, hbnil⟩, fun c ⟨hcsq, hcnil⟩ =>
    huniq c ⟨Commute.all c a, Commute.all c ε, hcsq, hcnil⟩⟩

/-! #### General `m`-th roots of `1 + x` via Newton / Hensel iteration -/

/-- The canonical inverse of a natural number `m` in a ring `R` given `IsUnit (m : R)`. -/
def invNat {m : ℕ} (hm : IsUnit (m : R)) : R :=
  ↑hm.unit⁻¹

@[simp]
theorem natCast_mul_invNat {m : ℕ} (hm : IsUnit (m : R)) : (m : R) * invNat hm = 1 := by
  simp [invNat]

@[simp]
theorem invNat_mul_natCast {m : ℕ} (hm : IsUnit (m : R)) : invNat hm * (m : R) = 1 := by
  simp [invNat]

theorem commute_invNat_left {m : ℕ} (hm : IsUnit (m : R)) (r : R) : Commute (invNat hm) r := by
  have h : Commute (hm.unit : R) r := by
    simpa [IsUnit.unit_spec] using (Nat.commute_cast r m).symm
  simpa [invNat] using h.units_inv_left

theorem commute_invNat_right {m : ℕ} (hm : IsUnit (m : R)) (r : R) : Commute r (invNat hm) :=
  (commute_invNat_left hm r).symm

theorem isUnit_nat_map (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) : IsUnit (m : S) := by
  have h := hm.map f
  rwa [map_natCast] at h

theorem map_invNat (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) (hm' : IsUnit (m : S)) :
    f (invNat hm) = invNat hm' := by
  have h : (m : S) * f (invNat hm) = 1 := by
    rw [← map_natCast f m, ← map_mul, natCast_mul_invNat, map_one]
  calc
    f (invNat hm) = (invNat hm' * (m : S)) * f (invNat hm) := by
      rw [invNat_mul_natCast, one_mul]
    _ = invNat hm' * ((m : S) * f (invNat hm)) := by rw [mul_assoc]
    _ = invNat hm' := by rw [h, mul_one]

/-- Helper binomial expansion: `(1 + t) ^ m = 1 + m * t + t ^ 2 * P`, where `P` commutes with
anything commuting with `t`. -/
private theorem one_add_pow_eq_linear_add_sq_mul (m : ℕ) (t : R) :
    ∃ P : R, (∀ z : R, Commute z t → Commute z P) ∧
      (1 + t) ^ m = 1 + (m : R) * t + t ^ 2 * P := by
  induction m with
  | zero =>
    refine ⟨0, fun _ _ => Commute.zero_right _, by simp⟩
  | succ m ih =>
    rcases ih with ⟨P, hPcomm, hP⟩
    refine ⟨(m : R) + P + t * P, ?_, ?_⟩
    · intro z hzt
      exact Commute.add_right (Commute.add_right (Nat.commute_cast z m) (hPcomm z hzt))
        (Commute.mul_right hzt (hPcomm z hzt))
    · have htP : Commute t P := hPcomm t (Commute.refl t)
      have hmt : Commute (m : R) (t ^ 2) := (Nat.commute_cast (t ^ 2) m).symm
      rw [pow_succ, hP]
      calc
        (1 + (m : R) * t + t ^ 2 * P) * (1 + t)
            = 1 + ((m : R) + 1) * t + ((m : R) * t ^ 2 + t ^ 2 * P + t ^ 2 * P * t) := by
              rw [sq]; noncomm_ring
        _ = 1 + ((m + 1 : ℕ) : R) * t + t ^ 2 * ((m : R) + P + t * P) := by
              push_cast
              have h2 : t ^ 2 * P * t = t ^ 2 * (t * P) := by
                rw [mul_assoc, htP.symm.eq]
              rw [hmt.eq, h2]
              noncomm_ring

/-- Newton / Hensel iteration for `y ^ m = 1 + x` starting at `y₀ = 1`:
`y_{n+1} = y_n * (1 + m⁻¹ * ((1 + x) * (Ring.inverse y_n) ^ m - 1))`. -/
def newtonRootIter {m : ℕ} (hm : IsUnit (m : R)) (x : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    let y := newtonRootIter hm x n
    y * (1 + invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1))

@[simp]
theorem newtonRootIter_zero {m : ℕ} (hm : IsUnit (m : R)) (x : R) :
    newtonRootIter hm x 0 = 1 := rfl

theorem newtonRootIter_succ {m : ℕ} (hm : IsUnit (m : R)) (x : R) (n : ℕ) :
    newtonRootIter hm x (n + 1) =
      newtonRootIter hm x n *
        (1 + invNat hm * ((1 + x) * (Ring.inverse (newtonRootIter hm x n)) ^ m - 1)) := rfl

/-- Quadratic convergence invariant for `newtonRootIter`:
at step `n`, `y_n` commutes with everything commuting with `x`, is unipotent, and
`y_n ^ m - (1 + x)` is divisible by `x ^ (2 ^ n)`. -/
theorem newtonRootIter_invariant {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    (n : ℕ) :
    (∀ z : R, Commute z x → Commute z (newtonRootIter hm x n)) ∧
      IsNilpotent (newtonRootIter hm x n - 1) ∧
      ∃ r : R, Commute x r ∧ newtonRootIter hm x n ^ m - (1 + x) = x ^ (2 ^ n) * r := by
  induction n with
  | zero =>
    refine ⟨fun z _ => Commute.one_right z, by simp, -1, (Commute.one_right x).neg_right, ?_⟩
    simp [pow_zero, pow_one]
  | succ n ih =>
    rcases ih with ⟨hcomm_n, hnil_n, r, hxr, herr_n⟩
    set y := newtonRootIter hm x n
    have hy_unit : IsUnit y := by simpa using hnil_n.isUnit_one_add
    have hyx : Commute y x := (hcomm_n x (Commute.refl x)).symm
    have hinv_all : ∀ z : R, Commute z x → Commute z (Ring.inverse y) :=
      fun z hzx => (commute_ringInverse_of_commute hy_unit (hcomm_n z hzx).symm).symm
    have hy_inv_mul : Ring.inverse y * y = 1 := Ring.inverse_mul_cancel y hy_unit
    have hy_mul_inv : y * Ring.inverse y = 1 := Ring.mul_inverse_cancel y hy_unit
    have hcomm_y_inv : Commute y (Ring.inverse y) := by
      rw [Commute, SemiconjBy, hy_mul_inv, hy_inv_mul]
    have hpow_mul_inv : y ^ m * (Ring.inverse y) ^ m = 1 := by
      rw [← hcomm_y_inv.mul_pow, hy_mul_inv, one_pow]
    set t := invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)
    have ht_all : ∀ z : R, Commute z x → Commute z t := by
      intro z hzx
      refine Commute.mul_right (commute_invNat_right hm z) ?_
      refine Commute.sub_right ?_ (Commute.one_right z)
      exact Commute.mul_right (Commute.add_right (Commute.one_right z) hzx)
        ((hinv_all z hzx).pow_right m)
    have hcomm_succ : ∀ z : R, Commute z x → Commute z (newtonRootIter hm x (n + 1)) := by
      intro z hzx
      rw [newtonRootIter_succ]
      exact Commute.mul_right (hcomm_n z hzx)
        (Commute.add_right (Commute.one_right z) (ht_all z hzx))
    have ht_eq : t = -invNat hm * (y ^ m - (1 + x)) * (Ring.inverse y) ^ m := by
      have hsub :
          (1 + x) * (Ring.inverse y) ^ m - 1 = -(y ^ m - (1 + x)) * (Ring.inverse y) ^ m := by
        rw [neg_sub, sub_mul, hpow_mul_inv]
      rw [show t = invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1) from rfl, hsub]
      noncomm_ring
    have ht_fac : ∃ q : R, Commute x q ∧ t = x ^ (2 ^ n) * q := by
      refine ⟨-invNat hm * r * (Ring.inverse y) ^ m, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right (commute_invNat_right hm x).neg_right hxr)
          ((hinv_all x (Commute.refl x)).pow_right m)
      · rw [ht_eq, herr_n]
        have hc1 : Commute (-invNat hm) (x ^ (2 ^ n)) :=
          (commute_invNat_left hm (x ^ (2 ^ n))).neg_left
        calc
          -invNat hm * (x ^ (2 ^ n) * r) * (Ring.inverse y) ^ m
              = (-invNat hm * x ^ (2 ^ n)) * r * (Ring.inverse y) ^ m := by simp only [mul_assoc]
          _ = (x ^ (2 ^ n) * -invNat hm) * r * (Ring.inverse y) ^ m := by rw [hc1.eq]
          _ = x ^ (2 ^ n) * (-invNat hm * r * (Ring.inverse y) ^ m) := by simp only [mul_assoc]
    rcases ht_fac with ⟨q, hxq, htq⟩
    have ht_nil : IsNilpotent t := by
      rw [htq]
      exact (hxq.pow_left _).isNilpotent_mul_right (isNilpotent_pow_pos hx (by positivity))
    have hyt : Commute y t := ht_all y hyx
    have hnil_succ : IsNilpotent (newtonRootIter hm x (n + 1) - 1) := by
      have heq : newtonRootIter hm x (n + 1) - 1 = (y - 1) + y * t := by
        rw [newtonRootIter_succ]; change y * (1 + t) - 1 = (y - 1) + y * t; noncomm_ring
      rw [heq]
      have hyt_nil : IsNilpotent (y * t) := hyt.isNilpotent_mul_left ht_nil
      have hc : Commute (y - 1) (y * t) :=
        Commute.sub_left (Commute.mul_right (Commute.refl y) hyt) (Commute.one_left _)
      exact hc.isNilpotent_add hnil_n hyt_nil
    rcases one_add_pow_eq_linear_add_sq_mul m t with ⟨P, hPcomm, hP⟩
    have h1mt : 1 + (m : R) * t = (1 + x) * (Ring.inverse y) ^ m := by
      have hmt : (m : R) * t = (1 + x) * (Ring.inverse y) ^ m - 1 := by
        calc
          (m : R) * t = (m : R) * (invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)) := rfl
          _ = ((m : R) * invNat hm) * ((1 + x) * (Ring.inverse y) ^ m - 1) := by rw [mul_assoc]
          _ = (1 + x) * (Ring.inverse y) ^ m - 1 := by rw [natCast_mul_invNat, one_mul]
      rw [hmt, add_sub_cancel]
    have hy_pow_succ : newtonRootIter hm x (n + 1) ^ m - (1 + x) = y ^ m * (t ^ 2 * P) := by
      rw [newtonRootIter_succ, (Commute.add_right (Commute.one_right y) hyt).mul_pow, hP, h1mt,
        mul_add]
      have hcomm_ym : Commute (y ^ m) (1 + x) :=
        Commute.add_right (Commute.one_right _) (hyx.pow_left m)
      have hmain : y ^ m * ((1 + x) * (Ring.inverse y) ^ m) = 1 + x := by
        rw [← mul_assoc, hcomm_ym.eq, mul_assoc, hpow_mul_inv, mul_one]
      rw [hmain, add_sub_cancel_left]
    have htsq : t ^ 2 = x ^ (2 ^ (n + 1)) * q ^ 2 := by
      rw [htq, (hxq.pow_left _).mul_pow, ← pow_mul, ← pow_succ]
    have hxP : Commute x P := hPcomm x (ht_all x (Commute.refl x))
    have herr_succ : ∃ r' : R, Commute x r' ∧
        newtonRootIter hm x (n + 1) ^ m - (1 + x) = x ^ (2 ^ (n + 1)) * r' := by
      refine ⟨y ^ m * q ^ 2 * P, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right ((hyx.symm).pow_right m) (hxq.pow_right 2)) hxP
      · rw [hy_pow_succ, htsq]
        have hcym : Commute (y ^ m) (x ^ (2 ^ (n + 1))) := (hyx.pow_left m).pow_right _
        calc
          y ^ m * (x ^ (2 ^ (n + 1)) * q ^ 2 * P)
              = (y ^ m * x ^ (2 ^ (n + 1))) * q ^ 2 * P := by simp only [mul_assoc]
          _ = (x ^ (2 ^ (n + 1)) * y ^ m) * q ^ 2 * P := by rw [hcym.eq]
          _ = x ^ (2 ^ (n + 1)) * (y ^ m * q ^ 2 * P) := by simp only [mul_assoc]
    exact ⟨hcomm_succ, hnil_succ, herr_succ⟩

/-- Once `newtonRootIter hm x n ^ m = 1 + x`, the Newton iteration stabilizes permanently. -/
theorem newtonRootIter_succ_of_pow_eq {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    {n : ℕ} (hpow : newtonRootIter hm x n ^ m = 1 + x) :
    newtonRootIter hm x (n + 1) = newtonRootIter hm x n := by
  set y := newtonRootIter hm x n
  have hnil : IsNilpotent (y - 1) := (newtonRootIter_invariant hm hx n).2.1
  have hy_unit : IsUnit y := by simpa using hnil.isUnit_one_add
  have hcomm_y_inv : Commute y (Ring.inverse y) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel y hy_unit, Ring.inverse_mul_cancel y hy_unit]
  have hpow_mul_inv : y ^ m * (Ring.inverse y) ^ m = 1 := by
    rw [← hcomm_y_inv.mul_pow, Ring.mul_inverse_cancel y hy_unit, one_pow]
  rw [newtonRootIter_succ]
  change y * (1 + invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)) = y
  rw [← hpow, hpow_mul_inv, sub_self, mul_zero, add_zero, mul_one]

/-- The canonical `m`-th root of `1 + x` for a nilpotent element `x` in any ring `R` where `m` is
a unit, constructed via quadratically convergent Newton iteration. -/
def nilRoot {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) : R :=
  newtonRootIter hm x (Classical.choose hx)

/-- `nilRoot hm hx` equals `newtonRootIter hm x n` whenever `x ^ N = 0` and `N ≤ 2 ^ n`. -/
theorem nilRoot_eq_newtonRootIter {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    {N n : ℕ} (hxN : x ^ N = 0) (hN : N ≤ 2 ^ n) :
    nilRoot hm hx = newtonRootIter hm x n := by
  have hpow_of : ∀ k, N ≤ 2 ^ k → newtonRootIter hm x k ^ m = 1 + x := by
    intro k hk
    rcases (newtonRootIter_invariant hm hx k).2.2 with ⟨r, _, hdiff⟩
    rw [pow_eq_zero_of_le hk hxN, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hstab : ∀ a b, N ≤ 2 ^ a → a ≤ b →
      newtonRootIter hm x b = newtonRootIter hm x a := by
    intro a b ha hab
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hb : N ≤ 2 ^ b := le_trans ha (Nat.pow_le_pow_right (by omega) hab')
        rw [newtonRootIter_succ_of_pow_eq hm hx (hpow_of b hb), ih hab']
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  have hpowM : newtonRootIter hm x M ^ m = 1 + x := by
    rcases (newtonRootIter_invariant hm hx M).2.2 with ⟨r, _, hdiff⟩
    have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
    rw [pow_eq_zero_of_le hMle hxM, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hstabM : ∀ b, M ≤ b → newtonRootIter hm x b = newtonRootIter hm x M := by
    intro b hMb
    induction b with
    | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMb
      rw [hM0]
    | succ b ih =>
      rcases eq_or_lt_of_le hMb with hEq | hlt
      · rw [hEq]
      · have hMb' : M ≤ b := Nat.lt_succ_iff.mp hlt
        have hpow_b : newtonRootIter hm x b ^ m = 1 + x := by rw [ih hMb', hpowM]
        rw [newtonRootIter_succ_of_pow_eq hm hx hpow_b, ih hMb']
  unfold nilRoot
  have h1 := hstabM (max M n) (le_max_left M n)
  have h2 := hstab n (max M n) hN (le_max_right M n)
  exact h1.symm.trans h2

/-- `(nilRoot hm hx) ^ m = 1 + x`. -/
theorem nilRoot_pow {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    (nilRoot hm hx) ^ m = 1 + x := by
  unfold nilRoot
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  rcases (newtonRootIter_invariant hm hx M).2.2 with ⟨r, _, hdiff⟩
  have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
  rw [pow_eq_zero_of_le hMle hxM, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

theorem nilRoot_sub_one_isNilpotent {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilRoot hm hx - 1) :=
  (newtonRootIter_invariant hm hx (Classical.choose hx)).2.1

theorem nilRoot_isUnit {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilRoot hm hx) := by
  simpa using (nilRoot_sub_one_isNilpotent hm hx).isUnit_one_add

theorem commute_nilRoot_of_commute {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilRoot hm hx) :=
  (newtonRootIter_invariant hm hx (Classical.choose hx)).1 y hxy

theorem nilRoot_commute_of_commute {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute x y) : Commute (nilRoot hm hx) y :=
  (commute_nilRoot_of_commute hm hx hxy.symm).symm

/-- Helper: if `y - 1` is nilpotent, then `y ^ k - 1` is nilpotent for every `k : ℕ`. -/
private theorem isNilpotent_pow_sub_one {y : R} (hy : IsNilpotent (y - 1)) (k : ℕ) :
    IsNilpotent (y ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : y ^ (k + 1) - 1 = (y ^ k - 1) + (y - 1) + (y ^ k - 1) * (y - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [heq]
    have hc : Commute (y ^ k - 1) (y - 1) :=
      Commute.sub_right
        (Commute.sub_left ((Commute.refl y).pow_left k) (Commute.one_left y))
        (Commute.one_right _)
    exact isNilpotent_add_add_mul hc ih hy

/-- Uniqueness of the unipotent `m`-th root of `1 + x`: if `y ^ m = 1 + x`, `Commute y x`,
and `IsNilpotent (y - 1)`, then `y = nilRoot hm hx`. -/
theorem eq_nilRoot_of_pow_eq {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ m = 1 + x) (hcomm : Commute y x) (hynil : IsNilpotent (y - 1)) :
    y = nilRoot hm hx := by
  set z := nilRoot hm hx
  have hyz : Commute y z := commute_nilRoot_of_commute hm hx hcomm
  have hprod : (y - z) * (∑ k ∈ Finset.range m, y ^ k * z ^ (m - 1 - k)) = 0 := by
    rw [hyz.mul_geom_sum₂ m, hy, nilRoot_pow, sub_self]
  set S := ∑ k ∈ Finset.range m, y ^ k * z ^ (m - 1 - k)
  have hS_sub : S - (m : R) = ∑ k ∈ Finset.range m, (y ^ k * z ^ (m - 1 - k) - 1) := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hterm_nil : ∀ k : ℕ, IsNilpotent (y ^ k * z ^ (m - 1 - k) - 1) := by
    intro k
    have heq : y ^ k * z ^ (m - 1 - k) - 1 =
        (y ^ k - 1) + (z ^ (m - 1 - k) - 1) + (y ^ k - 1) * (z ^ (m - 1 - k) - 1) := by
      noncomm_ring
    rw [heq]
    have hc : Commute (y ^ k - 1) (z ^ (m - 1 - k) - 1) :=
      Commute.sub_right
        (Commute.sub_left ((hyz.pow_left k).pow_right _) (Commute.one_left _))
        (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (isNilpotent_pow_sub_one hynil k)
      (isNilpotent_pow_sub_one (nilRoot_sub_one_isNilpotent hm hx) (m - 1 - k))
  have hterm_comm : ∀ i j : ℕ,
      Commute (y ^ i * z ^ (m - 1 - i) - 1) (y ^ j * z ^ (m - 1 - j) - 1) := by
    intro i j
    refine Commute.sub_right (Commute.sub_left ?_ (Commute.one_left _)) (Commute.one_right _)
    refine Commute.mul_left ?_ ?_
    · exact Commute.mul_right ((Commute.refl y).pow_left i |>.pow_right j)
        ((hyz.pow_left i).pow_right _)
    · exact Commute.mul_right ((hyz.symm.pow_left _).pow_right j)
        ((Commute.refl z).pow_left _ |>.pow_right _)
  have hS_nil : IsNilpotent (S - (m : R)) := by
    rw [hS_sub]
    have hsum_nil : ∀ s : Finset ℕ, IsNilpotent (∑ k ∈ s, (y ^ k * z ^ (m - 1 - k) - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hc : Commute (y ^ a * z ^ (m - 1 - a) - 1)
            (∑ k ∈ s, (y ^ k * z ^ (m - 1 - k) - 1)) :=
          Commute.sum_right _ _ _ fun k _ => hterm_comm a k
        exact hc.isNilpotent_add (hterm_nil a) ih
    exact hsum_nil (Finset.range m)
  have hS_unit : IsUnit S := by
    have heq : S = (m : R) + (S - (m : R)) := by abel
    rw [heq]
    exact hS_nil.isUnit_add_left_of_commute hm (Nat.commute_cast (S - (m : R)) m)
  exact sub_eq_zero.mp (hS_unit.mul_left_eq_zero.mp hprod)

/-- For `m = 2`, `nilRoot` coincides with the Catalan-binomial `nilSqrt`. -/
theorem nilRoot_two_eq_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilRoot h2 hx = nilSqrt h2 hx := by
  symm
  exact eq_nilRoot_of_pow_eq h2 hx (nilSqrt_sq h2 hx) (nilSqrt_commute_self h2 hx)
    (nilSqrt_sub_one_isNilpotent h2 hx)

/-- Multiplicativity of `nilRoot` for commuting nilpotent elements. -/
theorem nilRoot_mul_nilRoot {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hxy : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilRoot hm hx * nilRoot hm hy = nilRoot hm (isNilpotent_add_add_mul hxy hx hy) := by
  set sx := nilRoot hm hx
  set sy := nilRoot hm hy
  have hsxy : Commute sx sy :=
    commute_nilRoot_of_commute hm hy (nilRoot_commute_of_commute hm hx hxy)
  have hpow : (sx * sy) ^ m = 1 + (x + y + x * y) := by
    rw [hsxy.mul_pow, nilRoot_pow, nilRoot_pow]
    noncomm_ring
  have hcomm : Commute (sx * sy) (x + y + x * y) := by
    have h1 : Commute (sx * sy) x :=
      Commute.mul_left (nilRoot_commute_of_commute hm hx (Commute.refl x))
        (nilRoot_commute_of_commute hm hy hxy.symm)
    have h2 : Commute (sx * sy) y :=
      Commute.mul_left (nilRoot_commute_of_commute hm hx hxy)
        (nilRoot_commute_of_commute hm hy (Commute.refl y))
    exact Commute.add_right (Commute.add_right h1 h2) (Commute.mul_right h1 h2)
  have hnil : IsNilpotent (sx * sy - 1) := by
    have heq : sx * sy - 1 = (sx - 1) + (sy - 1) + (sx - 1) * (sy - 1) := by noncomm_ring
    rw [heq]
    have hc : Commute (sx - 1) (sy - 1) :=
      Commute.sub_right (Commute.sub_left hsxy (Commute.one_left sy)) (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (nilRoot_sub_one_isNilpotent hm hx)
      (nilRoot_sub_one_isNilpotent hm hy)
  exact eq_nilRoot_of_pow_eq hm (isNilpotent_add_add_mul hxy hx hy) hpow hcomm hnil

/-- Functoriality of `nilRoot` under ring homomorphisms. -/
theorem map_nilRoot (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) (hm' : IsUnit (m : S))
    {x : R} (hx : IsNilpotent x) :
    f (nilRoot hm hx) = nilRoot hm' (hx.map f) := by
  refine eq_nilRoot_of_pow_eq hm' (hx.map f) ?_ ?_ ?_
  · rw [← map_pow, nilRoot_pow, map_add, map_one]
  · exact (nilRoot_commute_of_commute hm hx (Commute.refl x)).map f
  · have h := (nilRoot_sub_one_isNilpotent hm hx).map f
    simpa [map_sub, map_one] using h

/-- General `m`-th root perturbation theorem: given a unit `a` and a commuting nilpotent
perturbation `ε` in a ring where `m` is a unit, there exists a UNIQUE `b` commuting with `a` and
`ε` such that `b ^ m = a ^ m + ε` and `IsNilpotent (b - a)`. -/
theorem existsUnique_root_perturbation {m : ℕ} (hm : IsUnit (m : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    ∃! b : R, Commute b a ∧ Commute b ε ∧ b ^ m = a ^ m + ε ∧ IsNilpotent (b - a) := by
  set aInv : R := ↑ha.unit⁻¹
  have haInv_a : aInv * a = 1 := ha.val_inv_mul
  have ha_aInv : a * aInv = 1 := ha.mul_val_inv
  have ha_aInv_comm : Commute a aInv := commute_self_unit_inv ha
  have haInv_ε : Commute aInv ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  have hx : IsNilpotent (aInv ^ m * ε) := (haInv_ε.pow_left m).isNilpotent_mul_left hε
  set s := nilRoot hm hx
  have hax : Commute a (aInv ^ m * ε) := Commute.mul_right (ha_aInv_comm.pow_right m) hcomm
  have hex : Commute ε (aInv ^ m * ε) :=
    Commute.mul_right (haInv_ε.symm.pow_right m) (Commute.refl ε)
  have has : Commute a s := commute_nilRoot_of_commute hm hx hax
  have hes : Commute ε s := commute_nilRoot_of_commute hm hx hex
  refine ⟨a * s, ⟨Commute.mul_left (Commute.refl a) has.symm,
    Commute.mul_left hcomm hes.symm, ?_, ?_⟩, ?_⟩
  · rw [has.mul_pow, nilRoot_pow, mul_add, mul_one, ← mul_assoc, ← ha_aInv_comm.mul_pow,
      ha_aInv, one_pow, one_mul]
  · have heq : a * s - a = a * (s - 1) := by rw [mul_sub, mul_one]
    rw [heq]
    exact (Commute.sub_right has (Commute.one_right a)).isNilpotent_mul_left
      (nilRoot_sub_one_isNilpotent hm hx)
  · rintro b ⟨hba, hbε, hbpow, hbnil⟩
    have hbaInv : Commute b aInv :=
      (show Commute (ha.unit : R) b by simpa [IsUnit.unit_spec] using hba.symm).units_inv_left.symm
    set y := aInv * b
    have hy_pow : y ^ m = 1 + aInv ^ m * ε := by
      rw [hbaInv.symm.mul_pow, hbpow, mul_add, ← ha_aInv_comm.symm.mul_pow, haInv_a, one_pow]
    have hy_comm : Commute y (aInv ^ m * ε) := by
      have h1 : Commute y aInv := Commute.mul_left (Commute.refl aInv) hbaInv
      have h2' : Commute y ε := Commute.mul_left haInv_ε hbε
      exact Commute.mul_right (h1.pow_right m) h2'
    have hy_nil : IsNilpotent (y - 1) := by
      have heq : y - 1 = aInv * (b - a) := by rw [mul_sub, haInv_a]
      rw [heq]
      exact (Commute.sub_right hbaInv.symm ha_aInv_comm.symm).isNilpotent_mul_left hbnil
    have hy_eq : aInv * b = s := eq_nilRoot_of_pow_eq hm hx hy_pow hy_comm hy_nil
    calc
      b = a * (aInv * b) := by rw [← mul_assoc, ha_aInv, one_mul]
      _ = a * s := by rw [hy_eq]

end PerturbationAndRoots

end ExoticS4.NilpotentSquareRoot
