/-
Doubled Casimir operator, nilpotence of `E` and `F`, and Casimir Fitting splitting for
finite-dimensional `sl₂`-modules over any characteristic-zero field.
-/
module

public import ExoticS4.Lib.Algebra.Sl2Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Doubled Casimir Operator and Fitting Splitting for `sl₂`

Continuing `ExoticS4.Lib.Algebra.Sl2Module` (Paper X §8.3, l.5097; §8.6, l.5622):

* `casimirOp = 2 • (E * F) + 2 • (F * E) + H * H`, commuting with `E, F, H` and natural under
  `Sl2Hom`.
* Elementary characteristic-zero proof (without algebraic closure) that `E` and `F` are nilpotent
  on any finite-dimensional `Sl2Module`, and that nilpotence of `casimirOp` forces the module to
  be trivial (`casimir_nilpotent_implies_trivial`).
* `casimirFittingSplit`: for any finite-dimensional `Sl2Module K V`, `V` decomposes as the direct
  sum of `Sl2Submodule`s `M.invariants ⊕ M.casimirRange`, with `ker casimirOp = invariants` and
  `casimirOp` bijective on `M.casimirRange`.
-/

@[expose] public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExoticS4.Sl2WhiteheadLevi

namespace Sl2Module

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-! ### Section 3: Doubled Casimir operator, nilpotence, and Fitting splitting -/

/-- The doubled Casimir endomorphism `C = 2 EF + 2 FE + H²`. -/
def casimirOp (M : Sl2Module K V) : Module.End K V :=
  (2 : K) • (M.E * M.F) + (2 : K) • (M.F * M.E) + M.H * M.H

lemma casimirOp_eq_FE (M : Sl2Module K V) :
    M.casimirOp = (4 : K) • (M.F * M.E) + M.H * M.H + (2 : K) • M.H := by
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [casimirOp, M.EF_eq, smul_add, h4, add_smul]
  abel

lemma casimirOp_eq_EF (M : Sl2Module K V) :
    M.casimirOp = (4 : K) • (M.E * M.F) + M.H * M.H - (2 : K) • M.H := by
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [casimirOp, M.FE_eq, smul_sub, h4, add_smul]
  abel

lemma casimirOp_apply (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (2 : K) • M.E (M.F v) + (2 : K) • M.F (M.E v) + M.H (M.H v) := by
  simp [casimirOp, mul_apply_eq_comp]

lemma casimirOp_apply_FE (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (4 : K) • M.F (M.E v) + M.H (M.H v) + (2 : K) • M.H v := by
  rw [M.casimirOp_eq_FE]
  simp [mul_apply_eq_comp]

lemma casimirOp_apply_EF (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (4 : K) • M.E (M.F v) + M.H (M.H v) - (2 : K) • M.H v := by
  rw [M.casimirOp_eq_EF]
  simp [mul_apply_eq_comp]

/-- `casimirOp` commutes with `H`. -/
lemma casimirOp_comm_H (M : Sl2Module K V) : M.casimirOp * M.H = M.H * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply, map_add, map_smul]
  rw [M.HE_apply, M.HF_apply, M.HF_apply, M.HE_apply]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  abel

/-- `casimirOp` commutes with `E`. -/
lemma casimirOp_comm_E (M : Sl2Module K V) : M.casimirOp * M.E = M.E * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply_FE, map_add, map_smul]
  rw [M.FE_apply (M.E v), M.HE_apply v, map_add, map_smul, M.HE_apply (M.H v), M.HE_apply v]
  simp only [smul_add, smul_sub, smul_smul]
  have h42 : (4 : K) * 2 = 2 * 2 + 2 * 2 := by norm_num
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [h42, h4]
  simp only [add_smul]
  abel

/-- `casimirOp` commutes with `F`. -/
lemma casimirOp_comm_F (M : Sl2Module K V) : M.casimirOp * M.F = M.F * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply_EF, map_add, map_sub, map_smul]
  rw [M.EF_apply (M.F v), M.HF_apply v, map_sub, map_smul, M.HF_apply (M.H v), M.HF_apply v]
  simp only [smul_add, smul_sub, smul_smul]
  have h42 : (4 : K) * 2 = 2 * 2 + 2 * 2 := by norm_num
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [h42, h4]
  simp only [add_smul]
  abel

/-- `casimirOp` commutes with `M.act x` for every `x : Sl2 K`. -/
lemma casimirOp_comm_act (M : Sl2Module K V) (x : Sl2 K) :
    M.casimirOp * M.act x = M.act x * M.casimirOp := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, act_E, act_F, act_H, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc]
  rw [M.casimirOp_comm_E, M.casimirOp_comm_F, M.casimirOp_comm_H]

/-- `casimirOp` as an `Sl2Hom M M`. -/
def casimirHom (M : Sl2Module K V) : Sl2Hom M M where
  toLinearMap := M.casimirOp
  map_E v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_E
    simpa [mul_apply_eq_comp] using h
  map_F v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_F
    simpa [mul_apply_eq_comp] using h
  map_H v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_H
    simpa [mul_apply_eq_comp] using h

/-- Naturality of `casimirOp` under `Sl2Hom`. -/
lemma casimirOp_natural {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) (v : V) :
    f (M.casimirOp v) = N.casimirOp (f v) := by
  rw [M.casimirOp_apply, N.casimirOp_apply]
  rw [f.toLinearMap.map_add, f.toLinearMap.map_add,
    f.toLinearMap.map_smul, f.toLinearMap.map_smul]
  rw [f.map_E, f.map_F, f.map_F, f.map_E, f.map_H, f.map_H]

/-- Powers of `casimirOp` commute with `M.E`, `M.F`, `M.H`. -/
lemma casimirOp_pow_comm_E (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.E = M.E * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_E n

lemma casimirOp_pow_comm_F (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.F = M.F * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_F n

lemma casimirOp_pow_comm_H (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.H = M.H * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_H n

/-- `M.casimirOp ^ n` as an `Sl2Hom M M`. -/
def casimirPowHom (M : Sl2Module K V) (n : ℕ) : Sl2Hom M M where
  toLinearMap := M.casimirOp ^ n
  map_E v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_E n)
    simpa [mul_apply_eq_comp] using h
  map_F v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_F n)
    simpa [mul_apply_eq_comp] using h
  map_H v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_H n)
    simpa [mul_apply_eq_comp] using h

/-- The image of `casimirOp` as an `Sl2Submodule`. -/
def casimirRange (M : Sl2Module K V) : Sl2Submodule M :=
  Sl2Submodule.range M.casimirHom

/-- Commutation relation `H * E^n - E^n * H = (2n) • E^n`. -/
lemma comm_H_E_pow (M : Sl2Module K V) :
    ∀ n : ℕ, M.H * M.E ^ n - M.E ^ n * M.H = ((2 * n : ℕ) : K) • M.E ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := M.comm_H_E_pow n
    have hstep : M.H * M.E ^ (n + 1) - M.E ^ (n + 1) * M.H =
        (M.H * M.E ^ n - M.E ^ n * M.H) * M.E + M.E ^ n * (M.H * M.E - M.E * M.H) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hstep, ih, M.comm_H_E, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- Commutation relation `H * F^n - F^n * H = -(2n) • F^n`. -/
lemma comm_H_F_pow (M : Sl2Module K V) (n : ℕ) :
    M.H * M.F ^ n - M.F ^ n * M.H = -(((2 * n : ℕ) : K) • M.F ^ n) := by
  have h := M.symm.comm_H_E_pow n
  change (-M.H) * M.F ^ n - M.F ^ n * (-M.H) = ((2 * n : ℕ) : K) • M.F ^ n at h
  have h' : -(M.H * M.F ^ n - M.F ^ n * M.H) = ((2 * n : ℕ) : K) • M.F ^ n := by
    convert h using 1
    simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
  exact neg_eq_iff_eq_neg.mp h'

/-- Fundamental lowering commutation identity:
`E * F^(n+1) - F^(n+1) * E = (n + 1) • (F^n * (H - n • 1))`. -/
lemma comm_E_F_pow_succ (M : Sl2Module K V) :
    ∀ n : ℕ, M.E * M.F ^ (n + 1) - M.F ^ (n + 1) * M.E =
      ((n + 1 : ℕ) : K) • (M.F ^ n * (M.H - (n : K) • 1))
  | 0 => by simp [M.comm_E_F]
  | n + 1 => by
    have ih := M.comm_E_F_pow_succ n
    have hstep : M.E * M.F ^ (n + 2) - M.F ^ (n + 2) * M.E =
        (M.E * M.F ^ (n + 1) - M.F ^ (n + 1) * M.E) * M.F +
          M.F ^ (n + 1) * (M.E * M.F - M.F * M.E) := by
      rw [pow_succ M.F (n + 1)]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hstep, ih, M.comm_E_F]
    have hHF : (M.H - (n : K) • 1) * M.F = M.F * (M.H - ((n + 2 : ℕ) : K) • 1) := by
      rw [sub_mul, M.HF_eq, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      rw [sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [smul_mul_assoc, mul_assoc, hHF, ← mul_assoc, ← pow_succ]
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul]
    have hc1 : ((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) + (M.F ^ (n + 1)) (M.H v) =
        ((n + 2 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) := by
      have h : ((n + 2 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
      rw [h, add_smul, one_smul]
    have hc2 : ((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K) =
        ((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K) := mul_comm _ _
    rw [hc2]
    calc
      ((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v +
          (M.F ^ (n + 1)) (M.H v)
        = (((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) + (M.F ^ (n + 1)) (M.H v)) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v := by abel
      _ = ((n + 2 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v := by rw [hc1]

/-- Consequence of `comm_E_F_pow_succ` on vectors in `ker E`. -/
lemma E_F_pow_succ_apply_of_kerE (M : Sl2Module K V) {v : V} (hv : M.E v = 0) (n : ℕ) :
    M.E ((M.F ^ (n + 1)) v) = ((n + 1 : ℕ) : K) • (M.F ^ n) (M.H v - (n : K) • v) := by
  have h := congr_arg (fun f : Module.End K V => f v) (M.comm_E_F_pow_succ n)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, hv, map_zero, sub_zero] at h
  exact h

end Sl2Module

/-! ### Finite-dimensional char-0 structure theory (`casimirFittingSplit`) -/

namespace Sl2Module

section CharZeroFinDim

variable {K V : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]

/-- On any finite-dimensional `Sl2Module` over a characteristic-zero field, `M.E` is nilpotent. -/
lemma isNilpotent_E [FiniteDimensional K V] (M : Sl2Module K V) : IsNilpotent M.E := by
  by_contra hnot
  have hne : ∀ n : ℕ, M.E ^ n ≠ 0 := fun n hn => hnot ⟨n, hn⟩
  let adH : Module.End K (Module.End K V) :=
    { toFun := fun X => M.H * X - X * M.H
      map_add' := fun X Y => by simp [mul_add, add_mul]; abel
      map_smul' := fun c X => by simp [smul_sub] }
  let d := Module.finrank K (Module.End K V)
  let μ : Fin (d + 1) → K := fun n => ((2 * (n : ℕ) : ℕ) : K)
  have hμ : Function.Injective μ := by
    intro i j hij
    have hnat : 2 * (i : ℕ) = 2 * (j : ℕ) := Nat.cast_injective hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by norm_num) hnat)
  let v : Fin (d + 1) → Module.End K V := fun n => M.E ^ (n : ℕ)
  have heig : ∀ i : Fin (d + 1), adH.HasEigenvector (μ i) (v i) := by
    intro i
    refine ⟨?_, hne i⟩
    rw [Module.End.mem_eigenspace_iff]
    exact M.comm_H_E_pow i
  have hli : LinearIndependent K v := adH.eigenvectors_linearIndependent' μ hμ v heig
  have hle : Fintype.card (Fin (d + 1)) ≤ d := hli.fintype_card_le_finrank
  simp at hle

/-- On any finite-dimensional `Sl2Module` over a characteristic-zero field, `M.F` is nilpotent. -/
lemma isNilpotent_F [FiniteDimensional K V] (M : Sl2Module K V) : IsNilpotent M.F :=
  M.symm.isNilpotent_E

/-- A nonzero vector in `ker E` cannot be an `H`-eigenvector with eigenvalue `-2`. -/
lemma eq_zero_of_kerE_of_H_eq_neg_two [FiniteDimensional K V] (M : Sl2Module K V)
    {v : V} (hE : M.E v = 0) (hH : M.H v = -((2 : K) • v)) : v = 0 := by
  by_contra hv
  obtain ⟨N, hN⟩ := M.isNilpotent_F
  have hex : ∃ k : ℕ, (M.F ^ k) v = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (M.F ^ k) v = 0 := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero] at hk
    exact hv hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hFm_ne : (M.F ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hFm1 : (M.F ^ (m + 1)) v = 0 := by rwa [← Nat.succ_eq_add_one, ← hm]
  have hcalc := M.E_F_pow_succ_apply_of_kerE hE m
  rw [hFm1, map_zero, hH] at hcalc
  have hsub : -((2 : K) • v) - (m : K) • v = (-((m + 2 : ℕ) : K)) • v := by
    rw [sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [hsub, map_smul, smul_smul] at hcalc
  have hcoeff : ((m + 1 : ℕ) : K) * -((m + 2 : ℕ) : K) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact hFm_ne ((smul_eq_zero.mp hcalc.symm).resolve_left hcoeff)

/-- A vector in `ker E ∩ ker H` is automatically killed by `F`, hence is `sl₂`-invariant. -/
lemma F_eq_zero_of_kerE_kerH [FiniteDimensional K V] (M : Sl2Module K V)
    {v : V} (hE : M.E v = 0) (hH : M.H v = 0) : M.F v = 0 := by
  by_contra hFv
  obtain ⟨N, hN⟩ := M.isNilpotent_F
  have hex : ∃ k : ℕ, (M.F ^ k) v = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (M.F ^ k) v = 0 := Nat.find_spec hex
  have hkge2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k
    · simp only [pow_zero, one_apply_eq_self] at hk
      rw [hk, map_zero] at hFv; exact hFv rfl
    · simp only [pow_one] at hk
      exact hFv hk
  let m := k - 1
  have hm_pos : 0 < m := by omega
  have hm_succ : m + 1 = k := by omega
  have hFm_ne : (M.F ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hFm1 : (M.F ^ (m + 1)) v = 0 := by rwa [hm_succ]
  have hcalc := M.E_F_pow_succ_apply_of_kerE hE m
  rw [hFm1, map_zero, hH, zero_sub, ← neg_smul, map_smul, smul_smul] at hcalc
  have hcoeff : ((m + 1 : ℕ) : K) * -(m : K) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
  exact hFm_ne ((smul_eq_zero.mp hcalc.symm).resolve_left hcoeff)

omit [CharZero K] in
/-- Any nilpotent endomorphism on a nontrivial module has a nonzero kernel element. -/
private lemma exists_ne_zero_map_eq_zero_of_isNilpotent {E : Type*} [AddCommGroup E] [Module K E]
    (f : Module.End K E) (hf : IsNilpotent f) {x : E} (hx : x ≠ 0) :
    ∃ y : E, y ≠ 0 ∧ f y = 0 := by
  obtain ⟨N, hN⟩ := hf
  have hex : ∃ k : ℕ, (f ^ k) x = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (f ^ k) x = 0 := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero] at hk
    exact hx hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  refine ⟨(f ^ m) x, Nat.find_min hex (by omega), ?_⟩
  have : (f ^ (m + 1)) x = 0 := by rwa [← Nat.succ_eq_add_one, ← hm]
  rwa [pow_succ', mul_apply_eq_comp] at this

/-- If `casimirOp` is nilpotent on a finite-dimensional nontrivial `Sl2Module`, then
`M.invariants` is nontrivial. -/
lemma exists_ne_zero_invariants_of_casimir_nilpotent [FiniteDimensional K V] (M : Sl2Module K V)
    (hC : IsNilpotent M.casimirOp) (hne : ∃ v : V, v ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ v ∈ M.invariants := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨w, hw_ne, hw_E⟩ := exists_ne_zero_map_eq_zero_of_isNilpotent M.E M.isNilpotent_E hv₀
  have hH_kerE : ∀ x ∈ LinearMap.ker M.E, M.H x ∈ LinearMap.ker M.E := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [M.EH_apply, hx, map_zero, smul_zero, sub_zero]
  let hRes : Module.End K (LinearMap.ker M.E) := M.H.restrict hH_kerE
  let hShift : Module.End K (LinearMap.ker M.E) := hRes + (2 : K) • (1 : Module.End K _)
  have hC_on_kerE : ∀ (n : ℕ) (x : LinearMap.ker M.E),
      (((hRes * hShift) ^ n) x : V) = (M.casimirOp ^ n) x.val := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp]
      have h1 : (((hRes * hShift) ^ n) x : V) = (M.casimirOp ^ n) x.val := ih x
      have hxE : M.E (((hRes * hShift) ^ n) x).val = 0 :=
        (((hRes * hShift) ^ n) x).property
      change M.H (M.H (((hRes * hShift) ^ n) x).val +
        (2 : K) • (((hRes * hShift) ^ n) x).val) = M.casimirOp ((M.casimirOp ^ n) x.val)
      rw [map_add, map_smul, M.casimirOp_apply_FE, ← h1, hxE, map_zero, smul_zero, zero_add]
  obtain ⟨k, hk⟩ := hC
  have hprod_zero : hShift ^ k * hRes ^ k = 0 := by
    have hcomm : Commute hRes hShift := by
      rw [Commute, SemiconjBy]
      dsimp only [hShift]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← Commute.mul_pow hcomm.symm, hcomm.symm.eq]
    ext x
    have h := hC_on_kerE k x
    rw [hk] at h
    simpa using h
  have hinj : Function.Injective hShift := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply Subtype.ext
    have hHx : M.H x.val = -((2 : K) • x.val) := by
      have := congr_arg Subtype.val hx
      exact eq_neg_of_add_eq_zero_left this
    exact M.eq_zero_of_kerE_of_H_eq_neg_two x.property hHx
  have hRes_nilp : IsNilpotent hRes := by
    have hinjPow : ∀ m : ℕ, Function.Injective (hShift ^ m) := by
      intro m
      induction m with
      | zero => exact Function.injective_id
      | succ m ihm =>
        rw [pow_succ']
        exact hinj.comp ihm
    refine ⟨k, ?_⟩
    ext x
    have h0 : (hShift ^ k) ((hRes ^ k) x) = 0 := by
      have := congr_arg (fun f : Module.End K (LinearMap.ker M.E) => f x) hprod_zero
      simpa [mul_apply_eq_comp] using this
    have hx0 : (hRes ^ k) x = 0 := hinjPow k (by simpa using h0)
    exact congr_arg Subtype.val hx0
  have hw_sub_ne : (⟨w, hw_E⟩ : LinearMap.ker M.E) ≠ 0 := by
    intro h; exact hw_ne (congr_arg Subtype.val h)
  obtain ⟨u, hu_ne, hu_H⟩ := exists_ne_zero_map_eq_zero_of_isNilpotent hRes hRes_nilp hw_sub_ne
  have hu_val_ne : u.val ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_E : M.E u.val = 0 := u.property
  have hu_H' : M.H u.val = 0 := congr_arg Subtype.val hu_H
  have hu_F : M.F u.val = 0 := M.F_eq_zero_of_kerE_kerH hu_E hu_H'
  exact ⟨u.val, hu_val_ne, M.mem_invariants_iff.mpr ⟨hu_E, hu_F, hu_H'⟩⟩

/-- **Nilpotent Casimir forces trivial action**: if `M.casimirOp` is nilpotent on a
finite-dimensional `Sl2Module K V` over `[Field K] [CharZero K]`, then `M.E = 0`, `M.F = 0`,
and `M.H = 0`. -/
theorem casimir_nilpotent_implies_trivial [FiniteDimensional K V] (M : Sl2Module K V)
    (hC : IsNilpotent M.casimirOp) : M.E = 0 ∧ M.F = 0 ∧ M.H = 0 := by
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (N : Sl2Module K W), Module.finrank K W ≤ n → IsNilpotent N.casimirOp →
      N.E = 0 ∧ N.F = 0 ∧ N.H = 0 from
    h (Module.finrank K V) V M le_rfl hC
  intro n
  induction n with
  | zero =>
    intro W _ _ _ N hdim _
    have : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hdim)
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro W _ _ _ N hdim hCN
    by_cases htriv : ∀ w : W, w = 0
    · have : Subsingleton W := subsingleton_of_forall_eq 0 htriv
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · push Not at htriv
      obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := N.exists_ne_zero_invariants_of_casimir_nilpotent hCN htriv
      let Q := N.invariants.quotientModule
      have hpos : 0 < Module.finrank K N.invariants.toSubmodule := by
        rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨v₀, hv₀_inv⟩, 0, fun h => hv₀_ne (congr_arg Subtype.val h)⟩⟩
      have hdimQ : Module.finrank K (W ⧸ N.invariants.toSubmodule) ≤ n := by
        have hadd := Submodule.finrank_quotient_add_finrank N.invariants.toSubmodule
        omega
      have hCQ : IsNilpotent Q.casimirOp := by
        obtain ⟨k, hk⟩ := hCN
        refine ⟨k, ?_⟩
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on N.invariants.toSubmodule q fun w => ?_
        have hnat : ∀ m : ℕ,
            N.invariants.mkQ ((N.casimirOp ^ m) w) = (Q.casimirOp ^ m) (N.invariants.mkQ w) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
              N.casimirOp_natural N.invariants.mkQ, ihm]
        have h := hnat k
        rw [hk] at h
        simpa [Sl2Submodule.mkQ] using h.symm
      obtain ⟨hQE, hQF, hQH⟩ := ih (W ⧸ N.invariants.toSubmodule) Q hdimQ hCQ
      have hE_inv : ∀ w : W, N.E w ∈ N.invariants := by
        intro w
        have hq : N.invariants.toSubmodule.mkQ (N.E w) = 0 := by
          have h1 : Q.E (N.invariants.toSubmodule.mkQ w) = 0 := by rw [hQE]; rfl
          exact h1
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hF_inv : ∀ w : W, N.F w ∈ N.invariants := by
        intro w
        have hq : N.invariants.toSubmodule.mkQ (N.F w) = 0 := by
          have h1 : Q.F (N.invariants.toSubmodule.mkQ w) = 0 := by rw [hQF]; rfl
          exact h1
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hH_zero : N.H = 0 := by
        ext w
        have hEF : N.E (N.F w) = 0 := (N.mem_invariants_iff.mp (hF_inv w)).1
        have hFE : N.F (N.E w) = 0 := (N.mem_invariants_iff.mp (hE_inv w)).2.1
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_E_F
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, hEF, hFE, sub_self] at h
        exact h.symm
      have hE_zero : N.E = 0 := by
        ext w
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_H_E
        rw [hH_zero] at h
        simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.smul_apply] at h
        exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
      have hF_zero : N.F = 0 := by
        ext w
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_H_F
        rw [hH_zero] at h
        simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.neg_apply,
          LinearMap.smul_apply] at h
        have h2 : (2 : K) • N.F w = 0 := neg_eq_zero.mp h.symm
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      exact ⟨hE_zero, hF_zero, hH_zero⟩

/-- On any finite-dimensional `Sl2Module` over `[Field K] [CharZero K]`, `ker (casimirOp ^ n) =
invariants` for every `n ≥ 1`. -/
lemma ker_casimirOp_pow_eq_invariants [FiniteDimensional K V] (M : Sl2Module K V)
    {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker (M.casimirOp ^ n) = M.invariants.toSubmodule := by
  let W₀ : Sl2Submodule M := Sl2Submodule.ker (M.casimirPowHom n)
  have hC_nilp : IsNilpotent W₀.toSl2Module.casimirOp := by
    refine ⟨n, ?_⟩
    ext ⟨v, hv⟩
    have hpow : ∀ m : ℕ, ((W₀.toSl2Module.casimirOp ^ m) ⟨v, hv⟩ : V) = (M.casimirOp ^ m) v := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        have := W₀.toSl2Module.casimirOp_natural W₀.subtype ((W₀.toSl2Module.casimirOp ^ m) ⟨v, hv⟩)
        simpa [Sl2Submodule.subtype, ihm] using this
    rw [hpow n]
    exact hv
  obtain ⟨hE, hF, hH⟩ := casimir_nilpotent_implies_trivial W₀.toSl2Module hC_nilp
  apply le_antisymm
  · intro v hv
    rw [← Sl2Submodule.mem_iff, M.mem_invariants_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hE)
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hF)
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hH)
  · intro v hv
    rw [LinearMap.mem_ker]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_one, mul_apply_eq_comp]
    obtain ⟨hEv, hFv, hHv⟩ := M.mem_invariants_iff.mp hv
    have hCv : M.casimirOp v = 0 := by simp [M.casimirOp_apply, hEv, hFv, hHv]
    rw [hCv, map_zero]

/-- `ker M.casimirOp = M.invariants`. -/
theorem casimir_ker_eq_invariants [FiniteDimensional K V] (M : Sl2Module K V) :
    LinearMap.ker M.casimirOp = M.invariants.toSubmodule := by
  simpa using M.ker_casimirOp_pow_eq_invariants (n := 1) le_rfl

/-- **Casimir Fitting Splitting**: on any finite-dimensional `Sl2Module K V` over
`[Field K] [CharZero K]`, `M.invariants` and `M.casimirRange` are complementary submodules. -/
theorem casimirFittingSplit [FiniteDimensional K V] (M : Sl2Module K V) :
    IsCompl M.invariants.toSubmodule M.casimirRange.toSubmodule := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp M.casimirOp.eventually_isCompl_ker_pow_range_pow
  let k := max N 1
  have hk_ge : N ≤ k := le_max_left N 1
  have hk_pos : 1 ≤ k := le_max_right N 1
  have hcomp : IsCompl (LinearMap.ker (M.casimirOp ^ k)) (LinearMap.range (M.casimirOp ^ k)) :=
    hN k hk_ge
  have hker : LinearMap.ker (M.casimirOp ^ k) = M.invariants.toSubmodule :=
    M.ker_casimirOp_pow_eq_invariants hk_pos
  have hrange : LinearMap.range (M.casimirOp ^ k) = M.casimirRange.toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk_pos
      rw [hm, pow_succ', mul_apply_eq_comp]
      exact ⟨(M.casimirOp ^ m) v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have htop : v ∈ LinearMap.ker (M.casimirOp ^ k) ⊔ LinearMap.range (M.casimirOp ^ k) := by
        rw [hcomp.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨v₀, hv₀, v₁, ⟨w, rfl⟩, rfl⟩
      rw [hker] at hv₀
      obtain ⟨hE, hF, hH⟩ := M.mem_invariants_iff.mp hv₀
      have hCv₀ : M.casimirOp v₀ = 0 := by simp [M.casimirOp_apply, hE, hF, hH]
      change M.casimirOp (v₀ + (M.casimirOp ^ k) w) ∈ LinearMap.range (M.casimirOp ^ k)
      rw [map_add, hCv₀, zero_add]
      refine ⟨M.casimirOp w, ?_⟩
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  rwa [hker, hrange] at hcomp

/-- `casimirOp` restricts to a bijection on `M.casimirRange`. -/
theorem casimirOp_bijective_on_casimirRange [FiniteDimensional K V] (M : Sl2Module K V) :
    Function.Bijective M.casimirRange.toSl2Module.casimirOp := by
  have hinj : Function.Injective M.casimirRange.toSl2Module.casimirOp := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨v, hv⟩ hzero
    apply Subtype.ext
    have hCv : M.casimirOp v = 0 := by
      have hnat := M.casimirRange.toSl2Module.casimirOp_natural M.casimirRange.subtype ⟨v, hv⟩
      rw [LinearMap.mem_ker] at hzero
      rw [hzero, map_zero] at hnat
      exact hnat.symm
    have hv_inv : v ∈ M.invariants.toSubmodule := by
      rw [← M.casimir_ker_eq_invariants]
      exact hCv
    have hv_bot : v ∈ M.invariants.toSubmodule ⊓ M.casimirRange.toSubmodule := ⟨hv_inv, hv⟩
    rw [M.casimirFittingSplit.inf_eq_bot] at hv_bot
    exact hv_bot
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [CharZero K] in
/-- Complementary projections onto `p` and `q` sum to the identity. -/
private lemma projectionOnto_add_symm {p q : Submodule K V} (h : IsCompl p q) (v : V) :
    (p.projectionOnto q h v).val + (q.projectionOnto p h.symm v).val = v := by
  have htop : v ∈ p ⊔ q := by rw [h.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, map_add,
    Submodule.projectionOnto_apply_of_mem_left h ha,
    Submodule.projectionOnto_apply_of_mem_right h hb,
    Submodule.projectionOnto_apply_of_mem_right h.symm ha,
    Submodule.projectionOnto_apply_of_mem_left h.symm hb]
  simp

/-- The `sl₂`-equivariant projection onto `M.invariants` along `M.casimirRange`. -/
def projInvariants [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M M.invariants.toSl2Module where
  toLinearMap := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule
    M.casimirFittingSplit
  map_E v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hEv : M.E v = (M.invariants.toSl2Module.E (p v)).val +
        (M.casimirRange.toSl2Module.E (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.E (p v)).val = M.invariants.toSl2Module.E (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.E (p v))
    have hright : p (M.casimirRange.toSl2Module.E (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.E (q v)).property
    change p (M.E v) = M.invariants.toSl2Module.E (p v)
    rw [hEv, map_add, hleft, hright, add_zero]
  map_F v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hFv : M.F v = (M.invariants.toSl2Module.F (p v)).val +
        (M.casimirRange.toSl2Module.F (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.F (p v)).val = M.invariants.toSl2Module.F (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.F (p v))
    have hright : p (M.casimirRange.toSl2Module.F (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.F (q v)).property
    change p (M.F v) = M.invariants.toSl2Module.F (p v)
    rw [hFv, map_add, hleft, hright, add_zero]
  map_H v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hHv : M.H v = (M.invariants.toSl2Module.H (p v)).val +
        (M.casimirRange.toSl2Module.H (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.H (p v)).val = M.invariants.toSl2Module.H (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.H (p v))
    have hright : p (M.casimirRange.toSl2Module.H (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.H (q v)).property
    change p (M.H v) = M.invariants.toSl2Module.H (p v)
    rw [hHv, map_add, hleft, hright, add_zero]

/-- The `sl₂`-equivariant projection onto `M.casimirRange` along `M.invariants`. -/
def projCasimirRange [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M M.casimirRange.toSl2Module where
  toLinearMap := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule
    M.casimirFittingSplit.symm
  map_E v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hEv : M.E v = (M.invariants.toSl2Module.E (p v)).val +
        (M.casimirRange.toSl2Module.E (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.E (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.E (p v)).property
    have hright : q (M.casimirRange.toSl2Module.E (q v)).val = M.casimirRange.toSl2Module.E (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.E (q v))
    change q (M.E v) = M.casimirRange.toSl2Module.E (q v)
    rw [hEv, map_add, hleft, hright, zero_add]
  map_F v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hFv : M.F v = (M.invariants.toSl2Module.F (p v)).val +
        (M.casimirRange.toSl2Module.F (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.F (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.F (p v)).property
    have hright : q (M.casimirRange.toSl2Module.F (q v)).val = M.casimirRange.toSl2Module.F (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.F (q v))
    change q (M.F v) = M.casimirRange.toSl2Module.F (q v)
    rw [hFv, map_add, hleft, hright, zero_add]
  map_H v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hHv : M.H v = (M.invariants.toSl2Module.H (p v)).val +
        (M.casimirRange.toSl2Module.H (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.H (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.H (p v)).property
    have hright : q (M.casimirRange.toSl2Module.H (q v)).val = M.casimirRange.toSl2Module.H (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.H (q v))
    change q (M.H v) = M.casimirRange.toSl2Module.H (q v)
    rw [hHv, map_add, hleft, hright, zero_add]

lemma projInvariants_add_projCasimirRange [FiniteDimensional K V] (M : Sl2Module K V) (v : V) :
    (M.projInvariants v).val + (M.projCasimirRange v).val = v :=
  projectionOnto_add_symm M.casimirFittingSplit v

/-- The inverse of `casimirOp` on `M.casimirRange` as an `Sl2Hom`. -/
def casimirRangeInv [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M.casimirRange.toSl2Module M.casimirRange.toSl2Module :=
  let e := LinearEquiv.ofBijective M.casimirRange.toSl2Module.casimirOp
    M.casimirOp_bijective_on_casimirRange
  { toLinearMap := e.symm.toLinearMap
    map_E := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.E v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.E (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_E (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.E (e.symm v)) =
        M.casimirRange.toSl2Module.E (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm)
    map_F := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.F v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.F (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_F (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.F (e.symm v)) =
        M.casimirRange.toSl2Module.F (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm)
    map_H := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.H v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.H (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_H (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.H (e.symm v)) =
        M.casimirRange.toSl2Module.H (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm) }

lemma casimirRangeInv_casimirOp [FiniteDimensional K V] (M : Sl2Module K V)
    (v : M.casimirRange.toSubmodule) :
    M.casimirRangeInv (M.casimirRange.toSl2Module.casimirOp v) = v := by
  let e := LinearEquiv.ofBijective M.casimirRange.toSl2Module.casimirOp
    M.casimirOp_bijective_on_casimirRange
  exact e.symm_apply_apply v

end CharZeroFinDim

end Sl2Module

end ExoticS4.Sl2WhiteheadLevi
