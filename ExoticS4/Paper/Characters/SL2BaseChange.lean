module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Base change of Zariski density in `SL₂`

If a representation `ρ : G →* SL(2, K)` over a characteristic-zero field `K` is Zariski dense in
`SL(2, K)`, then its scalar extension along any field extension `K → L` is Zariski dense in
`SL(2, L)` (Paper X, lines 1156–1157, 1471–1473).
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix Polynomial
open scoped MatrixGroups

private theorem linearMap_eval_algebraMap {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    [Finite σ] (f : L →ₗ[K] K) (Q : MvPolynomial σ L) (x : σ → K) :
    f (MvPolynomial.eval (fun a ↦ algebraMap K L (x a)) Q) =
      MvPolynomial.eval x (∑ m ∈ Q.support, MvPolynomial.monomial m (f (Q.coeff m))) := by
  classical
  let := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq', map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : (∏ a : σ, algebraMap K L (x a) ^ m a) =
      algebraMap K L (∏ a : σ, x a ^ m a) := by
    simp only [map_prod, map_pow]
  rw [hprod, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    MvPolynomial.eval_monomial]
  congr 1
  exact (Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)).symm

private theorem mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero {K L : Type*} [Field K]
    [Infinite K] [Field L] [Algebra K L] :
    ∀ {n : ℕ} (R : MvPolynomial (Fin n) L),
      (∀ v : Fin n → K, MvPolynomial.eval (fun i ↦ algebraMap K L (v i)) R = 0) → R = 0
  | 0, R, hR => by
    have h0 : MvPolynomial.constantCoeff R = 0 := by
      have := hR Fin.elim0
      rwa [show MvPolynomial.eval (fun i : Fin 0 ↦ algebraMap K L (Fin.elim0 i)) R =
        MvPolynomial.constantCoeff R from by
          rw [← MvPolynomial.eval_zero]
          congr 2; funext i; exact i.elim0] at this
    ext m
    have hm : m = 0 := Finsupp.ext fun i ↦ i.elim0
    subst hm
    simpa [MvPolynomial.constantCoeff_eq] using h0
  | n + 1, R, hR => by
    classical
    let p : (MvPolynomial (Fin n) L)[X] := MvPolynomial.finSuccEquiv L n R
    suffices hp : p = 0 from
      (MvPolynomial.finSuccEquiv L n).injective (hp.trans (map_zero _).symm)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    change p.coeff d = (0 : (MvPolynomial (Fin n) L)[X]).coeff d
    rw [Polynomial.coeff_zero]
    apply mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero (K := K)
    intro v
    let ev : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i ↦ algebraMap K L (v i))
    let q : L[X] := p.map ev
    have hq_root : ∀ t : K, q.IsRoot (algebraMap K L t) := by
      intro t
      rw [Polynomial.IsRoot.def]
      let w : Fin (n + 1) → K := Fin.cons t v
      have h1 := MvPolynomial.eval_eq_eval_mv_eval'
        (fun i ↦ algebraMap K L (v i)) (algebraMap K L t) R
      have hcons : Fin.cons (algebraMap K L t) (fun i ↦ algebraMap K L (v i)) =
          fun i ↦ algebraMap K L (w i) := by
        funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcons, hR w] at h1
      exact h1.symm
    have hinf : Set.Infinite {x : L | q.IsRoot x} :=
      (Set.infinite_range_of_injective (algebraMap K L).injective).mono (by
        rintro _ ⟨t, rfl⟩; exact hq_root t)
    have hq0 : q = 0 := by
      by_contra hne
      have hfin : {x : L | q.IsRoot x}.Finite :=
        q.roots.toFinset.finite_toSet.subset fun x hx ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hx)
      exact hinf hfin
    have hc : q.coeff d = 0 := by rw [hq0, Polynomial.coeff_zero]
    simpa [q, ev] using hc

private theorem eval_sl2_cleared_chart {L : Type*} [Field L]
    (Q : MvPolynomial (Fin 2 × Fin 2) L) (M : SL(2, L)) :
    let D := Q.totalDegree
    let R : MvPolynomial (Fin 3) L := ∑ m ∈ Q.support,
      MvPolynomial.C (Q.coeff m) *
        MvPolynomial.X 0 ^ (m (0, 0) + (D - m (1, 1))) *
        MvPolynomial.X 1 ^ m (0, 1) *
        MvPolynomial.X 2 ^ m (1, 0) *
        (1 + MvPolynomial.X 1 * MvPolynomial.X 2) ^ m (1, 1)
    MvPolynomial.eval ![M.val 0 0, M.val 0 1, M.val 1 0] R =
      M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q := by
  classical
  intro D R
  have hdet : 1 + M.val 0 1 * M.val 1 0 = M.val 0 0 * M.val 1 1 := by
    have h := M.property
    rw [Matrix.det_fin_two] at h
    linear_combination -h
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m (1, 1) ≤ D := by
    refine le_trans ?_ (Finset.le_sup (f := fun s : (Fin 2 × Fin 2) →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
    by_cases hmem : (1, 1) ∈ m.support
    · exact Finset.single_le_sum (f := fun ij ↦ m ij) (fun _ _ ↦ Nat.zero_le _) hmem
    · simp [Finsupp.notMem_support_iff.mp hmem]
  have hprod : (∏ ij : Fin 2 × Fin 2, M.val ij.1 ij.2 ^ m ij) =
      M.val 0 0 ^ m (0, 0) * M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) *
        M.val 1 1 ^ m (1, 1) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  rw [hprod]
  simp only [map_mul, map_add, map_one, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdet, mul_pow]
  have hpow : M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 0 ^ m (1, 1) =
      M.val 0 0 ^ D * M.val 0 0 ^ m (0, 0) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc Q.coeff m * M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 1 ^ m (0, 1) *
        M.val 1 0 ^ m (1, 0) * (M.val 0 0 ^ m (1, 1) * M.val 1 1 ^ m (1, 1))
      = Q.coeff m * (M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 0 ^ m (1, 1)) *
          M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1) := by ring
    _ = Q.coeff m * (M.val 0 0 ^ D * M.val 0 0 ^ m (0, 0)) *
          M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1) := by rw [hpow]
    _ = M.val 0 0 ^ D * (Q.coeff m * (M.val 0 0 ^ m (0, 0) * M.val 0 1 ^ m (0, 1) *
          M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1))) := by ring

/-- Base change of `SL₂` Zariski density: if `ρ : G →* SL(2, K)` is Zariski dense over a
characteristic-zero field `K`, then its base change to any extension field `L` of `K` is
Zariski dense in `SL(2, L)` (X l.1156–1157, 1471–1473). -/
theorem sl2_zariski_dense_extendScalars {K L G : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [Group G] (ρ : G →* SL(2, K))
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g, MvPolynomial.eval (fun ij ↦ (ρ g).val ij.1 ij.2) P = 0) →
      ∀ A : SL(2, K), MvPolynomial.eval (fun ij ↦ A.val ij.1 ij.2) P = 0) :
    let σ := (SpecialLinearGroup.map (algebraMap K L)).comp ρ
    ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ g, MvPolynomial.eval (fun ij ↦ (σ g).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  intro σ Q hQ
  have hK : ∀ A : SL(2, K),
      MvPolynomial.eval (fun ij ↦ algebraMap K L (A.val ij.1 ij.2)) Q = 0 := by
    intro A
    let b := Module.Basis.ofVectorSpace K L
    apply b.repr.injective
    ext α
    rw [map_zero, Finsupp.zero_apply]
    change b.coord α (MvPolynomial.eval (fun ij ↦ algebraMap K L (A.val ij.1 ij.2)) Q) = 0
    rw [linearMap_eval_algebraMap]
    apply hdense
    intro g
    rw [← linearMap_eval_algebraMap]
    have hg : MvPolynomial.eval (fun ij ↦ algebraMap K L ((ρ g).val ij.1 ij.2)) Q = 0 := hQ g
    rw [hg, map_zero]
  let D := Q.totalDegree
  let R : MvPolynomial (Fin 3) L := ∑ m ∈ Q.support,
    MvPolynomial.C (Q.coeff m) *
      MvPolynomial.X 0 ^ (m (0, 0) + (D - m (1, 1))) *
      MvPolynomial.X 1 ^ m (0, 1) *
      MvPolynomial.X 2 ^ m (1, 0) *
      (1 + MvPolynomial.X 1 * MvPolynomial.X 2) ^ m (1, 1)
  have hXR : MvPolynomial.X 0 * R = 0 := by
    apply mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero (K := K)
    intro v
    by_cases hv0 : v 0 = 0
    · simp [hv0]
    · let A : SL(2, K) := ⟨!![v 0, v 1; v 2, (1 + v 1 * v 2) / v 0], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hv0]
        ring⟩
      let AL : SL(2, L) := SpecialLinearGroup.map (algebraMap K L) A
      have hvec : (fun i : Fin 3 ↦ algebraMap K L (v i)) =
          ![AL.val 0 0, AL.val 0 1, AL.val 1 0] := by
        funext i
        fin_cases i <;> rfl
      rw [map_mul, hvec, eval_sl2_cleared_chart Q AL]
      have hQA : MvPolynomial.eval (fun ij ↦ AL.val ij.1 ij.2) Q = 0 := hK A
      rw [hQA, mul_zero, mul_zero]
  have hR0 : R = 0 := (mul_eq_zero.mp hXR).resolve_left (MvPolynomial.X_ne_zero 0)
  have hopen : ∀ M : SL(2, L), M.val 0 0 ≠ 0 →
      MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
    intro M hM0
    have hchart : MvPolynomial.eval ![M.val 0 0, M.val 0 1, M.val 1 0] R =
        M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q :=
      eval_sl2_cleared_chart Q M
    have h0 : M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
      rw [← hchart, hR0, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hM0)
  intro M
  by_cases hM0 : M.val 0 0 ≠ 0
  · exact hopen M hM0
  · push Not at hM0
    have hM01 : M.val 0 1 ≠ 0 := by
      intro h01
      have hdet := M.property
      rw [Matrix.det_fin_two, hM0, h01] at hdet
      simp at hdet
    let U : Matrix (Fin 2) (Fin 2) L[X] := !![1, 0; Polynomial.X, 1]
    let p : L[X] := MvPolynomial.eval₂ Polynomial.C
      (fun ij : Fin 2 × Fin 2 ↦ (M.val.map Polynomial.C * U) ij.1 ij.2) Q
    have hp_eval (t : L) : p.eval t =
        MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦ (M.val * !![1, 0; t, 1]) ij.1 ij.2) Q := by
      have hhom : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C
          (fun ij : Fin 2 × Fin 2 ↦ (M.val.map Polynomial.C * U) ij.1 ij.2)) =
          MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦ (M.val * !![1, 0; t, 1]) ij.1 ij.2) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp
        · intro ij
          rcases ij with ⟨a, b⟩
          fin_cases a <;> fin_cases b <;>
            simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      exact RingHom.congr_fun hhom Q
    have hp_root (t : L) (ht : t ≠ 0) : p.IsRoot t := by
      rw [Polynomial.IsRoot.def, hp_eval]
      let Et : SL(2, L) := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
      have hEntry : (M * Et).val 0 0 ≠ 0 := by
        have hval : (M * Et).val 0 0 = M.val 0 1 * t := by
          change (M.val * !![1, 0; t, 1]) 0 0 = M.val 0 1 * t
          simp [Matrix.mul_apply, Fin.sum_univ_two, hM0]
        rw [hval]
        exact mul_ne_zero hM01 ht
      exact hopen (M * Et) hEntry
    have hinf : Set.Infinite {t : L | p.IsRoot t} :=
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono (by
        intro t ht
        exact hp_root t (Set.notMem_singleton_iff.mp ht.2))
    have hp0 : p = 0 := by
      by_contra hne
      have hfin : {t : L | p.IsRoot t}.Finite :=
        p.roots.toFinset.finite_toSet.subset fun t ht ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ht)
      exact hinf hfin
    have h0 := hp_eval 0
    rw [hp0, Polynomial.eval_zero] at h0
    have hI : (!![(1 : L), 0; 0, 1] : Matrix (Fin 2) (Fin 2) L) = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hI, mul_one] at h0
    exact h0.symm

end ExoticS4.Characters.Marking
