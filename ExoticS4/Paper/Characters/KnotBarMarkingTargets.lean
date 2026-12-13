module

public import ExoticS4.Paper.Characters.CycleFaceMultiplicativeIndependence
public import ExoticS4.Paper.Manifold.ZonedTriangulation
import all TauCeti.FieldTheory.FunctionField.Basic

/-!
# Finite-field target constructors for knot-bar narrow marking independence

Helper lemmas for `KnotBarMarkingIndependence.lean`:
1. Finite-field `SL₂` eigenvalue, trace, and `traceDiscriminant` lemmas, including cycle-edge
   transcendence/squareness and non-cycle transcendence from non-square discriminant.
2. Combinatorial `TestIdx T` indexing single-edge and pair-of-edges quadratic-character tests on a
   `ZonedTriangulation`, and finite-field target constructors (`exists_singleEdge_target`,
   `exists_pairEdge_target`, `exists_testIdx_targets`) matching paper X, lines 1559–1618.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite ProjectiveLine Marking
open scoped MatrixGroups Polynomial IntermediateField

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Finite-field `SL₂` trace & discriminant helpers -/

section SL2FieldHelpers

lemma sl_val_mul {R : Type*} [CommRing R] (A B : SL R) : (A * B).val = A.val * B.val := rfl
lemma sl_val_one {R : Type*} [CommRing R] : (1 : SL R).val = 1 := rfl
lemma sl_val_inv {R : Type*} [CommRing R] (A : SL R) : A⁻¹.val = A.val.adjugate := rfl
lemma sl_val_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : SL R) :
    (SLmap f A).val = A.val.map f := rfl

theorem exists_SL2_with_trace {K : Type*} [Field K] (τ : K) :
    ∃ M : SL K, M.val.trace = τ :=
  ⟨⟨!![τ, 1; -1, 0], by simp [Matrix.det_fin_two]⟩, by simp [Matrix.trace_fin_two]⟩

theorem not_isSquare_mul_of_isSquare_ne_zero {K : Type*} [Field K] {a b : K}
    (ha_sq : IsSquare a) (ha0 : a ≠ 0) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  obtain ⟨r, hr⟩ := ha_sq.exists_sq
  have hr0 : r ≠ 0 := fun h0 => ha0 (by rw [hr, h0]; ring)
  rintro ⟨x, hx⟩
  apply hb
  refine ⟨x * r⁻¹, ?_⟩
  rw [hr] at hx
  calc b = (r ^ 2 * b) * (r⁻¹) ^ 2 := by field_simp [hr0]
    _ = (x * x) * (r⁻¹) ^ 2 := by rw [hx]
    _ = (x * r⁻¹) * (x * r⁻¹) := by ring

theorem charpoly_isRoot_zpow {K : Type*} [Field K] (M : SL K) (z : Kˣ)
    (hz : M.val.charpoly.IsRoot (z : K)) (m : ℤ) :
    (M ^ m).val.charpoly.IsRoot ((z ^ m : Kˣ) : K) := by
  let L : Module.End K (Fin 2 → K) := M.val.mulVecLin
  have hval : L.HasEigenvalue (z : K) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simpa [L, Matrix.charpoly_mulVecLin] using hz
  obtain ⟨v, hv⟩ := hval.exists_hasEigenvector
  have hv_mul : M.val *ᵥ v = (z : K) • v := hv.apply_eq_smul
  have hpow : ∀ n : ℕ, (M ^ n).val *ᵥ v = ((z ^ n : Kˣ) : K) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, sl_val_mul, ← Matrix.mulVec_mulVec, hv_mul,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ, Units.val_mul, mul_comm]
  have hinv_mul : (M⁻¹).val *ᵥ v = ((z⁻¹ : Kˣ) : K) • v := by
    have h1 : (M⁻¹).val *ᵥ (M.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← sl_val_mul, inv_mul_cancel, sl_val_one, Matrix.one_mulVec]
    rw [hv_mul, Matrix.mulVec_smul] at h1
    have h2 := congrArg (((z⁻¹ : Kˣ) : K) • ·) h1
    rw [smul_smul, Units.inv_mul, one_smul] at h2
    exact h2
  have hzpow : (M ^ m).val *ᵥ v = ((z ^ m : Kˣ) : K) • v := by
    cases m with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, _root_.zpow_natCast] using hpow n
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow]
      induction (n + 1) with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, sl_val_mul, ← Matrix.mulVec_mulVec, hinv_mul,
          Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_inv, Units.val_mul, mul_comm]
  let Lm : Module.End K (Fin 2 → K) := (M ^ m).val.mulVecLin
  have hev : Lm.HasEigenvalue ((z ^ m : Kˣ) : K) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hzpow, hv.2⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hev
  simpa [Lm, Matrix.charpoly_mulVecLin] using hev

theorem trace_eq_add_inv_of_charpoly_root {K : Type*} [Field K] (M : SL K) (z : Kˣ)
    (hz : M.val.charpoly.IsRoot (z : K)) :
    M.val.trace = (z : K) + ((z⁻¹ : Kˣ) : K) := by
  have h : (z : K) ^ 2 - M.val.trace * (z : K) + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, M.property, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using hz
  apply mul_right_cancel₀ z.ne_zero
  rw [add_mul, Units.inv_mul]
  linear_combination -h

private theorem trace_conj_SL2 {K : Type*} [Field K] (P A : SL K) :
    (P⁻¹ * A * P).val.trace = A.val.trace := by
  rw [sl_val_mul, sl_val_mul, Matrix.trace_mul_cycle, ← sl_val_mul, mul_inv_cancel,
    sl_val_one, Matrix.one_mul]

theorem exists_SL2_trace_pair_of_unit_root {K : Type*} [Field K]
    {D : SL K} {z : Kˣ} (hz : D.val.charpoly.IsRoot (z : K)) (hreg : (z : K) ^ 2 ≠ 1)
    (τ₁ τ₂ : K) :
    ∃ X : SL K, X.val.trace = τ₁ ∧ (X * D).val.trace = τ₂ := by
  obtain ⟨P, hP⟩ := exists_SL2_conj_diagonal_of_unit_root D z hz hreg
  obtain ⟨M, hM₁, hM₂, -⟩ := exists_SL2_trace_pair z.ne_zero hreg τ₁ τ₂
  refine ⟨P⁻¹ * M * P, ?_, ?_⟩
  · rw [trace_conj_SL2, hM₁]
  · have heq : P⁻¹ * M * P * D = P⁻¹ * (M * (P * D * P⁻¹)) * P := by group
    rw [heq, trace_conj_SL2, sl_val_mul, Matrix.trace_mul_comm, hP, hM₂]

theorem traceDiscriminant_inv_eq {R : Type*} [CommRing R] (M : SL R) :
    traceDiscriminant M⁻¹ = traceDiscriminant M := by
  have htr : M⁻¹.val.trace = M.val.trace := by
    rw [sl_val_inv, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [add_comm]
  simp only [traceDiscriminant, SL2.tr, htr]

theorem traceDiscriminant_neg_eq {R : Type*} [CommRing R] (M : SL R) :
    traceDiscriminant (-M) = traceDiscriminant M := by
  have htr : (-M).val.trace = -M.val.trace := by
    change (-M.val).trace = -M.val.trace
    exact Matrix.trace_neg M.val
  simp only [traceDiscriminant, SL2.tr, htr, neg_sq]

private theorem eq_or_eq_neg_of_projectiveQuotient_eq {K : Type*} [Field K] {A B : SL K}
    (h : projectiveQuotient K A = projectiveQuotient K B) : A = B ∨ A = -B := by
  have hker : A * B⁻¹ ∈ Subgroup.center (SL K) := by
    have h1 : projectiveQuotient K (A * B⁻¹) = 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h1
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with h1 | h1
  · left; exact eq_of_mul_inv_eq_one h1
  · right
    calc A = (A * B⁻¹) * B := by group
      _ = (-1) * B := by rw [h1]
      _ = -B := by simp

theorem traceDiscriminant_mul_inv_of_proj_eq {K : Type*} [Field K]
    {A₁ A₂ B₁ B₂ : SL K}
    (h₁ : projectiveQuotient K A₁ = projectiveQuotient K B₁)
    (h₂ : projectiveQuotient K A₂ = projectiveQuotient K B₂) :
    traceDiscriminant (A₁ * A₂⁻¹) = traceDiscriminant (B₁ * B₂⁻¹) := by
  rcases eq_or_eq_neg_of_projectiveQuotient_eq h₁ with rfl | rfl <;>
  rcases eq_or_eq_neg_of_projectiveQuotient_eq h₂ with rfl | rfl
  · rfl
  · rw [inv_neg, mul_neg, traceDiscriminant_neg_eq]
  · rw [neg_mul, traceDiscriminant_neg_eq]
  · rw [inv_neg, neg_mul_neg]

theorem traceDiscriminant_edge_sym2 {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → SL R) {u v a b : ι} (hs : s(u, v) = s(a, b)) :
    traceDiscriminant (f u * (f v)⁻¹) = traceDiscriminant (f a * (f b)⁻¹) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [show f u * (f v)⁻¹ = (f v * (f u)⁻¹)⁻¹ by group, traceDiscriminant_inv_eq]

theorem zpow_sq_ne_one_of_lt_orderOf {K : Type*} [Field K] (z : Kˣ) {m : ℤ}
    (hm0 : m ≠ 0) (hm_lt : m.natAbs < orderOf (z ^ 2)) :
    ((z ^ m : Kˣ) : K) ^ 2 ≠ 1 := by
  intro hsq
  have hu : (z ^ 2) ^ m = 1 := by
    apply Units.ext
    rw [Units.val_one, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      ← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
    simpa only [Units.val_zpow_eq_zpow_val] using hsq
  have hnat : (z ^ 2) ^ m.natAbs = 1 := by
    cases m with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast, _root_.zpow_natCast] using hu
    | negSucc n =>
      rw [Int.natAbs_negSucc]
      rw [zpow_negSucc, inv_eq_one] at hu
      exact hu
  have hdvd : orderOf (z ^ 2) ∣ m.natAbs := orderOf_dvd_of_pow_eq_one hnat
  have hle : orderOf (z ^ 2) ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hdvd
  omega

theorem cycle_edge_transcendental_and_square {p : ℕ} [Fact p.Prime]
    {G : Type} [Field G] [Algebra (ZMod p) G]
    (M : SL G) (z : Gˣ) (hz : M.val.charpoly.IsRoot (z : G))
    (htrans : Transcendental (ZMod p) (M.val.trace ^ 2)) {m : ℤ} (hm : m ≠ 0) :
    Transcendental (ZMod p) ((M ^ m).val.trace ^ 2) ∧
      IsSquare (traceDiscriminant (M ^ m)) ∧
      traceDiscriminant (M ^ m) ≠ 0 := by
  have hz_trans : Transcendental (ZMod p) (z : G) := by
    intro halg
    have htr_eq : M.val.trace = (z : G) + (z : G)⁻¹ := by
      simpa only [Units.val_inv_eq_inv_val] using trace_eq_add_inv_of_charpoly_root M z hz
    exact htrans (by rw [htr_eq]; exact (halg.add halg.inv).pow 2)
  have hzm_trans : Transcendental (ZMod p) ((z ^ m : Gˣ) : G) := by
    intro halg
    apply hz_trans
    have hnat_alg : IsAlgebraic (ZMod p) ((z : G) ^ m.natAbs) := by
      cases m with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, _root_.zpow_natCast, Units.val_pow_eq_pow_val] at halg
        simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast] using halg
      | negSucc n =>
        rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at halg
        simpa only [Int.natAbs_negSucc, inv_inv] using halg.inv
    obtain ⟨q, hq0, hq⟩ := hnat_alg
    have hn_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    refine ⟨q.comp (Polynomial.X ^ m.natAbs), ?_, ?_⟩
    · intro hcomp0
      have hdeg := congrArg Polynomial.natDegree hcomp0
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      have hqdeg0 : q.natDegree = 0 := (mul_eq_zero.mp hdeg).resolve_right hn_pos.ne'
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0] at hcomp0 hq0
      simp only [Polynomial.C_comp, Polynomial.C_eq_zero] at hcomp0
      exact hq0 (by rw [hcomp0, Polynomial.C_0])
    · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
      exact hq
  have hzm_root : (M ^ m).val.charpoly.IsRoot ((z ^ m : Gˣ) : G) :=
    charpoly_isRoot_zpow M z hz m
  have htrm : (M ^ m).val.trace = ((z ^ m : Gˣ) : G) + (((z ^ m : Gˣ) : G)⁻¹) := by
    simpa only [Units.val_inv_eq_inv_val] using
      trace_eq_add_inv_of_charpoly_root (M ^ m) (z ^ m) hzm_root
  have htrans_m : Transcendental (ZMod p) ((M ^ m).val.trace ^ 2) := by
    intro halg
    have htr_alg : IsAlgebraic (ZMod p) ((M ^ m).val.trace) := by
      obtain ⟨q, hq0, hq⟩ := halg
      refine ⟨q.comp (Polynomial.X ^ 2), ?_, ?_⟩
      · intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_zero] at hdeg
        have hqdeg0 : q.natDegree = 0 := (mul_eq_zero.mp hdeg).resolve_right (by decide)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0] at h0 hq0
        simp only [Polynomial.C_comp, Polynomial.C_eq_zero] at h0
        exact hq0 (by rw [h0, Polynomial.C_0])
      · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]; exact hq
    apply hzm_trans
    let K₁ := IntermediateField.adjoin (ZMod p) ({(M ^ m).val.trace} : Set G)
    have : FiniteDimensional (ZMod p) K₁ :=
      IntermediateField.adjoin.finiteDimensional htr_alg.isIntegral
    have : Algebra.IsIntegral (ZMod p) K₁ := Algebra.IsIntegral.of_finite (ZMod p) K₁
    have hzm_K₁ : IsAlgebraic K₁ ((z ^ m : Gˣ) : G) := by
      let poly : K₁[X] :=
        Polynomial.X ^ 2 -
          Polynomial.C ⟨(M ^ m).val.trace, IntermediateField.mem_adjoin_simple_self _ _⟩ *
            Polynomial.X + 1
      refine ⟨poly, ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun f : K₁[X] => f.coeff 2) h0
        simp [poly, Polynomial.coeff_one] at hc
      · have hroot := hzm_root
        simp only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, (M ^ m).property,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at hroot
        simpa [poly, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
          Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hroot
    exact (isIntegral_trans (R := ZMod p) (A := K₁) (B := G) _ hzm_K₁.isIntegral).isAlgebraic
  have hdisc_eq : traceDiscriminant (M ^ m) =
      (((z ^ m : Gˣ) : G) - ((z ^ m : Gˣ) : G)⁻¹) ^ 2 := by
    simp only [traceDiscriminant, SL2.tr, htrm]
    have hmul : ((z ^ m : Gˣ) : G) * ((z ^ m : Gˣ) : G)⁻¹ = 1 :=
      mul_inv_cancel₀ (Units.ne_zero _)
    calc (((z ^ m : Gˣ) : G) + ((z ^ m : Gˣ) : G)⁻¹) ^ 2 - 4
        = (((z ^ m : Gˣ) : G) - ((z ^ m : Gˣ) : G)⁻¹) ^ 2 +
            4 * (((z ^ m : Gˣ) : G) * ((z ^ m : Gˣ) : G)⁻¹) - 4 := by ring
      _ = (((z ^ m : Gˣ) : G) - ((z ^ m : Gˣ) : G)⁻¹) ^ 2 := by rw [hmul]; ring
  have hdisc_ne : traceDiscriminant (M ^ m) ≠ 0 := by
    rw [hdisc_eq]
    intro h0
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hsq1 : ((z ^ m : Gˣ) : G) ^ 2 = 1 := by
      calc ((z ^ m : Gˣ) : G) ^ 2 = ((z ^ m : Gˣ) : G) * ((z ^ m : Gˣ) : G) := pow_two _
        _ = ((z ^ m : Gˣ) : G) * ((z ^ m : Gˣ) : G)⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    apply hzm_trans
    refine ⟨Polynomial.X ^ 2 - 1, ?_, ?_⟩
    · intro h0'
      have hc := congrArg (fun f : (ZMod p)[X] => f.coeff 2) h0'
      simp [Polynomial.coeff_one] at hc
    · rw [map_sub, Polynomial.aeval_X_pow, map_one, hsq1, sub_self]
  exact ⟨htrans_m, hdisc_eq ▸ ⟨_, pow_two _⟩, hdisc_ne⟩

theorem transcendental_zmod_of_not_isSquare_discriminant {p : ℕ} [Fact p.Prime]
    {B G : Type*} [Field B] [Field G] [Algebra (ZMod p) B] [Algebra B G] [Algebra (ZMod p) G]
    [IsScalarTower (ZMod p) B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G]
    {M : SL G} (hnsq : ¬ IsSquare (traceDiscriminant M)) :
    Transcendental (ZMod p) (M.val.trace ^ 2) := by
  have htransB : Transcendental B (traceDiscriminant M) :=
    transcendental_of_not_isSquare_geometric hnsq
  intro halg
  apply htransB
  have htr_algB : IsAlgebraic B (M.val.trace ^ 2) := halg.tower_top B
  have h4_algB : IsAlgebraic B (4 : G) := by
    rw [show (4 : G) = algebraMap B G 4 from (map_ofNat (algebraMap B G) 4).symm]
    exact isAlgebraic_algebraMap (4 : B)
  exact htr_algB.sub h4_algB

end SL2FieldHelpers

/-! ### 2. Test index and finite-field target constructors -/

section TestTargets

/-- Index of all single-edge and pair-of-edges quadratic-character tests on `T`. -/
inductive KnotBarTestIdx (T : ZonedTriangulation) where
  | singleEdge (e : Fin (3 * T.genus - 3)) (wantSq : Bool)
  | pairEdge (P : Fin (2 * T.genus - 2)) (t₁ t₂ : Fin 3) (wantSq₂ : Bool)
  deriving DecidableEq

/-- Equivalence presenting `KnotBarTestIdx T` as a finite sum type. -/
def knotBarTestIdxEquiv (T : ZonedTriangulation) :
    KnotBarTestIdx T ≃ (Fin (3 * T.genus - 3) × Bool) ⊕
      (Fin (2 * T.genus - 2) × Fin 3 × Fin 3 × Bool) where
  toFun
    | .singleEdge e b => .inl (e, b)
    | .pairEdge P t₁ t₂ b => .inr (P, t₁, t₂, b)
  invFun
    | .inl (e, b) => .singleEdge e b
    | .inr (P, t₁, t₂, b) => .pairEdge P t₁ t₂ b
  left_inv := by rintro (⟨e, b⟩ | ⟨P, t₁, t₂, b⟩) <;> rfl
  right_inv := by rintro (⟨e, b⟩ | ⟨P, t₁, t₂, b⟩) <;> rfl

noncomputable instance (T : ZonedTriangulation) : Fintype (KnotBarTestIdx T) :=
  Fintype.ofEquiv _ (knotBarTestIdxEquiv T).symm

private theorem triangle_pair_decomp (T : ZonedTriangulation) (P : Fin (2 * T.genus - 2))
    {t₁ t₂ : Fin 3} (hne : t₁ ≠ t₂) :
    ∃ (a b c : Fin (T.genus + 1)) (t₃ : Fin 3),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      s((T.edge (T.pants P t₁)).1, (T.edge (T.pants P t₁)).2) = s(a, b) ∧
      s((T.edge (T.pants P t₂)).1, (T.edge (T.pants P t₂)).2) = s(a, c) ∧
      s((T.edge (T.pants P t₃)).1, (T.edge (T.pants P t₃)).2) = s(b, c) := by
  obtain ⟨x, y, z, hxy, hyz, hxz, h0, h1, h2⟩ := T.triangle P
  rcases (show t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 by omega) with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨y, x, z, 2, hxy.symm, hxz, hyz, h0.trans Sym2.eq_swap, h1, h2⟩
  · exact ⟨x, y, z, 1, hxy, hyz, hxz, h0, h2, h1⟩
  · exact ⟨y, z, x, 2, hyz, hxz.symm, hxy.symm, h1, h0.trans Sym2.eq_swap, h2.trans Sym2.eq_swap⟩
  · exact absurd rfl hne
  · exact ⟨z, y, x, 0, hyz.symm, hxy.symm, hxz.symm, h1.trans Sym2.eq_swap,
      h2.trans Sym2.eq_swap, h0.trans Sym2.eq_swap⟩
  · exact ⟨x, z, y, 1, hxz, hyz.symm, hxy, h2, h0, h1.trans Sym2.eq_swap⟩
  · exact ⟨z, x, y, 0, hxz.symm, hxy, hyz.symm, h2.trans Sym2.eq_swap,
      h1.trans Sym2.eq_swap, h0⟩
  · exact absurd rfl hne

/-- Single-edge finite-field target assignment on free vertices: achieves nonzero split/nonsplit
`traceDiscriminant` on a non-cycle edge `e`. -/
theorem exists_singleEdge_target {K : Type*} [Field K] [Finite K]
    (hchar : ringChar K ≠ 2) (hsize : 4 ≤ Nat.card K)
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) [DecidablePred T.IsFree] (b : Fin 2)
    (σ : (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc →* SL K)
    (e : Fin (3 * T.genus - 3)) (he : ¬ T.IsCycleEdge e) (wantSq : Bool) :
    ∃ target : Fin (T.genus + 1) → SL K,
      let val v := if T.IsFree v then target v else σ (zonedFixedWord T b v)
      let Δ := traceDiscriminant (val (T.edge e).1 * (val (T.edge e).2)⁻¹)
      IsUnit Δ ∧ (if wantSq then IsSquare Δ else ¬ IsSquare Δ) := by
  let : Fintype K := Fintype.ofFinite K
  have : NeZero (2 : K) := ⟨Ring.two_ne_zero hchar⟩
  have hlt : 3 < Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using Nat.lt_of_succ_le hsize
  obtain ⟨s, n, ⟨hs_ne, hs_sq⟩, ⟨hn_ne, hn_nsq⟩⟩ := exists_split_nonsplit_traces hchar hlt
  let τ : K := if wantSq then s else n
  obtain ⟨M, hM⟩ := exists_SL2_with_trace τ
  have hΔ_props : IsUnit (traceDiscriminant M) ∧
      (if wantSq then IsSquare (traceDiscriminant M) else ¬ IsSquare (traceDiscriminant M)) := by
    have hD : traceDiscriminant M = τ ^ 2 - 4 := by simp [traceDiscriminant, SL2.tr, hM]
    rw [hD]
    cases wantSq
    · exact ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn_ne), hn_nsq⟩
    · exact ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hs_ne), hs_sq⟩
  have hne : (T.edge e).1 ≠ (T.edge e).2 := T.edge_fst_ne_snd e
  by_cases hf1 : T.IsFree (T.edge e).1
  · let fixed2 : SL K :=
      if T.IsFree (T.edge e).2 then 1 else σ (zonedFixedWord T b (T.edge e).2)
    let target : Fin (T.genus + 1) → SL K :=
      fun v => if v = (T.edge e).1 then M * fixed2 else 1
    refine ⟨target, ?_⟩
    have hv1 : (if T.IsFree (T.edge e).1 then target (T.edge e).1
        else σ (zonedFixedWord T b (T.edge e).1)) = M * fixed2 := by simp [hf1, target]
    have hv2 : (if T.IsFree (T.edge e).2 then target (T.edge e).2
        else σ (zonedFixedWord T b (T.edge e).2)) = fixed2 := by
      by_cases hf2 : T.IsFree (T.edge e).2 <;> simp [hf2, fixed2, target, hne.symm]
    dsimp only; rw [hv1, hv2, mul_inv_cancel_right]; exact hΔ_props
  · have hf2 : T.IsFree (T.edge e).2 := fun hfix2 => he ⟨not_not.mp hf1, hfix2⟩
    let fixed1 : SL K := σ (zonedFixedWord T b (T.edge e).1)
    let target : Fin (T.genus + 1) → SL K :=
      fun v => if v = (T.edge e).2 then M⁻¹ * fixed1 else 1
    refine ⟨target, ?_⟩
    have hv1 : (if T.IsFree (T.edge e).1 then target (T.edge e).1
        else σ (zonedFixedWord T b (T.edge e).1)) = fixed1 := by simp [hf1, fixed1]
    have hv2 : (if T.IsFree (T.edge e).2 then target (T.edge e).2
        else σ (zonedFixedWord T b (T.edge e).2)) = M⁻¹ * fixed1 := by simp [hf2, target]
    dsimp only; rw [hv1, hv2, show fixed1 * (M⁻¹ * fixed1)⁻¹ = M by group]; exact hΔ_props

/-- Pair-of-edges finite-field target assignment on free vertices: achieves nonzero `Δ₁ * Δ₂`
that is a square iff `wantSq₂ = true` on any two distinct non-cycle edges of triangle `P`. -/
theorem exists_pairEdge_target {K : Type*} [Field K] [Finite K]
    (hchar : ringChar K ≠ 2) (hsize : 4 ≤ Nat.card K)
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (T : ZonedTriangulation) [DecidablePred T.IsFree] (b : Fin 2)
    (σ : (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc →* SL K)
    (z : Fin 2 → Kˣ)
    (hz : ∀ c : Fin 2, (σ (knotCycleMeridian b c)).val.charpoly.IsRoot (z c : K))
    (hord : ∀ c : Fin 2, T.maxCyclePowerDiff < orderOf (z c ^ 2))
    (P : Fin (2 * T.genus - 2)) {t₁ t₂ : Fin 3} (hne : t₁ ≠ t₂)
    (h1 : ¬ T.IsCycleEdge (T.pants P t₁)) (h2 : ¬ T.IsCycleEdge (T.pants P t₂))
    (wantSq₂ : Bool) :
    ∃ target : Fin (T.genus + 1) → SL K,
      let val v := if T.IsFree v then target v else σ (zonedFixedWord T b v)
      let Δ₁ := traceDiscriminant
        (val (T.edge (T.pants P t₁)).1 * (val (T.edge (T.pants P t₁)).2)⁻¹)
      let Δ₂ := traceDiscriminant
        (val (T.edge (T.pants P t₂)).1 * (val (T.edge (T.pants P t₂)).2)⁻¹)
      IsUnit (Δ₁ * Δ₂) ∧ (if wantSq₂ then IsSquare (Δ₁ * Δ₂) else ¬ IsSquare (Δ₁ * Δ₂)) := by
  let : Fintype K := Fintype.ofFinite K
  have : NeZero (2 : K) := ⟨Ring.two_ne_zero hchar⟩
  have hlt : 3 < Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using Nat.lt_of_succ_le hsize
  obtain ⟨s, n, ⟨hs_ne, hs_sq⟩, ⟨hn_ne, hn_nsq⟩⟩ := exists_split_nonsplit_traces hchar hlt
  let τ₁ : K := s
  let τ₂ : K := if wantSq₂ then s else n
  have hprod_props : IsUnit ((τ₁ ^ 2 - 4) * (τ₂ ^ 2 - 4)) ∧
      (if wantSq₂ then IsSquare ((τ₁ ^ 2 - 4) * (τ₂ ^ 2 - 4))
        else ¬ IsSquare ((τ₁ ^ 2 - 4) * (τ₂ ^ 2 - 4))) := by
    cases wantSq₂
    · exact ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hs_ne) (sub_ne_zero.mpr hn_ne)),
        not_isSquare_mul_of_isSquare_ne_zero hs_sq (sub_ne_zero.mpr hs_ne) hn_nsq⟩
    · exact ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hs_ne) (sub_ne_zero.mpr hs_ne)),
        hs_sq.mul hs_sq⟩
  obtain ⟨a, bb, cc, t₃, hab, hbc, hac, he1, he2, he3⟩ := triangle_pair_decomp T P hne
  suffices ∃ target : Fin (T.genus + 1) → SL K,
      let val v := if T.IsFree v then target v else σ (zonedFixedWord T b v)
      (val a * (val bb)⁻¹).val.trace = τ₁ ∧ (val a * (val cc)⁻¹).val.trace = τ₂ by
    obtain ⟨target, htr1, htr2⟩ := this
    refine ⟨target, ?_⟩
    let val v := if T.IsFree v then target v else σ (zonedFixedWord T b v)
    have hD1 : traceDiscriminant
        (val (T.edge (T.pants P t₁)).1 * (val (T.edge (T.pants P t₁)).2)⁻¹) = τ₁ ^ 2 - 4 := by
      rw [traceDiscriminant_edge_sym2 val he1]
      change (val a * (val bb)⁻¹).val.trace ^ 2 - 4 = τ₁ ^ 2 - 4; rw [htr1]
    have hD2 : traceDiscriminant
        (val (T.edge (T.pants P t₂)).1 * (val (T.edge (T.pants P t₂)).2)⁻¹) = τ₂ ^ 2 - 4 := by
      rw [traceDiscriminant_edge_sym2 val he2]
      change (val a * (val cc)⁻¹).val.trace ^ 2 - 4 = τ₂ ^ 2 - 4; rw [htr2]
    dsimp only; rw [hD1, hD2]; exact hprod_props
  obtain ⟨M₁, hM₁⟩ := exists_SL2_with_trace τ₁
  obtain ⟨M₂, hM₂⟩ := exists_SL2_with_trace τ₂
  by_cases hfb : T.IsFree bb <;> by_cases hfc : T.IsFree cc
  · let valA : SL K := if T.IsFree a then 1 else σ (zonedFixedWord T b a)
    let target : Fin (T.genus + 1) → SL K := fun v =>
      if v = bb then M₁⁻¹ * valA else if v = cc then M₂⁻¹ * valA else 1
    refine ⟨target, ?_, ?_⟩
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = valA := by
        by_cases hfa : T.IsFree a <;> simp [hfa, valA, target, hab, hac]
      have hvb : (if T.IsFree bb then target bb else σ (zonedFixedWord T b bb)) =
          M₁⁻¹ * valA := by simp [hfb, target]
      rw [hva, hvb, show valA * (M₁⁻¹ * valA)⁻¹ = M₁ by group, hM₁]
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = valA := by
        by_cases hfa : T.IsFree a <;> simp [hfa, valA, target, hab, hac]
      have hvc : (if T.IsFree cc then target cc else σ (zonedFixedWord T b cc)) =
          M₂⁻¹ * valA := by simp [hfc, target, hbc.symm]
      rw [hva, hvc, show valA * (M₂⁻¹ * valA)⁻¹ = M₂ by group, hM₂]
  · have hfa : T.IsFree a := by
      intro hfixa; apply h2
      rcases Sym2.eq_iff.mp he2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨h1' ▸ hfixa, h2' ▸ not_not.mp hfc⟩
      · exact ⟨h1' ▸ not_not.mp hfc, h2' ▸ hfixa⟩
    let valC : SL K := σ (zonedFixedWord T b cc)
    let target : Fin (T.genus + 1) → SL K := fun v =>
      if v = a then M₂ * valC else if v = bb then M₁⁻¹ * (M₂ * valC) else 1
    refine ⟨target, ?_, ?_⟩
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = M₂ * valC := by
        simp [hfa, target]
      have hvb : (if T.IsFree bb then target bb else σ (zonedFixedWord T b bb)) =
          M₁⁻¹ * (M₂ * valC) := by simp [hfb, target, hab.symm]
      rw [hva, hvb, show M₂ * valC * (M₁⁻¹ * (M₂ * valC))⁻¹ = M₁ by group, hM₁]
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = M₂ * valC := by
        simp [hfa, target]
      have hvc : (if T.IsFree cc then target cc else σ (zonedFixedWord T b cc)) = valC := by
        simp [hfc, valC]
      rw [hva, hvc, mul_inv_cancel_right, hM₂]
  · have hfa : T.IsFree a := by
      intro hfixa; apply h1
      rcases Sym2.eq_iff.mp he1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨h1' ▸ hfixa, h2' ▸ not_not.mp hfb⟩
      · exact ⟨h1' ▸ not_not.mp hfb, h2' ▸ hfixa⟩
    let valB : SL K := σ (zonedFixedWord T b bb)
    let target : Fin (T.genus + 1) → SL K := fun v =>
      if v = a then M₁ * valB else if v = cc then M₂⁻¹ * (M₁ * valB) else 1
    refine ⟨target, ?_, ?_⟩
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = M₁ * valB := by
        simp [hfa, target]
      have hvb : (if T.IsFree bb then target bb else σ (zonedFixedWord T b bb)) = valB := by
        simp [hfb, valB]
      rw [hva, hvb, mul_inv_cancel_right, hM₁]
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) = M₁ * valB := by
        simp [hfa, target]
      have hvc : (if T.IsFree cc then target cc else σ (zonedFixedWord T b cc)) =
          M₂⁻¹ * (M₁ * valB) := by simp [hfc, target, hac.symm]
      rw [hva, hvc, show M₁ * valB * (M₂⁻¹ * (M₁ * valB))⁻¹ = M₂ by group, hM₂]
  · have hfa : T.IsFree a := by
      intro hfixa; apply h1
      rcases Sym2.eq_iff.mp he1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨h1' ▸ hfixa, h2' ▸ not_not.mp hfb⟩
      · exact ⟨h1' ▸ not_not.mp hfb, h2' ▸ hfixa⟩
    have hcyc3 : T.IsCycleEdge (T.pants P t₃) := by
      rcases Sym2.eq_iff.mp he3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨h1' ▸ not_not.mp hfb, h2' ▸ not_not.mp hfc⟩
      · exact ⟨h1' ▸ not_not.mp hfc, h2' ▸ not_not.mp hfb⟩
    obtain ⟨c₀, k₁, k₂, hr1, hr2, hk_ne⟩ := T.isCycleEdge_spec hcyc3
    have hroles : ∃ k_b k_c : ℤ, T.role bb = .cycle c₀ k_b ∧ T.role cc = .cycle c₀ k_c ∧
        k_b ≠ k_c := by
      rcases Sym2.eq_iff.mp he3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨k₁, k₂, h1' ▸ hr1, h2' ▸ hr2, hk_ne⟩
      · exact ⟨k₂, k₁, h2' ▸ hr2, h1' ▸ hr1, hk_ne.symm⟩
    obtain ⟨k_b, k_c, hrb, hrc, hkbc⟩ := hroles
    let D : SL K := σ (zonedFixedWord T b bb) * (σ (zonedFixedWord T b cc))⁻¹
    have hD_eq : D = σ (knotCycleMeridian b c₀) ^ (k_b - k_c) := by
      dsimp only [D]
      rw [zonedFixedWord_cycle T b hrb, zonedFixedWord_cycle T b hrc,
        map_zpow, map_zpow, _root_.zpow_sub]
    have hD_root : D.val.charpoly.IsRoot ((z c₀ ^ (k_b - k_c) : Kˣ) : K) := by
      rw [hD_eq]
      exact charpoly_isRoot_zpow (σ (knotCycleMeridian b c₀)) (z c₀) (hz c₀) (k_b - k_c)
    have hD_reg : ((z c₀ ^ (k_b - k_c) : Kˣ) : K) ^ 2 ≠ 1 :=
      zpow_sq_ne_one_of_lt_orderOf (z c₀) (sub_ne_zero.mpr hkbc)
        (lt_of_le_of_lt (T.natAbs_sub_le_maxCyclePowerDiff hrb hrc) (hord c₀))
    obtain ⟨X, hX₁, hX₂⟩ := exists_SL2_trace_pair_of_unit_root hD_root hD_reg τ₁ τ₂
    let target : Fin (T.genus + 1) → SL K := fun v =>
      if v = a then X * σ (zonedFixedWord T b bb) else 1
    refine ⟨target, ?_, ?_⟩
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) =
          X * σ (zonedFixedWord T b bb) := by simp [hfa, target]
      have hvb : (if T.IsFree bb then target bb else σ (zonedFixedWord T b bb)) =
          σ (zonedFixedWord T b bb) := by simp [hfb]
      rw [hva, hvb, mul_inv_cancel_right, hX₁]
    · dsimp only
      have hva : (if T.IsFree a then target a else σ (zonedFixedWord T b a)) =
          X * σ (zonedFixedWord T b bb) := by simp [hfa, target]
      have hvc : (if T.IsFree cc then target cc else σ (zonedFixedWord T b cc)) =
          σ (zonedFixedWord T b cc) := by simp [hfc]
      rw [hva, hvc, mul_assoc, hX₂]

/-- Test specification for a single test index `idx : KnotBarTestIdx T` on `val`. -/
def KnotBarTestIdx.Spec {K : Type*} [Field K] {T : ZonedTriangulation}
    (val : Fin (T.genus + 1) → SL K) : KnotBarTestIdx T → Prop
  | .singleEdge e wantSq =>
    ¬ T.IsCycleEdge e →
      let Δ := traceDiscriminant (val (T.edge e).1 * (val (T.edge e).2)⁻¹)
      IsUnit Δ ∧ (if wantSq then IsSquare Δ else ¬ IsSquare Δ)
  | .pairEdge P t₁ t₂ wantSq₂ =>
    t₁ ≠ t₂ → ¬ T.IsCycleEdge (T.pants P t₁) → ¬ T.IsCycleEdge (T.pants P t₂) →
      let Δ₁ := traceDiscriminant
        (val (T.edge (T.pants P t₁)).1 * (val (T.edge (T.pants P t₁)).2)⁻¹)
      let Δ₂ := traceDiscriminant
        (val (T.edge (T.pants P t₂)).1 * (val (T.edge (T.pants P t₂)).2)⁻¹)
      IsUnit (Δ₁ * Δ₂) ∧ (if wantSq₂ then IsSquare (Δ₁ * Δ₂) else ¬ IsSquare (Δ₁ * Δ₂))

/-- Assemble one finite-field target family across all `KnotBarTestIdx T` tests. -/
theorem exists_testIdx_targets {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {T : ZonedTriangulation} [DecidablePred T.IsFree] (b : Fin 2)
    {m : ℕ} (eIdx : KnotBarTestIdx T ≃ Fin m)
    {E : Fin m → Type*} [∀ j, Field (E j)] [∀ j, Finite (E j)]
    (hcharE : ∀ j, ringChar (E j) ≠ 2) (hsizeE : ∀ j, 4 ≤ Nat.card (E j))
    (σE : ∀ j, (satelliteBarGroups p₁ p₂ hp₁ hp₂).H b.castSucc →* SL (E j))
    (zE : ∀ j, Fin 2 → (E j)ˣ)
    (hzE : ∀ j c, (σE j (knotCycleMeridian b c)).val.charpoly.IsRoot (zE j c : E j))
    (hordE : ∀ j c, T.maxCyclePowerDiff < orderOf (zE j c ^ 2)) :
    ∃ target : ∀ j : Fin m, Fin (T.genus + 1) → SL (E j),
      ∀ idx : KnotBarTestIdx T,
        idx.Spec (fun v =>
          if T.IsFree v then target (eIdx idx) v else σE (eIdx idx) (zonedFixedWord T b v)) := by
  have hex (j : Fin m) :
      ∃ tgt : Fin (T.genus + 1) → SL (E j),
        (eIdx.symm j).Spec (fun v =>
          if T.IsFree v then tgt v else σE j (zonedFixedWord T b v)) := by
    cases eIdx.symm j with
    | singleEdge e wantSq =>
      by_cases he : T.IsCycleEdge e
      · exact ⟨fun _ => 1, fun h => (h he).elim⟩
      · obtain ⟨tgt, htgt⟩ := exists_singleEdge_target (hcharE j) (hsizeE j) T b (σE j) e he wantSq
        exact ⟨tgt, fun _ => htgt⟩
    | pairEdge P t₁ t₂ wantSq₂ =>
      by_cases hcond : t₁ ≠ t₂ ∧ ¬ T.IsCycleEdge (T.pants P t₁) ∧ ¬ T.IsCycleEdge (T.pants P t₂)
      · obtain ⟨tgt, htgt⟩ := exists_pairEdge_target (hcharE j) (hsizeE j) T b (σE j)
          (zE j) (hzE j) (hordE j) P hcond.1 hcond.2.1 hcond.2.2 wantSq₂
        exact ⟨tgt, fun _ _ _ => htgt⟩
      · exact ⟨fun _ => 1, fun hne h1 h2 => (hcond ⟨hne, h1, h2⟩).elim⟩
  obtain ⟨target, htarget⟩ := Classical.axiomOfChoice hex
  refine ⟨target, fun idx => ?_⟩
  simpa only [Equiv.symm_apply_apply] using htarget (eIdx idx)

end TestTargets

/-! ### 3. Geometric constant compositum model -/

section GeometricCompositum

private theorem isFunctionField_of_algEquiv_local {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (hF : TauCeti.IsFunctionField k F) (e : F ≃ₐ[k] F') :
    TauCeti.IsFunctionField k F' := by
  obtain ⟨x, hx, hfin⟩ := hF
  have hx' : Transcendental k (e x) := fun halg =>
    hx ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp halg)
  refine ⟨e x, hx', ?_⟩
  let : Module k⟮x⟯ F := Algebra.toModule
  have : FiniteDimensional k⟮x⟯ F := hfin
  let eSub : k⟮x⟯ ≃ₐ[k] k⟮e x⟯ :=
    (k⟮x⟯.equivMap e.toAlgHom).trans
      (IntermediateField.equivOfEq (by simp [IntermediateField.adjoin_map]))
  let φ : F →ₛₗ[eSub.toRingHom] F' :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun c y => by
        change e ((c : F) * y) = (eSub c : F') * e y
        rw [map_mul]; rfl }
  have : RingHomSurjective eSub.toRingHom := ⟨eSub.surjective⟩
  exact Module.Finite.of_surjective φ e.surjective

/-- Construct a geometric compositum `G` of a function field `F / B` with `AlgebraicClosure B`,
presenting `F` as an intermediate field `Cfield` fraction ring of `Cring`. -/
theorem exists_geometric_compositum_for_slice
    {B Cring F : Type} [Field B] [CommRing Cring] [Algebra B Cring]
    [Field F] [Algebra B F] [Algebra Cring F] [IsScalarTower B Cring F] [IsFractionRing Cring F]
    (hF : TauCeti.IsFunctionField B F) (hex : IsIntegrallyClosedIn B F) :
    ∃ (G : Type) (_ : Field G) (_ : Algebra B G) (_ : Algebra (AlgebraicClosure B) G)
      (_ : IsScalarTower B (AlgebraicClosure B) G)
      (Cfield : IntermediateField B G)
      (_ : Algebra Cring Cfield) (_ : IsScalarTower B Cring Cfield)
      (_ : IsFractionRing Cring Cfield),
      TauCeti.IsFunctionField B Cfield ∧ IsIntegrallyClosedIn B Cfield ∧
      TauCeti.constantCompositum Cfield (AlgebraicClosure B) G = ⊤ := by
  let Ω := AlgebraicClosure F
  let jL : AlgebraicClosure B →ₐ[B] Ω := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure B) Ω := jL.toRingHom.toAlgebra
  have : IsScalarTower B (AlgebraicClosure B) Ω :=
    IsScalarTower.of_algebraMap_eq fun b => (jL.commutes b).symm
  let Gsub : IntermediateField F Ω := TauCeti.constantCompositum F (AlgebraicClosure B) Ω
  let G := (Gsub : Type)
  let : Algebra F G := Gsub.algebra
  let : Algebra B G := ((algebraMap F G).comp (algebraMap B F)).toAlgebra
  have : IsScalarTower B F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jG : AlgebraicClosure B →ₐ[B] G :=
    { toFun := fun x => ⟨jL x, TauCeti.algebraMap_mem_constantCompositum F (AlgebraicClosure B) Ω x⟩
      map_one' := Subtype.ext jL.map_one
      map_mul' := fun x y => Subtype.ext (jL.map_mul x y)
      map_zero' := Subtype.ext jL.map_zero
      map_add' := fun x y => Subtype.ext (jL.map_add x y)
      commutes' := fun b => Subtype.ext (jL.commutes b) }
  let : Algebra (AlgebraicClosure B) G := jG.toRingHom.toAlgebra
  have : IsScalarTower B (AlgebraicClosure B) G :=
    IsScalarTower.of_algebraMap_eq fun b => (jG.commutes b).symm
  have : IsScalarTower (AlgebraicClosure B) G Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fFG : F →ₐ[B] G := IsScalarTower.toAlgHom B F G
  let Cfield : IntermediateField B G := fFG.fieldRange
  let eF : F ≃ₐ[B] Cfield := AlgEquiv.ofInjectiveField fFG
  let : Algebra Cring Cfield := (eF.toRingHom.comp (algebraMap Cring F)).toAlgebra
  have : IsScalarTower B Cring Cfield :=
    IsScalarTower.of_algebraMap_eq fun b => by
      change algebraMap B Cfield b = eF (algebraMap Cring F (algebraMap B Cring b))
      rw [← IsScalarTower.algebraMap_apply B Cring F b, eF.commutes]
  have hFrac : IsFractionRing Cring Cfield := by
    let eC : F ≃ₐ[Cring] Cfield := AlgEquiv.ofCommutes (R := Cring) eF.toRingEquiv fun _ => rfl
    exact IsFractionRing.of_algEquiv eC
  have hFC : TauCeti.IsFunctionField B Cfield := isFunctionField_of_algEquiv_local hF eF
  have hexC : IsIntegrallyClosedIn B Cfield := eF.isIntegrallyClosedIn.mp hex
  have hGtop : TauCeti.constantCompositum F (AlgebraicClosure B) G = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff F (AlgebraicClosure B) Ω Gsub).mpr rfl
  have hrange : (algebraMap Cfield G).range = (algebraMap F G).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; obtain ⟨z, hz⟩ := y.property; exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩; exact ⟨⟨fFG z, ⟨z, rfl⟩⟩, rfl⟩
  have hgeom : TauCeti.constantCompositum Cfield (AlgebraicClosure B) G = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff_of_range_eq F (AlgebraicClosure B) G hrange).mpr hGtop
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    Cfield, inferInstance, inferInstance, hFrac, hFC, hexC, hgeom⟩

end GeometricCompositum

end ExoticS4.Characters
