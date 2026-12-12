module

public import ExoticS4.Paper.Characters.TranscendentalDensity
public import ExoticS4.Paper.Handles.CuffMarking
public import ExoticS4.Paper.Handles.TraceCharts
public import Mathlib.LinearAlgebra.Trace

/-! # Constant cuff holonomies on the localized pants chart -/

@[expose] public section

namespace ExoticS4.Handles

open Matrix Characters

variable {K : Type*} [Field K]

private theorem trace_eq_zero_of_exchanges_lines (g : Matrix (Fin 2) (Fin 2) K)
    {v w : Fin 2 → K} (h : LinearIndependent K ![v, w])
    {a b : K} (hv : g *ᵥ v = a • w) (hw : g *ᵥ w = b • v) :
    g.trace = 0 := by
  classical
  let basis := basisOfPiSpaceOfLinearIndependent h
  rw [← Matrix.trace_mulVecLin_eq, LinearMap.trace_eq_matrix_trace K basis, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, basis, coe_basisOfPiSpaceOfLinearIndependent, hv, hw]
  change a * basis.repr w 0 + b * basis.repr v 1 = 0
  have hvb : v = basis 0 := (congrFun (coe_basisOfPiSpaceOfLinearIndependent h) 0).symm
  have hwb : w = basis 1 := (congrFun (coe_basisOfPiSpaceOfLinearIndependent h) 1).symm
  simp [hvb, hwb]

/-- A constant holonomy of finite order has algebraic squared trace over any
coefficient field, in particular in good odd characteristic (X l.5615–5618). -/
theorem isAlgebraic_sqTrace_of_isOfFinOrder {F : Type*} [Field F] [Algebra F K]
    [IsAlgClosed K] {g : SpecialLinearGroup (Fin 2) K} (h : IsOfFinOrder g) :
    IsAlgebraic F (SL2.tr g ^ 2) := by
  obtain ⟨n, hn, hg⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have htr : IsIntegral F (SL2.tr g) := (isIntegral_tr_of_pow_eq_one hn hg).tower_top
  exact (htr.pow 2).isAlgebraic

/-- The localized squared-trace divisor excludes a common invariant line
for any determinant-one lift of the two pants generators (X l.5514–5519). -/
theorem not_isReduciblePair_of_pants_divisor_ne_zero {K : Type} [Field K]
    (a b : SpecialLinearGroup (Fin 2) K)
    (h : (SL2.tr a ^ 2 + SL2.tr b ^ 2 + SL2.tr (a * b) ^ 2 - 4) ^ 2 -
        SL2.tr a ^ 2 * SL2.tr b ^ 2 * SL2.tr (a * b) ^ 2 ≠ 0) :
    ¬ IsReduciblePair a.val b.val := by
  intro hr
  apply h
  rw [pants_reducibility]
  apply mul_eq_zero.mpr ∘ Or.inl
  have hcomm := trace_commutator_eq_two_of_reducible hr
  rw [SL2.trace_commutator] at hcomm
  linear_combination hcomm

/-- An irreducible pair with one transcendental squared trace and a second nonzero
trace is dense. This includes the companion meridian and axis of X l.1202–1204. -/
theorem zariski_dense_of_transcendental_nonzero {F : Type*} [Field F] [Algebra F K]
    [IsAlgClosed K] (a b : SpecialLinearGroup (Fin 2) K)
    (hirr : ¬ IsReduciblePair a.val b.val)
    (ha : Transcendental F (SL2.tr a ^ 2)) (hb : SL2.tr b ≠ 0)
    (P : MvPolynomial (Fin 2 × Fin 2) K)
    (hP : ∀ g ∈ Subgroup.closure {a, b},
      MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0 := by
  have hma : a ∈ Subgroup.closure ({a, b} : Set _) := Subgroup.subset_closure (by simp)
  have hmb : b ∈ Subgroup.closure ({a, b} : Set _) := Subgroup.subset_closure (by simp)
  apply TranscendentalDensity.zariski_dense_of_regular_infinite_order
    (Subgroup.closure {a, b}) hma _ _ _ _ P hP g
  · intro he
    exact ha (he ▸ (isAlgebraic_natCast (R := F) (A := K) 4))
  · exact fun h => ha (isAlgebraic_sqTrace_of_isOfFinOrder h)
  · rintro ⟨v, hv, h⟩
    exact hirr ⟨v, hv, h a hma, h b hmb⟩
  · rintro ⟨v, w, hlin, h⟩
    have fixes (z : SpecialLinearGroup (Fin 2) K) (hz : z ∈ Subgroup.closure ({a, b} : Set _))
        (ht : SL2.tr z ≠ 0) : ∃ c : K, z.val *ᵥ v = c • v := by
      refine ((h z hz).resolve_right ?_).1
      rintro ⟨⟨c, hc⟩, d, hd⟩
      exact ht (trace_eq_zero_of_exchanges_lines z.val hlin hc hd)
    exact hirr ⟨v, hlin.ne_zero 0, fixes a hma (fun ht => ha.ne_zero (by simp [ht])), fixes b hmb hb⟩

/-- On the constant pants chart, irreducibility and squared cuff traces
transcendental over the subfield `F` imply the polynomial density test for
determinant-one lifts over the algebraically closed field `K`. The first trace
gives a regular element of infinite order. Both traces rule out swapping the
lines of an invariant pair. This criterion requires no characteristic restriction
(X l.1195–1207, 1529–1535, 5615–5619). -/
theorem zariski_dense_constant_cuffs {F : Type*} [Field F] [Algebra F K]
    [IsAlgClosed K] (a b : SpecialLinearGroup (Fin 2) K)
    (hirr : ¬ IsReduciblePair a.val b.val)
    (ha : Transcendental F (SL2.tr a ^ 2)) (hb : Transcendental F (SL2.tr b ^ 2))
    (P : MvPolynomial (Fin 2 × Fin 2) K)
    (hP : ∀ g ∈ Subgroup.closure {a, b},
      MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (g : SpecialLinearGroup (Fin 2) K) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0 :=
  zariski_dense_of_transcendental_nonzero a b hirr ha
    (fun ht => hb.ne_zero (by simp [ht])) P hP g

end ExoticS4.Handles

namespace ExoticS4

open Matrix Characters

/-- The two oriented words of a face of the pin's narrow marking generate a
dense constant pair over the algebraic closure of the characteristic-zero pin field
(X l.1456–1473, 5615–5619). -/
theorem NarrowMarking.zariski_dense_constant_cuffs {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹) :
    let K := AlgebraicClosure k
    let σ := (SpecialLinearGroup.map (algebraMap k K)).comp ρ
    ∀ f : MvPolynomial (Fin 2 × Fin 2) K,
    (∀ g ∈ Subgroup.closure {σ u, σ v},
      MvPolynomial.eval (fun ij => g.val ij.1 ij.2) f = 0) →
    ∀ g : SpecialLinearGroup (Fin 2) K, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) f = 0 := by
  intro K σ f hf g
  have hmap (w : B.H i) : (σ w).val.trace = algebraMap k K (ρ w).val.trace :=
    (AddMonoidHom.map_trace (algebraMap k K) (ρ w).val).symm
  have htrace (t : Fin 3) (w : B.H i)
      (h : M.cuff (M.pants P t) = w ∨ M.cuff (M.pants P t) = w⁻¹) :
      Transcendental ℚ (SL2.tr (σ w) ^ 2) := by
    change Transcendental ℚ ((σ w).val.trace ^ 2)
    rw [hmap, ← map_pow, transcendental_algebraMap_iff (algebraMap k K).injective]
    change Transcendental ℚ (SL2.tr (ρ w) ^ 2)
    rcases h with h | h <;>
      simpa only [h, map_inv, SL2.tr_inv] using
        (show Transcendental ℚ (SL2.tr (ρ (M.cuff (M.pants P t))) ^ 2) from
          M.transcendental_sq_trace P t)
  exact Handles.zariski_dense_constant_cuffs (σ u) (σ v)
    (M.irreducible_cuff_pair P hu hv hw) (htrace 0 u hu) (htrace 1 v hv) f hf g

end ExoticS4
