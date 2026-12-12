module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # The trace coordinates of the two bar-45 theta pants (X l.1619–1629) -/

@[expose] public section

open Set Algebra
open scoped Matrix

namespace ExoticS4.Characters

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Recovering an independent finite family algebraically from the same number
of coordinates forces the new family to be independent (X l.1624–1628). -/
private theorem independent_of_recovery {ι : Type*} [Finite ι] {x y : ι → K}
    (hx : AlgebraicIndependent F x)
    (hr : ∀ i, IsAlgebraic (adjoin F (range y)) (x i)) : AlgebraicIndependent F y := by
  let M := AlgebraicIndependent.matroid F K
  have hi : M.Indep (range x) := (algebraicIndependent_subtype_range hx.injective).mpr hx
  have hsub : range x ⊆ M.closure (range y) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact hr i
  have hle : ENat.card ι ≤ M.eRk (range y) := by
    rw [← hx.injective.encard_range, ← hi.eRk_eq_encard, ← M.eRk_closure_eq (range y)]
    exact M.eRk_mono hsub
  have hu : (range y).encard ≤ ENat.card ι := by
    simpa only [image_univ, encard_univ] using encard_image_le y (univ : Set ι)
  have he := hu.antisymm (hle.trans (M.eRk_le_encard _))
  have hj : Function.Injective y := injOn_univ.mp (finite_univ.injOn_of_encard_image_eq
    (by simpa only [image_univ, encard_univ] using he))
  have ⟨B, hB⟩ := M.exists_isBasis (range y)
  have hf := hB.isRkFinite_of_finite ((finite_range y).subset hB.subset)
  exact (algebraicIndependent_subtype_range hj).mp (hf.indep_of_encard_le_eRk (hu.trans hle))

private theorem algebraic_coord {ι : Type*} (y : ι → K) (i : ι) :
    IsAlgebraic (adjoin F (range y)) (y i) :=
  isAlgebraic_algebraMap (A := K) (⟨y i, subset_adjoin ⟨i, rfl⟩⟩ : adjoin F (range y))

open SL2

/-- The actual theta traces are independent as soon as the two self traces
and the external commutator trace are independent. The Fricke identity is
valid in either characteristic (X l.1623–1627). -/
theorem thetaTraces_independent (a b : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : AlgebraicIndependent F ![tr a, tr b, tr (a * b * a⁻¹ * b⁻¹)]) :
    AlgebraicIndependent F ![tr a, tr b, tr (a * b⁻¹)] := by
  let y := ![tr a, tr b, tr (a * b⁻¹)]
  let S := adjoin F (range y)
  have ha : IsAlgebraic S (tr a) := algebraic_coord y 0
  have hb : IsAlgebraic S (tr b) := algebraic_coord y 1
  have hd : IsAlgebraic S (tr (a * b⁻¹)) := algebraic_coord y 2
  have hc : IsAlgebraic S (tr (a * b)) :=
    (show tr (a * b) = tr a * tr b - tr (a * b⁻¹) by rw [tr_mul_inv]; ring) ▸
      (ha.mul hb).sub hd
  apply independent_of_recovery h
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · change IsAlgebraic S (tr (a * b * a⁻¹ * b⁻¹))
    rw [trace_commutator]
    exact ((((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)).sub ((ha.mul hb).mul hc)).sub
      (isAlgebraic_natCast (R := S) (A := K) 2)

/-- Squaring the three coordinates preserves their independence, and hence
every prescribed nonzero polynomial in the squared traces stays nonzero
(X l.1471–1473, 1626–1629). -/
theorem independent_thetaSquares {x : Fin 3 → K} (h : AlgebraicIndependent F x) :
    AlgebraicIndependent F (fun i => x i ^ 2) :=
  independent_of_recovery h fun i => IsAlgebraic.of_pow (by decide : 0 < 2)
    (algebraic_coord (fun j => x j ^ 2) i)

/-- Any choices of the three eigenvalue ratios are algebraically independent
when the squared traces are. The equality of a squared trace with
`r + r⁻¹ + 2` works over arbitrary coefficient fields (X l.1627–1629). -/
theorem independent_thetaRatios {x r : Fin 3 → K} (h : AlgebraicIndependent F x)
    (he : ∀ i, x i = r i + (r i)⁻¹ + 2) : AlgebraicIndependent F r :=
  independent_of_recovery h fun i => he i ▸
    ((algebraic_coord r i).add (algebraic_coord r i).inv).add (isAlgebraic_natCast _)

/-- A nontrivial Laurent monomial in independent theta ratios is transcendental
over the constants. This is the multiplicative criterion of X l.1464–1469,
1627–1629 for either choice of eigenvalue on each cuff. -/
theorem thetaRatioMonomial_transcendental {r : Fin 3 → K} (h : AlgebraicIndependent F r)
    (e : Fin 3 → ℤ) (he : e ≠ 0) : Transcendental F (∏ i, r i ^ e i) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.mp he
  let S := adjoin F (r '' ({j}ᶜ : Set (Fin 3)))
  have ht : Transcendental S (r j) := h.transcendental_adjoin (by simp)
  let T := Subalgebra.algebraicClosure S K
  have hr (i : Fin 3) (hi : i ≠ j) : IsAlgebraic S (r i) :=
    isAlgebraic_algebraMap (A := K) (⟨r i, subset_adjoin ⟨i, hi, rfl⟩⟩ : S)
  have hpow (i : Fin 3) (hi : i ≠ j) : r i ^ e i ∈ T := by
    change IsAlgebraic S (r i ^ e i)
    cases e i with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (hr i hi).pow n
    | negSucc n => simpa only [zpow_negSucc] using ((hr i hi).pow (n + 1)).inv
  have hp : (∏ i ∈ Finset.univ.erase j, r i ^ e i) ∈ T :=
    T.prod_mem (fun i hi => hpow i (Finset.mem_erase.mp hi).1)
  have hn : (∏ i ∈ Finset.univ.erase j, r i ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (h.transcendental i).ne_zero)
  intro halg
  have hall : IsAlgebraic S (∏ i, r i ^ e i) := halg.extendScalars (algebraMap F S).injective
  have hjpow : IsAlgebraic S (r j ^ e j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => r i ^ e i) (Finset.mem_univ j)] at hall
    simpa only [mul_assoc, mul_inv_cancel₀ hn, mul_one] using
      hall.mul (show IsAlgebraic S _ from hp).inv
  cases hz : e j with
  | ofNat n =>
    have hn : n ≠ 0 := fun he => hj (by simpa [he] using hz)
    rw [hz, Int.ofNat_eq_natCast, zpow_natCast] at hjpow
    exact ht (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) hjpow)
  | negSucc n =>
    rw [hz, zpow_negSucc] at hjpow
    exact ht (IsAlgebraic.of_pow (Nat.succ_pos n) (IsAlgebraic.inv_iff.mp hjpow))

end ExoticS4.Characters
