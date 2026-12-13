module

public import ExoticS4.Paper.Characters.DistinctFieldSpecialization
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable

/-!
# Meridian eigenbases over the cycle-face test fields

The opened pin retains a unit eigenvalue of each common meridian. At a test
where its square differs from one, this eigenvalue orders a determinant-one
eigenbasis over the test field itself (X l.1523–1536, 1567–1577).
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open Matrix Polynomial
open scoped MatrixGroups

/-- Diagonalize a split regular meridian in its given eigenvalue order, with
a change of basis of determinant one over the original coefficient field. -/
theorem exists_SL2_conj_diagonal_of_unit_root {K : Type*} [Field K] (M : SL(2, K))
    (z : Kˣ) (hz : M.val.charpoly.IsRoot (z : K)) (hreg : (z : K) ^ 2 ≠ 1) :
    ∃ P : SL(2, K), (P * M * P⁻¹).val = !![(z : K), 0; 0, (z : K)⁻¹] := by
  have root (x : K) : M.val.charpoly.IsRoot x ↔ x ^ 2 - M.val.trace * x + 1 = 0 := by
    simp only [IsRoot.def, charpoly_fin_two, M.property, eval_add, eval_sub, eval_pow,
      eval_X, eval_mul, eval_C]
  have h := (root _).mp hz
  have hi : M.val.charpoly.IsRoot (z : K)⁻¹ := by
    apply (root _).mpr
    field_simp
    linear_combination h
  have hne : (z : K) ≠ (z : K)⁻¹ := fun he ↦ hreg (by
    exact (pow_two (z : K)).trans ((congrArg (· * (z : K)) he).trans (inv_mul_cancel₀ z.ne_zero)))
  let e : Fin 2 → K := ![(z : K), (z : K)⁻¹]
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, hne.symm]
  obtain ⟨Q, hQ⟩ := M.val.exists_mul_eq_mul_diagonal_of_isRoot_charpoly hinj (by
    intro i
    fin_cases i
    · exact hz
    · exact hi)
  let c : Fin 2 → K := ![Q.val.det⁻¹, 1]
  let S : SL(2, K) := ⟨Q.val * diagonal c, by
    rw [det_mul, det_diagonal, Fin.prod_univ_two]
    exact (by simpa only [c, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] using
      mul_inv_cancel₀ Q.det_ne_zero)⟩
  let D : SL(2, K) := ⟨diagonal e, by
    rw [det_diagonal, Fin.prod_univ_two]
    exact mul_inv_cancel₀ z.ne_zero⟩
  have hcomm : diagonal e * diagonal c = diagonal c * diagonal e := by
    simp only [diagonal_mul_diagonal, mul_comm]
  have hS : M * S = S * D := Subtype.ext (by
    change M.val * (Q.val * diagonal c) = (Q.val * diagonal c) * diagonal e
    rw [← Matrix.mul_assoc, hQ, Matrix.mul_assoc, hcomm, Matrix.mul_assoc])
  have hconj : S⁻¹ * M * S = D := by rw [mul_assoc, hS, inv_mul_cancel_left]
  refine ⟨S⁻¹, ?_⟩
  rw [inv_inv, hconj]
  exact diagonal_fin_two e

/-- In the two distinct odd-degree tests of X l.1552–1603, the eigenvalue
retained on the chart supplies both meridian eigenbases. Splitting of the
two face edges is stated on the entrywise evaluations of the original
representation, so the resulting word and discriminants require no basis choices. -/
theorem exists_word_on_cycleFace_of_meridian_root
    {B A G Γ : Type*} [Field B] [Finite B] [CommRing A] [Algebra B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C] [Group Γ]
    (hchar : ringChar B ≠ 2) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    (K : Fin 2 → Type*) [∀ i, Field (K i)] [∀ i, Finite (K i)] [∀ i, Algebra B (K i)]
    (hodd : ∀ i, Odd (Module.finrank B (K i))) (hsize : ∀ i, 4 ≤ Nat.card (K i))
    (hcard : Function.Injective fun i ↦ Nat.card (K i))
    (ev : ∀ i, A →ₐ[B] K i) (ρ : Γ →* SL(2, A))
    (hρ : ∀ i, Function.Surjective
      (((projectiveQuotient (K i)).comp (SpecialLinearGroup.map (ev i).toRingHom)).comp ρ))
    (μ : Γ) (z : Aˣ) (hz : (ρ μ).val.charpoly.IsRoot (z : A))
    (hreg : ∀ i, ev i (z : A) ^ 2 ≠ 1) :
    ∃ w : Γ,
      let σ (i : Fin 2) := (SpecialLinearGroup.map (ev i).toRingHom).comp ρ
      let d := traceDiscriminant (ρ w⁻¹)
      let d' := traceDiscriminant (ρ (μ * w⁻¹))
      (∀ i,
        let q := RingHom.ker (ev i).toRingHom
        letI : q.IsPrime := RingHom.ker_isPrime (ev i).toRingHom
        IsUnit (algebraMap A (Localization.AtPrime q) d) ∧
          IsUnit (algebraMap A (Localization.AtPrime q) d')) ∧
      (∀ i, (σ i w⁻¹).val.charpoly.Splits) ∧
      (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
      IsSquare (ev 0 (d * d')) ∧ ¬ IsSquare (ev 1 (d * d')) ∧
      ¬ IsSquare ((algebraMap A C (d * d') : C) : G) := by
  let σ (i : Fin 2) := (SpecialLinearGroup.map (ev i).toRingHom).comp ρ
  let u (i : Fin 2) := Units.map (ev i).toRingHom.toMonoidHom z
  have hr (i : Fin 2) : (σ i μ).val.charpoly.IsRoot (u i : K i) := by
    change ((ρ μ).val.map (ev i).toRingHom).charpoly.IsRoot (ev i (z : A))
    rw [charpoly_map]
    exact hz.map (ev i).toRingHom
  choose P hP using fun i ↦ exists_SL2_conj_diagonal_of_unit_root (σ i μ) (u i) (hr i) (hreg i)
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_nonsquare_discriminant_product hchar hex hgeom K
    hodd hsize hcard ev ρ P hρ μ (fun i ↦ (u i : K i)) (fun i ↦ (u i).ne_zero) hreg hP
  have hpoly (i : Fin 2) (g : Γ) :
      (cycleFaceTestRepresentation ρ (ev i).toRingHom (P i) g).val.charpoly =
        (σ i g).val.charpoly := by
    change ((P i * σ i g * (P i)⁻¹).val).charpoly = _
    rw [charpoly_fin_two, charpoly_fin_two, (P i * σ i g * (P i)⁻¹).property, (σ i g).property,
      show (P i * σ i g * (P i)⁻¹).val.trace = (σ i g).val.trace from SL2.tr_conj _ _]
  exact ⟨w, by simpa only [hpoly] using hw⟩

end ExoticS4.Characters.Marking
