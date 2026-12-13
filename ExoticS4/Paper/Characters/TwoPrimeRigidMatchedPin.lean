module

public import ExoticS4.Paper.Characters.ConcreteMatchedPin
public import ExoticS4.Paper.Characters.ConcretePinExternalRigidity
public import ExoticS4.Paper.Characters.PolygonTraceIndependence

/-!
# Arbitrarily large two-prime rigid matched pins (I.19 and Proposition 3.2)

This file wires the varying-prime theorem (`TwoPrimeCharacters`, paper X lines 1103–1116,
`PLAN.md` I.19) directly into the rigid matched pin construction (`MatchedPinData`,
`MatchedPoint.rigid_of_marked_satellites`, paper X Proposition 3.2(1)–(2), lines 1153–1313)
and the external-rigidity and finite-word pole-exclusion consequences of
`ConcretePinExternalRigidity` (paper X lines 2130–2219):

1. `exists_jInvariant_deg36_poly` (and `exists_jInvariant_deg36_poly_over`) packages the
   descended degree-36 `j`-invariant open condition together with meridian and longitude
   nondegeneracy into a single nonzero polynomial `P₀ ∈ ℚ[c, C, h, H']`.
2. `exists_two_prime_rigid_matchedPin` proves that for every `N : ℕ` and every nonzero
   `P ∈ (AlgebraicClosure ℚ)[c, C, h, H']`, there exist distinct odd primes `N ≤ p₁ < p₂`
   (`5 ≤ p₁`), an algebraically closed characteristic-zero field `K` over `AlgebraicClosure ℚ`,
   and a `MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)` satisfying `pin.Rigid`,
   `pin.AffineRigid`, `pin.Realizable`, `P(pin.c, pin.C, pin.h, pin.H') ≠ 0`, whole-bar Zariski
   density on all three bars, nonzero tangent differentials on all four polygon traces, and
   finite-word pole exclusion over every Noetherian ring `R`.
3. `exists_two_prime_rigid_matchedPin_finite_tests`,
   `exists_infinitely_many_rigid_matchedPin_prime_pairs`, and
   `infinite_rigid_matchedPin_prime_pairs` record the finite-test and infinite-family corollaries.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 Polynomial KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped MatrixGroups

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Polynomial open condition for degree-36 `j`-invariant -/

section Degree36Open

/-- The descended degree-36 `j`-invariant condition together with nonvanishing and regularity of
`(c, C, h, H')` is cut out by a single nonzero polynomial `P₀ ∈ ℚ[c, C, h, H']`
(paper X, lines 1220–1235). -/
theorem exists_jInvariant_deg36_poly :
    ∃ P₀ : MvPolynomial (Fin 4) ℚ, P₀ ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] (c C h H' : K),
        MvPolynomial.aeval ![c, C, h, H'] P₀ ≠ 0 →
        c ≠ 0 ∧ C ≠ 0 ∧ c ^ 2 ≠ 4 ∧ C ^ 2 ≠ 4 ∧ h ≠ 0 ∧ H' ≠ 0 ∧
          DoubleTwist.HasDegree36Jacobian (c, h) (C, H') := by
  obtain ⟨R₀, hR₀, hopen⟩ := Descent.exists_open_j_degree_descended
  let Rq : MvPolynomial (Fin 4) ℚ := R₀.map (algebraMap ℤ ℚ)
  have hRq : Rq ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hR₀
  have hsq4 (i : Fin 4) : (MvPolynomial.X i ^ 2 - 4 : MvPolynomial (Fin 4) ℚ) ≠ 0 := fun h => by
    have he := congrArg (MvPolynomial.eval (0 : Fin 4 → ℚ)) h
    simp [map_ofNat] at he
  let P₀ : MvPolynomial (Fin 4) ℚ :=
    Rq * MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 - 4) *
      (MvPolynomial.X 1 ^ 2 - 4) * MvPolynomial.X 2 * MvPolynomial.X 3
  have hP₀ : P₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hRq (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1))
      (hsq4 0)) (hsq4 1)) (MvPolynomial.X_ne_zero 2)) (MvPolynomial.X_ne_zero 3)
  refine ⟨P₀, hP₀, fun K _ _ c C h H' hne => ?_⟩
  have hv0 : (![c, C, h, H'] : Fin 4 → K) 0 = c := rfl
  have hv1 : (![c, C, h, H'] : Fin 4 → K) 1 = C := rfl
  have hv2 : (![c, C, h, H'] : Fin 4 → K) 2 = h := rfl
  have hv3 : (![c, C, h, H'] : Fin 4 → K) 3 = H' := rfl
  simp only [P₀, map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
    hv0, hv1, hv2, hv3, mul_ne_zero_iff] at hne
  obtain ⟨⟨⟨⟨⟨⟨hRq_ne, hc_ne⟩, hC_ne⟩, hc4⟩, hC4⟩, hh_ne⟩, hH_ne⟩ := hne
  have hR₀_ne : @MvPolynomial.aeval ℤ K (Fin 4) _ _ (Ring.toIntAlgebra K)
      ![c, C, h, H'] R₀ ≠ 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hRq_ne
    have hhom : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    rwa [hhom] at hRq_ne
  refine ⟨hc_ne, hC_ne, sub_ne_zero.mp hc4, sub_ne_zero.mp hC4, hh_ne, hH_ne,
    fun q Q hq hQ hqc hQC => ?_⟩
  obtain ⟨⟨_, hq1, _, hQ1, _, _⟩, hdisc, hdeg⟩ :=
    hopen K (by norm_num) c C h H' q Q hq hQ hqc hQC hR₀_ne
  exact ⟨⟨hq1, hQ1⟩, hdisc, hdeg⟩

/-- Base change of `exists_jInvariant_deg36_poly` to any characteristic-zero field `k`. -/
theorem exists_jInvariant_deg36_poly_over (k : Type) [Field k] [CharZero k] :
    ∃ P₀ : MvPolynomial (Fin 4) k, P₀ ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (c C h H' : K),
        MvPolynomial.aeval ![c, C, h, H'] P₀ ≠ 0 →
        c ≠ 0 ∧ C ≠ 0 ∧ c ^ 2 ≠ 4 ∧ C ^ 2 ≠ 4 ∧ h ≠ 0 ∧ H' ≠ 0 ∧
          DoubleTwist.HasDegree36Jacobian (c, h) (C, H') := by
  obtain ⟨P₀, hP₀, hopen⟩ := exists_jInvariant_deg36_poly
  refine ⟨P₀.map (algebraMap ℚ k),
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ k).injective)).mpr hP₀, ?_⟩
  intro K _ _ _ c C h H' hne
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℚ k K] at hne
  exact hopen K c C h H' hne

private theorem exists_two_prime_knot_data_in_open (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    let k₀ := AlgebraicClosure ℚ
    let A := DoubleTwist.SpecializationField k₀
    let K₀ := DoubleTwist.SpecializationField A
    ∃ (p₁ p₂ : ℕ), p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      ∃ (rep₁ : DoubleTwist.PeripheralRepresentation A (-(2 * p₁ : ℕ)) 1)
        (rep₂ : DoubleTwist.PeripheralRepresentation K₀ (-(2 * p₂ : ℕ)) 1)
        (q₁ : A) (Q : K₀),
        Transcendental k₀ (tr (DoubleTwist.w rep₁.u rep₁.v)) ∧
        Transcendental A (tr (DoubleTwist.w rep₂.u rep₂.v)) ∧
        q₁ ≠ 0 ∧ q₁ ^ 2 ≠ 1 ∧ q₁ + q₁⁻¹ = rep₁.point.1 ∧
        Q ≠ 0 ∧ Q ^ 2 ≠ 1 ∧ Q + Q⁻¹ = rep₂.point.1 ∧
        rep₁.point.1 ≠ 0 ∧ rep₂.point.1 ≠ 0 ∧
        rep₁.point.1 ^ 2 ≠ 4 ∧ rep₂.point.1 ^ 2 ≠ 4 ∧
        rep₁.h * (rep₁.point.1 ^ 2 - 4) + 1 ≠ 0 ∧
        max (External.jInvariant (algebraMap A K₀ q₁) Q
            (algebraMap A K₀ rep₁.h) rep₂.h).num.natDegree
          (External.jInvariant (algebraMap A K₀ q₁) Q
            (algebraMap A K₀ rep₁.h) rep₂.h).denom.natDegree = 36 ∧
        MvPolynomial.aeval ![algebraMap A K₀ rep₁.point.1, rep₂.point.1,
          algebraMap A K₀ rep₁.h, rep₂.h] P ≠ 0 := by
  let k₀ := AlgebraicClosure ℚ
  let A := DoubleTwist.SpecializationField k₀
  let K₀ := DoubleTwist.SpecializationField A
  obtain ⟨P₀, hP₀, hopen⟩ := exists_jInvariant_deg36_poly_over k₀
  let P₁ : MvPolynomial (Fin 4) k₀ :=
    MvPolynomial.X 2 * (MvPolynomial.X 0 ^ 2 - 4) + 1
  have hP₁ : P₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.aeval (0 : Fin 4 → k₀)) h0
    simp [P₁] at h1
  obtain ⟨p₁, p₂, hp₁, hp₂, hN, hp₁5, hp12, rep₁, rep₂, hW₁, hW₂, hprod⟩ :=
    DoubleTwist.exists_two_prime_genericRepresentations_tower (k := k₀) N
      (fun p => -(2 * p : ℕ)) (fun _ => 1) (fun p => Or.inr (by simp))
      (fun _ _ _ => one_ne_zero) ((P * P₀) * P₁) (mul_ne_zero (mul_ne_zero hP hP₀) hP₁)
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k₀ A).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k₀ K₀).injective
  rw [map_mul, map_mul] at hprod
  have hP_ne := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hP₀_ne := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hP₁_ne := right_ne_zero_of_mul hprod
  obtain ⟨hc_neK, hC_ne, hc4K, hC4, _, _, hj⟩ :=
    hopen K₀ (algebraMap A K₀ rep₁.point.1) rep₂.point.1 (algebraMap A K₀ rep₁.h) rep₂.h hP₀_ne
  have hc_ne : rep₁.point.1 ≠ 0 := fun h0 => hc_neK (by rw [h0, map_zero])
  have hc4 : rep₁.point.1 ^ 2 ≠ 4 := fun h0 => hc4K (by rw [← map_pow, h0, map_ofNat])
  have hhc : rep₁.h * (rep₁.point.1 ^ 2 - 4) + 1 ≠ 0 := by
    intro h0
    apply hP₁_ne
    have hval : MvPolynomial.aeval ![algebraMap A K₀ rep₁.point.1, rep₂.point.1,
        algebraMap A K₀ rep₁.h, rep₂.h] P₁ =
        algebraMap A K₀ (rep₁.h * (rep₁.point.1 ^ 2 - 4) + 1) := by
      simp [P₁, map_ofNat]
    change MvPolynomial.aeval ![algebraMap A K₀ rep₁.point.1, rep₂.point.1,
      algebraMap A K₀ rep₁.h, rep₂.h] P₁ = 0
    rw [hval, h0, map_zero]
  obtain ⟨q₁, hq₁, hq₁1, hq₁c⟩ := DoubleTwist.exists_eigenvalue_of_trace hc4
  obtain ⟨Q, hQ, hQ1, hQC⟩ := DoubleTwist.exists_eigenvalue_of_trace hC4
  have hqK : algebraMap A K₀ q₁ ≠ 0 := (map_ne_zero (algebraMap A K₀)).mpr hq₁
  have hqKc : algebraMap A K₀ q₁ + (algebraMap A K₀ q₁)⁻¹ = algebraMap A K₀ rep₁.point.1 := by
    rw [← map_inv₀, ← map_add, hq₁c]
  exact ⟨p₁, p₂, hp₁, hp₂, hN, hp₁5, hp12, rep₁, rep₂, q₁, Q, hW₁, hW₂, hq₁, hq₁1, hq₁c,
    hQ, hQ1, hQC, hc_ne, hC_ne, hc4, hC4, hhc, (hj _ Q hqK hQ hqKc hQC).2.2, hP_ne⟩

end Degree36Open

/-! ### 2. Satellite knot representation from a generic peripheral representation -/

section SatelliteLift

private theorem exists_neg_one_root_of_odd {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) : ∃ z : K, z ^ p = -1 ∧ z ≠ -1 := by
  let q : K[X] := ∑ i ∈ Finset.range p, X ^ i
  have hmul : q * (X - 1) = X ^ p - 1 := geom_sum_mul (X : K[X]) p
  have hcoeff : q.coeff (p - 1) = 1 := by
    change (Polynomial.lcoeff K (p - 1)) (∑ i ∈ Finset.range p, (X : K[X]) ^ i) = 1
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range p,
        (Polynomial.lcoeff K (p - 1)) ((X : K[X]) ^ i) = if i = p - 1 then (1 : K) else 0 := by
      intro i _
      change ((X : K[X]) ^ i).coeff (p - 1) = _
      rw [Polynomial.coeff_X_pow]; by_cases hi : i = p - 1 <;> simp [hi, eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (p - 1),
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hdeg : q.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root q hdeg
  have hζp : ζ ^ p = 1 := by
    have he := congrArg (Polynomial.eval ζ) hmul
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hζ.eq_zero, zero_mul] at he
    exact sub_eq_zero.mp he.symm
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    have hev : q.eval (1 : K) = (p : K) := by
      change (Polynomial.evalRingHom (1 : K)) (∑ i ∈ Finset.range p, (X : K[X]) ^ i) = p
      rw [map_sum]; simp
    have hp0 : p = 0 := Nat.cast_eq_zero.mp (hev.symm.trans hζ.eq_zero)
    omega
  refine ⟨-ζ, ?_, fun h => hζ1 (neg_inj.mp h)⟩
  rw [neg_eq_neg_one_mul, mul_pow, hp.neg_one_pow, hζp, mul_one]

private theorem companion_commutator_trace_ne_two {K : Type*} [Field K] {p : ℕ} (hp : Odd p)
    {z : K} (hzp : z ^ p = -1) (hz : z ≠ -1) {W : SL₂ K}
    (hexc : tr W ^ 2 ≠ 2 + (z + z⁻¹)) (β : CompanionPresentation p →* SL₂ K)
    (hβμ : β (companionMeridian p) = W) (hβr : tr (β (PresentedGroup.of 1)) = z + z⁻¹)
    (hβb : ((β (PresentedGroup.of 0) ^ 2 : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1) :
    tr (β (PresentedGroup.of 1) * β (PresentedGroup.of 0) *
      (β (PresentedGroup.of 1))⁻¹ * (β (PresentedGroup.of 0))⁻¹) ≠ 2 := by
  obtain ⟨m, hm⟩ := hp
  have hhalf : (p - 1) / 2 = m := by omega
  have hz0 : z ≠ 0 := by rintro rfl; simp [hm] at hzp
  have hz2 : z ^ 2 ≠ 1 := fun h => by
    rcases sq_eq_one_iff.mp h with rfl | hneg
    · exact hz (by simpa using hzp)
    · exact hz hneg
  have hzz : z - z⁻¹ ≠ 0 := fun h =>
    hz2 (by simpa only [pow_two, ← sub_eq_zero.mp h] using mul_inv_cancel₀ hz0)
  let u := z ^ m; have hu : u ≠ 0 := pow_ne_zero m hz0
  have huz : u ^ 2 * z = -1 := by
    change (z ^ m) ^ 2 * z = -1; rw [← pow_mul, ← pow_succ, Nat.mul_comm m 2, ← hm]; exact hzp
  have hu2 : u ^ 2 = -z⁻¹ := (mul_left_inj' hz0).mp (by simpa [hz0] using huz)
  have hui : (u⁻¹) ^ 2 = -z := by simpa [inv_pow] using congrArg Inv.inv hu2
  let d := u⁻¹ - u
  have hd2 : d ^ 2 = -(2 + (z + z⁻¹)) := by dsimp [d]; rw [sub_sq, hui, hu2]; field_simp; ring
  have hd : d ≠ 0 := fun h => by
    have h1 : u ^ 2 = 1 := by simpa only [pow_two, sub_eq_zero.mp h] using inv_mul_cancel₀ hu
    rw [h1, one_mul] at huz; exact hz huz
  let a := tr W / d
  have ha : 1 + a ^ 2 ≠ 0 := fun h => hexc (by
    rw [← div_mul_cancel₀ (tr W) hd, mul_pow, ← neg_neg (2 + (z + z⁻¹)), ← hd2]
    linear_combination d ^ 2 * h)
  let r₀ : SL₂ K := ⟨!![z, 0; 0, z⁻¹], by simp [det_fin_two, hz0]⟩
  let b₀ : SL₂ K := ⟨!![a, 1; -1 - a ^ 2, -a], by simp [det_fin_two]; ring⟩
  have hr₀_pow : ∀ n : ℕ, ((r₀ ^ n : SL₂ K) : Matrix (Fin 2) (Fin 2) K) =
      !![z ^ n, 0; 0, (z ^ n)⁻¹] := fun n => by
    induction n with
    | zero => simp [one_fin_two]
    | succ n ih =>
      rw [pow_succ]; change (r₀ ^ n : SL₂ K).val * !![z, 0; 0, z⁻¹] = _; rw [ih, pow_succ]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hb₀_tr : tr b₀ = 0 := by simp [b₀, tr, trace_fin_two]
  have hb₀_sq : ((b₀ ^ 2 : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1 := by
    rw [pow_two]; change b₀.val * b₀.val = _; rw [coe_mul_self, hb₀_tr, zero_smul, zero_sub]
  have hrb₀ : r₀ ^ p = b₀ ^ 2 := Subtype.ext (by rw [hr₀_pow, hzp, hb₀_sq]; simp [one_fin_two])
  let β₀ : CompanionPresentation p →* SL₂ K := PresentedGroup.toGroup (f := ![b₀, r₀]) (by
    rintro _ ⟨⟩; simp [hrb₀])
  have hβ₀_μ : tr (β₀ (companionMeridian p)) = tr W := by
    have h0 : β₀ (companionMeridian p) = b₀ * (r₀ ^ m)⁻¹ := by
      simp [β₀, companionMeridian, hhalf]
    rw [h0, tr_mul_inv, hb₀_tr, zero_mul, zero_sub]
    change -(b₀.val * (r₀ ^ m : SL₂ K).val).trace = tr W; rw [hr₀_pow]
    simp only [b₀, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, add_zero, zero_add, neg_mul]
    calc -(a * z ^ m + -(a * (z ^ m)⁻¹)) = a * d := by dsimp [d, u]; ring
      _ = tr W := div_mul_cancel₀ _ hd
      _ = W.val 0 0 + W.val 1 1 := by simp [tr, trace_fin_two]
  obtain ⟨C, hC⟩ := companion_representations_conjugate ⟨m, hm⟩ hzp hz hexc β₀ β
    (by simpa [β₀] using hb₀_sq) hβb (by simp [β₀, r₀, tr, trace_fin_two]) hβr hβ₀_μ
    (congrArg tr hβμ)
  let comm : CompanionPresentation p :=
    PresentedGroup.of 1 * PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ * (PresentedGroup.of 0)⁻¹
  have htr_eq : tr (β comm) = tr (β₀ comm) := by
    change ((SpecialLinearGroup.toGL (β comm)).val).trace =
      ((SpecialLinearGroup.toGL (β₀ comm)).val).trace
    rw [← hC comm]; exact Matrix.trace_units_conj C (SpecialLinearGroup.toGL (β₀ comm)).val
  rw [show β (PresentedGroup.of 1) * β (PresentedGroup.of 0) * (β (PresentedGroup.of 1))⁻¹ *
      (β (PresentedGroup.of 0))⁻¹ = β comm by simp [comm], htr_eq,
    show β₀ comm = r₀ * b₀ * r₀⁻¹ * b₀⁻¹ by simp [comm, β₀], SL2.trace_commutator]
  have htr_rb : tr (r₀ * b₀) = a * (z - z⁻¹) := by
    change (!![z, 0; 0, z⁻¹] * !![a, 1; -1 - a ^ 2, -a] : Matrix (Fin 2) (Fin 2) K).trace = _
    simp [trace_fin_two]; ring
  rw [show tr r₀ = z + z⁻¹ by simp [r₀, tr, trace_fin_two], hb₀_tr, htr_rb]
  exact fun he =>
    mul_ne_zero (pow_ne_zero 2 hzz) ha (by linear_combination he - 4 * mul_inv_cancel₀ hz0)

private theorem exists_presented_satellite_of_peripheral {F K : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] [Field K] [IsAlgClosed K] [Algebra F K] {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p)
    (rep : DoubleTwist.PeripheralRepresentation K (-(2 * p : ℕ)) 1)
    (hW : Transcendental F (tr (DoubleTwist.w rep.u rep.v))) :
    ∃ σ : SatelliteKnotGroup p →* SL₂ K,
      σ (satelliteMeridian p) = rep.u ∧
      σ (satelliteLinkHom p LinkGroup.v) = rep.v ∧
      σ (satelliteGluingMeridian p) = DoubleTwist.w rep.u rep.v ∧
      rep.h * (tr rep.u ^ 2 - 4) = tr (σ (satelliteLongitude p)) ^ 2 - 4 ∧
      ConstituentDense (σ.comp (satelliteLinkHom p)) ∧
      ConstituentDense (σ.comp (satelliteCompanionHom p)) ∧
      tr (σ (satelliteCompanionHom p
        (companionAxis p * companionB p * (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨z, hzp, hz⟩ := exists_neg_one_root_of_odd (K := K) hp (by omega)
  let n : ℤ := -(2 * p : ℕ); let U := rep.u; let V := rep.v; let W := DoubleTwist.w U V
  have hU2 : Transcendental F (tr U ^ 2) :=
    (DoubleTwist.generic_peripheral_traces (by simp; omega) rep.equalTrace rep.relator hW).1
  have hW2 : Transcendental F (tr W ^ 2) := fun ha => hW (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hV : tr V ≠ 0 := fun hv => hU2.ne_zero (by rw [rep.equalTrace, hv]; simp)
  have halg : IsAlgebraic F z :=
    IsAlgebraic.of_pow hp.pos (hzp ▸ (isAlgebraic_one (R := F) (A := K)).neg)
  have hWexc : tr W ^ 2 ≠ 2 + (z + z⁻¹) := fun e =>
    hW2 (e ▸ (isAlgebraic_natCast 2).add (halg.add halg.inv))
  obtain ⟨β, hβμ, hβr, hβb, hβLong, hβirr⟩ :=
    exists_companion_representation_of_regular_meridian hp hzp hz W
      (fun e => hW2 (e ▸ isAlgebraic_natCast 4)) hWexc
  have hw_id : U * (U⁻¹ * V) ^ 2 * U⁻¹ * ((U⁻¹ * V) ^ 2)⁻¹ = W := by
    simp only [W, DoubleTwist.w, pow_two]; group
  let dt : LinkGroup.DoubleTwistGroup n →* SL₂ K := PresentedGroup.toGroup (f := ![U, V]) (by
    rintro _ (rfl : _ = LinkGroup.doubleTwistRelator n)
    have hrel : W ^ n * U * (W ^ n)⁻¹ = V := rep.relator
    simp [LinkGroup.doubleTwistRelator, LinkGroup.doubleTwistWWord, hw_id, hrel])
  let τ := dt.comp (LinkGroup.toDoubleTwistAux n)
  have hτu : τ LinkGroup.u = U := by
    simp [τ, dt, LinkGroup.toDoubleTwistAux, LinkGroup.u, LinkGroup.doubleTwistGen]
  have hτv : τ LinkGroup.v = V := by
    simp [τ, dt, LinkGroup.toDoubleTwistAux, LinkGroup.v, LinkGroup.doubleTwistGen]
  have hτlJ : τ LinkGroup.lJ = W := by
    rw [LinkGroup.lJ_eq_doubleTwist_w]
    simp only [DoubleTwist.w, map_mul, map_inv, map_pow, hτu, hτv, W]
  have hτmJ : τ LinkGroup.mJ = W ^ n := by
    simp [τ, dt, LinkGroup.toDoubleTwistAux, LinkGroup.mJ, LinkGroup.doubleTwistGen, hw_id]
  have hτlD : τ LinkGroup.lD = DoubleTwist.w V U ^ n * W ^ n := by
    rw [LinkGroup.lD, map_mul, map_mul, map_mul, map_inv, map_inv,
      show τ LinkGroup.c = (U⁻¹ * V) ^ 2 by simp [LinkGroup.c, hτu, hτv], hτmJ]
    have hconj_w : ((U⁻¹ * V) ^ 2)⁻¹ * W⁻¹ * (U⁻¹ * V) ^ 2 = DoubleTwist.w V U := by
      simp only [W, DoubleTwist.w, pow_two]; group
    have hconj : ((U⁻¹ * V) ^ 2)⁻¹ * (W ^ n)⁻¹ * (U⁻¹ * V) ^ 2 = DoubleTwist.w V U ^ n := by
      let c₀ := ((U⁻¹ * V) ^ 2)⁻¹
      rw [← _root_.inv_zpow]
      simpa only [c₀, inv_inv] using (conj_zpow (a := c₀) (b := W⁻¹) (i := n)).symm.trans
        (congrArg (· ^ n) (by simpa only [c₀, inv_inv] using hconj_w))
    rw [hconj]
  let ρ := signTwist LinkGroup.paritySign τ
  have hρu : ρ LinkGroup.u = U := (signTwist_positive _ _ LinkGroup.paritySign_mD).trans hτu
  have hρv : ρ LinkGroup.v = V := (signTwist_positive _ _ LinkGroup.paritySign_v).trans hτv
  have hρlJ : ρ LinkGroup.lJ = W := (signTwist_positive _ _ LinkGroup.paritySign_lJ).trans hτlJ
  have hρlD : ρ LinkGroup.lD = DoubleTwist.w V U ^ n * W ^ n :=
    (signTwist_positive _ _ LinkGroup.paritySign_lD).trans hτlD
  have hm : ρ LinkGroup.mJ = β (companionLongitude p) := by
    change signTwist LinkGroup.paritySign τ LinkGroup.mJ = _
    rw [signTwist_negative _ _ LinkGroup.paritySign_mJ, hτmJ,
      show W ^ n = (W ^ (2 * p))⁻¹ by dsimp only [n]; rw [_root_.zpow_neg, zpow_natCast]]
    exact Subtype.ext hβLong.symm
  let σ : SatelliteKnotGroup p →* SL₂ K :=
    KnotBar.Satellite.lift LinkGroup.mJ LinkGroup.lJ
      (companionMeridian p) (companionLongitude p) ρ β hm (hρlJ.trans hβμ.symm)
  have hL : σ.comp (satelliteLinkHom p) = ρ := MonoidHom.ext fun x => by
    change σ (link _ _ _ _ x) = ρ x; exact lift_link _ _ _ _ _ _ _ _ x
  have hT : σ.comp (satelliteCompanionHom p) = β := MonoidHom.ext fun x => by
    change σ (companion _ _ _ _ x) = β x; exact lift_companion _ _ _ _ _ _ _ _ x
  refine ⟨σ, (DFunLike.congr_fun hL LinkGroup.mD).trans hρu,
    (DFunLike.congr_fun hL LinkGroup.v).trans hρv,
    (DFunLike.congr_fun hL LinkGroup.lJ).trans hρlJ, ?_, ?_, ?_, ?_⟩
  · have hlong : σ (satelliteLongitude p) = DoubleTwist.w V U ^ n * W ^ n :=
      (DFunLike.congr_fun hL LinkGroup.lD).trans hρlD
    have hU4 : tr U ^ 2 ≠ 4 := fun e => hU2 (e ▸ isAlgebraic_natCast 4)
    rw [hlong]
    have hq := rep.quotient; rw [zpow_one] at hq
    rw [← hq, div_mul_cancel₀ _ (sub_ne_zero.mpr hU4)]
  · rw [hL]
    exact ConstituentDense.of_pair (F := F) ρ LinkGroup.u LinkGroup.v
      (by rw [hρu, hρv]; exact not_isReduciblePair_of_trace_commutator rep.irreducible)
      (hρu ▸ hU2) (hρv ▸ hV)
  · rw [hT]
    exact companion_constituentDense (F := F) hp hzp (by norm_num) β (hβμ ▸ hW2) hβr hβirr
  · simp only [map_mul, map_inv]
    change tr (σ (satelliteCompanionHom p (companionAxis p)) *
      σ (satelliteCompanionHom p (companionB p)) *
      (σ (satelliteCompanionHom p (companionAxis p)))⁻¹ *
      (σ (satelliteCompanionHom p (companionB p)))⁻¹) ≠ 2
    have ha : σ (satelliteCompanionHom p (companionAxis p)) = β (PresentedGroup.of 1) :=
      DFunLike.congr_fun hT (companionAxis p)
    have hb : σ (satelliteCompanionHom p (companionB p)) = β (PresentedGroup.of 0) :=
      DFunLike.congr_fun hT (companionB p)
    rw [ha, hb]
    exact companion_commutator_trace_ne_two hp hzp hz hWexc β hβμ hβr hβb

end SatelliteLift

/-! ### 3. Generic conic point over `AlgebraicClosure (RatFunc (RatFunc K₀))` -/

section GenericConic

private theorem isScalarTower_ratFunc {A B : Type} [Field A] [Field B] [Algebra A B] :
    IsScalarTower A B (RatFunc B) := ⟨fun a b c => by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]; congr 1
  change RatFunc.mk (Polynomial.C (algebraMap A B a * b)) 1 =
    RatFunc.mk (Polynomial.C (algebraMap A B a)) 1 * RatFunc.mk (Polynomial.C b) 1
  rw [Polynomial.C_mul, RatFunc.mk_one, RatFunc.mk_one, RatFunc.mk_one, map_mul]⟩

private theorem isScalarTower_algClosure {A B C : Type} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    IsScalarTower A B (AlgebraicClosure C) := ⟨fun a b c => by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]; congr 1
  rw [IsScalarTower.algebraMap_apply B C (AlgebraicClosure C),
      IsScalarTower.algebraMap_apply A C (AlgebraicClosure C),
      IsScalarTower.algebraMap_apply B C (AlgebraicClosure C),
      map_mul, ← IsScalarTower.algebraMap_apply A B C, map_mul]⟩

private local instance twoPrimeRatFuncTower (K₀ : Type) [Field K₀] :
    IsScalarTower K₀ (RatFunc K₀) (RatFunc (RatFunc K₀)) := isScalarTower_ratFunc

private local instance twoPrimeConicTower (K₀ : Type) [Field K₀] :
    IsScalarTower K₀ (RatFunc K₀) (AlgebraicClosure (RatFunc (RatFunc K₀))) :=
  isScalarTower_algClosure

private theorem transcendental_of_monic_quad {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t x a b c : E} (ht : Transcendental F t)
    (ha : IsIntegral F a) (hb : IsIntegral F b) (hc : IsIntegral F c)
    (heq : t ^ 2 + (a * x + b) * t + c = 0) : Transcendental F x := fun hx => by
  let A := integralClosure F E
  have htA : IsIntegral A t := ⟨X ^ 2 + C ⟨a * x + b, (ha.mul hx.isIntegral).add hb⟩ * X +
    C ⟨c, hc⟩, by monicity!, by
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using heq⟩
  have hmem : t ∈ integralClosure A E := htA
  rw [integralClosure_idem] at hmem
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp hmem
  exact ht (hy ▸ y.property.isAlgebraic)

private theorem quadratic_ne_zero_of_transcendental {F E : Type*} [Field F] [Field E]
    [Algebra F E] {t : E} (ht : Transcendental F t) (a : F) : t ^ 2 + algebraMap F E a ≠ 0 :=
  fun h0 => ht ⟨X ^ 2 + C a, fun h => by
    have := congrArg (fun P : F[X] => P.coeff 2) h; simp at this,
    by simpa [aeval_add, map_pow, aeval_X, aeval_C] using h0⟩

private theorem quartic_ne_zero_of_transcendental {F E : Type*} [Field F] [Field E]
    [Algebra F E] {u : E} (hu : Transcendental F u) {a₄ a₃ a₂ a₁ a₀ : F} (ha₄ : a₄ ≠ 0) :
    algebraMap F E a₄ * u ^ 4 + algebraMap F E a₃ * u ^ 3 + algebraMap F E a₂ * u ^ 2 +
      algebraMap F E a₁ * u + algebraMap F E a₀ ≠ 0 := fun h0 => hu
  ⟨C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀, fun h => by
    have := congrArg (fun Q : F[X] => Q.coeff 4) h; exact ha₄ (by simpa using this),
    by simpa [aeval_add, aeval_mul, map_pow, aeval_X, aeval_C] using h0⟩

private theorem algebraicIndependent_ratFunc_tower (K₀ : Type) [Field K₀] :
    AlgebraicIndependent K₀
      ![algebraMap (RatFunc K₀) (AlgebraicClosure (RatFunc (RatFunc K₀))) RatFunc.X,
        algebraMap (RatFunc (RatFunc K₀)) (AlgebraicClosure (RatFunc (RatFunc K₀))) RatFunc.X] := by
  let K₁ := RatFunc K₀; let K₂ := RatFunc K₁; let K := AlgebraicClosure K₂
  have hT₁ : Transcendental K₀ (RatFunc.X : K₁) := RatFunc.transcendental_X (K := K₀)
  have hU : Transcendental K₁ (algebraMap K₂ K (RatFunc.X : K₂)) :=
    (transcendental_algebraMap_iff (algebraMap K₂ K).injective).mpr
      (RatFunc.transcendental_X (K := K₁))
  rw [algebraicIndependent_iff_injective_aeval]; intro P Q hPQ
  suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
  have hsub : MvPolynomial.aeval ![algebraMap K₁ K (RatFunc.X : K₁),
      algebraMap K₂ K (RatFunc.X : K₂)] (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  set R := P - Q
  let swap : Fin 2 → Fin 2 := Equiv.swap 0 1; let e := MvPolynomial.finSuccEquiv K₀ 1
  let S : (MvPolynomial (Fin 1) K₀)[X] := e (MvPolynomial.rename swap R)
  let evT : MvPolynomial (Fin 1) K₀ →+* K₁ := (MvPolynomial.aeval ![(RatFunc.X : K₁)]).toRingHom
  have hevT_inj : Function.Injective evT := by
    let toP : MvPolynomial (Fin 1) K₀ →ₐ[K₀] K₀[X] := MvPolynomial.aeval ![Polynomial.X]
    let fromP : K₀[X] →ₐ[K₀] MvPolynomial (Fin 1) K₀ := Polynomial.aeval (MvPolynomial.X 0)
    have hinv : fromP.comp toP = AlgHom.id K₀ _ := by ext i; fin_cases i; simp [fromP, toP]
    have hcomp : (Polynomial.aeval (RatFunc.X : K₁)).comp toP =
        MvPolynomial.aeval ![(RatFunc.X : K₁)] := by ext i; fin_cases i; simp [toP]
    intro a b hab
    have hto : toP a = toP b := (transcendental_iff_injective.mp hT₁)
      ((congrArg (fun f : MvPolynomial (Fin 1) K₀ →ₐ[K₀] K₁ => f a = f b) hcomp).mpr hab)
    exact (DFunLike.congr_fun hinv a).symm.trans ((congrArg fromP hto).trans
      (DFunLike.congr_fun hinv b))
  have hhom : ((Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂))).toRingHom.comp
      (Polynomial.mapRingHom evT)).comp e.toRingHom =
      (MvPolynomial.aeval ![algebraMap K₂ K (RatFunc.X : K₂),
        algebraMap K₁ K (RatFunc.X : K₁)]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C, Polynomial.coe_mapRingHom]
      rw [show e.toRingEquiv.toRingHom (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) from
        e.commutes r, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K₁ K (evT (MvPolynomial.C r)) = algebraMap K₀ K r
      simp only [evT, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply K₀ K₁ K r).symm
    · intro i; fin_cases i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
        change Polynomial.aeval _ (Polynomial.map evT (e (MvPolynomial.X 0))) =
          algebraMap K₂ K (RatFunc.X : K₂)
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
        change Polynomial.aeval _ (Polynomial.map evT (e (MvPolynomial.X (Fin.succ 0)))) =
          algebraMap K₁ K (RatFunc.X : K₁)
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C]; simp [evT]
  have hS_eval : Polynomial.aeval (algebraMap K₂ K (RatFunc.X : K₂)) (S.map evT) = 0 := by
    have h1 := RingHom.congr_fun hhom (MvPolynomial.rename swap R)
    change Polynomial.aeval _ (S.map evT) = MvPolynomial.aeval _ (MvPolynomial.rename swap R) at h1
    rw [h1, MvPolynomial.aeval_rename]
    have hvec : ![algebraMap K₂ K (RatFunc.X : K₂), algebraMap K₁ K (RatFunc.X : K₁)] ∘ swap =
        ![algebraMap K₁ K (RatFunc.X : K₁), algebraMap K₂ K (RatFunc.X : K₂)] := by
      funext i; fin_cases i <;> simp [swap]
    rwa [hvec]
  have hS0 : S = 0 := (Polynomial.map_eq_zero_iff hevT_inj).mp
    ((transcendental_iff_injective.mp hU) (by simpa [map_zero] using hS_eval))
  exact MvPolynomial.rename_injective swap (Equiv.swap (0 : Fin 2) 1).injective
    ((e.injective (hS0.trans (map_zero e).symm)).trans (map_zero _).symm)

private theorem cert_map_x₀ {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.x₀ (f q) (f h) = f (Certificate.x₀ q h) := by
  simp [Certificate.x₀, Certificate.tr, map_ofNat]

private theorem cert_map_y₀ {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.y₀ (f q) (f h) = f (Certificate.y₀ q h) := by
  simp [Certificate.y₀, Certificate.tr, cert_map_x₀, map_ofNat]

private theorem cert_map_b {A B : Type*} [Field A] [Field B] (f : A →+* B) (q h : A) :
    Certificate.b (f q) (f h) = f (Certificate.b q h) := by
  simp [Certificate.b, Certificate.tr, cert_map_x₀, cert_map_y₀, map_ofNat]

private theorem cert_map_x {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q h T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.x (f q) (f h) (f T) = f (Certificate.x q h T) := by
  rw [Certificate.x_eq ((map_ne_zero f).mpr hq) (fun e => hq1 (f.injective (by simpa using e))),
    Certificate.x_eq hq hq1, cert_map_x₀, cert_map_b]; simp

private theorem cert_map_y {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q h T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.y (f q) (f h) (f T) = f (Certificate.y q h T) := by
  rw [Certificate.y_eq ((map_ne_zero f).mpr hq) (fun e => hq1 (f.injective (by simpa using e))),
    Certificate.y_eq hq hq1, cert_map_y₀, cert_map_b]; simp

private theorem cert_map_B {A B : Type*} [Field A] [Field B] (f : A →+* B)
    {q Q h H' T : A} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Certificate.B (f q) (f Q) (f h) (f H') (f T) = f (Certificate.B q Q h H' T) := by
  simp [Certificate.B, Certificate.tr, cert_map_y f hq hq1, map_ofNat]

private theorem cert_first_conic_identities {K : Type*} [Field K] {q h T : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hh : h ≠ 0) (hT : T ≠ 0) :
    let x := Certificate.x q h T; let y := Certificate.y q h T
    (T ^ 2 + ((q ^ 2 - 1) * x + -(q ^ 2 - 1) * Certificate.x₀ q h) * T +
        (-(q ^ 2 * Certificate.b q h)) = 0) ∧
    (T ^ 2 + (((q ^ 2 - 1) / q) * y + -((q ^ 2 - 1) / q) * Certificate.y₀ q h) * T +
        (-Certificate.b q h) = 0) ∧
    (1 - h * (2 * x - Certificate.tr q * y) = -h * (T ^ 2 + Certificate.b q h) / T) ∧
    (2 * y - Certificate.tr q * x = -(T ^ 2 + q ^ 2 * Certificate.b q h) / (q * T)) ∧
    (x - Certificate.x₀ q h - q * (y - Certificate.y₀ q h) = T) := by
  have hq21 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hx := Certificate.x_eq (h := h) (T := T) hq hq1
  have hy := Certificate.y_eq (h := h) (T := T) hq hq1
  have hconst := certificate_constants h2 hq hq1 hh
  have hc1 : 2 * Certificate.y₀ q h = Certificate.tr q * Certificate.x₀ q h := hconst.1
  have hc2 : h * (2 * Certificate.x₀ q h - Certificate.tr q * Certificate.y₀ q h) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * (h * (2 * Certificate.x₀ q h -
      Certificate.tr q * Certificate.y₀ q h) - 1) = 0 by
      have h2' : h * Certificate.x₀ q h * (4 - Certificate.tr q ^ 2) = 2 := hconst.2.1
      linear_combination h2' - h * Certificate.tr q * hc1)).resolve_left h2)
  dsimp only
  refine ⟨by rw [hx]; field_simp [hq21, hT]; ring, by rw [hy]; field_simp [hq, hq21, hT]; ring,
    ?_, ?_, by rw [hx, hy]; field_simp [hq21, hT]; ring⟩
  · rw [show 1 - h * (2 * Certificate.x q h T - Certificate.tr q * Certificate.y q h T) =
      -h * (2 * (Certificate.x q h T - Certificate.x₀ q h) -
        Certificate.tr q * (Certificate.y q h T - Certificate.y₀ q h)) by linear_combination -hc2,
      hx, hy]; simp only [Certificate.tr]; field_simp [hq, hq21, hT]; ring
  · rw [show 2 * Certificate.y q h T - Certificate.tr q * Certificate.x q h T =
      2 * (Certificate.y q h T - Certificate.y₀ q h) -
        Certificate.tr q * (Certificate.x q h T - Certificate.x₀ q h) by
        linear_combination hc1,
      hx, hy]; simp only [Certificate.tr]; field_simp [hq, hq21, hT]; ring

private theorem cert_second_conic_identities {K : Type*} [Field K] {q Q h H' T U : K}
    (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1) (hU : U ≠ 0) :
    let X := Certificate.X q Q h H' T U; let Y := Certificate.Y q Q h H' T U
    let B := Certificate.B q Q h H' T
    (U ^ 2 + ((Q ^ 2 - 1) * X + 0) * U + (-(Q ^ 2 * B)) = 0) ∧
    (U ^ 2 + (((Q ^ 2 - 1) / Q) * Y + 0) * U + (-B) = 0) ∧
    (2 * X - Certificate.tr Q * Y = (U ^ 2 + B) / U) ∧
    (2 * Y - Certificate.tr Q * X = -(U ^ 2 + Q ^ 2 * B) / (Q * U)) ∧
    (X - Q * Y = U) := by
  have hQ21 : Q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hQ1
  have hX := Certificate.X_eq q Q h H' T U; have hY := Certificate.Y_eq q Q h H' T U
  rw [Certificate.α_eq hQ hQ1, Certificate.β_eq hQ hQ1] at hX
  rw [Certificate.γ_eq hQ hQ1, Certificate.ε_eq hQ hQ1] at hY
  dsimp only
  refine ⟨by rw [hX]; field_simp [hQ21, hU]; ring, by rw [hY]; field_simp [hQ, hQ21, hU]; ring,
    by rw [hX, hY]; simp only [Certificate.tr]; field_simp [hQ, hQ21, hU]; ring,
    by rw [hX, hY]; simp only [Certificate.tr]; field_simp [hQ, hQ21, hU]; ring,
    by rw [hX, hY]; field_simp [hQ21, hU]; ring⟩

private structure GenericConicPoint (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K]
    (q Q h H' : K₀) where
  (x y X Y Z T : K)
  T_trans : Transcendental K₀ T
  x_cert : x = Certificate.x (algebraMap K₀ K q) (algebraMap K₀ K h) T
  y_cert : y = Certificate.y (algebraMap K₀ K q) (algebraMap K₀ K h) T
  X_trans_T : Transcendental (IntermediateField.adjoin K₀ ({T} : Set K)) X
  eqs : MatchingEquations (algebraMap K₀ K (Certificate.tr q)) (algebraMap K₀ K h)
    (algebraMap K₀ K (Certificate.tr Q)) (algebraMap K₀ K H') x y X Y Z
  trans : ∀ i : Fin 4, Transcendental K₀ (![x, y, X, Y] i)
  indep : let f := algebraMap K₀ K
    AlgebraicIndependent K₀ ![x - f (Certificate.x₀ q h) -
      f q * (y - f (Certificate.y₀ q h)), X - f Q * Y]
  jac : ∀ v : Fin 4,
    ((matchingJacobian (algebraMap K₀ K (Certificate.tr q)) (algebraMap K₀ K h)
      (algebraMap K₀ K (Certificate.tr Q)) (algebraMap K₀ K H') x y X Y Z).submatrix
        id (Fin.succAbove v.castSucc)).rank = 3

private theorem exists_generic_conic_point {K₀ : Type} [Field K₀] [CharZero K₀]
    {q Q h H' : K₀} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) (hQ : Q ≠ 0) (hQ1 : Q ^ 2 ≠ 1)
    (hh : h ≠ 0) (hH : H' ≠ 0) :
    Nonempty (GenericConicPoint K₀ (AlgebraicClosure (RatFunc (RatFunc K₀))) q Q h H') := by
  let K₁ := RatFunc K₀; let K₂ := RatFunc K₁; let K := AlgebraicClosure K₂
  let φ₁ : K₀ →+* K₁ := algebraMap K₀ K₁; let ι₁ : K₁ →+* K := algebraMap K₁ K
  let ι₀ : K₀ →+* K := algebraMap K₀ K
  have : CharZero K := charZero_of_injective_algebraMap (RingHom.injective ι₀)
  have h2K : (2 : K) ≠ 0 := by norm_num
  let T₁ : K₁ := RatFunc.X; let T : K := ι₁ T₁; let U : K := algebraMap K₂ K (RatFunc.X : K₂)
  have hT_trans : Transcendental K₀ T :=
    (transcendental_algebraMap_iff (RingHom.injective ι₁)).mpr (RatFunc.transcendental_X (K := K₀))
  have hU_trans : Transcendental K₁ U :=
    (transcendental_algebraMap_iff (algebraMap K₂ K).injective).mpr
      (RatFunc.transcendental_X (K := K₁))
  let q₁ := φ₁ q; let Q₁ := φ₁ Q; let h₁ := φ₁ h; let H₁ := φ₁ H'
  let qK := ι₀ q; let QK := ι₀ Q; let hK := ι₀ h; let HK := ι₀ H'
  have hqK : qK ≠ 0 := (map_ne_zero ι₀).mpr hq
  have hqK1 : qK ^ 2 ≠ 1 := fun e => hq1 (ι₀.injective (by simpa [qK] using e))
  have hQK : QK ≠ 0 := (map_ne_zero ι₀).mpr hQ
  have hQK1 : QK ^ 2 ≠ 1 := fun e => hQ1 (ι₀.injective (by simpa [QK] using e))
  have hhK : hK ≠ 0 := (map_ne_zero ι₀).mpr hh; have hHK : HK ≠ 0 := (map_ne_zero ι₀).mpr hH
  have hq₁ : q₁ ≠ 0 := (map_ne_zero φ₁).mpr hq
  have hq₁1 : q₁ ^ 2 ≠ 1 := fun e => hq1 (φ₁.injective (by simpa [q₁] using e))
  have hQ₁ : Q₁ ≠ 0 := (map_ne_zero φ₁).mpr hQ
  have hQ₁1 : Q₁ ^ 2 ≠ 1 := fun e => hQ1 (φ₁.injective (by simpa [Q₁] using e))
  let x := Certificate.x qK hK T; let y := Certificate.y qK hK T
  let X := Certificate.X qK QK hK HK T U; let Y := Certificate.Y qK QK hK HK T U
  have hι₀_eq (a : K₀) : ι₀ a = ι₁ (φ₁ a) := IsScalarTower.algebraMap_apply K₀ K₁ K a
  have hx_eq : Certificate.x qK hK T = ι₁ (Certificate.x q₁ h₁ T₁) := cert_map_x ι₁ hq₁ hq₁1
  have hB_eq : Certificate.B qK QK hK HK T = ι₁ (Certificate.B q₁ Q₁ h₁ H₁ T₁) :=
    cert_map_B ι₁ hq₁ hq₁1
  obtain ⟨hx_quad, hy_quad, hxy_id, hyx_id, hrecT⟩ :=
    cert_first_conic_identities h2K hqK hqK1 hhK hT_trans.ne_zero
  obtain ⟨hX_quad, hY_quad, hXY_id, hYX_id, hrecU⟩ :=
    cert_second_conic_identities (q := qK) (h := hK) (H' := HK) (T := T) hQK hQK1 hU_trans.ne_zero
  have hi₀ (a : K₀) : IsIntegral K₀ (ι₀ a) := isIntegral_algebraMap
  have hi₁ (a : K₁) : IsIntegral K₁ (ι₁ a) := isIntegral_algebraMap
  have hx_trans : Transcendental K₀ x := transcendental_of_monic_quad hT_trans
    (by convert hi₀ (q ^ 2 - 1) using 1; simp only [qK, map_sub, map_pow, map_one])
    (by convert hi₀ (-(q ^ 2 - 1) * Certificate.x₀ q h) using 1
        rw [cert_map_x₀]; simp only [qK, map_mul, map_neg, map_sub, map_pow, map_one])
    (by convert hi₀ (-(q ^ 2 * Certificate.b q h)) using 1
        rw [cert_map_b]; simp only [qK, map_neg, map_mul, map_pow]) hx_quad
  have hy_trans : Transcendental K₀ y := transcendental_of_monic_quad hT_trans
    (by convert hi₀ ((q ^ 2 - 1) / q) using 1; simp only [qK, map_div₀, map_sub, map_pow, map_one])
    (by convert hi₀ (-((q ^ 2 - 1) / q) * Certificate.y₀ q h) using 1
        rw [cert_map_y₀]; simp only [qK, map_mul, map_neg, map_div₀, map_sub, map_pow, map_one])
    (by convert hi₀ (-Certificate.b q h) using 1; rw [cert_map_b]; simp only [map_neg]) hy_quad
  have hX_trans₁ : Transcendental K₁ X := transcendental_of_monic_quad hU_trans
    (by convert hi₁ (Q₁ ^ 2 - 1) using 1; simp only [QK, Q₁, hι₀_eq, map_sub, map_pow, map_one])
    isIntegral_zero
    (by convert hi₁ (-(Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁)) using 1
        rw [hB_eq]; simp only [QK, Q₁, hι₀_eq, map_neg, map_mul, map_pow]) hX_quad
  have hY_trans₁ : Transcendental K₁ Y := transcendental_of_monic_quad hU_trans
    (by convert hi₁ ((Q₁ ^ 2 - 1) / Q₁) using 1
        simp only [QK, Q₁, hι₀_eq, map_div₀, map_sub, map_pow, map_one])
    isIntegral_zero
    (by convert hi₁ (-Certificate.B q₁ Q₁ h₁ H₁ T₁) using 1
        rw [hB_eq]; simp only [map_neg]) hY_quad
  have ha₄_map : Certificate.a₄ qK QK hK HK T = ι₁ (Certificate.a₄ q₁ Q₁ h₁ H₁ T₁) := by
    simp only [Certificate.a₄, Certificate.A, Certificate.α_eq hQK hQK1, Certificate.α_eq hQ₁ hQ₁1,
      hx_eq]; simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₃_map : Certificate.a₃ qK QK hK HK T = ι₁ (Certificate.a₃ q₁ Q₁ h₁ H₁ T₁) := by
    simp only [Certificate.a₃, Certificate.γ_eq hQK hQK1, Certificate.γ_eq hQ₁ hQ₁1]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₂_map : Certificate.a₂ qK QK hK HK T = ι₁ (Certificate.a₂ q₁ Q₁ h₁ H₁ T₁) := by
    simp only [Certificate.a₂, Certificate.A, Certificate.α_eq hQK hQK1, Certificate.α_eq hQ₁ hQ₁1,
      Certificate.β_eq hQK hQK1, Certificate.β_eq hQ₁ hQ₁1, hx_eq, hB_eq]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₁_map : Certificate.a₁ qK QK hK HK T = ι₁ (Certificate.a₁ q₁ Q₁ h₁ H₁ T₁) := by
    simp only [Certificate.a₁, Certificate.ε_eq hQK hQK1, Certificate.ε_eq hQ₁ hQ₁1, hB_eq]
    simp [QK, Q₁, hι₀_eq, map_ofNat]
  have ha₀_map : Certificate.a₀ qK QK hK HK T = ι₁ (Certificate.a₀ q₁ Q₁ h₁ H₁ T₁) := by
    simp only [Certificate.a₀, Certificate.A, Certificate.β_eq hQK hQK1, Certificate.β_eq hQ₁ hQ₁1,
      hx_eq, hB_eq]; simp [QK, Q₁, hι₀_eq, map_ofNat]
  let rhs : K := Certificate.a₄ qK QK hK HK T * U ^ 4 + Certificate.a₃ qK QK hK HK T * U ^ 3 +
    Certificate.a₂ qK QK hK HK T * U ^ 2 + Certificate.a₁ qK QK hK HK T * U +
    Certificate.a₀ qK QK hK HK T
  obtain ⟨W, hWsq⟩ := IsAlgClosed.exists_pow_nat_eq rhs (by decide : 0 < 2)
  let Z : K := W / U
  have hUZ : (U * Z) ^ 2 = rhs := by
    rw [show U * Z = W from mul_div_cancel₀ W hU_trans.ne_zero, hWsq]
  have hmatched :=
    (isMatched_param_iff h2K hqK hqK1 hQK hQK1 hhK hHK hT_trans.ne_zero hU_trans.ne_zero).mpr hUZ
  have ha₄_ne : Certificate.a₄ q₁ Q₁ h₁ H₁ T₁ ≠ 0 := fun h0 => by
    have hK0 : Certificate.a₄ qK QK hK HK T = 0 := by rw [ha₄_map, h0, map_zero]
    rw [Certificate.a₄, Certificate.α_eq hQK hQK1, Certificate.A] at hK0
    rcases mul_eq_zero.mp hK0 with hα | hA
    · exact div_ne_zero (by norm_num) (sub_ne_zero.mpr hQK1) (eq_zero_of_pow_eq_zero hα)
    · exact hx_trans (IsAlgebraic.of_pow (by decide : 0 < 2)
        (by rw [sub_eq_zero.mp hA]; exact isAlgebraic_natCast 4))
  have h2Z : 2 * Z ≠ 0 := fun h0 => by
    rw [(mul_eq_zero.mp h0).resolve_left h2K, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hUZ
    apply quartic_ne_zero_of_transcendental hU_trans ha₄_ne
    change ι₁ (Certificate.a₄ q₁ Q₁ h₁ H₁ T₁) * U ^ 4 +
      ι₁ (Certificate.a₃ q₁ Q₁ h₁ H₁ T₁) * U ^ 3 +
      ι₁ (Certificate.a₂ q₁ Q₁ h₁ H₁ T₁) * U ^ 2 +
      ι₁ (Certificate.a₁ q₁ Q₁ h₁ H₁ T₁) * U + ι₁ (Certificate.a₀ q₁ Q₁ h₁ H₁ T₁) = 0
    rw [← ha₄_map, ← ha₃_map, ← ha₂_map, ← ha₁_map, ← ha₀_map]; exact hUZ.symm
  have htr_q : ι₀ (Certificate.tr q) = Certificate.tr qK := by simp [Certificate.tr, qK]
  have htr_Q : ι₀ (Certificate.tr Q) = Certificate.tr QK := by simp [Certificate.tr, QK]
  have hX_trans_T : Transcendental (IntermediateField.adjoin K₀ ({T} : Set K)) X := by
    let L₁ := IntermediateField.adjoin K₀ ({T} : Set K)
    have hL₁_le : L₁ ≤ (IsScalarTower.toAlgHom K₀ K₁ K).fieldRange :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨T₁, rfl⟩)
    let eK₁ : K₁ ≃ₐ[K₀] (IsScalarTower.toAlgHom K₀ K₁ K).fieldRange :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K₀ K₁ K)
    let lift : L₁ →+* K₁ := eK₁.symm.toRingHom.comp
      { toFun := fun z => ⟨z.val, hL₁_le z.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hlift_inj : Function.Injective lift :=
      eK₁.symm.injective.comp fun _ _ h =>
        Subtype.ext (congrArg (Subtype.val : (IsScalarTower.toAlgHom K₀ K₁ K).fieldRange → K) h)
    have hlift_eq (z : L₁) : ι₁ (lift z) = z.val := by
      have := congrArg Subtype.val (eK₁.apply_symm_apply ⟨z.val, hL₁_le z.property⟩)
      exact this
    rintro ⟨p, hp0, hp⟩
    refine hX_trans₁ ⟨p.map lift, (Polynomial.map_ne_zero_iff hlift_inj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : ι₁.comp lift = algebraMap L₁ K := RingHom.ext hlift_eq
    change Polynomial.eval₂ (ι₁.comp lift) X p = 0
    rw [hcomp]
    exact hp
  refine ⟨⟨x, y, X, Y, Z, T, hT_trans, rfl, rfl, hX_trans_T,
      by rw [htr_q, htr_Q]; exact ⟨hmatched.first, hmatched.second, hmatched.third⟩, fun i => by
    fin_cases i
    · exact hx_trans
    · exact hy_trans
    · exact fun ha => hX_trans₁ (ha.extendScalars φ₁.injective)
    · exact fun ha => hY_trans₁ (ha.extendScalars φ₁.injective), ?_, ?_⟩⟩
  · convert algebraicIndependent_ratFunc_tower K₀ using 1
    funext i; fin_cases i
    · change x - ι₀ (Certificate.x₀ q h) - ι₀ q * (y - ι₀ (Certificate.y₀ q h)) = T
      rw [← cert_map_x₀, ← cert_map_y₀]; exact hrecT
    · exact hrecU
  · rw [htr_q, htr_Q]
    refine matchingJacobian_rank_three h2Z hhK hHK ?_ ?_ ?_ ?_
    · rw [hyx_id, cert_map_b]
      have hq2b : T ^ 2 + qK ^ 2 * ι₀ (Certificate.b q h) ≠ 0 := by
        have h0 := quadratic_ne_zero_of_transcendental hT_trans (q ^ 2 * Certificate.b q h)
        change T ^ 2 + ι₀ (q ^ 2 * Certificate.b q h) ≠ 0 at h0
        simpa only [qK, map_mul, map_pow] using h0
      exact div_ne_zero (neg_ne_zero.mpr hq2b) (mul_ne_zero hqK hT_trans.ne_zero)
    · rw [hxy_id, cert_map_b]
      have h0 := quadratic_ne_zero_of_transcendental hT_trans (Certificate.b q h)
      change T ^ 2 + ι₀ (Certificate.b q h) ≠ 0 at h0
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hhK) h0) hT_trans.ne_zero
    · rw [hXY_id, hB_eq]
      have h0 := quadratic_ne_zero_of_transcendental hU_trans (Certificate.B q₁ Q₁ h₁ H₁ T₁)
      change U ^ 2 + ι₁ (Certificate.B q₁ Q₁ h₁ H₁ T₁) ≠ 0 at h0
      exact div_ne_zero h0 hU_trans.ne_zero
    · rw [hYX_id, hB_eq]
      have hQ2B : U ^ 2 + QK ^ 2 * ι₁ (Certificate.B q₁ Q₁ h₁ H₁ T₁) ≠ 0 := by
        have h0 :=
          quadratic_ne_zero_of_transcendental hU_trans (Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁)
        change U ^ 2 + ι₁ (Q₁ ^ 2 * Certificate.B q₁ Q₁ h₁ H₁ T₁) ≠ 0 at h0
        simpa only [QK, Q₁, hι₀_eq, map_mul, map_pow] using h0
      exact div_ne_zero (neg_ne_zero.mpr hQ2B) (mul_ne_zero hQK hU_trans.ne_zero)

end GenericConic

/-! ### 4. Arbitrarily large two-prime rigid matched pins -/

section TwoPrimeRigidPin

open scoped PowerSeries LaurentSeries
attribute [local instance] twoPrimeRatFuncTower twoPrimeConicTower

private abbrev TwoPrimeBaseField := AlgebraicClosure ℚ
private abbrev TwoPrimeKnotField :=
  DoubleTwist.SpecializationField (DoubleTwist.SpecializationField TwoPrimeBaseField)

/-- The concrete algebraically closed characteristic-zero field tower in which the two-prime
rigid matched pins of `exists_two_prime_rigid_matchedPin` are constructed. -/
abbrev TwoPrimePinField : Type :=
  AlgebraicClosure (RatFunc (RatFunc
    (DoubleTwist.SpecializationField (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)))))

private local instance twoPrimeBaseTower₁ :
    IsScalarTower TwoPrimeBaseField TwoPrimeKnotField (RatFunc TwoPrimeKnotField) :=
  isScalarTower_ratFunc

private local instance twoPrimeBaseTower₂ :
    IsScalarTower TwoPrimeBaseField TwoPrimeKnotField (RatFunc (RatFunc TwoPrimeKnotField)) :=
  ⟨fun a b c => c.induction_on' fun p q _ => by
    rw [← RatFunc.mk_smul, ← RatFunc.mk_smul, ← RatFunc.mk_smul, smul_assoc]⟩

private local instance twoPrimeBaseTower :
    IsScalarTower TwoPrimeBaseField TwoPrimeKnotField
      (AlgebraicClosure (RatFunc (RatFunc TwoPrimeKnotField))) := isScalarTower_algClosure

private theorem exists_pair_of_traces {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {x y c : K} (hx : x ^ 2 ≠ 4) :
    ∃ a b : SL₂ K, tr a = x ∧ tr b = y ∧ tr (a * b) = c := by
  obtain ⟨q, hq, hq1, hqx⟩ := DoubleTwist.exists_eigenvalue_of_trace hx
  have hqd : q - q⁻¹ ≠ 0 := fun h0 => hq1 (by
    rw [pow_two]; nth_rewrite 2 [sub_eq_zero.mp h0]; exact mul_inv_cancel₀ hq)
  let d : K := (c - q⁻¹ * y) / (q - q⁻¹)
  refine ⟨⟨!![q, 0; 0, q⁻¹], by simp [det_fin_two, hq]⟩,
    ⟨!![d, 1; d * (y - d) - 1, y - d], by simp [det_fin_two]⟩,
    by simp [tr, trace_fin_two, hqx], by simp [tr, trace_fin_two], ?_⟩
  change (!![q, 0; 0, q⁻¹] * !![d, 1; d * (y - d) - 1, y - d]).trace = c
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, cons_val_fin_one, zero_mul, add_zero, zero_add, d]
  field_simp [hq, hqd]; ring

private theorem free_constituentDense_of_transcendental {F K : Type} [Field F] [Field K]
    [IsAlgClosed K] [Algebra F K] {B : BarGroups} (ρ : ∀ i, B.H i →* SL₂ K)
    {x y X Y Z c h C H' : K} (m : PolygonMatched B (fun i g => tr (ρ i g)) ![x, y, X, Y])
    (e : MatchingEquations c h C H' x y X Y Z)
    (hc : tr (ρ 0 (B.selfA 0 * B.selfB 0)) = c) (hC : tr (ρ 1 (B.selfA 1 * B.selfB 1)) = C)
    (hZ : Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - X * x)
    (ht : ∀ i : Fin 4, Transcendental F (![x, y, X, Y] i)) (h2 : (2 : K) ≠ 0) :
    ∀ i : Fin 3, ConstituentDense ((ρ i).comp (B.incl i 0)) := by
  have ht2 (i : Fin 4) : Transcendental F (![x, y, X, Y] i ^ 2) :=
    fun ha => ht i (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
  have hn2 (i : Fin 4) : ![x, y, X, Y] i ≠ 2 := fun he => ht i (he ▸ isAlgebraic_natCast 2)
  have hcomm_ne : ∀ {u v : SL₂ K} {a b m₀ k₀ t₀ : K}, tr u = a → tr v = b → tr (u * v) = m₀ →
      t₀ - 2 = k₀ * (a ^ 2 + b ^ 2 + m₀ ^ 2 - m₀ * a * b - 4) → t₀ ≠ 2 →
      tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
    intro u v a b m₀ k₀ t₀ ha hb hm he ht0 hr
    rw [SL2.trace_commutator, ha, hb, hm] at hr
    exact ht0 (by linear_combination he + k₀ * hr)
  have freeD : ∀ i : Fin 3, Transcendental F (tr (ρ i (B.selfA i)) ^ 2) →
      tr (ρ i (B.selfB i)) ≠ 0 →
      tr (ρ i (B.selfA i) * ρ i (B.selfB i) * (ρ i (B.selfA i))⁻¹ * (ρ i (B.selfB i))⁻¹) ≠ 2 →
      ConstituentDense ((ρ i).comp (B.incl i 0)) := fun i hu hv hcm => by
    obtain ⟨a, ha⟩ := (B.self_mem i).1; obtain ⟨b, hb⟩ := (B.self_mem i).2
    exact ConstituentDense.of_pair (F := F) _ a b
      (by
        simpa only [MonoidHom.comp_apply, ha, hb] using not_isReduciblePair_of_trace_commutator hcm)
      (by simpa only [MonoidHom.comp_apply, ha] using hu)
      (by simpa only [MonoidHom.comp_apply, hb] using hv)
  simp only [map_mul] at hc hC hZ
  intro i; fin_cases i
  · exact freeD 0 (m.p0.1 ▸ ht2 0) (m.p1.1 ▸ (ht 1).ne_zero)
      (hcomm_ne m.p0.1 m.p1.1 hc e.first (hn2 0))
  · exact freeD 1 (m.p2.1 ▸ ht2 2) (m.p3.1 ▸ (ht 3).ne_zero)
      (hcomm_ne m.p2.1 m.p3.1 hC e.second (hn2 1))
  · exact freeD 2 (m.p2.2 ▸ ht2 2) (m.p0.2.1 ▸ (ht 0).ne_zero)
      ((matchedFree_commutator m.p2.2 m.p0.2.1 hZ e.fricke h2) ▸ hn2 3)

private theorem external_trace_of_matching {K : Type*} [Field K] {a b l : SL₂ K}
    {x y c h t : K} (ha : tr a = x) (hb : tr b = y) (hc : tr (a * b) = c)
    (hcomm : Commute l (a * b)) (hreg : c ^ 2 ≠ 4)
    (hh : h * (c ^ 2 - 4) = tr l ^ 2 - 4)
    (heq : t - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4)) :
    tr (a * l * a⁻¹ * l⁻¹) = t := by
  have hex := PeripheralTrace.external_trace_of_isUnit a b l hcomm
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc.symm ▸ hreg)))
  rw [ha, hb, hc, ← hh] at hex
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (c ^ 2 - 4) * (tr (a * l * a⁻¹ * l⁻¹) - t) = 0 by
    linear_combination hex - (c ^ 2 - 4) * heq)).resolve_left (sub_ne_zero.mpr hreg))

private theorem exists_rigid_pin_of_satellites {K₀ K : Type} [Field K₀] [IsAlgClosed K₀]
    [CharZero K₀] [Field K] [IsAlgClosed K] [CharZero K] [Algebra K₀ K]
    {p₁ p₂ : ℕ} (hp₁ : Odd p₁) (hp₂ : Odd p₂) (hp₁5 : 5 ≤ p₁) (hp12 : p₁ < p₂)
    {q Q h₀ H₀ : K₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hc_ne : algebraMap K₀ K (Certificate.tr q) ≠ 0)
    (hC_ne : algebraMap K₀ K (Certificate.tr Q) ≠ 0)
    (hc4 : algebraMap K₀ K (Certificate.tr q) ^ 2 ≠ 4)
    (hC4 : algebraMap K₀ K (Certificate.tr Q) ^ 2 ≠ 4)
    (hh_ne : algebraMap K₀ K h₀ ≠ 0) (hH_ne : algebraMap K₀ K H₀ ≠ 0)
    (hdeg36 : max (External.jInvariant q Q h₀ H₀).num.natDegree
      (External.jInvariant q Q h₀ H₀).denom.natDegree = 36)
    (pt : GenericConicPoint K₀ K q Q h₀ H₀)
    (σ₁ : SatelliteKnotGroup p₁ →* SL₂ K) (σ₂ : SatelliteKnotGroup p₂ →* SL₂ K)
    (hσ₁_mer : tr (σ₁ (satelliteMeridian p₁)) = algebraMap K₀ K (Certificate.tr q))
    (hσ₂_mer : tr (σ₂ (satelliteMeridian p₂)) = algebraMap K₀ K (Certificate.tr Q))
    (hσ₁_h : algebraMap K₀ K h₀ * (algebraMap K₀ K (Certificate.tr q) ^ 2 - 4) =
      tr (σ₁ (satelliteLongitude p₁)) ^ 2 - 4)
    (hσ₂_h : algebraMap K₀ K H₀ * (algebraMap K₀ K (Certificate.tr Q) ^ 2 - 4) =
      tr (σ₂ (satelliteLongitude p₂)) ^ 2 - 4)
    (hσ₁_gl : tr (σ₁ (satelliteGluingMeridian p₁)) ^ 2 ≠ 4)
    (hσ₂_gl : tr (σ₂ (satelliteGluingMeridian p₂)) ^ 2 ≠ 4)
    (hσ₁_Ld : ConstituentDense (σ₁.comp (satelliteLinkHom p₁)))
    (hσ₂_Ld : ConstituentDense (σ₂.comp (satelliteLinkHom p₂)))
    (hσ₁_Td : ConstituentDense (σ₁.comp (satelliteCompanionHom p₁)))
    (hσ₂_Td : ConstituentDense (σ₂.comp (satelliteCompanionHom p₂)))
    (hσ₁_link : tr (σ₁ (satelliteLinkHom p₁
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2)
    (hσ₂_link : tr (σ₂ (satelliteLinkHom p₂
      (LinkGroup.u * LinkGroup.v * LinkGroup.u⁻¹ * LinkGroup.v⁻¹))) ≠ 2)
    (hσ₁_comp : tr (σ₁ (satelliteCompanionHom p₁
      (companionAxis p₁ * companionB p₁ * (companionAxis p₁)⁻¹ * (companionB p₁)⁻¹))) ≠ 2)
    (hσ₂_comp : tr (σ₂ (satelliteCompanionHom p₂
      (companionAxis p₂ * companionB p₂ * (companionAxis p₂)⁻¹ * (companionB p₂)⁻¹))) ≠ 2) :
    ∃ pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂), pin.Rigid ∧
      pin.c = algebraMap K₀ K (Certificate.tr q) ∧ pin.C = algebraMap K₀ K (Certificate.tr Q) ∧
      pin.h = algebraMap K₀ K h₀ ∧ pin.H' = algebraMap K₀ K H₀ ∧
      pin.x = pt.x ∧ pin.y = pt.y ∧ pin.X = pt.X ∧ pin.Y = pt.Y ∧
      tr (pin.ρ 0 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 0)) =
        tr (σ₁ (satelliteGluingMeridian p₁)) ∧
      tr (pin.ρ 1 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 1)) =
        tr (σ₂ (satelliteGluingMeridian p₂)) := by
  have h2K : (2 : K) ≠ 0 := by norm_num
  let c := algebraMap K₀ K (Certificate.tr q); let C := algebraMap K₀ K (Certificate.tr Q)
  let h := algebraMap K₀ K h₀; let H' := algebraMap K₀ K H₀
  have hx_tr : Transcendental K₀ pt.x := pt.trans 0
  have hX_tr : Transcendental K₀ pt.X := pt.trans 2
  have hx4 : pt.x ^ 2 ≠ 4 := fun e =>
    hx_tr (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4))
  have hX4 : pt.X ^ 2 ≠ 4 := fun e =>
    hX_tr (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4))
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := exists_pair_of_traces (x := pt.x) (y := pt.y) (c := c) hx4
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := exists_pair_of_traces (x := pt.X) (y := pt.Y) (c := C) hX4
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁₂⟩ :=
    exists_pair_of_traces (x := pt.X) (y := pt.x) (c := (pt.Z + pt.X * pt.x) / 2) hX4
  let f₀ := FreeGroup.lift ![a₀, b₀]; let f₁ := FreeGroup.lift ![a₁, b₁]
  let ρ₂ := FreeGroup.lift ![g₁, g₂]
  obtain ⟨ρ₀, _, hρ₀_knot, hρ₀_free⟩ := SatelliteRealization.exists_knotBar_rep
    (satelliteMeridian p₁) σ₁ f₀ (by rw [hσ₁_mer]; simp [f₀, hab₀, c]) (by rw [hσ₁_mer]; exact hc4)
  obtain ⟨ρ₁, _, hρ₁_knot, hρ₁_free⟩ := SatelliteRealization.exists_knotBar_rep
    (satelliteMeridian p₂) σ₂ f₁ (by rw [hσ₂_mer]; simp [f₁, hab₁, C]) (by rw [hσ₂_mer]; exact hC4)
  let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
  let ρ : ∀ i, B.H i →* SL₂ K | ⟨0, _⟩ => ρ₀ | ⟨1, _⟩ => ρ₁ | ⟨_ + 2, _⟩ => ρ₂
  have htr_0a : tr (ρ 0 (B.selfA 0)) = pt.x := by
    change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)))) = pt.x
    rw [hρ₀_free, SatelliteRealization.trace_changeBasis]; simp [f₀, ha₀]
  have htr_0b : tr (ρ 0 (B.selfB 0)) = pt.y := by
    change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)))) = pt.y
    rw [hρ₀_free, SatelliteRealization.trace_changeBasis]; simp [f₀, hb₀]
  have htr_0ab : tr (ρ 0 (B.selfA 0 * B.selfB 0)) = c := by
    change tr (ρ₀ (satelliteSelfA p₁ * satelliteSelfB p₁)) = c
    rw [satelliteSelf_mul_eq_meridian, satelliteKnotIncl]
    exact (congrArg tr (hρ₀_knot _)).trans hσ₁_mer
  have htr_1a : tr (ρ 1 (B.selfA 1)) = pt.X := by
    change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 0)))) = pt.X
    rw [hρ₁_free, SatelliteRealization.trace_changeBasis]; simp [f₁, ha₁]
  have htr_1b : tr (ρ 1 (B.selfB 1)) = pt.Y := by
    change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of 1)))) = pt.Y
    rw [hρ₁_free, SatelliteRealization.trace_changeBasis]; simp [f₁, hb₁]
  have htr_1ab : tr (ρ 1 (B.selfA 1 * B.selfB 1)) = C := by
    change tr (ρ₁ (satelliteSelfA p₂ * satelliteSelfB p₂)) = C
    rw [satelliteSelf_mul_eq_meridian, satelliteKnotIncl]
    exact (congrArg tr (hρ₁_knot _)).trans hσ₂_mer
  have htr_2a : tr (ρ 2 (B.selfA 2)) = pt.X := by
    change tr (ρ₂ (FreeGroup.of 0)) = pt.X; simpa [ρ₂] using hg₁
  have htr_2b : tr (ρ 2 (B.selfB 2)) = pt.x := by
    change tr (ρ₂ (FreeGroup.of 1)) = pt.x; simpa [ρ₂] using hg₂
  have hZ_def : pt.Z = 2 * tr (ρ 2 (B.selfA 2 * B.selfB 2)) - pt.X * pt.x := by
    have hmul : ρ 2 (B.selfA 2 * B.selfB 2) = g₁ * g₂ := by
      rw [map_mul]; change ρ₂ (FreeGroup.of 0) * ρ₂ (FreeGroup.of 1) = g₁ * g₂; simp [ρ₂]
    rw [hmul, hg₁₂]; field_simp [h2K]; ring
  have hh_def : h * (c ^ 2 - 4) = tr (ρ 0 (B.long 0)) ^ 2 - 4 := by
    change h * (c ^ 2 - 4) =
      tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLongitude p₁)))) ^ 2 - 4
    rw [hρ₀_knot]; exact hσ₁_h
  have hH_def : H' * (C ^ 2 - 4) = tr (ρ 1 (B.long 1)) ^ 2 - 4 := by
    change H' * (C ^ 2 - 4) =
      tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLongitude p₂)))) ^ 2 - 4
    rw [hρ₁_knot]; exact hσ₂_h
  have hpoly : PolygonMatched B (fun i g => (ρ i g).val.trace) ![pt.x, pt.y, pt.X, pt.Y] :=
    ⟨⟨htr_0a, htr_2b, by
        change tr (ρ 0 (B.selfA 0 * B.long 0 * (B.selfA 0)⁻¹ * (B.long 0)⁻¹)) = pt.x
        simp only [map_mul, map_inv]
        exact external_trace_of_matching htr_0a htr_0b (by simpa [map_mul] using htr_0ab)
          (by simpa [map_mul] using (B.long_comm 0).map (ρ 0)) hc4 hh_def pt.eqs.first⟩,
      ⟨htr_0b, by
        change tr (ρ 1 (B.selfA 1 * B.long 1 * (B.selfA 1)⁻¹ * (B.long 1)⁻¹)) = pt.y
        simp only [map_mul, map_inv]
        exact external_trace_of_matching htr_1a htr_1b (by simpa [map_mul] using htr_1ab)
          (by simpa [map_mul] using (B.long_comm 1).map (ρ 1)) hC4 hH_def pt.eqs.second⟩,
      ⟨htr_1a, htr_2a⟩,
      ⟨htr_1b, by
        change tr (ρ 2 (B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)) = pt.Y
        simp only [map_mul, map_inv]
        exact matchedFree_commutator htr_2a htr_2b (by simpa [map_mul] using hZ_def)
          pt.eqs.fricke h2K⟩⟩
  have hfree_dense := free_constituentDense_of_transcendental (F := K₀) ρ hpoly pt.eqs
    htr_0ab htr_1ab hZ_def pt.trans h2K
  let pin : MatchedPinData K B :=
    { ρ := ρ, c := c, h := h, C := C, H' := H', x := pt.x, y := pt.y, X := pt.X, Y := pt.Y,
      Z := pt.Z, eqs := pt.eqs, matched := hpoly, tr_c := htr_0ab, tr_C := htr_1ab,
      h_def := hh_def, H'_def := hH_def, Z_def := hZ_def,
      generic := ⟨hc4, hh_ne, hC4, hH_ne⟩,
      regular_gluing := fun i => by
        fin_cases i
        · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteGluingMeridian p₁)))) ^ 2 ≠ 4
          rw [hρ₀_knot]; exact hσ₁_gl
        · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteGluingMeridian p₂)))) ^ 2 ≠ 4
          rw [hρ₁_knot]; exact hσ₂_gl,
      dense_constituent := fun i j hij => by
        fin_cases j
        · exact hfree_dense i
        · fin_cases i
          · change ConstituentDense ((ρ 0).comp (B.incl 0 1))
            rw [show (ρ 0).comp (B.incl 0 1) = σ₁.comp (satelliteLinkHom p₁) from
              MonoidHom.ext fun g => hρ₀_knot (satelliteLinkHom p₁ g)]; exact hσ₁_Ld
          · change ConstituentDense ((ρ 1).comp (B.incl 1 1))
            rw [show (ρ 1).comp (B.incl 1 1) = σ₂.comp (satelliteLinkHom p₂) from
              MonoidHom.ext fun g => hρ₁_knot (satelliteLinkHom p₂ g)]; exact hσ₂_Ld
          · exact (hij.elim (fun h => h rfl) (by decide)).elim
        · fin_cases i
          · change ConstituentDense ((ρ 0).comp (B.incl 0 2))
            rw [show (ρ 0).comp (B.incl 0 2) = σ₁.comp (satelliteCompanionHom p₁) from
              MonoidHom.ext fun g => hρ₀_knot (satelliteCompanionHom p₁ g)]; exact hσ₁_Td
          · change ConstituentDense ((ρ 1).comp (B.incl 1 2))
            rw [show (ρ 1).comp (B.incl 1 2) = σ₂.comp (satelliteCompanionHom p₂) from
              MonoidHom.ext fun g => hρ₁_knot (satelliteCompanionHom p₂ g)]; exact hσ₂_Td
          · exact (hij.elim (fun h => h rfl) (by decide)).elim,
      jacobian := pt.jac }
  refine ⟨pin, MatchedPoint.rigid_of_marked_satellites (k₀ := K₀) pin
    (MatchedPoint.satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂) (p := ![p₁, p₂])
    (MatchedPoint.satelliteKnotBarSatellite p₁ p₂ hp₁ hp₂)
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> dsimp <;> omega)
    (MatchedPoint.satelliteBarGroups_handle_generators p₁ p₂ hp₁ hp₂)
    (MatchedPoint.satelliteBarGroups_handle_external p₁ p₂ hp₁ hp₂)
    hq hQ hdeg36 ⟨rfl, rfl, rfl, rfl⟩ pt.indep
    ⟨(pt.trans 0).ne_zero, (pt.trans 1).ne_zero, (pt.trans 2).ne_zero, (pt.trans 3).ne_zero,
      hc_ne, hC_ne⟩ ?_ ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    congrArg tr (hρ₀_knot _), congrArg tr (hρ₁_knot _)⟩
  · intro i; fin_cases i
    · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLinkHom p₁ _)))) ≠ 2
      rw [hρ₀_knot]; exact hσ₁_link
    · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteLinkHom p₂ _)))) ≠ 2
      rw [hρ₁_knot]; exact hσ₂_link
  · intro i; fin_cases i
    · change tr (ρ₀ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteCompanionHom p₁ _)))) ≠ 2
      rw [hρ₀_knot]; exact hσ₁_comp
    · change tr (ρ₁ (QuotientGroup.mk (Monoid.Coprod.inr (satelliteCompanionHom p₂ _)))) ≠ 2
      rw [hρ₁_knot]; exact hσ₂_comp

private theorem twoPrimePin_polygon_indep
    {p₁ p₂ : ℕ}
    (rep₁A : DoubleTwist.PeripheralRepresentation
      (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) (-(2 * p₁ : ℕ)) 1)
    (rep₂ : DoubleTwist.PeripheralRepresentation TwoPrimeKnotField (-(2 * p₂ : ℕ)) 1)
    {q₁ : DoubleTwist.SpecializationField (AlgebraicClosure ℚ)} {Q : TwoPrimeKnotField}
    (hq₁ : q₁ ≠ 0) (hq₁1 : q₁ ^ 2 ≠ 1)
    (hcA_trans : Transcendental (AlgebraicClosure ℚ) rep₁A.point.1)
    (hcA4 : rep₁A.point.1 ^ 2 ≠ 4) (hhcA : rep₁A.h * (rep₁A.point.1 ^ 2 - 4) + 1 ≠ 0)
    (hCK_trans : Transcendental (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) rep₂.point.1)
    (hC₀4 : rep₂.point.1 ^ 2 ≠ 4)
    (hqc : algebraMap (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) TwoPrimeKnotField q₁ +
      (algebraMap (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) TwoPrimeKnotField q₁)⁻¹ =
      algebraMap (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) TwoPrimeKnotField
        rep₁A.point.1)
    (hQC : Q + Q⁻¹ = rep₂.point.1)
    (pt : GenericConicPoint TwoPrimeKnotField TwoPrimePinField
      (algebraMap (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) TwoPrimeKnotField q₁) Q
      (algebraMap (DoubleTwist.SpecializationField (AlgebraicClosure ℚ)) TwoPrimeKnotField rep₁A.h)
      rep₂.h) :
    AlgebraicIndependent (AlgebraicClosure ℚ) ![pt.x, pt.y, pt.X, pt.Y] := by
  let k₀ := AlgebraicClosure ℚ
  let A := DoubleTwist.SpecializationField k₀
  let K₀ := TwoPrimeKnotField
  let K := TwoPrimePinField
  let ι₀ : K₀ →+* K := algebraMap K₀ K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k₀ A).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k₀ K₀).injective
  have : CharZero K := charZero_of_injective_algebraMap (RingHom.injective ι₀)
  have : IsScalarTower A K₀ (RatFunc K₀) := isScalarTower_ratFunc
  have : IsScalarTower A K₀ (RatFunc (RatFunc K₀)) :=
    ⟨fun a b c => c.induction_on' fun p q _ => by
      rw [← RatFunc.mk_smul, ← RatFunc.mk_smul, ← RatFunc.mk_smul, smul_assoc]⟩
  have : IsScalarTower A K₀ K := isScalarTower_algClosure
  have : IsScalarTower k₀ A K := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k₀ K₀ K, IsScalarTower.algebraMap_apply k₀ A K₀,
      ← IsScalarTower.algebraMap_apply A K₀ K]
  let M := IntermediateField.adjoin A ({pt.T} : Set K)
  let TM : M := ⟨pt.T, IntermediateField.mem_adjoin_simple_self A pt.T⟩
  let qM : M := algebraMap A M q₁
  let hM : M := algebraMap A M rep₁A.h
  have hqM : qM ≠ 0 := (map_ne_zero (algebraMap A M)).mpr hq₁
  have hqM1 : qM ^ 2 ≠ 1 := fun e => hq₁1 ((algebraMap A M).injective (by
    simpa [qM, map_pow, map_one] using e))
  have hqeqM : M.val qM = ι₀ (algebraMap A K₀ q₁) :=
    IsScalarTower.algebraMap_apply A K₀ K q₁
  have hheqM : M.val hM = ι₀ (algebraMap A K₀ rep₁A.h) :=
    IsScalarTower.algebraMap_apply A K₀ K rep₁A.h
  have hx_mem : pt.x ∈ M := by
    let xM : M := Certificate.x qM hM TM
    have hx_eqM : (xM : K) = pt.x := by
      change M.val.toRingHom (Certificate.x qM hM TM) = pt.x
      rw [← cert_map_x M.val.toRingHom hqM hqM1, pt.x_cert]
      exact congrArg (fun a => Certificate.x a _ _) hqeqM |>.trans
        (congrArg (fun b => Certificate.x _ b _) hheqM)
    rw [← hx_eqM]
    exact xM.property
  have hy_mem : pt.y ∈ M := by
    let yM : M := Certificate.y qM hM TM
    have hy_eqM : (yM : K) = pt.y := by
      change M.val.toRingHom (Certificate.y qM hM TM) = pt.y
      rw [← cert_map_y M.val.toRingHom hqM hqM1, pt.y_cert]
      exact congrArg (fun a => Certificate.y a _ _) hqeqM |>.trans
        (congrArg (fun b => Certificate.y _ b _) hheqM)
    rw [← hy_eqM]
    exact yM.property
  have hheqK : algebraMap A K rep₁A.h = ι₀ (algebraMap A K₀ rep₁A.h) := hheqM
  have hceqK : algebraMap A K rep₁A.point.1 =
      ι₀ (Certificate.tr (algebraMap A K₀ q₁)) := by
    rw [show Certificate.tr (algebraMap A K₀ q₁) = algebraMap A K₀ rep₁A.point.1 from hqc]
    exact IsScalarTower.algebraMap_apply A K₀ K rep₁A.point.1
  have hCeqK : ι₀ rep₂.point.1 = ι₀ (Certificate.tr Q) := (congrArg ι₀ hQC).symm
  exact algebraicIndependent_of_matched_conics_tower (F := k₀) (A := A) (K₀ := K₀) (K := K)
    (by norm_num : (2 : A) ≠ 0) hcA_trans hcA4 rep₁A.nonzero hhcA hCK_trans hC₀4 rep₂.nonzero
    pt.T_trans hx_mem hy_mem (pt.trans 0) (pt.trans 1) pt.X_trans_T
    (by rw [hheqK, hceqK]; exact pt.eqs.first)
    (by rw [hCeqK]; exact pt.eqs.second)

/-- Core two-prime rigid matched pin construction in the explicit tower `TwoPrimePinField`,
together with algebraic independence of the four ordinary polygon traces `![x, y, X, Y]` over `ℚ`
(Proposition 3.2(1), paper X lines 1158–1159, 1190–1194) and transcendence of all four shared
meridian squared traces over `ℚ`. -/
theorem exists_two_prime_rigid_matchedPin_core (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (_ : CharZero TwoPrimePinField) (_ : Algebra (AlgebraicClosure ℚ) TwoPrimePinField)
      (pin : MatchedPinData TwoPrimePinField (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 ∧
      AlgebraicIndependent ℚ ![pin.x, pin.y, pin.X, pin.Y] ∧
      Transcendental ℚ (pin.c ^ 2) ∧
      Transcendental ℚ
        (tr (pin.ρ 0 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 0)) ^ 2) ∧
      Transcendental ℚ (pin.C ^ 2) ∧
      Transcendental ℚ
        (tr (pin.ρ 1 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 1)) ^ 2) := by
  let k₀ := AlgebraicClosure ℚ
  let A := DoubleTwist.SpecializationField k₀
  let K₀ := DoubleTwist.SpecializationField A
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k₀ A).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k₀ K₀).injective
  obtain ⟨p₁, p₂, hp₁_p, hp₂_p, hN, hp₁5, hp12, rep₁A, rep₂, q₁, Q,
    hW₁A, hW₂A, hq₁, hq₁1, hq₁c, hQ, hQ1, hQC, hcA_ne, hC₀_ne, hcA4, hC₀4, hhcA, hdeg36, hP₀⟩ :=
    exists_two_prime_knot_data_in_open N P hP
  have hp₁ : Odd p₁ := hp₁_p.odd_of_ne_two (by omega)
  have hp₂ : Odd p₂ := hp₂_p.odd_of_ne_two (by omega)
  let rep₁ := rep₁A.map (algebraMap A K₀)
  let q : K₀ := algebraMap A K₀ q₁
  have hq : q ≠ 0 := (map_ne_zero (algebraMap A K₀)).mpr hq₁
  have hq1 : q ^ 2 ≠ 1 := fun e => hq₁1 ((algebraMap A K₀).injective (by
    simpa [q, map_pow, map_one] using e))
  have hqc : q + q⁻¹ = rep₁.point.1 := by
    rw [DoubleTwist.PeripheralRepresentation.map_point]
    simpa [q, map_add, map_inv₀] using congrArg (algebraMap A K₀) hq₁c
  have hc₀_ne : rep₁.point.1 ≠ 0 := by
    rw [DoubleTwist.PeripheralRepresentation.map_point]
    exact (map_ne_zero (algebraMap A K₀)).mpr hcA_ne
  have hc₀4 : rep₁.point.1 ^ 2 ≠ 4 := by
    rw [DoubleTwist.PeripheralRepresentation.map_point]
    exact fun e => hcA4 ((algebraMap A K₀).injective (by simpa [map_pow, map_ofNat] using e))
  have hW₁₀ : Transcendental k₀ (tr (DoubleTwist.w rep₁.u rep₁.v)) := by
    rw [DoubleTwist.PeripheralRepresentation.map_wordTrace]
    exact (transcendental_algebraMap_iff (algebraMap A K₀).injective).mpr hW₁A
  have hW₂₀ : Transcendental k₀ (tr (DoubleTwist.w rep₂.u rep₂.v)) :=
    hW₂A.restrictScalars (algebraMap k₀ A).injective
  let K := AlgebraicClosure (RatFunc (RatFunc K₀))
  let ι₀ : K₀ →+* K := algebraMap K₀ K
  have hι₀_inj : Function.Injective ι₀ := RingHom.injective ι₀
  have : CharZero K := charZero_of_injective_algebraMap hι₀_inj
  have hrep₁_hA : rep₁.h = algebraMap A K₀ rep₁A.h := by
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₁] using
      congrArg Prod.snd (rep₁A.map_point (algebraMap A K₀))
  obtain ⟨pt⟩ := exists_generic_conic_point hq hq1 hQ hQ1 rep₁.nonzero rep₂.nonzero
  let rep₁K := rep₁.map ι₀; let rep₂K := rep₂.map ι₀
  have hW₁ : Transcendental k₀ (tr (DoubleTwist.w rep₁K.u rep₁K.v)) := by
    rw [DoubleTwist.PeripheralRepresentation.map_wordTrace]
    exact (transcendental_algebraMap_iff hι₀_inj).mpr hW₁₀
  have hW₂ : Transcendental k₀ (tr (DoubleTwist.w rep₂K.u rep₂K.v)) := by
    rw [DoubleTwist.PeripheralRepresentation.map_wordTrace]
    exact (transcendental_algebraMap_iff hι₀_inj).mpr hW₂₀
  obtain ⟨σ₁, hσ₁_mer, hσ₁_v, hσ₁_gl, hσ₁_h, hσ₁_Ld, hσ₁_Td, hσ₁_comp⟩ :=
    exists_presented_satellite_of_peripheral (F := k₀) hp₁ hp₁5 rep₁K hW₁
  obtain ⟨σ₂, hσ₂_mer, hσ₂_v, hσ₂_gl, hσ₂_h, hσ₂_Ld, hσ₂_Td, hσ₂_comp⟩ :=
    exists_presented_satellite_of_peripheral (F := k₀) hp₂ (by omega) rep₂K hW₂
  have hrep₁_tr : tr rep₁K.u = ι₀ (Certificate.tr q) := by
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₁K, Certificate.tr, hqc] using
      congrArg Prod.fst (rep₁.map_point ι₀)
  have hrep₂_tr : tr rep₂K.u = ι₀ (Certificate.tr Q) := by
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₂K, Certificate.tr, hQC] using
      congrArg Prod.fst (rep₂.map_point ι₀)
  have hrep₁_h : rep₁K.h = ι₀ rep₁.h := by
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₁K] using
      congrArg Prod.snd (rep₁.map_point ι₀)
  have hrep₂_h : rep₂K.h = ι₀ rep₂.h := by
    simpa [DoubleTwist.PeripheralRepresentation.point, rep₂K] using
      congrArg Prod.snd (rep₂.map_point ι₀)
  have hc_tr : ι₀ (Certificate.tr q) = ι₀ rep₁.point.1 := congrArg ι₀ hqc
  have hC_tr : ι₀ (Certificate.tr Q) = ι₀ rep₂.point.1 := congrArg ι₀ hQC
  obtain ⟨pin, hrigid, hpc, hpC, hph, hpH, hpx, hpy, hpX, hpY, hpgl0, hpgl1⟩ :=
    exists_rigid_pin_of_satellites hp₁ hp₂ hp₁5 hp12 hq hQ
      (by change ι₀ (Certificate.tr q) ≠ 0; rw [hc_tr]; exact (map_ne_zero ι₀).mpr hc₀_ne)
      (by change ι₀ (Certificate.tr Q) ≠ 0; rw [hC_tr]; exact (map_ne_zero ι₀).mpr hC₀_ne)
      (by change ι₀ (Certificate.tr q) ^ 2 ≠ 4; rw [hc_tr]; exact fun e =>
          hc₀4 (ι₀.injective (by simpa [map_pow, map_ofNat] using e)))
      (by change ι₀ (Certificate.tr Q) ^ 2 ≠ 4; rw [hC_tr]; exact fun e =>
          hC₀4 (ι₀.injective (by simpa [map_pow, map_ofNat] using e)))
      ((map_ne_zero ι₀).mpr rep₁.nonzero) ((map_ne_zero ι₀).mpr rep₂.nonzero)
      (by simpa [q, hrep₁_hA] using hdeg36) pt σ₁ σ₂
      (by rw [hσ₁_mer]; exact hrep₁_tr) (by rw [hσ₂_mer]; exact hrep₂_tr)
      (by change ι₀ rep₁.h * (ι₀ (Certificate.tr q) ^ 2 - 4) = _;
          rw [← hrep₁_h, ← hrep₁_tr]; exact hσ₁_h)
      (by change ι₀ rep₂.h * (ι₀ (Certificate.tr Q) ^ 2 - 4) = _;
          rw [← hrep₂_h, ← hrep₂_tr]; exact hσ₂_h)
      (by rw [hσ₁_gl]; exact fun e =>
          hW₁ (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4)))
      (by rw [hσ₂_gl]; exact fun e =>
          hW₂ (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [e]; exact isAlgebraic_natCast 4)))
      hσ₁_Ld hσ₂_Ld hσ₁_Td hσ₂_Td
      (by simp only [map_mul, map_inv]
          change tr (σ₁ (satelliteMeridian p₁) * σ₁ (satelliteLinkHom p₁ LinkGroup.v) *
            (σ₁ (satelliteMeridian p₁))⁻¹ * (σ₁ (satelliteLinkHom p₁ LinkGroup.v))⁻¹) ≠ 2
          rw [hσ₁_mer, hσ₁_v]; exact rep₁K.irreducible)
      (by simp only [map_mul, map_inv]
          change tr (σ₂ (satelliteMeridian p₂) * σ₂ (satelliteLinkHom p₂ LinkGroup.v) *
            (σ₂ (satelliteMeridian p₂))⁻¹ * (σ₂ (satelliteLinkHom p₂ LinkGroup.v))⁻¹) ≠ 2
          rw [hσ₂_mer, hσ₂_v]; exact rep₂K.irreducible)
      hσ₁_comp hσ₂_comp
  have hP_pin : MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 := by
    let φ : K₀ →ₐ[k₀] K := IsScalarTower.toAlgHom k₀ K₀ K
    have hcomp : (MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] :
        MvPolynomial (Fin 4) k₀ →ₐ[k₀] K) =
        φ.comp (MvPolynomial.aeval ![algebraMap A K₀ rep₁A.point.1, rep₂.point.1,
          algebraMap A K₀ rep₁A.h, rep₂.h]) := by
      ext i; fin_cases i
      · have h1 : rep₁.point.1 = algebraMap A K₀ rep₁A.point.1 :=
          congrArg Prod.fst (rep₁A.map_point (algebraMap A K₀))
        simpa [φ, h1] using hpc.trans hc_tr
      · simpa [φ] using hpC.trans hC_tr
      · simpa [φ, hrep₁_hA] using hph
      · simpa [φ] using hpH
    rw [DFunLike.congr_fun hcomp P]
    exact (map_ne_zero φ).mpr hP₀
  -- Meridian trace transcendences over `k₀` and `A` via `DoubleTwist.generic_peripheral_traces`.
  have hcA_sq_trans : Transcendental k₀ (rep₁A.point.1 ^ 2) :=
    (DoubleTwist.generic_peripheral_traces (k := k₀) (by omega) rep₁A.equalTrace
      rep₁A.relator hW₁A).1
  have hCK_sq_trans : Transcendental A (rep₂.point.1 ^ 2) :=
    (DoubleTwist.generic_peripheral_traces (k := A) (by omega) rep₂.equalTrace
      rep₂.relator hW₂A).1
  have hcA_trans : Transcendental k₀ rep₁A.point.1 := fun ha =>
    hcA_sq_trans (ha.pow 2)
  have hCK_trans : Transcendental A rep₂.point.1 := fun ha =>
    hCK_sq_trans (ha.pow 2)
  -- Algebraic independence of `![pin.x, pin.y, pin.X, pin.Y]` over `ℚ`.
  have hpoly_indep : AlgebraicIndependent ℚ ![pin.x, pin.y, pin.X, pin.Y] := by
    have hqc' : algebraMap A K₀ q₁ + (algebraMap A K₀ q₁)⁻¹ = algebraMap A K₀ rep₁A.point.1 := by
      have h1 : rep₁.point.1 = algebraMap A K₀ rep₁A.point.1 :=
        congrArg Prod.fst (rep₁A.map_point (algebraMap A K₀))
      rwa [← h1]
    have hind_k₀ := twoPrimePin_polygon_indep rep₁A rep₂ hq₁ hq₁1 hcA_trans hcA4 hhcA
      hCK_trans hC₀4 hqc' hQC (hrep₁_hA ▸ pt)
    have hvec : (![pin.x, pin.y, pin.X, pin.Y] : Fin 4 → K) =
        ![(hrep₁_hA ▸ pt).x, (hrep₁_hA ▸ pt).y, (hrep₁_hA ▸ pt).X, (hrep₁_hA ▸ pt).Y] := by
      cases hrep₁_hA
      funext i; fin_cases i <;> assumption
    rw [hvec, algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hPeq
    apply MvPolynomial.map_injective (algebraMap ℚ k₀) (algebraMap ℚ k₀).injective
    apply (algebraicIndependent_iff_injective_aeval.mp hind_k₀)
    have hqeq : (algebraMap k₀ TwoPrimePinField).comp (algebraMap ℚ k₀) =
        algebraMap ℚ TwoPrimePinField := Subsingleton.elim _ _
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map, hqeq]
    exact hPeq
  -- Shared meridian squared-trace transcendences over `ℚ`.
  have htr_c2 : Transcendental ℚ (pin.c ^ 2) := by
    have hc_eq : pin.c ^ 2 = ι₀ (algebraMap A K₀ (rep₁A.point.1 ^ 2)) := by
      have h1 : rep₁.point.1 = algebraMap A K₀ rep₁A.point.1 :=
        congrArg Prod.fst (rep₁A.map_point (algebraMap A K₀))
      rw [hpc, hc_tr, h1, map_pow, map_pow]
    rw [hc_eq]
    have h0 : Transcendental k₀ (algebraMap A K₀ (rep₁A.point.1 ^ 2)) :=
      (transcendental_algebraMap_iff (algebraMap A K₀).injective).mpr hcA_sq_trans
    have h1 : Transcendental k₀ (ι₀ (algebraMap A K₀ (rep₁A.point.1 ^ 2))) :=
      (transcendental_algebraMap_iff hι₀_inj).mpr h0
    exact h1.restrictScalars (algebraMap ℚ k₀).injective
  have htr_gl0 : Transcendental ℚ
      (tr (pin.ρ 0 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 0)) ^ 2) := by
    rw [hpgl0, hσ₁_gl]
    have hsq : Transcendental k₀ (tr (DoubleTwist.w rep₁K.u rep₁K.v) ^ 2) := fun ha =>
      hW₁ (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
    exact hsq.restrictScalars (algebraMap ℚ k₀).injective
  have htr_C2 : Transcendental ℚ (pin.C ^ 2) := by
    have hC_eq : pin.C ^ 2 = ι₀ (rep₂.point.1 ^ 2) := by rw [hpC, hC_tr, map_pow]
    rw [hC_eq]
    have h1 : Transcendental k₀ (rep₂.point.1 ^ 2) :=
      hCK_sq_trans.restrictScalars (algebraMap k₀ A).injective
    have h2 : Transcendental k₀ (ι₀ (rep₂.point.1 ^ 2)) :=
      (transcendental_algebraMap_iff hι₀_inj).mpr h1
    exact h2.restrictScalars (algebraMap ℚ k₀).injective
  have htr_gl1 : Transcendental ℚ
      (tr (pin.ρ 1 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 1)) ^ 2) := by
    rw [hpgl1, hσ₂_gl]
    have hsq : Transcendental k₀ (tr (DoubleTwist.w rep₂K.u rep₂K.v) ^ 2) := fun ha =>
      hW₂ (IsAlgebraic.of_pow (by decide : 0 < 2) ha)
    exact hsq.restrictScalars (algebraMap ℚ k₀).injective
  exact ⟨p₁, p₂, hp₁, hp₂, inferInstance, inferInstance, pin,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, hP_pin, hpoly_indep, htr_c2, htr_gl0, htr_C2, htr_gl1⟩

/-- **Arbitrarily large two-prime rigid matched pin in any prescribed peripheral open**
(paper X, lines 1103–1116, Proposition 3.2(1)–(3), lines 1153–1313, 2130–2219;
`PLAN.md` I.19, I.21–I.22). -/
theorem exists_two_prime_rigid_matchedPin (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (_ : Algebra (AlgebraicClosure ℚ) K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] P ≠ 0 ∧
      (∀ (i : Fin 3) (Q : MvPolynomial (Fin 2 × Fin 2) K),
        (∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) Q = 0) →
        ∀ A : SL₂ K, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0) ∧
      (∀ v : Fin 4, ∃ ξ : Fin 5 → K,
        (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
        ξ v.castSucc ≠ 0) ∧
      (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
        ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
          Algebra.adjoin R
            (Set.range fun j : s =>
              squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
                j.val.1 j.val.2) = ⊤ ∧
          ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra K L]
            (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
            (d : ℕ) (A : s → O⟦X⟧)
            (φ : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+* K'⸨X⸩),
            (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
            (∀ j : s, φ (squareSymbol (universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
              j.val.1 j.val.2) =
              integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
            (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
            (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
              algebraMap K L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
            (∀ j n, n < d → (A j).coeff n = 0) ∧
            (∀ z : ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R,
              φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, _, _, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, hP_pin,
    -, -, -, -, -⟩ := exists_two_prime_rigid_matchedPin_core N P hP
  exact ⟨p₁, p₂, hp₁, hp₂, TwoPrimePinField, inferInstance, inferInstance, inferInstance,
    inferInstance, pin,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, satellitePin_affineRigid pin hrigid,
    satellitePin_realizable pin, hP_pin, fun i Q hQ => pin.dense i Q hQ,
    pin.exists_tangent, fun R _ _ => satellitePin_exists_finite_pole_test pin hrigid R⟩

/-- Arbitrarily large two-prime rigid matched pin avoiding any finite family of nonzero
polynomials in `(c, C, h, H')` (paper X, lines 1103–1116, 1153–1313). -/
theorem exists_two_prime_rigid_matchedPin_finite_tests (N : ℕ)
    (tests : Finset (MvPolynomial (Fin 4) (AlgebraicClosure ℚ)))
    (htests : ∀ F ∈ tests, F ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (_ : Algebra (AlgebraicClosure ℚ) K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      ∀ F ∈ tests, MvPolynomial.aeval ![pin.c, pin.C, pin.h, pin.H'] F ≠ 0 := by
  classical
  let P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ) := ∏ F ∈ tests, F
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, _, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12,
    hrigid, haff, hreal, hP_pin, -, -, -⟩ :=
    exists_two_prime_rigid_matchedPin N P (Finset.prod_ne_zero_iff.mpr htests)
  refine ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, inferInstance, pin,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff, hreal, ?_⟩
  simp only [P, map_prod] at hP_pin
  exact Finset.prod_ne_zero_iff.mp hP_pin

/-- **Infinite family of prime pairs admitting a rigid matched pin** (paper X, lines 1103–1116,
1153–1313; `PLAN.md` I.19). For every `N : ℕ`, there exist distinct odd primes `N ≤ p₁ < p₂`
(`5 ≤ p₁`) admitting a rigid and affine-rigid `MatchedPinData` on `satelliteBarGroups p₁ p₂`. -/
theorem exists_infinitely_many_rigid_matchedPin_prime_pairs (N : ℕ) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, _, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12,
    hrigid, haff, -, -, -, -, -⟩ := exists_two_prime_rigid_matchedPin N 1 one_ne_zero
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff⟩

/-- Set-theoretic formulation: the set of ordered prime pairs `(p₁, p₂)` with `5 ≤ p₁ < p₂`
admitting a rigid `MatchedPinData` on `satelliteBarGroups p₁ p₂` is infinite
(paper X, lines 1103–1116, 1153–1313). -/
theorem infinite_rigid_matchedPin_prime_pairs :
    Set.Infinite { pair : ℕ × ℕ |
      ∃ (hp₁ : Odd pair.1) (hp₂ : Odd pair.2),
        pair.1.Prime ∧ pair.2.Prime ∧ 5 ≤ pair.1 ∧ pair.1 < pair.2 ∧
        ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
          (pin : MatchedPinData K (satelliteBarGroups pair.1 pair.2 hp₁ hp₂)),
          pin.Rigid ∧ pin.AffineRigid } := by
  intro hfin
  let S := hfin.toFinset
  let M : ℕ := S.sup Prod.fst
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, haff⟩ :=
    exists_infinitely_many_rigid_matchedPin_prime_pairs (M + 1)
  have hmem : (p₁, p₂) ∈ S := hfin.mem_toFinset.mpr
    ⟨hp₁, hp₂, hp₁_p, hp₂_p, hp₁5, hp12, K, inferInstance, inferInstance, inferInstance, pin,
      hrigid, haff⟩
  have hle : p₁ ≤ M := Finset.le_sup (f := Prod.fst) hmem
  exact Nat.not_lt.mpr hle (Nat.lt_of_succ_le hN)

end TwoPrimeRigidPin

end ExoticS4.Characters
