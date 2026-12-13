module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Generic good prime reduction of finitely generated `ℤ`-domains

Given a finitely generated integral domain `A` over `ℤ` of characteristic zero, a nonzero element
`d : A`, and finitely many elements `f : Fin m → A` transcendental over `ℚ` in `FractionRing A`,
every sufficiently large prime `p` admits a prime ideal `Q : Ideal A` containing `p` such that
`d ∉ Q` and each `f j mod Q` remains transcendental over `ZMod p`.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters

section GenericGoodPrime

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  rfl

private theorem exists_int_poly_of_rat_poly (g : ℚ[X]) :
    ∃ (d : ℕ) (g_int : ℤ[X]), 0 < d ∧
      g_int.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * g := by
  classical
  let d : ℕ := ∏ i ∈ Finset.range (g.natDegree + 1), (g.coeff i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (g.coeff i).pos
  let g_int : ℤ[X] := ∑ i ∈ Finset.range (g.natDegree + 1),
    Polynomial.C ((g.coeff i).num *
      (∏ j ∈ (Finset.range (g.natDegree + 1)).erase i, (g.coeff j).den : ℕ)) * X ^ i
  refine ⟨d, g_int, hd, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hk : k < g.natDegree + 1
  · simp only [g_int, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range.mpr hk, ↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
    have hprod : (d : ℚ) = ((g.coeff k).den : ℚ) *
        (∏ j ∈ (Finset.range (g.natDegree + 1)).erase k, (g.coeff j).den : ℕ) := by
      have h1 := (Finset.mul_prod_erase (Finset.range (g.natDegree + 1))
        (fun i => (g.coeff i).den) (Finset.mem_range.mpr hk)).symm
      exact_mod_cast h1
    rw [hprod, mul_comm ((g.coeff k).den : ℚ), mul_assoc, mul_comm ((g.coeff k).den : ℚ),
      Rat.mul_den_eq_num]
    ring
  · simp only [g_int, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_zero fun i hi => by
      have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [hne], map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private theorem exists_finset_transcendence_basis
    {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ (S : Finset A) (r : ℕ) (t : Fin r → A),
      Algebra.adjoin ℤ (S : Set A) = ⊤ ∧
      AlgebraicIndependent ℚ (fun i => algebraMap A (FractionRing A) (t i)) ∧
      ∀ a : A, IsAlgebraic
        (Algebra.adjoin ℚ (Set.range fun i => algebraMap A (FractionRing A) (t i)))
        (algebraMap A (FractionRing A) a) := by
  classical
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
  let M := AlgebraicIndependent.matroid ℚ K
  let SK : Set K := algebraMap A K '' (S : Set A)
  obtain ⟨B, hB⟩ := M.exists_isBasis SK
  have hBfin : B.Finite := (S.finite_toSet.image (algebraMap A K)).subset hB.subset
  let e : Fin (hBfin.toFinset.card) ≃ B :=
    (Finset.equivFin hBfin.toFinset).symm.trans
      (Equiv.subtypeEquivRight fun x => hBfin.mem_toFinset)
  have ht_exists : ∀ i : Fin hBfin.toFinset.card, ∃ a : A, algebraMap A K a = (e i).val := by
    intro i
    obtain ⟨a, _, ha⟩ := hB.subset (e i).property
    exact ⟨a, ha⟩
  choose t ht using ht_exists
  have hrange : Set.range (fun i => algebraMap A K (t i)) = B := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; dsimp only; rw [ht i]; exact (e i).property
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by dsimp only; rw [ht, e.apply_symm_apply]⟩
  have hind : AlgebraicIndependent ℚ (fun i => algebraMap A K (t i)) := by
    have hB_ind : AlgebraicIndependent ℚ ((↑) : B → K) := hB.indep
    have h_eq : (fun i => algebraMap A K (t i)) = ((↑) : B → K) ∘ e := funext ht
    rw [h_eq]
    exact hB_ind.comp e e.injective
  let T := Algebra.adjoin ℚ (Set.range fun i => algebraMap A K (t i))
  let TF : IntermediateField ℚ K :=
    IntermediateField.adjoin ℚ (Set.range fun i => algebraMap A K (t i))
  let algCl : Subalgebra ℤ K :=
    { carrier := integralClosure TF K
      add_mem' := fun hx hy => (integralClosure TF K).add_mem hx hy
      zero_mem' := (integralClosure TF K).zero_mem
      mul_mem' := fun hx hy => (integralClosure TF K).mul_mem hx hy
      one_mem' := (integralClosure TF K).one_mem
      algebraMap_mem' := fun z => by
        rw [show algebraMap ℤ K z = algebraMap TF K (z : TF) by simp]
        exact isIntegral_algebraMap }
  have hS_alg : ∀ a ∈ S, algebraMap A K a ∈ algCl := by
    intro a ha
    have hmem : algebraMap A K a ∈ M.closure B := by
      rw [hB.closure_eq_closure]
      exact M.subset_closure SK (Set.subset_univ _) ⟨a, ha, rfl⟩
    rw [← hrange] at hmem
    have halg_T : IsAlgebraic T (algebraMap A K a) := by
      rwa [AlgebraicIndependent.matroid_closure_eq] at hmem
    have halg_TF : IsAlgebraic TF (algebraMap A K a) := by
      obtain ⟨p, hp0, hp⟩ := halg_T
      let incl : T →+* TF := (Subalgebra.inclusion
        (Algebra.adjoin_le (fun _ hx => IntermediateField.subset_adjoin _ _ hx))).toRingHom
      have hincl_inj : Function.Injective incl := fun x y hxy =>
        Subtype.ext (congrArg (fun z : TF => (z : K)) hxy)
      refine ⟨p.map incl, (Polynomial.map_ne_zero_iff hincl_inj).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    exact halg_TF.isIntegral
  have hall_alg : ∀ a : A, IsAlgebraic T (algebraMap A K a) := by
    intro a
    have hmem : a ∈ (Algebra.adjoin ℤ (S : Set A) : Set A) := by rw [hS]; trivial
    have hmap : algebraMap A K a ∈ Algebra.adjoin ℤ (algebraMap A K '' (S : Set A)) := by
      have h1 := AlgHom.map_adjoin (IsScalarTower.toAlgHom ℤ A K) (S : Set A)
      have h2 : (IsScalarTower.toAlgHom ℤ A K) '' (S : Set A) = algebraMap A K '' (S : Set A) := rfl
      rw [h2] at h1
      rw [← h1]
      exact ⟨a, hmem, rfl⟩
    have hle : Algebra.adjoin ℤ (algebraMap A K '' (S : Set A)) ≤ algCl :=
      Algebra.adjoin_le (by rintro _ ⟨s, hs, rfl⟩; exact hS_alg s hs)
    have hint_TF : IsIntegral TF (algebraMap A K a) := hle hmap
    obtain ⟨p, hp_monic, hp⟩ := hint_TF
    let Sfrac : IntermediateField ℚ K :=
      { carrier := {x : K | ∃ n d : T, d ≠ 0 ∧ x * d.val = n.val}
        add_mem' := by
          rintro x y ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
          refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
          push_cast; linear_combination d₂.val * h₁ + d₁.val * h₂
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro x y ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
          refine ⟨n₁ * n₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
          push_cast; linear_combination y * d₂.val * h₁ + n₁.val * h₂
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro x ⟨n, d, hd, h⟩
          by_cases hx : x = 0
          · rw [hx, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hn : n ≠ 0 := by
              intro h0; rw [h0, ZeroMemClass.coe_zero] at h
              exact (mul_ne_zero hx (Subtype.coe_ne_coe.mpr hd)) h
            refine ⟨d, n, hn, ?_⟩
            rw [inv_mul_eq_iff_eq_mul₀ hx]
            exact h.symm
        algebraMap_mem' := fun q => ⟨algebraMap ℚ T q, 1, one_ne_zero, by simp⟩ }
    have hTF_le : TF ≤ Sfrac :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx =>
        ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩)
    choose n d hd hnd using fun i : Fin (p.natDegree + 1) => hTF_le (p.coeff i).property
    let D : T := ∏ i : Fin (p.natDegree + 1), d i
    let q : T[X] := ∑ i : Fin (p.natDegree + 1),
      Polynomial.C (n i * ∏ j ∈ Finset.univ.erase i, d j) * X ^ (i : ℕ)
    have hq_ne : q ≠ 0 := by
      intro h0
      let last : Fin (p.natDegree + 1) := ⟨p.natDegree, Nat.lt_succ_self _⟩
      have hc := congrArg (fun f : T[X] => f.coeff p.natDegree) h0
      simp only [q, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single last
        (fun j _ hji => by
          have hne : p.natDegree ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
          simp [hne])
        (fun h => (h (Finset.mem_univ last)).elim)] at hc
      simp only [last, ↓reduceIte] at hc
      have hprod_ne : (∏ j ∈ Finset.univ.erase last, d j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hd j
      have hn_zero : n last = 0 := (mul_eq_zero.mp hc).resolve_right hprod_ne
      have hlast := hnd last
      rw [hn_zero, ZeroMemClass.coe_zero] at hlast
      have hpc : (p.coeff p.natDegree : K) = 1 := by
        have : p.coeff p.natDegree = 1 := hp_monic
        rw [this]; rfl
      rw [hpc, one_mul] at hlast
      exact hd last (Subtype.ext hlast)
    refine ⟨q, hq_ne, ?_⟩
    have hq_eval : Polynomial.aeval (algebraMap A K a) q =
        D.val * Polynomial.eval₂ (algebraMap TF K) (algebraMap A K a) p := by
      simp only [q, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      rw [Polynomial.eval₂_eq_sum_range' (algebraMap TF K) (Nat.lt_succ_self p.natDegree),
        Finset.mul_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hD_eq : D.val = (d i).val * (∏ j ∈ Finset.univ.erase i, d j).val := by
        have h1 := (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
        exact_mod_cast congrArg Subtype.val h1
      have hni := hnd i
      change ((n i).val * (∏ j ∈ Finset.univ.erase i, d j).val) * (algebraMap A K a) ^ (i : ℕ) =
        D.val * ((p.coeff i.val).val * (algebraMap A K a) ^ (i : ℕ))
      rw [hD_eq, ← hni]
      ring
    rw [hq_eval, hp, mul_zero]
  exact ⟨S, hBfin.toFinset.card, t, hS, hind, hall_alg⟩

private theorem eval₂Hom_int_injective_of_algebraicIndependent
    {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {r : ℕ} (t : Fin r → A)
    (ht : AlgebraicIndependent ℚ (fun i => algebraMap A (FractionRing A) (t i))) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom A) t) := by
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  let φ₀ := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  have hφ₀_K : (algebraMap A K).comp φ₀ =
      (MvPolynomial.aeval (fun i => algebraMap A K (t i)) :
        MvPolynomial (Fin r) ℚ →ₐ[ℚ] K).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [φ₀]
    · intro i
      simp [φ₀]
  intro x y hxy
  have hK : ((algebraMap A K).comp φ₀) x = ((algebraMap A K).comp φ₀) y :=
    congrArg (algebraMap A K) hxy
  rw [hφ₀_K] at hK
  have hmap_inj : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) :
      MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) ℚ) :=
    MvPolynomial.map_injective _ Int.cast_injective
  exact hmap_inj ((algebraicIndependent_iff_injective_aeval.mp ht) hK)

private theorem exists_irred_poly_over_mvPoly_int
    {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {r : ℕ} (t : Fin r → A)
    (ht : AlgebraicIndependent ℚ (fun i => algebraMap A (FractionRing A) (t i)))
    (a : A)
    (ha : IsAlgebraic
      (Algebra.adjoin ℚ (Set.range fun i => algebraMap A (FractionRing A) (t i)))
      (algebraMap A (FractionRing A) a)) :
    let B₀ := MvPolynomial (Fin r) ℤ
    let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
    let Qt := FractionRing B₀
    ∃ P : B₀[X], P ≠ 0 ∧ (P.map φ₀).eval a = 0 ∧
      Irreducible (P.map (algebraMap B₀ Qt)) ∧
      (a ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  let K := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  let B₀ := MvPolynomial (Fin r) ℤ
  let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  have hφ₀_inj : Function.Injective φ₀ := eval₂Hom_int_injective_of_algebraicIndependent t ht
  let Qt := FractionRing B₀
  let ιK : Qt →+* K := IsFractionRing.lift (g := (algebraMap A K).comp φ₀)
    ((IsFractionRing.injective A K).comp hφ₀_inj)
  have hιK_alg (x : B₀) : ιK (algebraMap B₀ Qt x) = algebraMap A K (φ₀ x) :=
    IsFractionRing.lift_algebraMap (g := (algebraMap A K).comp φ₀)
      ((IsFractionRing.injective A K).comp hφ₀_inj) x
  let : Algebra Qt K := ιK.toAlgebra
  have ha_Qt : IsAlgebraic Qt (algebraMap A K a) := by
    let T := Algebra.adjoin ℚ (Set.range fun i => algebraMap A K (t i))
    have hT_le : ∀ z : T, ∃ q : Qt, ιK q = z.val := by
      let Rsub : Subalgebra ℚ K :=
        { carrier := ιK.range
          add_mem' := fun hx hy => ιK.range.add_mem hx hy
          zero_mem' := ιK.range.zero_mem
          mul_mem' := fun hx hy => ιK.range.mul_mem hx hy
          one_mem' := ιK.range.one_mem
          algebraMap_mem' := fun q => by
            refine ⟨algebraMap ℚ Qt q, ?_⟩
            have hq : ιK.comp (algebraMap ℚ Qt) = algebraMap ℚ K := Subsingleton.elim _ _
            exact RingHom.congr_fun hq q }
      have hsub : T ≤ Rsub := by
        apply Algebra.adjoin_le
        rintro _ ⟨i, rfl⟩
        refine ⟨algebraMap B₀ Qt (MvPolynomial.X i), ?_⟩
        rw [hιK_alg, MvPolynomial.eval₂Hom_X']
      exact fun z => hsub z.property
    obtain ⟨p, hp0, hp⟩ := ha
    choose lift hlift using hT_le
    let pQ : Qt[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (lift (p.coeff i)) * X ^ i
    have hpQ0 : pQ ≠ 0 := by
      intro h0
      have hlc := congrArg (fun f : Qt[X] => f.coeff p.natDegree) h0
      have hlc' : pQ.coeff p.natDegree = lift (p.coeff p.natDegree) := by
        simp only [pQ, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      rw [hlc', Polynomial.coeff_zero] at hlc
      have hval : (p.coeff p.natDegree : K) = 0 := by
        rw [← hlift (p.coeff p.natDegree), hlc, map_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hval)
    refine ⟨pQ, hpQ0, ?_⟩
    have hpQ_deg : pQ.natDegree < p.natDegree + 1 := by
      calc pQ.natDegree ≤ p.natDegree := by
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun i hi => ?_⟩
            calc (Polynomial.C (lift (p.coeff i)) * X ^ i).natDegree
                ≤ (Polynomial.C (lift (p.coeff i))).natDegree + (X ^ i).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = i := by simp
              _ ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        _ < p.natDegree + 1 := Nat.lt_succ_self _
    rw [Polynomial.aeval_def]
    change Polynomial.eval₂ ιK (algebraMap A K a) pQ = 0
    rw [Polynomial.eval₂_eq_sum_range' ιK hpQ_deg]
    have hcoeff (i : ℕ) (hi : i ∈ Finset.range (p.natDegree + 1)) :
        ιK (pQ.coeff i) = (p.coeff i : K) := by
      have hc : pQ.coeff i = lift (p.coeff i) := by
        simp only [pQ, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp [hi]
      rw [hc, hlift]
    calc ∑ i ∈ Finset.range (p.natDegree + 1), ιK (pQ.coeff i) * (algebraMap A K a) ^ i
        = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : K) * (algebraMap A K a) ^ i :=
          Finset.sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = Polynomial.aeval (algebraMap A K a) p := by
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
          rfl
      _ = 0 := hp
  have ha_int : IsIntegral Qt (algebraMap A K a) := ha_Qt.isIntegral
  let mp : Qt[X] := minpoly Qt (algebraMap A K a)
  have hmp_irred : Irreducible mp := minpoly.irreducible ha_int
  have hden : ∀ i : Fin (mp.natDegree + 1),
      ∃ n d : B₀, d ≠ 0 ∧ mp.coeff i * algebraMap B₀ Qt d = algebraMap B₀ Qt n := by
    intro i
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors B₀) (mp.coeff i)
    exact ⟨n, d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, hd⟩
  choose n d hd hnd using hden
  let D : B₀ := ∏ i : Fin (mp.natDegree + 1), d i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  let P : B₀[X] := ∑ i : Fin (mp.natDegree + 1),
    Polynomial.C (n i * ∏ j ∈ Finset.univ.erase i, d j) * X ^ (i : ℕ)
  have hP_map : P.map (algebraMap B₀ Qt) = Polynomial.C (algebraMap B₀ Qt D) * mp := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hk : k < mp.natDegree + 1
    · let idx : Fin (mp.natDegree + 1) := ⟨k, hk⟩
      have hPc : P.coeff k = n idx * ∏ j ∈ Finset.univ.erase idx, d j := by
        simp only [P, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single idx
          (fun j _ hji => by
            have hne : k ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
            simp [hne])
          (fun h => (h (Finset.mem_univ idx)).elim)]
        simp [idx]
      rw [hPc, map_mul, ← hnd idx]
      have hD_eq : D = d idx * ∏ j ∈ Finset.univ.erase idx, d j :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ idx)).symm
      rw [hD_eq, map_mul]
      ring
    · have hPc : P.coeff k = 0 := by
        simp only [P, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        exact Finset.sum_eq_zero fun j _ => by
          have hne : k ≠ j.val := by omega
          simp [hne]
      rw [hPc, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hD_Qt_ne : algebraMap B₀ Qt D ≠ 0 := by
    intro h0; exact hD0 (IsFractionRing.injective B₀ Qt (h0.trans (map_zero _).symm))
  have hD_unit : IsUnit (Polynomial.C (algebraMap B₀ Qt D) : Qt[X]) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hD_Qt_ne)
  have hP_irred : Irreducible (P.map (algebraMap B₀ Qt)) := by
    rw [hP_map]
    exact (associated_unit_mul_left mp _ hD_unit).irreducible_iff.mpr hmp_irred
  have hP_ne : P ≠ 0 := fun h0 => hP_irred.ne_zero (by rw [h0, Polynomial.map_zero])
  have hP_eval : (P.map φ₀).eval a = 0 := by
    apply IsFractionRing.injective A K
    rw [map_zero]
    have h1 : algebraMap A K ((P.map φ₀).eval a) =
        Polynomial.aeval (algebraMap A K a) (P.map (algebraMap B₀ Qt)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map,
        Polynomial.hom_eval₂]
      change Polynomial.eval₂ ((algebraMap A K).comp φ₀) (algebraMap A K a) P =
        Polynomial.eval₂ (ιK.comp (algebraMap B₀ Qt)) (algebraMap A K a) P
      have hcomp : ιK.comp (algebraMap B₀ Qt) = (algebraMap A K).comp φ₀ :=
        RingHom.ext hιK_alg
      rw [hcomp]
    rw [h1, hP_map, map_mul, minpoly.aeval, mul_zero]
  refine ⟨P, hP_ne, hP_eval, hP_irred, fun ha0 => ?_⟩
  intro h0
  have hmp0 : mp.coeff 0 = 0 := by
    have hc := congrArg (fun f : Qt[X] => f.coeff 0) hP_map
    rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hD_Qt_ne
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hmp0
  rcases hmp_irred.isUnit_or_isUnit hq with hXu | hqu
  · exact Polynomial.not_isUnit_X hXu
  · have hroot : Polynomial.aeval (algebraMap A K a) (X * q) = 0 := hq ▸ minpoly.aeval Qt _
    rw [map_mul, Polynomial.aeval_X] at hroot
    have hq_ne : Polynomial.aeval (algebraMap A K a) q ≠ 0 := by
      obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hqu
      rw [← hc.2, Polynomial.aeval_C]
      exact (map_ne_zero ιK).mpr hc.1.ne_zero
    have haK0 : algebraMap A K a = 0 := (mul_eq_zero.mp hroot).resolve_right hq_ne
    exact ha0 ((IsFractionRing.injective A K) (haK0.trans (map_zero _).symm))

private theorem exists_bezout_rat_of_irred
    {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {r : ℕ} (t : Fin r → A)
    (hφ₀_inj : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom A) t))
    {P : (MvPolynomial (Fin r) ℤ)[X]}
    (hP_irred : Irreducible (P.map (algebraMap (MvPolynomial (Fin r) ℤ)
      (FractionRing (MvPolynomial (Fin r) ℤ)))))
    {a : A} (ha_trans : Transcendental ℚ (algebraMap A (FractionRing A) a))
    (hP_eval : (P.map (MvPolynomial.eval₂Hom (Int.castRingHom A) t)).eval a = 0) :
    let supp : Finset (Fin r →₀ ℕ) :=
      (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support
    let cQ (α : Fin r →₀ ℕ) : ℚ[X] :=
      (∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n).map
        (Int.castRingHom ℚ)
    Ideal.span (cQ '' (supp : Set (Fin r →₀ ℕ))) = ⊤ := by
  classical
  let B₀ := MvPolynomial (Fin r) ℤ
  let Qt := FractionRing B₀
  let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  let supp : Finset (Fin r →₀ ℕ) :=
    (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support
  let cPoly (α : Fin r →₀ ℕ) : ℤ[X] :=
    ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n
  let cQ (α : Fin r →₀ ℕ) : ℚ[X] := (cPoly α).map (Int.castRingHom ℚ)
  let I : Ideal ℚ[X] := Ideal.span (cQ '' (supp : Set (Fin r →₀ ℕ)))
  change I = ⊤
  obtain ⟨g, hg⟩ : ∃ g : ℚ[X], I = Ideal.span {g} :=
    ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  by_cases hgu : IsUnit g
  · rw [hg, Ideal.span_singleton_eq_top]; exact hgu
  · exfalso
    have hg0 : g ≠ 0 := by
      intro h0; apply hP_irred.ne_zero
      have hP0 : P = 0 := by
        ext n α
        rw [Polynomial.coeff_zero, show (0 : B₀).coeff α = 0 from rfl]
        by_cases hn : n < P.natDegree + 1
        · by_cases hα : α ∈ (P.coeff n).support
          · have hmem : cQ α ∈ I :=
              Ideal.subset_span ⟨α, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, hα⟩, rfl⟩
            rw [hg, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
            have hc := congrArg (fun f : ℚ[X] => f.coeff n) hmem
            simp only [cQ, Polynomial.coeff_map, cPoly, coeff_finset_sum, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
            rw [Finset.sum_ite_eq] at hc
            simpa only [Finset.mem_range.mpr hn, ↓reduceIte, Polynomial.coeff_zero, eq_intCast,
              Int.cast_eq_zero] using hc
          · exact MvPolynomial.notMem_support_iff.mp hα
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
      rw [hP0, Polynomial.map_zero]
    have hdvd : ∀ α ∈ supp, ∃ q : ℚ[X], cQ α = g * q := fun α hα =>
      Ideal.mem_span_singleton.mp (hg ▸ Ideal.subset_span ⟨α, hα, rfl⟩)
    choose q hq using fun α : supp => hdvd α.val α.property
    let ιQ : ℚ →+* Qt := algebraMap ℚ Qt
    let R : Qt[X] := ∑ α : supp,
      Polynomial.C (algebraMap B₀ Qt (MvPolynomial.monomial α.val 1)) * (q α).map ιQ
    have hfac : P.map (algebraMap B₀ Qt) = g.map ιQ * R := by
      have hP_decomp : P.map (algebraMap B₀ Qt) =
          ∑ α : supp, Polynomial.C (algebraMap B₀ Qt (MvPolynomial.monomial α.val 1)) *
            (cQ α.val).map ιQ := by
        ext n
        rw [Polynomial.coeff_map]
        simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        by_cases hn : n < P.natDegree + 1
        · have hdecomp : P.coeff n =
              ∑ α ∈ supp, MvPolynomial.monomial α ((P.coeff n).coeff α) := by
            conv_lhs => rw [MvPolynomial.as_sum (P.coeff n)]
            refine Finset.sum_subset (fun α hα => Finset.mem_biUnion.mpr
              ⟨n, Finset.mem_range.mpr hn, hα⟩) fun α _ hα => ?_
            rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
          rw [hdecomp, map_sum, ← Finset.sum_attach supp]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hcQ : (cQ α.val).coeff n = ((P.coeff n).coeff α.val : ℚ) := by
            simp only [cQ, Polynomial.coeff_map, cPoly, coeff_finset_sum, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq]; simp [Finset.mem_range.mpr hn]
          rw [hcQ]
          have hmon : MvPolynomial.monomial α.val ((P.coeff n).coeff α.val) =
              MvPolynomial.monomial α.val 1 * MvPolynomial.C ((P.coeff n).coeff α.val) := by
            rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon, map_mul]; congr 1
          change algebraMap B₀ Qt (((P.coeff n).coeff α.val : ℤ) : B₀) =
            ιQ (((P.coeff n).coeff α.val : ℤ) : ℚ)
          simp [ιQ]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; symm
          refine Finset.sum_eq_zero fun α _ => ?_
          have hcQ : (cQ α.val).coeff n = 0 := by
            simp only [cQ, Polynomial.coeff_map, cPoly, coeff_finset_sum, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_zero fun k hk => by
              have hne : n ≠ k := by have := Finset.mem_range.mp hk; omega
              simp [hne], map_zero]
          rw [hcQ, map_zero, mul_zero]
      rw [hP_decomp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [hq α, Polynomial.map_mul]; ring
    have hgn : ¬ IsUnit (g.map ιQ) := by
      intro hu; obtain ⟨u, _, hu2⟩ := Polynomial.isUnit_iff.mp hu
      have hdeg0 : g.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hu2
        rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective ιQ.injective] at this
        exact this.symm
      exact hgu (Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
        IsUnit.mk0 _ (fun hc0 => hg0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero])),
        (Polynomial.eq_C_of_natDegree_eq_zero hdeg0).symm⟩)
    rcases hP_irred.isUnit_or_isUnit hfac with hgu' | hRu
    · exact hgn hgu'
    · obtain ⟨u, hu, hRu_eq⟩ := Polynomial.isUnit_iff.mp hRu
      obtain ⟨n₀, hn₀⟩ : ∃ n₀, g.coeff n₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hg0 (by ext n; exact hall n)
      have hcoeff_rel (n : ℕ) : algebraMap B₀ Qt (P.coeff n) = ιQ (g.coeff n) * u := by
        have := congrArg (fun f : Qt[X] => f.coeff n) hfac
        rwa [Polynomial.coeff_map, ← hRu_eq, Polynomial.coeff_mul_C, Polynomial.coeff_map] at this
      obtain ⟨d_g, g_int, hd_g, hg_int⟩ := exists_int_poly_of_rat_poly g
      have hB₀_rel (n : ℕ) :
          MvPolynomial.C (g_int.coeff n₀) * P.coeff n =
            MvPolynomial.C (g_int.coeff n) * P.coeff n₀ := by
        apply IsFractionRing.injective B₀ Qt
        rw [map_mul, map_mul, hcoeff_rel n, hcoeff_rel n₀]
        have hgi (k : ℕ) : algebraMap B₀ Qt (MvPolynomial.C (g_int.coeff k)) =
            ιQ (d_g : ℚ) * ιQ (g.coeff k) := by
          have hc := congrArg (fun f : ℚ[X] => f.coeff k) hg_int
          rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
          simp only [eq_intCast] at hc
          have h1 : algebraMap B₀ Qt (MvPolynomial.C (g_int.coeff k)) =
              ιQ ((g_int.coeff k : ℤ) : ℚ) := by
            change algebraMap B₀ Qt ((g_int.coeff k : ℤ) : B₀) = ιQ ((g_int.coeff k : ℤ) : ℚ)
            simp [ιQ]
          rw [h1, hc, map_mul]
        rw [hgi n₀, hgi n]; ring
      have hPn₀ : P.coeff n₀ ≠ 0 := fun h0 => by
        have h1 := hcoeff_rel n₀; rw [h0, map_zero] at h1
        exact (mul_ne_zero ((map_ne_zero ιQ).mpr hn₀) hu.ne_zero) h1.symm
      have hPA_rel : Polynomial.C ((g_int.coeff n₀ : ℤ) : A) * P.map φ₀ =
          Polynomial.C (φ₀ (P.coeff n₀)) * g_int.map (Int.castRingHom A) := by
        ext n
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_map, Polynomial.coeff_map]
        have h1 := congrArg φ₀ (hB₀_rel n); simp only [map_mul] at h1
        have hC (z : ℤ) : φ₀ (MvPolynomial.C z) = (z : A) := by simp [φ₀]
        rw [hC, hC] at h1
        simpa only [eq_intCast, mul_comm (φ₀ (P.coeff n₀))] using h1
      have hgeval0 : (g_int.map (Int.castRingHom A)).eval a = 0 := by
        have hev := congrArg (fun f : A[X] => f.eval a) hPA_rel
        rw [Polynomial.eval_mul, Polynomial.eval_C, hP_eval, mul_zero,
          Polynomial.eval_mul, Polynomial.eval_C] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left fun h0 =>
          hPn₀ (hφ₀_inj (h0.trans (map_zero φ₀).symm))
      refine ha_trans ⟨g, hg0, ?_⟩
      have h1 : Polynomial.aeval (algebraMap A (FractionRing A) a)
          (g_int.map (Int.castRingHom ℚ)) = 0 := by
        have h2 : algebraMap A (FractionRing A) ((g_int.map (Int.castRingHom A)).eval a) =
            Polynomial.aeval (algebraMap A (FractionRing A) a)
              (g_int.map (Int.castRingHom ℚ)) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map, Polynomial.hom_eval₂]
          have hcomp : (algebraMap ℚ (FractionRing A)).comp (Int.castRingHom ℚ) =
              (algebraMap A (FractionRing A)).comp (Int.castRingHom A) := by ext; simp
          rw [hcomp]
        rw [← h2, hgeval0, map_zero]
      rw [hg_int, map_mul, Polynomial.aeval_C] at h1
      have hdg_ne : algebraMap ℚ (FractionRing A) (d_g : ℚ) ≠ 0 := by
        have : CharZero (FractionRing A) :=
          charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
        simpa using Nat.cast_ne_zero (R := FractionRing A).mpr hd_g.ne'
      exact (mul_eq_zero.mp h1).resolve_left hdg_ne

private theorem exists_bezout_integer_of_irred_transcendental
    {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {r : ℕ} (t : Fin r → A)
    (hφ₀_inj : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom A) t))
    {P : (MvPolynomial (Fin r) ℤ)[X]}
    (hP_irred : Irreducible (P.map (algebraMap (MvPolynomial (Fin r) ℤ)
      (FractionRing (MvPolynomial (Fin r) ℤ)))))
    {a : A}
    (ha_trans : Transcendental ℚ (algebraMap A (FractionRing A) a))
    (hP_eval : (P.map (MvPolynomial.eval₂Hom (Int.castRingHom A) t)).eval a = 0) :
    let supp : Finset (Fin r →₀ ℕ) :=
      (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support
    let cPoly (α : Fin r →₀ ℕ) : ℤ[X] :=
      ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n
    ∃ (N : ℕ) (u : (Fin r →₀ ℕ) → ℤ[X]), 0 < N ∧
      ∑ α ∈ supp, u α * cPoly α = Polynomial.C (N : ℤ) := by
  classical
  let supp : Finset (Fin r →₀ ℕ) :=
    (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support
  let cPoly (α : Fin r →₀ ℕ) : ℤ[X] :=
    ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n
  let cQ (α : Fin r →₀ ℕ) : ℚ[X] := (cPoly α).map (Int.castRingHom ℚ)
  have hI_top : Ideal.span (cQ '' (supp : Set (Fin r →₀ ℕ))) = ⊤ :=
    exists_bezout_rat_of_irred t hφ₀_inj hP_irred ha_trans hP_eval
  have h1_lin : ∃ v : (Fin r →₀ ℕ) → ℚ[X], ∑ α ∈ supp, v α * cQ α = 1 := by
    have hmem2 : (1 : ℚ[X]) ∈ Submodule.span ℚ[X] (Set.range fun α : supp => cQ α.val) := by
      have hr : Set.range (fun α : supp => cQ α.val) = cQ '' (supp : Set (Fin r →₀ ℕ)) := by
        ext x; simp
      rw [hr]; change (1 : ℚ[X]) ∈ Ideal.span (cQ '' (supp : Set (Fin r →₀ ℕ)))
      rw [hI_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem2
    obtain ⟨f, hf⟩ := hmem2
    refine ⟨fun α => if h : α ∈ supp then f ⟨α, h⟩ else 0, ?_⟩
    rw [← Finset.sum_attach supp]; simpa [smul_eq_mul] using hf
  obtain ⟨v, hv⟩ := h1_lin
  choose dv v_int hdv hv_int using fun α : Fin r →₀ ℕ => exists_int_poly_of_rat_poly (v α)
  let N : ℕ := ∏ α ∈ supp, dv α
  have hN : 0 < N := Finset.prod_pos fun α _ => hdv α
  let u (α : Fin r →₀ ℕ) : ℤ[X] :=
    Polynomial.C ((∏ β ∈ supp.erase α, dv β : ℕ) : ℤ) * v_int α
  refine ⟨N, u, hN, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_sum, Polynomial.map_C]
  have hsum : (∑ α ∈ supp, (u α * cPoly α).map (Int.castRingHom ℚ)) =
      Polynomial.C (N : ℚ) * ∑ α ∈ supp, v α * cQ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Polynomial.map_mul]
    have hu_map : (u α).map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * v α := by
      dsimp only [u]
      rw [Polynomial.map_mul, Polynomial.map_C, hv_int α, ← mul_assoc, ← map_mul]
      congr 2
      have hN_eq : (N : ℚ) = (∏ β ∈ supp.erase α, dv β : ℕ) * (dv α : ℚ) := by
        have h1 := (Finset.mul_prod_erase supp dv hα).symm
        rw [mul_comm] at h1; exact_mod_cast h1
      simpa using hN_eq.symm
    rw [hu_map]
    change Polynomial.C (N : ℚ) * v α * cQ α = Polynomial.C (N : ℚ) * (v α * cQ α); ring
  rw [hsum, hv, mul_one]; simp

theorem charP_quotient_of_prime_mem
    {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] (Q : Ideal A) [Q.IsPrime]
    (hpQ : (p : A) ∈ Q) : CharP (A ⧸ Q) p := by
  have : Nontrivial (A ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk Q)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ

private theorem isDomain_localizationAway {R : Type} [CommRing R] [IsDomain R]
    {x : R} (hx : x ≠ 0) :
    IsDomain (Localization.Away x) ∧ Function.Injective (algebraMap R (Localization.Away x)) := by
  have hle : Submonoid.powers x ≤ nonZeroDivisors R := by
    rintro y ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hx)
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away x) hle,
    IsLocalization.injective (Localization.Away x) hle⟩

private theorem isIntegral_localization_over_mvPoly
    {A : Type} [CommRing A] {r : ℕ} (t : Fin r → A)
    (S : Finset A) (hS : Algebra.adjoin ℤ (S : Set A) = ⊤)
    (Pa : S → (MvPolynomial (Fin r) ℤ)[X])
    (hPa_eval : ∀ a : S, ((Pa a).map (MvPolynomial.eval₂Hom (Int.castRingHom A) t)).eval a.val = 0)
    (L : MvPolynomial (Fin r) ℤ) (hL0 : L ≠ 0)
    (hL_dvd : ∀ a : S, (Pa a).leadingCoeff ∣ L) :
    let B₀ := MvPolynomial (Fin r) ℤ
    let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
    let BL := Localization.Away L
    let AL := Localization.Away (φ₀ L)
    let φL : BL →+* AL :=
      IsLocalization.Away.lift L (g := (algebraMap A AL).comp φ₀)
        (by simpa only [RingHom.comp_apply] using IsLocalization.Away.algebraMap_isUnit (φ₀ L))
    let : Algebra BL AL := φL.toAlgebra
    Algebra.IsIntegral BL AL := by
  let B₀ := MvPolynomial (Fin r) ℤ
  let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  let BL := Localization.Away L
  let AL := Localization.Away (φ₀ L)
  let φL : BL →+* AL :=
    IsLocalization.Away.lift L (g := (algebraMap A AL).comp φ₀)
      (by simpa only [RingHom.comp_apply] using IsLocalization.Away.algebraMap_isUnit (φ₀ L))
  have hφL_eq (b : B₀) : φL (algebraMap B₀ BL b) = algebraMap A AL (φ₀ b) :=
    IsLocalization.Away.lift_eq _ _ _
  let : Algebra BL AL := φL.toAlgebra
  have : IsDomain BL := (isDomain_localizationAway hL0).1
  constructor; intro z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ₀ L)) z
  dsimp only; obtain ⟨k, hk⟩ := s.property
  have hA_int : ∀ x : A, IsIntegral BL (algebraMap A AL x) := by
    intro x
    have hmem : x ∈ Algebra.adjoin ℤ (S : Set A) := by rw [hS]; trivial
    let intSub : Subalgebra ℤ AL :=
      { carrier := integralClosure BL AL
        add_mem' := fun hx hy => (integralClosure BL AL).add_mem hx hy
        zero_mem' := (integralClosure BL AL).zero_mem
        mul_mem' := fun hx hy => (integralClosure BL AL).mul_mem hx hy
        one_mem' := (integralClosure BL AL).one_mem
        algebraMap_mem' := fun n => by
          rw [show algebraMap ℤ AL n = algebraMap BL AL (n : BL) by simp]
          exact isIntegral_algebraMap }
    have hle : Algebra.adjoin ℤ (S : Set A) ≤ intSub.comap (IsScalarTower.toAlgHom ℤ A AL) := by
      apply Algebra.adjoin_le; intro s₀ hs₀
      change IsIntegral BL (algebraMap A AL s₀)
      let P₀ := Pa ⟨s₀, hs₀⟩
      obtain ⟨u, hu⟩ : IsUnit (algebraMap B₀ BL P₀.leadingCoeff) :=
        isUnit_of_dvd_unit (map_dvd (algebraMap B₀ BL) (hL_dvd ⟨s₀, hs₀⟩))
          (IsLocalization.Away.algebraMap_isUnit L)
      let q : BL[X] := Polynomial.C (↑u⁻¹ : BL) * P₀.map (algebraMap B₀ BL)
      have hq_monic : q.Monic := by
        have hdeg : (P₀.map (algebraMap B₀ BL)).natDegree = P₀.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (isDomain_localizationAway hL0).2 P₀
        have hqdeg : q.natDegree = P₀.natDegree := by
          rw [Polynomial.natDegree_C_mul (Units.ne_zero _), hdeg]
        rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hqdeg,
          Polynomial.coeff_C_mul, Polynomial.coeff_map]
        change (u⁻¹ : BLˣ) * algebraMap B₀ BL P₀.leadingCoeff = 1
        rw [← hu, Units.inv_mul]
      refine ⟨q, hq_monic, ?_⟩
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
      change (algebraMap BL AL) ↑u⁻¹ * Polynomial.eval₂ (φL.comp (algebraMap B₀ BL))
        (algebraMap A AL s₀) P₀ = 0
      rw [show φL.comp (algebraMap B₀ BL) = (algebraMap A AL).comp φ₀ from RingHom.ext hφL_eq,
        ← Polynomial.hom_eval₂]
      have hev : (P₀.map φ₀).eval s₀ = 0 := hPa_eval ⟨s₀, hs₀⟩
      rw [Polynomial.eval_map] at hev; rw [hev, map_zero, mul_zero]
    exact hle hmem
  have hs_inv : IsIntegral BL (IsLocalization.mk' AL 1 s) := by
    let uL : BLˣ := (IsLocalization.Away.algebraMap_isUnit L).unit
    have huL : (uL : BL) = algebraMap B₀ BL L := (IsLocalization.Away.algebraMap_isUnit L).unit_spec
    let b_inv : BL := (uL⁻¹ : BLˣ) ^ k
    have heq : IsLocalization.mk' AL (1 : A) s = algebraMap BL AL b_inv := by
      apply (IsLocalization.mk'_eq_iff_eq_mul).mpr; rw [map_one]
      change 1 = φL b_inv * algebraMap A AL s.val
      have hs_eq : algebraMap A AL s.val = φL (algebraMap B₀ BL (L ^ k)) := by
        dsimp only at hk; rw [← hk, map_pow, map_pow, map_pow, hφL_eq]
      rw [hs_eq, ← map_mul]
      have hprod1 : b_inv * algebraMap B₀ BL (L ^ k) = 1 := by
        dsimp only [b_inv]; rw [map_pow, ← mul_pow, ← huL, Units.inv_mul, one_pow]
      rw [hprod1, map_one]
    rw [heq]; exact isIntegral_algebraMap
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact (hA_int a).mul hs_inv

private theorem transcendental_quotient_of_bezout
    {A Ω : Type} [CommRing A] [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] [Algebra (ZMod p) Ω]
    {Q : Ideal A} [Algebra (ZMod p) (A ⧸ Q)]
    (toΩ : A ⧸ Q →+* Ω) {r : ℕ} (t : Fin r → A)
    (htBar_ind : AlgebraicIndependent (ZMod p) (fun i => toΩ (Ideal.Quotient.mk Q (t i))))
    (P : (MvPolynomial (Fin r) ℤ)[X]) (a : A)
    (hP_eval : (P.map (MvPolynomial.eval₂Hom (Int.castRingHom A) t)).eval a = 0)
    (N : ℕ) (hN : 0 < N) (hp_gt : N < p) (u : (Fin r →₀ ℕ) → ℤ[X])
    (hbez : ∑ α ∈ (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support,
      u α * (∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n) =
        Polynomial.C (N : ℤ)) :
    Transcendental (ZMod p) (Ideal.Quotient.mk Q a) := by
  classical
  let φ₀ : MvPolynomial (Fin r) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  let tBar : Fin r → Ω := fun i => toΩ (Ideal.Quotient.mk Q (t i))
  intro halg
  let fBar : Ω := toΩ (Ideal.Quotient.mk Q a)
  have hfBar_alg : IsAlgebraic (ZMod p) fBar := by
    obtain ⟨q, hq0, hq⟩ := halg
    refine ⟨q, hq0, ?_⟩
    let toΩ_alg : A ⧸ Q →ₐ[ZMod p] Ω :=
      { toRingHom := toΩ
        commutes' := fun z => by obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z; simp }
    have h1 := congrArg toΩ_alg hq
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h1
  let E := IntermediateField.adjoin (ZMod p) ({fBar} : Set Ω)
  have : Algebra.IsAlgebraic (ZMod p) E :=
    IntermediateField.isAlgebraic_adjoin_simple hfBar_alg.isIntegral
  have htBar_E : AlgebraicIndependent E tBar := htBar_ind.extendScalars (S := E)
  let supp := (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support
  let cPoly (α : Fin r →₀ ℕ) : ℤ[X] :=
    ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff n).coeff α) * X ^ n
  let cVal (α : Fin r →₀ ℕ) : E :=
    ((cPoly α).map (Int.castRingHom E)).eval ⟨fBar, IntermediateField.mem_adjoin_simple_self _ _⟩
  let polyE : MvPolynomial (Fin r) E := ∑ α ∈ supp, MvPolynomial.monomial α (cVal α)
  have hpolyE_eval : MvPolynomial.aeval tBar polyE = 0 := by
    have h1 : MvPolynomial.aeval tBar polyE = toΩ (Ideal.Quotient.mk Q ((P.map φ₀).eval a)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, map_sum]
      simp only [map_sum, MvPolynomial.aeval_monomial, IntermediateField.algebraMap_apply]
      have hcVal_coe (α : Fin r →₀ ℕ) : (cVal α : Ω) =
          ∑ n ∈ Finset.range (P.natDegree + 1), (((P.coeff n).coeff α : ℤ) : Ω) * fBar ^ n := by
        change algebraMap E Ω (((cPoly α).map (Int.castRingHom E)).eval
          ⟨fBar, IntermediateField.mem_adjoin_simple_self _ _⟩) = _
        have hev_sum : ((cPoly α).map (Int.castRingHom E)).eval
            ⟨fBar, IntermediateField.mem_adjoin_simple_self _ _⟩ =
            ∑ n ∈ Finset.range (P.natDegree + 1),
              (((P.coeff n).coeff α : ℤ) : E) *
                (⟨fBar, IntermediateField.mem_adjoin_simple_self _ _⟩ : E) ^ n := by
          dsimp only [cPoly]
          rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, eq_intCast]
        rw [hev_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, map_intCast, map_pow]; rfl
      simp_rw [hcVal_coe, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hcoeff_decomp : P.coeff n =
          ∑ α ∈ supp, MvPolynomial.monomial α ((P.coeff n).coeff α) := by
        conv_lhs => rw [MvPolynomial.as_sum (P.coeff n)]
        refine Finset.sum_subset (fun α hα => Finset.mem_biUnion.mpr ⟨n, hn, hα⟩) fun α _ hα => ?_
        rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
      have hrhs : toΩ (Ideal.Quotient.mk Q (φ₀ (P.coeff n) * a ^ n)) =
          (∑ α ∈ supp, toΩ (Ideal.Quotient.mk Q
            (φ₀ (MvPolynomial.monomial α ((P.coeff n).coeff α))))) * fBar ^ n := by
        conv_lhs => rw [hcoeff_decomp]
        rw [map_sum, map_mul (Ideal.Quotient.mk Q), map_sum (Ideal.Quotient.mk Q),
          map_mul toΩ, map_sum toΩ, map_pow (Ideal.Quotient.mk Q), map_pow toΩ]
      rw [hrhs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hmon : toΩ (Ideal.Quotient.mk Q (φ₀ (MvPolynomial.monomial α ((P.coeff n).coeff α)))) =
          (((P.coeff n).coeff α : ℤ) : Ω) * ∏ i ∈ α.support, tBar i ^ α i := by
        have hcomp : (toΩ.comp (Ideal.Quotient.mk Q)).comp φ₀ =
            MvPolynomial.eval₂Hom (Int.castRingHom Ω) tBar := by
          apply MvPolynomial.ringHom_ext
          · intro z; simp
          · intro i; simp [φ₀, tBar]
        change ((toΩ.comp (Ideal.Quotient.mk Q)).comp φ₀) _ = _
        rw [hcomp, MvPolynomial.eval₂Hom_monomial]; simp [Finsupp.prod]
      rw [hmon]
      change (((P.coeff n).coeff α : ℤ) : Ω) * fBar ^ n * (Finsupp.prod α fun i k => tBar i ^ k) =
        (((P.coeff n).coeff α : ℤ) : Ω) * (∏ i ∈ α.support, tBar i ^ α i) * fBar ^ n
      simp only [Finsupp.prod]; ring
    rw [h1, hP_eval, map_zero, map_zero]
  have hpolyE_zero : polyE = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp htBar_E) (hpolyE_eval.trans (map_zero _).symm)
  have hcVal_zero (α : Fin r →₀ ℕ) (hα : α ∈ supp) : cVal α = 0 := by
    have hcoeff := congrArg (fun g : MvPolynomial (Fin r) E => g.coeff α) hpolyE_zero
    rw [show (0 : MvPolynomial (Fin r) E).coeff α = 0 from rfl] at hcoeff
    have hpoly_coeff : polyE.coeff α = cVal α := by
      simp only [polyE, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']; simp [hα]
    rwa [hpoly_coeff] at hcoeff
  have hNf_zero : ((N : ℤ) : E) = 0 := by
    have hev := congrArg (fun g : ℤ[X] =>
      (g.map (Int.castRingHom E)).eval ⟨fBar, IntermediateField.mem_adjoin_simple_self _ _⟩) hbez
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.map_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, eq_intCast] at hev
    rw [← hev]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Polynomial.map_mul, Polynomial.eval_mul]
    change _ * cVal α = 0; rw [hcVal_zero α hα, mul_zero]
  have hNf_Ω : (N : Ω) = 0 := by simpa using congrArg (algebraMap E Ω) hNf_zero
  exact absurd (Nat.le_of_dvd hN ((CharP.cast_eq_zero_iff Ω p N).mp hNf_Ω)) (not_le_of_gt hp_gt)

/-- **Generic good prime reduction for finitely generated `ℤ`-domains**:
for any finitely generated integral domain `A` over `ℤ` of characteristic zero, any `N : ℕ`,
nonzero `d : A`, and finite family `f : Fin m → A` of elements transcendental over `ℚ` in
`FractionRing A`, there exist a prime `p ≥ N` and a prime ideal `Q : Ideal A` such that
`(p : A) ∈ Q`, `d ∉ Q`, and every `Ideal.Quotient.mk Q (f j)` is transcendental over `ZMod p`. -/
theorem exists_good_prime_ideal
    {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (N : ℕ) (d : A) (hd : d ≠ 0) {m : ℕ} (f : Fin m → A)
    (hf : ∀ j, Transcendental ℚ (algebraMap A (FractionRing A) (f j))) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (Q : Ideal A) (_ : Q.IsPrime),
      N ≤ p ∧ (p : A) ∈ Q ∧ d ∉ Q ∧
      ∀ (hpQ : (p : A) ∈ Q),
        letI : CharP (A ⧸ Q) p := charP_quotient_of_prime_mem Q hpQ
        letI : Algebra (ZMod p) (A ⧸ Q) := ZMod.algebra (A ⧸ Q) p
        ∀ j, Transcendental (ZMod p) (Ideal.Quotient.mk Q (f j)) := by
  classical
  obtain ⟨S, r, t, hS, ht, hall_alg⟩ := exists_finset_transcendence_basis (A := A)
  let B₀ := MvPolynomial (Fin r) ℤ
  let φ₀ : B₀ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) t
  have hφ₀_inj : Function.Injective φ₀ := eval₂Hom_int_injective_of_algebraicIndependent t ht
  choose Pa hPa0 hPa_eval _ _ using
    fun a : S => exists_irred_poly_over_mvPoly_int t ht a.val (hall_alg a.val)
  obtain ⟨Pd, hPd0, hPd_eval, _, hPd_c0⟩ := exists_irred_poly_over_mvPoly_int t ht d (hall_alg d)
  choose Pf hPf0 hPf_eval hPf_irred _ using
    fun j : Fin m => exists_irred_poly_over_mvPoly_int t ht (f j) (hall_alg (f j))
  choose Nf uf hNf hbez using fun j : Fin m =>
    exists_bezout_integer_of_irred_transcendental t hφ₀_inj (hPf_irred j) (hf j) (hPf_eval j)
  let L : B₀ := Pd.coeff 0 * ∏ a : S, (Pa a).leadingCoeff
  have hL0 : L ≠ 0 := mul_ne_zero (hPd_c0 hd) (Finset.prod_ne_zero_iff.mpr fun a _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (hPa0 a))
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, L.coeff α₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hL0 (MvPolynomial.ext _ _ fun α => by rw [hall α]; rfl)
  let M₀ : ℕ := (L.coeff α₀).natAbs
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max N (max M₀ (Finset.univ.sup Nf)) + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpN : N ≤ p := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hp_ge
  have hp_gt_M₀ : M₀ < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
    (Nat.lt_of_succ_le hp_ge)
  have hp_gt_Nf (j : Fin m) : Nf j < p :=
    lt_of_le_of_lt (le_trans (Finset.le_sup (Finset.mem_univ j))
      (le_trans (le_max_right _ _) (le_max_right _ _))) (Nat.lt_of_succ_le hp_ge)
  let modP : B₀ →+* MvPolynomial (Fin r) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p))
  have hL_modP : modP L ≠ 0 := fun h0 => by
    have hc := congrArg (fun g : MvPolynomial (Fin r) (ZMod p) => g.coeff α₀) h0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hc
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hα₀)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc))) (not_le_of_gt hp_gt_M₀)
  let BL := Localization.Away L
  let AL := Localization.Away (φ₀ L)
  have hφL_ne : φ₀ L ≠ 0 := fun h0 => hL0 (hφ₀_inj (h0.trans (map_zero φ₀).symm))
  have hBL_dom : IsDomain BL := (isDomain_localizationAway hL0).1
  have hAL_dom : IsDomain AL := (isDomain_localizationAway hφL_ne).1
  have hAL_inj : Function.Injective (algebraMap A AL) := (isDomain_localizationAway hφL_ne).2
  let φL : BL →+* AL :=
    IsLocalization.Away.lift L (g := (algebraMap A AL).comp φ₀)
      (by simpa only [RingHom.comp_apply] using IsLocalization.Away.algebraMap_isUnit (φ₀ L))
  have hφL_eq (b : B₀) : φL (algebraMap B₀ BL b) = algebraMap A AL (φ₀ b) :=
    IsLocalization.Away.lift_eq _ _ _
  have hφL_inj : Function.Injective φL := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers L) x
    dsimp only at hx ⊢
    have hmul : φL (algebraMap B₀ BL b) = 0 := by
      have h2 := congrArg φL (IsLocalization.mk'_spec' (S := BL) (M := Submonoid.powers L) b s)
      rw [map_mul, hx, mul_zero] at h2; exact h2.symm
    rw [hφL_eq] at hmul
    have hb0 : b = 0 := hφ₀_inj (hAL_inj (hmul.trans (map_zero _).symm))
    rw [hb0, IsLocalization.mk'_zero]
  let : Algebra BL AL := φL.toAlgebra
  have hAL_int : Algebra.IsIntegral BL AL :=
    isIntegral_localization_over_mvPoly t S hS Pa hPa_eval L hL0 (fun a =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : S => (Pa x).leadingCoeff)
        (Finset.mem_univ a)) (Pd.coeff 0))
  let Fp := FractionRing (MvPolynomial (Fin r) (ZMod p))
  let ψ : B₀ →+* Fp := (algebraMap (MvPolynomial (Fin r) (ZMod p)) Fp).comp modP
  have hψL_ne : ψ L ≠ 0 :=
    fun h0 => hL_modP (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hψL_unit : IsUnit (ψ L) :=
    ⟨⟨ψ L, (ψ L)⁻¹, mul_inv_cancel₀ hψL_ne, inv_mul_cancel₀ hψL_ne⟩, rfl⟩
  let ψL : BL →+* Fp := IsLocalization.Away.lift L hψL_unit
  let 𝔭 : Ideal BL := RingHom.ker ψL
  have : 𝔭.IsPrime := RingHom.ker_isPrime ψL
  obtain ⟨Q', hQ'_prime, hQ'_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := AL) 𝔭 (fun x hx => by
      rw [hφL_inj (hx.trans (map_zero _).symm)]; exact 𝔭.zero_mem)
  let Q : Ideal A := Q'.comap (algebraMap A AL)
  have : Q.IsPrime := Ideal.IsPrime.comap (algebraMap A AL)
  have hpQ : (p : A) ∈ Q := by
    change algebraMap A AL (p : A) ∈ Q'
    have hp_BL : (p : BL) ∈ 𝔭 := by
      change ψL (p : BL) = 0; rw [map_natCast]; exact CharP.cast_eq_zero Fp p
    rw [← hQ'_under] at hp_BL
    change φL (p : BL) ∈ Q' at hp_BL; simpa only [map_natCast] using hp_BL
  have hdQ : d ∉ Q := fun hd_mem => by
    have hd_dvd_c0 : d ∣ φ₀ (Pd.coeff 0) := by
      have hev := congrArg (fun g : A[X] => g.eval d) (Polynomial.X_mul_divX_add (Pd.map φ₀))
      rw [hPd_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.coeff_map] at hev
      exact ⟨-((Pd.map φ₀).divX.eval d), by linear_combination hev⟩
    exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' hd_mem
      (isUnit_of_dvd_unit (map_dvd (algebraMap A AL)
        (hd_dvd_c0.trans (map_dvd φ₀ (dvd_mul_right (Pd.coeff 0) _))))
        (IsLocalization.Away.algebraMap_isUnit (φ₀ L))))
  let : CharP (A ⧸ Q) p := charP_quotient_of_prime_mem Q hpQ
  let : Algebra (ZMod p) (A ⧸ Q) := ZMod.algebra (A ⧸ Q) p
  refine ⟨p, inferInstance, Q, inferInstance, hpN, hpQ, hdQ, fun _ j => ?_⟩
  let Ω := FractionRing (AL ⧸ Q')
  have : CharP (AL ⧸ Q') p :=
    charP_quotient_of_prime_mem Q'
      (by change algebraMap A AL (p : A) ∈ Q' at hpQ; simpa using hpQ)
  have : CharP Ω p := charP_of_injective_algebraMap (IsFractionRing.injective (AL ⧸ Q') Ω) p
  let : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let qAQ : A ⧸ Q →+* AL ⧸ Q' := Ideal.Quotient.lift Q
    ((Ideal.Quotient.mk Q').comp (algebraMap A AL))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  let toΩ : A ⧸ Q →+* Ω := (algebraMap (AL ⧸ Q') Ω).comp qAQ
  let tBar : Fin r → Ω := fun i => toΩ (Ideal.Quotient.mk Q (t i))
  have htBar_ind : AlgebraicIndependent (ZMod p) tBar := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]; intro g hg
    obtain ⟨gZ, hgZ⟩ :=
      MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective g
    have hgZ_Ω : algebraMap (AL ⧸ Q') Ω (Ideal.Quotient.mk Q' (φL (algebraMap B₀ BL gZ))) = 0 := by
      have h1 : algebraMap (AL ⧸ Q') Ω (Ideal.Quotient.mk Q' (φL (algebraMap B₀ BL gZ))) =
          MvPolynomial.aeval tBar g := by
        rw [hφL_eq, ← hgZ]
        change toΩ (Ideal.Quotient.mk Q (φ₀ gZ)) =
          MvPolynomial.aeval tBar (MvPolynomial.map (Int.castRingHom (ZMod p)) gZ)
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        have hcomp : (toΩ.comp (Ideal.Quotient.mk Q)).comp φ₀ =
            MvPolynomial.eval₂Hom
              ((algebraMap (ZMod p) Ω).comp (Int.castRingHom (ZMod p))) tBar := by
          apply MvPolynomial.ringHom_ext
          · intro z; simp [toΩ, qAQ]
          · intro i; simp [φ₀, tBar]
        exact RingHom.congr_fun hcomp gZ
      rw [h1, hg]
    have hgZ_Q' : φL (algebraMap B₀ BL gZ) ∈ Q' :=
      Ideal.Quotient.eq_zero_iff_mem.mp
        ((IsFractionRing.injective (AL ⧸ Q') Ω) (hgZ_Ω.trans (map_zero _).symm))
    have hgZ_p : algebraMap B₀ BL gZ ∈ 𝔭 := by rw [← hQ'_under]; exact hgZ_Q'
    have hψ_zero : ψ gZ = 0 := by
      change ψL (algebraMap B₀ BL gZ) = 0 at hgZ_p
      simpa only [ψL, IsLocalization.Away.lift_eq] using hgZ_p
    have hmod_zero : modP gZ = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin r) (ZMod p)) Fp)
        (hψ_zero.trans (map_zero _).symm)
    rw [← hgZ]; exact hmod_zero
  exact transcendental_quotient_of_bezout toΩ t htBar_ind (Pf j) (f j) (hPf_eval j)
    (Nf j) (hNf j) (hp_gt_Nf j) (uf j) (hbez j)

end GenericGoodPrime

end ExoticS4.Characters

