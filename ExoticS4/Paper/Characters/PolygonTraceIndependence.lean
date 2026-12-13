module

public import ExoticS4.Paper.Characters.ThetaTraces
public import ExoticS4.Paper.Characters.MatchedFreeDensity
public import ExoticS4.Paper.Manifold.ProductBarThetaCombinatorics
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Algebraic independence of matched polygon traces and bar-45 eigenvalue ratios

Proves Proposition 3.2(1) (paper X, lines 1158–1159, 1190–1194) for the conic parametrization of
the matched character variety: if `(x, y)` lies on a smooth conic `y² - c x y + (x² + α x + β) = 0`
over `L` with `x` transcendental over `L` and `c ∈ L` transcendental over `F ⊆ L`, then `x` and `y`
are algebraically independent over `F`. Applying this to the two matched conics of (3.6) gives
`AlgebraicIndependent F ![x, y, X, Y]`, which discharges the characteristic-zero eigenvalue-ratio
independence condition (`X 1623–1629`) on the bar-45 theta marking.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters

section ConicAlgebraicIndependence

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- If `x` is transcendental over `L` and `c ∈ L` is algebraic over `F(x)` for a subfield
`F ⊆ L`, then `c` is algebraic over `F`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin_transcendental
    {F L K : Type*} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]
    {c : L} {x : K} (hx : Transcendental L x)
    (hc : IsAlgebraic (IntermediateField.adjoin F ({x} : Set K)) (algebraMap L K c)) :
    IsAlgebraic F c := by
  obtain ⟨p, hp0, hp⟩ := hc
  have hfrac : ∀ i : Fin (p.natDegree + 1),
      ∃ a b : F[X], Polynomial.aeval x b ≠ 0 ∧
        (p.coeff i : K) * Polynomial.aeval x b = Polynomial.aeval x a := by
    intro i
    have hmem : (p.coeff i : K) ∈ IntermediateField.adjoin F ({x} : Set K) := (p.coeff i).property
    rw [IntermediateField.mem_adjoin_simple_iff] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    by_cases hb : Polynomial.aeval x b = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hab, hb, div_zero, zero_mul, map_zero]
    · refine ⟨a, b, hb, ?_⟩
      rw [hab, div_mul_cancel₀ _ hb]
  choose a b hb hab using hfrac
  let D : F[X] := ∏ i : Fin (p.natDegree + 1), b i
  have hD : Polynomial.aeval x D ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  let num (i : Fin (p.natDegree + 1)) : F[X] :=
    a i * ∏ j ∈ Finset.univ.erase i, b j
  have hnum (i : Fin (p.natDegree + 1)) :
      (p.coeff i : K) * Polynomial.aeval x D = Polynomial.aeval x (num i) := by
    have hD_eq : D = b i * ∏ j ∈ Finset.univ.erase i, b j :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
    rw [hD_eq, map_mul, ← mul_assoc, hab i, ← map_mul]
  let N : ℕ := Finset.univ.sup (fun i : Fin (p.natDegree + 1) => (num i).natDegree) + 1
  let q (k : ℕ) : F[X] :=
    ∑ i : Fin (p.natDegree + 1), Polynomial.C ((num i).coeff k) * Polynomial.X ^ (i : ℕ)
  let S : L[X] := ∑ k ∈ Finset.range N, Polynomial.C (Polynomial.aeval c (q k)) * Polynomial.X ^ k
  have hSx : Polynomial.aeval x S = 0 := by
    have h1 : Polynomial.aeval x S =
        ∑ i : Fin (p.natDegree + 1),
          Polynomial.aeval x (num i) * (algebraMap L K c) ^ (i : ℕ) := by
      have hterm (k : ℕ) :
          algebraMap L K (Polynomial.aeval c (q k)) * x ^ k =
            ∑ i : Fin (p.natDegree + 1),
              (algebraMap F K ((num i).coeff k) * x ^ k) * (algebraMap L K c) ^ (i : ℕ) := by
        simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          ← IsScalarTower.algebraMap_apply F L K, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [S, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdeg : (num i).natDegree < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (num j).natDegree) (Finset.mem_univ i))
      rw [Polynomial.aeval_eq_sum_range' hdeg]
      simp only [Algebra.smul_def, Finset.sum_mul]
    rw [h1]
    have h2 : ∑ i : Fin (p.natDegree + 1),
          Polynomial.aeval x (num i) * (algebraMap L K c) ^ (i : ℕ) =
        (∑ i : Fin (p.natDegree + 1),
          (p.coeff i : K) * (algebraMap L K c) ^ (i : ℕ)) * Polynomial.aeval x D := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hnum i]
      ring
    rw [h2]
    have hp_sum : ∑ i : Fin (p.natDegree + 1),
        (p.coeff i : K) * (algebraMap L K c) ^ (i : ℕ) = 0 := by
      have hp' := Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) (p := p)
        (x := algebraMap L K c)
      rw [hp] at hp'
      have hp'' : (0 : K) = ∑ i ∈ Finset.range (p.natDegree + 1),
          (p.coeff i : K) * (algebraMap L K c) ^ i := by
        simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hp'
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => (p.coeff i : K) * (algebraMap L K c) ^ i)] at hp''
      exact hp''.symm
    rw [hp_sum, zero_mul]
  have hS0 : S = 0 := by
    by_contra hne
    exact hx ⟨S, hne, hSx⟩
  have hnum_ne : ∃ i : Fin (p.natDegree + 1), num i ≠ 0 := by
    refine ⟨⟨p.natDegree, Nat.lt_succ_self _⟩, fun h0 => ?_⟩
    have hmul0 : (p.coeff p.natDegree : K) * Polynomial.aeval x D = 0 := by
      rw [hnum ⟨p.natDegree, Nat.lt_succ_self _⟩, h0, map_zero]
    have hlc0 : (p.coeff p.natDegree : K) = 0 := (mul_eq_zero.mp hmul0).resolve_right hD
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hlc0)
  obtain ⟨i₀, hi₀⟩ := hnum_ne
  obtain ⟨k, hk⟩ : ∃ k, (num i₀).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hi₀ (by ext n; exact hall n)
  have hkN : k < N := by
    have hle : k ≤ (num i₀).natDegree := Polynomial.le_natDegree_of_ne_zero hk
    have hsup : (num i₀).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (num j).natDegree) (Finset.mem_univ i₀))
    omega
  have hqk0 : q k ≠ 0 := by
    intro h0
    have hci := congrArg (fun r : F[X] => r.coeff i₀) h0
    have hci' : (q k).coeff i₀ = (num i₀).coeff k := by
      simp only [q, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i₀
        (fun j _ hji => by simp [Fin.val_ne_of_ne hji.symm])
        (fun h => (h (Finset.mem_univ i₀)).elim)]
      simp
    rw [hci', Polynomial.coeff_zero] at hci
    exact hk hci
  refine ⟨q k, hqk0, ?_⟩
  have hcoeff := congrArg (fun r : L[X] => r.coeff k) hS0
  have hSc : S.coeff k = Polynomial.aeval c (q k) := by
    simp only [S, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hkN]
  rw [hSc, Polynomial.coeff_zero] at hcoeff
  exact hcoeff

/-- If `x` is transcendental over `F` and `![x, y]` is algebraically dependent over `F`, then
`y` is algebraic over `F(x)`. -/
theorem isAlgebraic_adjoin_of_not_algebraicIndependent_pair
    {F K : Type*} [Field F] [Field K] [Algebra F K] {x y : K}
    (hx : Transcendental F x) (hdep : ¬ AlgebraicIndependent F ![x, y]) :
    IsAlgebraic (IntermediateField.adjoin F ({x} : Set K)) y := by
  let E := IntermediateField.adjoin F ({x} : Set K)
  have hnotinj : ¬ Function.Injective (MvPolynomial.aeval (![x, y] : Fin 2 → K) :
      MvPolynomial (Fin 2) F →ₐ[F] K) := by
    rwa [← algebraicIndependent_iff_injective_aeval]
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨P, hP0, hPne⟩ := hnotinj
  let P' : MvPolynomial (Fin 2) F := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P
  have hP'0 : MvPolynomial.aeval ![y, x] P' = 0 := by
    rw [MvPolynomial.aeval_rename]
    have hcomp : (![y, x] : Fin 2 → K) ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hP0
  have hP'ne : P' ≠ 0 := fun h => hPne ((MvPolynomial.rename_injective _ (Equiv.swap 0 1).injective)
    (by simpa [P'] using h))
  let Q : (MvPolynomial (Fin 1) F)[X] := MvPolynomial.finSuccEquiv F 1 P'
  have hQne : Q ≠ 0 :=
    fun h => hP'ne ((MvPolynomial.finSuccEquiv F 1).injective (by simpa [Q] using h))
  let xE : E := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  let φ : MvPolynomial (Fin 1) F →ₐ[F] E := MvPolynomial.aeval (fun _ : Fin 1 => xE)
  have hφ_inj : Function.Injective φ := by
    let toPoly : MvPolynomial (Fin 1) F →ₐ[F] F[X] := MvPolynomial.aeval (fun _ : Fin 1 => X)
    let fromPoly : F[X] →ₐ[F] MvPolynomial (Fin 1) F := Polynomial.aeval (MvPolynomial.X 0)
    have hleft : fromPoly.comp toPoly = AlgHom.id F (MvPolynomial (Fin 1) F) := by
      ext i; fin_cases i; simp [toPoly, fromPoly]
    have hcomp : (E.val.comp (φ.comp fromPoly)) = Polynomial.aeval x := by
      ext; simp [fromPoly, φ, xE]
    intro a b hab
    have h1 : Polynomial.aeval x (toPoly a) = Polynomial.aeval x (toPoly b) := by
      rw [← hcomp]
      change E.val (φ ((fromPoly.comp toPoly) a)) = E.val (φ ((fromPoly.comp toPoly) b))
      rw [hleft]
      simp [hab]
    have h2 : toPoly a = toPoly b := by
      by_contra hne
      exact hx ⟨toPoly a - toPoly b, sub_ne_zero.mpr hne, by rw [map_sub, h1, sub_self]⟩
    have h3 := congrArg fromPoly h2
    simpa only [← AlgHom.comp_apply, hleft, AlgHom.id_apply] using h3
  let q : E[X] := Q.map φ.toRingHom
  have hqne : q ≠ 0 := (Polynomial.map_ne_zero_iff hφ_inj).mpr hQne
  refine ⟨q, hqne, ?_⟩
  have heval : Polynomial.aeval y q = MvPolynomial.aeval ![y, x] P' := by
    have h1 : Polynomial.aeval y q =
        Polynomial.eval₂ (E.val.toRingHom.comp φ.toRingHom) y Q := by
      simp [q, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    have h2 : E.val.toRingHom.comp φ.toRingHom =
        (MvPolynomial.aeval (fun _ : Fin 1 => x) : MvPolynomial (Fin 1) F →ₐ[F] K).toRingHom := by
      apply RingHom.ext
      intro r
      change (E.val.comp φ) r = MvPolynomial.aeval (fun _ : Fin 1 => x) r
      have hcomp : E.val.comp φ = MvPolynomial.aeval (fun _ : Fin 1 => x) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i; simp [φ, xE]
      exact DFunLike.congr_fun hcomp r
    rw [h1, h2]
    let ev1 : MvPolynomial (Fin 2) F →ₐ[F] K :=
      ((Polynomial.aeval y : K[X] →ₐ[K] K).restrictScalars F).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval (fun _ : Fin 1 => x))).comp
          (MvPolynomial.finSuccEquiv F 1).toAlgHom)
    have hev : ev1 = MvPolynomial.aeval ![y, x] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [ev1, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X]
        change Polynomial.aeval y
          (Polynomial.map (MvPolynomial.aeval (fun _ : Fin 1 => x)).toRingHom
            (MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X 0))) = y
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp
      · simp only [ev1, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X]
        change Polynomial.aeval y
          (Polynomial.map (MvPolynomial.aeval (fun _ : Fin 1 => x)).toRingHom
            (MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X (Fin.succ 0)))) = x
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp
    have hP'_eq : Polynomial.eval₂
        (MvPolynomial.aeval (fun _ : Fin 1 => x) : MvPolynomial (Fin 1) F →ₐ[F] K).toRingHom y Q =
        ev1 P' := by
      change Polynomial.eval₂ _ y Q =
        Polynomial.aeval y (Q.map (MvPolynomial.aeval (fun _ : Fin 1 => x)).toRingHom)
      simp [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [hP'_eq, hev]
  rw [heval, hP'0]

/-- A nondegenerate quadratic polynomial `a X² + b X + d` over a field `L` of characteristic not 2
is not a square in `L(x)` when `x` is transcendental over `L`. -/
theorem quadratic_not_isSquare_adjoin_transcendental
    {L K : Type*} [Field L] [Field K] [Algebra L K]
    {a b d : L} (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * d ≠ 0)
    {x : K} (hx : Transcendental L x) :
    ¬ ∃ r : IntermediateField.adjoin L ({x} : Set K),
        (r : K) ^ 2 = algebraMap L K a * x ^ 2 + algebraMap L K b * x + algebraMap L K d := by
  classical
  rintro ⟨r, hr⟩
  have hmem := r.property
  rw [IntermediateField.mem_adjoin_simple_iff] at hmem
  obtain ⟨p, q, hpq⟩ := hmem
  let quad : L[X] := Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C d
  have hq0 : Polynomial.aeval x q ≠ 0 := by
    intro h0
    have hr0 : (r : K) = 0 := by rw [hpq, h0, div_zero]
    rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hr
    have hqne : quad ≠ 0 := by
      intro hq0'
      have h2c : quad.coeff 2 = a := by
        simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        simp
      rw [hq0', coeff_zero] at h2c
      exact ha h2c.symm
    exact hx ⟨quad, hqne, by simpa [quad] using hr.symm⟩
  let g : L[X] := EuclideanDomain.gcd p q
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  obtain ⟨p', hp'⟩ := hg_dvd_p
  obtain ⟨q', hq'⟩ := hg_dvd_q
  have hg0 : g ≠ 0 := fun h0 => hq0 (by rw [hq', h0, zero_mul, map_zero])
  have hcop : IsCoprime p' q' := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA p q * p' + EuclideanDomain.gcdB p q * q')
        = (g * p') * EuclideanDomain.gcdA p q + (g * q') * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp', ← hq']
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hpoly_eq : p' ^ 2 = quad * q' ^ 2 := by
    have haev : Polynomial.aeval x (p' ^ 2 - quad * q' ^ 2) = 0 := by
      have hg_x : Polynomial.aeval x g ≠ 0 := fun h0 => hq0 (by rw [hq', map_mul, h0, zero_mul])
      have hq'_x : Polynomial.aeval x q' ≠ 0 := fun h0 => hq0 (by rw [hq', map_mul, h0, mul_zero])
      have hr' : (r : K) * Polynomial.aeval x q' = Polynomial.aeval x p' := by
        rw [hpq, hp', hq', map_mul, map_mul, mul_div_mul_left _ _ hg_x, div_mul_cancel₀ _ hq'_x]
      have hsq : Polynomial.aeval x p' ^ 2 =
          (algebraMap L K a * x ^ 2 + algebraMap L K b * x + algebraMap L K d) *
            Polynomial.aeval x q' ^ 2 := by
        rw [← hr', mul_pow, hr]
      simp only [map_sub, map_mul, map_pow, quad, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
      exact sub_eq_zero.mpr hsq
    by_contra hne
    exact hx ⟨p' ^ 2 - quad * q' ^ 2, sub_ne_zero.mpr hne, haev⟩
  have hq'_unit : IsUnit q' := by
    have hcop2 : IsCoprime (p' ^ 2) (q' ^ 2) := (hcop.pow_left).pow_right
    have hdvd : q' ^ 2 ∣ p' ^ 2 := ⟨quad, by rw [hpoly_eq, mul_comm]⟩
    have hunit2 : IsUnit (q' ^ 2) := by
      obtain ⟨u, v, huv⟩ := hcop2
      obtain ⟨k, hk⟩ := hdvd
      exact isUnit_iff_exists_inv.mpr ⟨u * k + v, by
        calc q' ^ 2 * (u * k + v) = u * (q' ^ 2 * k) + v * q' ^ 2 := by ring
          _ = u * p' ^ 2 + v * q' ^ 2 := by rw [← hk]
          _ = 1 := huv⟩
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hunit2
  obtain ⟨u, hu⟩ := hq'_unit
  let s : L[X] := p' * ↑u⁻¹
  have hs_sq : s ^ 2 = quad := by
    calc s ^ 2 = p' ^ 2 * (↑u⁻¹) ^ 2 := by ring
      _ = (quad * q' ^ 2) * (↑u⁻¹) ^ 2 := by rw [hpoly_eq]
      _ = quad * (q' * ↑u⁻¹) ^ 2 := by ring
      _ = quad * 1 ^ 2 := by rw [← hu, Units.mul_inv]
      _ = quad := by ring
  have hdeg_quad : quad.natDegree = 2 := by
    have h1 : (Polynomial.C a * X ^ 2 : L[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 a ha]
    have h2' : (Polynomial.C b * X + Polynomial.C d : L[X]).natDegree <
        (Polynomial.C a * X ^ 2 : L[X]).natDegree := by
      rw [h1]
      calc (Polynomial.C b * X + Polynomial.C d : L[X]).natDegree
          ≤ max (Polynomial.C b * X : L[X]).natDegree (Polynomial.C d : L[X]).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            by_cases hb0 : b = 0
            · simp [hb0]
            · simp [Polynomial.natDegree_C_mul_X b hb0]) (by simp)
        _ < 2 := by decide
    have hq_eq : quad = Polynomial.C a * X ^ 2 + (Polynomial.C b * X + Polynomial.C d) := by
      simp [quad, add_assoc]
    rw [hq_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2', h1]
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow (by decide : 2 ≠ 0)] at hs_sq
    have := congrArg (fun f : L[X] => f.coeff 2) hs_sq
    simp [quad] at this
    exact ha this.symm
  have hs_deg : s.natDegree = 1 := by
    have h2d : 2 * s.natDegree = 2 := by
      rw [← Polynomial.natDegree_pow' (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hs_ne)),
        hs_sq, hdeg_quad]
    omega
  have hs_form : s = Polynomial.C (s.coeff 1) * X + Polynomial.C (s.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : s.natDegree < n + 2)]
  have hsq_exp : s ^ 2 = Polynomial.C (s.coeff 1 ^ 2) * X ^ 2 +
      Polynomial.C (2 * s.coeff 1 * s.coeff 0) * X + Polynomial.C (s.coeff 0 ^ 2) := by
    conv_lhs => rw [hs_form]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hsq_exp] at hs_sq
  have hc2 : s.coeff 1 ^ 2 = a := by
    have h := congrArg (fun f : L[X] => f.coeff 2) hs_sq
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  have hc1 : 2 * s.coeff 1 * s.coeff 0 = b := by
    have h := congrArg (fun f : L[X] => f.coeff 1) hs_sq
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  have hc0 : s.coeff 0 ^ 2 = d := by
    have h := congrArg (fun f : L[X] => f.coeff 0) hs_sq
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa using h
  apply hdisc
  rw [← hc2, ← hc1, ← hc0]
  ring

/-- **Conic algebraic-independence criterion** (paper X, lines 1190–1194):
if `F ⊆ L ⊆ K` is a tower of fields of characteristic not 2, `(x, y)` lies on a smooth conic
`y² - c x y + (x² + α x + β) = 0` over `L` with `x` transcendental over `L`, `c² ≠ 4`,
`α² + (c² - 4) β ≠ 0`, and `c ∈ L` transcendental over `F`, then `![x, y]` is algebraically
independent over `F`. -/
theorem algebraicIndependent_of_conic
    {F L K : Type*} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]
    (h2 : (2 : L) ≠ 0) {c α β : L} {x y : K}
    (hx : Transcendental L x)
    (heq : y ^ 2 - (algebraMap L K c * x) * y +
      (x ^ 2 + algebraMap L K α * x + algebraMap L K β) = 0)
    (hc4 : c ^ 2 ≠ 4) (hdisc : α ^ 2 + (c ^ 2 - 4) * β ≠ 0)
    (hc : Transcendental F c) :
    AlgebraicIndependent F ![x, y] := by
  by_contra hdep
  have hxF : Transcendental F x := hx.restrictScalars (algebraMap F L).injective
  let E : IntermediateField F K := IntermediateField.adjoin F ({x} : Set K)
  have hy_alg : IsAlgebraic E y :=
    isAlgebraic_adjoin_of_not_algebraicIndependent_pair hxF hdep
  obtain ⟨m, hm0, hm⟩ := hy_alg
  let Lx : IntermediateField L K := IntermediateField.adjoin L ({x} : Set K)
  have hELx : (E : Set K) ⊆ (Lx : Set K) := by
    have hle : E ≤ Lx.restrictScalars F :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        rw [hz]
        exact IntermediateField.mem_adjoin_simple_self L x)
    exact fun z hz => hle hz
  let ι : E →+* Lx :=
    { toFun := fun z => ⟨z.val, hELx z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := fun _ _ h => Subtype.ext (congrArg (Subtype.val : Lx → K) h)
  let mL : Lx[X] := m.map ι
  have hmL0 : mL ≠ 0 := (Polynomial.map_ne_zero_iff hι_inj).mpr hm0
  have hmLy : Polynomial.aeval y mL = 0 := by
    have : Polynomial.aeval y mL = Polynomial.aeval y m := by
      simp [mL, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [this, hm]
  let xL : Lx := ⟨x, IntermediateField.mem_adjoin_simple_self L x⟩
  let cL : Lx := algebraMap L Lx c
  let αL : Lx := algebraMap L Lx α
  let βL : Lx := algebraMap L Lx β
  let f : Lx[X] := X ^ 2 - Polynomial.C (cL * xL) * X + Polynomial.C (xL ^ 2 + αL * xL + βL)
  have hf_monic : f.Monic := by
    have hdeg1 : (Polynomial.C (cL * xL) * X : Lx[X]).degree < (X ^ 2 : Lx[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
    have hdeg0 : (Polynomial.C (xL ^ 2 + αL * xL + βL) : Lx[X]).degree <
        (X ^ 2 - Polynomial.C (cL * xL) * X : Lx[X]).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg0
  have hf_deg : f.natDegree = 2 := by
    have h1 : (X ^ 2 : Lx[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h2' : (-Polynomial.C (cL * xL) * X + Polynomial.C (xL ^ 2 + αL * xL + βL) :
        Lx[X]).natDegree < (X ^ 2 : Lx[X]).natDegree := by
      rw [h1]
      calc (-Polynomial.C (cL * xL) * X + Polynomial.C (xL ^ 2 + αL * xL + βL) : Lx[X]).natDegree
          ≤ max (-Polynomial.C (cL * xL) * X : Lx[X]).natDegree
              (Polynomial.C (xL ^ 2 + αL * xL + βL) : Lx[X]).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            by_cases hc0 : cL * xL = 0
            · simp [hc0]
            · rw [show -Polynomial.C (cL * xL) * X = Polynomial.C (-(cL * xL)) * X by simp,
                Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr hc0)]) (Polynomial.natDegree_C _).le
        _ < 2 := by decide
    have hfeq : f = X ^ 2 + (-Polynomial.C (cL * xL) * X +
        Polynomial.C (xL ^ 2 + αL * xL + βL)) := by ring
    rw [hfeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2', h1]
  have hfy : Polynomial.aeval y f = 0 := by
    have hval : Polynomial.aeval y f =
        y ^ 2 - (algebraMap L K c * x) * y +
          (x ^ 2 + algebraMap L K α * x + algebraMap L K β) := by
      simp only [f, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
        Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [hval, heq]
  have hf_noroot : ∀ r : Lx, f.eval r ≠ 0 := by
    intro r hr
    have hrK : (r : K) ^ 2 - (algebraMap L K c * x) * (r : K) +
        (x ^ 2 + algebraMap L K α * x + algebraMap L K β) = 0 := by
      have h1 : f.eval r = r ^ 2 - (cL * xL) * r + (xL ^ 2 + αL * xL + βL) := by
        simp only [f, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [h1] at hr
      have h2' := congrArg Subtype.val hr
      exact h2'
    let w : Lx := 2 * r - cL * xL
    have hw : (w : K) ^ 2 = algebraMap L K (c ^ 2 - 4) * x ^ 2 +
        algebraMap L K (-4 * α) * x + algebraMap L K (-4 * β) := by
      have hwK : (w : K) = 2 * (r : K) - algebraMap L K c * x := rfl
      rw [hwK]
      simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]
      linear_combination 4 * hrK
    have hdisc' : (-4 * α) ^ 2 - 4 * (c ^ 2 - 4) * (-4 * β) ≠ 0 := by
      have h4 : (4 : L) ≠ 0 := by
        have := mul_ne_zero h2 h2; norm_num at this ⊢; exact this
      have h16 : (16 : L) ≠ 0 := by
        have := mul_ne_zero h4 h4; norm_num at this ⊢; exact this
      have hfac : (-4 * α) ^ 2 - 4 * (c ^ 2 - 4) * (-4 * β) =
          16 * (α ^ 2 + (c ^ 2 - 4) * β) := by ring
      rw [hfac]
      exact mul_ne_zero h16 hdisc
    exact quadratic_not_isSquare_adjoin_transcendental (sub_ne_zero.mpr hc4) hdisc' hx ⟨w, hw⟩
  have hf_dvd : f ∣ mL := by
    have hmod := Polynomial.modByMonic_add_div mL f
    have hrem_y : Polynomial.aeval y (mL %ₘ f) = 0 := by
      have := congrArg (Polynomial.aeval y) hmod
      rw [map_add, map_mul, hfy, zero_mul, add_zero, hmLy] at this
      exact this
    have hrem0 : mL %ₘ f = 0 := by
      by_contra hr0
      have hdeg_lt : (mL %ₘ f).natDegree < 2 := by
        have hlt := Polynomial.degree_modByMonic_lt mL hf_monic
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_monic.ne_zero,
          hf_deg] at hlt
        exact Nat.cast_lt.mp hlt
      have hr_form : mL %ₘ f = Polynomial.C ((mL %ₘ f).coeff 1) * X +
          Polynomial.C ((mL %ₘ f).coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (mL %ₘ f).natDegree < n + 2)]
      have hc1_ne : (mL %ₘ f).coeff 1 ≠ 0 := by
        intro hc1
        rw [hc1, map_zero, zero_mul, zero_add] at hr_form
        rw [hr_form, Polynomial.aeval_C] at hrem_y
        have hc0 : (mL %ₘ f).coeff 0 = 0 := Subtype.ext hrem_y
        rw [hc0, map_zero] at hr_form
        exact hr0 hr_form
      let r : Lx := -((mL %ₘ f).coeff 0) * ((mL %ₘ f).coeff 1)⁻¹
      have hyr : y = (r : K) := by
        rw [hr_form, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.aeval_C] at hrem_y
        have hc1K : ((mL %ₘ f).coeff 1 : K) ≠ 0 := fun h0 => hc1_ne (Subtype.ext h0)
        change ((mL %ₘ f).coeff 1 : K) * y + ((mL %ₘ f).coeff 0 : K) = 0 at hrem_y
        have hrK : (r : K) = -((mL %ₘ f).coeff 0 : K) * ((mL %ₘ f).coeff 1 : K)⁻¹ := rfl
        rw [hrK]
        field_simp [hc1K]
        linear_combination hrem_y
      apply hf_noroot r
      apply Subtype.ext
      have hev_eq : ((Polynomial.eval r f : Lx) : K) = Polynomial.aeval (r : K) f := by
        change algebraMap Lx K (Polynomial.eval r f) = Polynomial.aeval (r : K) f
        rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
          map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow]
        rfl
      rw [hev_eq, ← hyr, hfy]
      rfl
    exact ⟨mL /ₘ f, by conv_lhs => rw [← hmod, hrem0, zero_add]⟩
  let y' : K := algebraMap L K c * x - y
  have hfy' : Polynomial.aeval y' f = 0 := by
    have hval : Polynomial.aeval y' f =
        y' ^ 2 - (algebraMap L K c * x) * y' +
          (x ^ 2 + algebraMap L K α * x + algebraMap L K β) := by
      simp only [f, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
        Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [hval]
    linear_combination heq
  have hmy' : Polynomial.aeval y' m = 0 := by
    obtain ⟨Q, hQ⟩ := hf_dvd
    have h1 : Polynomial.aeval y' mL = 0 := by rw [hQ, map_mul, hfy', zero_mul]
    have h2 : Polynomial.aeval y' mL = Polynomial.aeval y' m := by
      simp [mL, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    exact h2.symm.trans h1
  have hy_alg' : IsAlgebraic E y := ⟨m, hm0, hm⟩
  have hy'_alg : IsAlgebraic E y' := ⟨m, hm0, hmy'⟩
  have hcx_alg : IsAlgebraic E (algebraMap L K c * x) := by
    have hsum : y + y' = algebraMap L K c * x := by simp [y']
    exact hsum ▸ hy_alg'.add hy'_alg
  have hx_ne : x ≠ 0 := hxF.ne_zero
  have hxE_alg : IsAlgebraic E x⁻¹ :=
    (isAlgebraic_algebraMap (A := K) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : E)).inv
  have hc_algE : IsAlgebraic E (algebraMap L K c) := by
    have heqc : algebraMap L K c = (algebraMap L K c * x) * x⁻¹ := by field_simp [hx_ne]
    rw [heqc]
    exact hcx_alg.mul hxE_alg
  exact hc (isAlgebraic_of_isAlgebraic_adjoin_transcendental hx hc_algE)

/-- Combine algebraic independence of a pair in a subfield `M` over `F` with algebraic
independence of a second pair over `M` into algebraic independence of the 4-tuple over `F`. -/
theorem algebraicIndependent_fin4_of_tower
    {F M K : Type*} [Field F] [Field M] [Field K]
    [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K]
    {a b : M} {u v : K}
    (hab : AlgebraicIndependent F ![a, b])
    (huv : AlgebraicIndependent M ![u, v]) :
    AlgebraicIndependent F ![algebraMap M K a, algebraMap M K b, u, v] := by
  rw [algebraicIndependent_iff_injective_aeval]
  rw [injective_iff_map_eq_zero]
  intro P hP
  let toIter : MvPolynomial (Fin 4) F →ₐ[F] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) F) :=
    MvPolynomial.aeval ![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
      MvPolynomial.X 0, MvPolynomial.X 1]
  let fromIter : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) F) →+* MvPolynomial (Fin 4) F :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]).toRingHom
      ![MvPolynomial.X 2, MvPolynomial.X 3]
  have hleft : fromIter.comp toIter.toRingHom = RingHom.id (MvPolynomial (Fin 4) F) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toIter, fromIter]
    · intro i
      fin_cases i <;> simp [toIter, fromIter]
  let Q' : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) F) := toIter P
  let ev_ab : MvPolynomial (Fin 2) F →ₐ[F] M := MvPolynomial.aeval ![a, b]
  let Q_M : MvPolynomial (Fin 2) M := MvPolynomial.map ev_ab.toRingHom Q'
  have hQ_M_eval : MvPolynomial.aeval ![u, v] Q_M =
      MvPolynomial.aeval ![algebraMap M K a, algebraMap M K b, u, v] P := by
    let Φ : MvPolynomial (Fin 4) F →ₐ[F] K :=
      ((MvPolynomial.aeval ![u, v] : MvPolynomial (Fin 2) M →ₐ[M] K).restrictScalars F).comp
        ((MvPolynomial.mapAlgHom ev_ab).comp toIter)
    have hΦ : Φ = MvPolynomial.aeval ![algebraMap M K a, algebraMap M K b, u, v] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [Φ, toIter, ev_ab]
    exact DFunLike.congr_fun hΦ P
  rw [hP] at hQ_M_eval
  have hQ_M_zero : Q_M = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp huv) (hQ_M_eval.trans (map_zero _).symm)
  have hQ'_zero : Q' = 0 := by
    apply MvPolynomial.map_injective ev_ab.toRingHom
      (algebraicIndependent_iff_injective_aeval.mp hab)
    simpa [Q_M] using hQ_M_zero
  have hP0 : fromIter (toIter P) = P := RingHom.congr_fun hleft P
  rw [← hP0]
  change fromIter Q' = 0
  rw [hQ'_zero, map_zero]

/-- **Proposition 3.2(1) for the two matched conics** (paper X, lines 1158–1159, 1190–1194):
given a tower `F ⊆ A ⊆ K₀ ⊆ K` with `(c, h) ∈ A²`, `(C, H') ∈ K₀²`, `T ∈ K` transcendental over
`K₀`, `(x, y) ∈ A(T)²` on the first conic (3.6a), and `(X, Y) ∈ K²` on the second conic (3.6b)
with `X` transcendental over `K₀(T)`, the four polygon traces `![x, y, X, Y]` are algebraically
independent over `F`. -/
theorem algebraicIndependent_of_matched_conics_tower
    {F A K₀ K : Type*} [Field F] [Field A] [Field K₀] [Field K]
    [Algebra F A] [Algebra A K₀] [Algebra K₀ K] [Algebra A K] [Algebra F K]
    [IsScalarTower A K₀ K] [IsScalarTower F A K]
    (h2 : (2 : A) ≠ 0)
    {c h : A} {C H' : K₀} {T x y X Y : K}
    (hc : Transcendental F c) (hc4 : c ^ 2 ≠ 4) (hh : h ≠ 0) (hhc : h * (c ^ 2 - 4) + 1 ≠ 0)
    (hC : Transcendental A C) (hC4 : C ^ 2 ≠ 4) (hH : H' ≠ 0)
    (hT : Transcendental K₀ T)
    (hx_mem : x ∈ IntermediateField.adjoin A ({T} : Set K))
    (hy_mem : y ∈ IntermediateField.adjoin A ({T} : Set K))
    (hx_trans : Transcendental K₀ x)
    (hy_trans : Transcendental K₀ y)
    (hX_trans : Transcendental (IntermediateField.adjoin K₀ ({T} : Set K)) X)
    (heq1 : x - 2 = algebraMap A K h * (x ^ 2 + y ^ 2 + algebraMap A K c ^ 2 -
      algebraMap A K c * x * y - 4))
    (heq2 : y - 2 = algebraMap K₀ K H' * (X ^ 2 + Y ^ 2 + algebraMap K₀ K C ^ 2 -
      algebraMap K₀ K C * X * Y - 4)) :
    AlgebraicIndependent F ![x, y, X, Y] := by
  let M : IntermediateField A K := IntermediateField.adjoin A ({T} : Set K)
  let L₁ : IntermediateField K₀ K := IntermediateField.adjoin K₀ ({T} : Set K)
  have hML₁ : (M : Set K) ⊆ (L₁ : Set K) := by
    have hle : M ≤ L₁.restrictScalars A :=
      IntermediateField.adjoin_le_iff.mpr (by
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        rw [hz]
        exact IntermediateField.mem_adjoin_simple_self K₀ T)
    exact fun z hz => hle hz
  let ιML : M →+* L₁ :=
    { toFun := fun z => ⟨z.val, hML₁ z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra M L₁ := ιML.toAlgebra
  have : IsScalarTower M L₁ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra F M := ((algebraMap A M).comp (algebraMap F A)).toAlgebra
  have : IsScalarTower F A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap F K a = algebraMap A K (algebraMap F A a)
    exact IsScalarTower.algebraMap_apply F A K a
  -- Step 1: `![x, y]` in `M` is algebraically independent over `F` via Conic 1.
  let xM : M := ⟨x, hx_mem⟩
  let yM : M := ⟨y, hy_mem⟩
  have hxM_trans : Transcendental A xM := by
    rintro ⟨p, hp0, hp⟩
    refine (hx_trans.restrictScalars (algebraMap A K₀).injective) ⟨p, hp0, ?_⟩
    have h1 := congrArg (IsScalarTower.toAlgHom A M K) hp
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
    exact h1
  have hconic1 : yM ^ 2 - (algebraMap A M c * xM) * yM +
      (xM ^ 2 + algebraMap A M (-h⁻¹) * xM + algebraMap A M (c ^ 2 - 4 + 2 * h⁻¹)) = 0 := by
    apply Subtype.ext
    have hhK : algebraMap A K h ≠ 0 := (map_ne_zero (algebraMap A K)).mpr hh
    change y ^ 2 - (algebraMap A K c * x) * y +
      (x ^ 2 + algebraMap A K (-h⁻¹) * x + algebraMap A K (c ^ 2 - 4 + 2 * h⁻¹)) = 0
    simp only [map_neg, map_inv₀, map_add, map_sub, map_pow, map_mul, map_ofNat]
    apply mul_left_cancel₀ hhK
    rw [mul_zero]
    field_simp [hhK]
    linear_combination -heq1
  have hdisc1 : (-h⁻¹) ^ 2 + (c ^ 2 - 4) * (c ^ 2 - 4 + 2 * h⁻¹) ≠ 0 := by
    have hfac : (-h⁻¹) ^ 2 + (c ^ 2 - 4) * (c ^ 2 - 4 + 2 * h⁻¹) =
        ((h * (c ^ 2 - 4) + 1) * h⁻¹) ^ 2 := by
      field_simp [hh]
      ring
    rw [hfac]
    exact pow_ne_zero 2 (mul_ne_zero hhc (inv_ne_zero hh))
  have hxy_ind : AlgebraicIndependent F ![xM, yM] :=
    algebraicIndependent_of_conic h2 hxM_trans hconic1 hc4 hdisc1 hc
  -- Step 2: `![X, Y]` is algebraically independent over `M` via Conic 2 over `L₁`.
  have h2L₁ : (2 : L₁) ≠ 0 := by
    intro h0
    apply h2
    apply (algebraMap A K).injective
    have h1 : ((2 : L₁) : K) = 0 := congrArg Subtype.val h0
    have h2K : (2 : K) = 0 := h1
    rw [map_ofNat, map_zero]
    exact h2K
  let CL : L₁ := algebraMap K₀ L₁ C
  let HL : L₁ := algebraMap K₀ L₁ H'
  let yL : L₁ := ⟨y, hML₁ hy_mem⟩
  let βL : L₁ := CL ^ 2 - 4 - (yL - 2) * HL⁻¹
  have hCL_trans : Transcendental M CL := by
    rintro ⟨p, hp0, hp⟩
    have halgK : IsAlgebraic M (algebraMap K₀ K C) := by
      refine ⟨p, hp0, ?_⟩
      have h1 := congrArg (IsScalarTower.toAlgHom M L₁ K) hp
      rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
      exact h1
    exact hC (isAlgebraic_of_isAlgebraic_adjoin_transcendental hT halgK)
  have hCL4 : CL ^ 2 ≠ 4 := fun h0 => hC4 ((algebraMap K₀ L₁).injective (by
    simpa [CL, map_pow, map_ofNat] using h0))
  have hHL_ne : HL ≠ 0 := (map_ne_zero (algebraMap K₀ L₁)).mpr hH
  have hβL_ne : βL ≠ 0 := by
    intro h0
    have hy_eq : y = algebraMap K₀ K (2 + H' * (C ^ 2 - 4)) := by
      have h0K : (βL : K) = 0 := congrArg Subtype.val h0
      have hHK : algebraMap K₀ K H' ≠ 0 := (map_ne_zero (algebraMap K₀ K)).mpr hH
      change algebraMap K₀ K C ^ 2 - 4 - (y - 2) * (algebraMap K₀ K H')⁻¹ = 0 at h0K
      simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
      field_simp [hHK] at h0K
      linear_combination -h0K
    exact hy_trans (hy_eq ▸ isAlgebraic_algebraMap _)
  have hdisc2 : (0 : L₁) ^ 2 + (CL ^ 2 - 4) * βL ≠ 0 := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr hCL4) hβL_ne
  have hconic2 : Y ^ 2 - (algebraMap L₁ K CL * X) * Y +
      (X ^ 2 + algebraMap L₁ K (0 : L₁) * X + algebraMap L₁ K βL) = 0 := by
    have hHK : algebraMap K₀ K H' ≠ 0 := (map_ne_zero (algebraMap K₀ K)).mpr hH
    change Y ^ 2 - (algebraMap K₀ K C * X) * Y +
      (X ^ 2 + 0 * X + (algebraMap K₀ K C ^ 2 - 4 - (y - 2) * (algebraMap K₀ K H')⁻¹)) = 0
    apply mul_left_cancel₀ hHK
    rw [mul_zero]
    field_simp [hHK]
    linear_combination -heq2
  have hXY_ind : AlgebraicIndependent M ![X, Y] :=
    algebraicIndependent_of_conic h2L₁ hX_trans hconic2 hCL4 hdisc2 hCL_trans
  -- Step 3: Combine `![xM, yM]` over `F` and `![X, Y]` over `M`.
  have hfin4 := algebraicIndependent_fin4_of_tower (F := F) (M := M) (K := K) hxy_ind hXY_ind
  have heq_vec : (![algebraMap M K xM, algebraMap M K yM, X, Y] : Fin 4 → K) = ![x, y, X, Y] := by
    funext i; fin_cases i <;> rfl
  rwa [heq_vec] at hfin4

end ConicAlgebraicIndependence

section ProductBarIndependence

open Matrix SL2

/-- For any `MatchedPinData ℂ B` whose four ordinary polygon traces `![x, y, X, Y]` are
algebraically independent over `ℚ`, the three bar-45 theta cuff words `A, B, A B⁻¹` satisfy
characteristic-zero multiplicative independence of eigenvalue ratios modulo `ℚ`-algebraic
constants (paper X, lines 1619–1629). -/
theorem productBar_theta_eigenvalueRatios_independent
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    (pin : MatchedPinData ℂ B)
    (hgen : AlgebraicIndependent ℚ ![pin.x, pin.y, pin.X, pin.Y]) :
    ∀ (r : Fin 3 → AlgebraicClosure ℂ),
      (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap ℂ (AlgebraicClosure ℂ)
        ((pin.ρ 2
          (e.thetaWord (KnotBar.ProductBar.Theta.edge t).1 *
            (e.thetaWord (KnotBar.ProductBar.Theta.edge t).2)⁻¹)).val.trace ^ 2 - 2)) →
      ∀ d : Fin 3 → ℤ, d ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ d t) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have htr_ind : AlgebraicIndependent ℚ
      ![tr (pin.ρ 2 (B.selfA 2)), tr (pin.ρ 2 (B.selfB 2)),
        tr (pin.ρ 2 (B.selfA 2) * (pin.ρ 2 (B.selfB 2))⁻¹)] :=
    matchedFree_thetaTraces (F := ℚ) pin.ρ pin.matched pin.Z_def pin.eqs.fricke hgen h2
  have hsq_ind : AlgebraicIndependent ℚ
      (fun t : Fin 3 =>
        (pin.ρ 2
          (e.thetaWord (KnotBar.ProductBar.Theta.edge t).1 *
            (e.thetaWord (KnotBar.ProductBar.Theta.edge t).2)⁻¹)).val.trace ^ 2) := by
    have hsq := independent_thetaSquares htr_ind
    convert hsq using 1
    funext t
    fin_cases t
    · simp [KnotBar.ProductBar.Theta.edge, e.thetaWord_eq, SL2.tr]
    · simp [KnotBar.ProductBar.Theta.edge, e.thetaWord_eq, SL2.tr]
    · simp [KnotBar.ProductBar.Theta.edge, e.thetaWord_eq, SL2.tr]
  have hsq_algCl : AlgebraicIndependent ℚ
      (fun t : Fin 3 => algebraMap ℂ (AlgebraicClosure ℂ)
        ((pin.ρ 2
          (e.thetaWord (KnotBar.ProductBar.Theta.edge t).1 *
            (e.thetaWord (KnotBar.ProductBar.Theta.edge t).2)⁻¹)).val.trace ^ 2)) :=
    hsq_ind.map' (f := IsScalarTower.toAlgHom ℚ ℂ (AlgebraicClosure ℂ))
      (algebraMap ℂ (AlgebraicClosure ℂ)).injective
  intro r hr d hd
  have hr_ind : AlgebraicIndependent ℚ r :=
    independent_thetaRatios hsq_algCl fun t => by
      have hrt := (hr t).2
      rw [map_sub, map_ofNat] at hrt
      linear_combination -hrt
  exact thetaRatioMonomial_transcendental hr_ind d hd

end ProductBarIndependence

end ExoticS4.Characters
