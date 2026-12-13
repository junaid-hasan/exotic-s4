module

public import ExoticS4.Paper.Characters.GenericPrimeReduction
public import ExoticS4.Paper.Characters.ConcretePinIntegralDescent
public import ExoticS4.Paper.Characters.ComplexPinData

/-!
# Good prime reduction for complex satellite pins

Given a complex matched pin `pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` whose four
shared meridian squared traces are transcendental over `ℚ`, we construct:
1. Pairs of zone words `(u i, v i)` with nonzero `squareWordDefect` in all six constituent zones
   from `pin.dense_constituent`.
2. A finitely generated `ℤ`-subalgebra `domain : Subalgebra ℤ ℂ` over which `pin` descends as an
   `IntegralMatchedPin` AND all four shared meridians have unit eigenvalues in `domainˣ`.
3. By `exists_good_prime_ideal`, a prime `p ≥ 41` and a prime ideal `Q : Ideal domain` containing
   `p` such that all six `squareWordDefect`s stay nonzero modulo `Q` and all four shared meridian
   squared traces stay transcendental over `ZMod p`.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite ProjectiveLine
open scoped MatrixGroups

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

section SquareWordDefectDensity

private noncomputable def entryVar {K : Type} [CommRing K] (i j : Fin 2) :
    MvPolynomial (Fin 2 × Fin 2) K :=
  MvPolynomial.X (i, j)

private noncomputable def leftDefectPoly {K : Type} [CommRing K] (B : SL K) :
    MvPolynomial (Fin 2 × Fin 2) K :=
  let a00 := entryVar (K := K) 0 0
  let a01 := entryVar (K := K) 0 1
  let a10 := entryVar (K := K) 1 0
  let a11 := entryVar (K := K) 1 1
  let b00 := MvPolynomial.C (B.val 0 0)
  let b01 := MvPolynomial.C (B.val 0 1)
  let b10 := MvPolynomial.C (B.val 1 0)
  let b11 := MvPolynomial.C (B.val 1 1)
  let c00 := a01 * b10 - b01 * a10
  let c01 := a00 * b01 + a01 * b11 - b00 * a01 - b01 * a11
  let c10 := a10 * b00 + a11 * b10 - b10 * a00 - b11 * a10
  let c11 := a10 * b01 - b10 * a01
  (a00 + a11) ^ 2 * (b00 + b11) ^ 2 * -(c00 * c11 - c01 * c10)

private theorem eval_leftDefectPoly {K : Type} [CommRing K] (A B : SL K) :
    MvPolynomial.eval (fun ij => A.val ij.1 ij.2) (leftDefectPoly B) = squareWordDefect A B := by
  rw [squareWordDefect_eq, SL2.trace_commutator_sub_two]
  simp only [leftDefectPoly, entryVar, map_mul, map_neg, map_sub, map_add, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, SL2.tr, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private noncomputable def rightDefectPoly {K : Type} [CommRing K] (A : SL K) :
    MvPolynomial (Fin 2 × Fin 2) K :=
  let a00 := MvPolynomial.C (A.val 0 0)
  let a01 := MvPolynomial.C (A.val 0 1)
  let a10 := MvPolynomial.C (A.val 1 0)
  let a11 := MvPolynomial.C (A.val 1 1)
  let b00 := entryVar (K := K) 0 0
  let b01 := entryVar (K := K) 0 1
  let b10 := entryVar (K := K) 1 0
  let b11 := entryVar (K := K) 1 1
  let c00 := a01 * b10 - b01 * a10
  let c01 := a00 * b01 + a01 * b11 - b00 * a01 - b01 * a11
  let c10 := a10 * b00 + a11 * b10 - b10 * a00 - b11 * a10
  let c11 := a10 * b01 - b10 * a01
  (a00 + a11) ^ 2 * (b00 + b11) ^ 2 * -(c00 * c11 - c01 * c10)

private theorem eval_rightDefectPoly {K : Type} [CommRing K] (A B : SL K) :
    MvPolynomial.eval (fun ij => B.val ij.1 ij.2) (rightDefectPoly A) = squareWordDefect A B := by
  rw [squareWordDefect_eq, SL2.trace_commutator_sub_two]
  simp only [rightDefectPoly, entryVar, map_mul, map_neg, map_sub, map_add, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, SL2.tr, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def witnessU {K : Type} [CommRing K] : SL K :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def witnessV {K : Type} [CommRing K] : SL K :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

private theorem squareWordDefect_witness {K : Type} [CommRing K] :
    squareWordDefect (witnessU (K := K)) (witnessV (K := K)) = 16 := by
  rw [squareWordDefect_eq, SL2.trace_commutator_sub_two]
  simp only [witnessU, witnessV, SL2.tr, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- A Zariski-dense constituent representation over a characteristic-zero field admits two words
with nonzero `squareWordDefect`. -/
theorem exists_squareWordDefect_ne_zero_of_constituentDense
    {K : Type} [Field K] [CharZero K] {Γ : Type} [Group Γ] {ρ : Γ →* SL K}
    (hdense : ConstituentDense ρ) :
    ∃ u v : Γ, squareWordDefect (ρ u) (ρ v) ≠ 0 := by
  have hw_ne : squareWordDefect (witnessU (K := K)) (witnessV (K := K)) ≠ 0 := by
    rw [squareWordDefect_witness]
    norm_num
  have hu : ∃ u : Γ, squareWordDefect (ρ u) (witnessV (K := K)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hvan := hdense (leftDefectPoly (witnessV (K := K)))
      (fun g => by rw [eval_leftDefectPoly]; exact hall g) (witnessU (K := K))
    rw [eval_leftDefectPoly] at hvan
    exact hw_ne hvan
  obtain ⟨u, hu_ne⟩ := hu
  have hv : ∃ v : Γ, squareWordDefect (ρ u) (ρ v) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hvan := hdense (rightDefectPoly (ρ u))
      (fun g => by rw [eval_rightDefectPoly]; exact hall g) (witnessV (K := K))
    rw [eval_rightDefectPoly] at hvan
    exact hu_ne hvan
  obtain ⟨v, hv_ne⟩ := hv
  exact ⟨u, v, hv_ne⟩

end SquareWordDefectDensity

section SatellitePinGoodPrime

private theorem adjoin_finset_subalgebra_finiteType {K : Type} [Field K]
    (A₀ : Subalgebra ℤ K) [Algebra.FiniteType ℤ A₀] (extra : Set K) (hextra : extra.Finite) :
    ∃ A : Subalgebra ℤ K, A₀ ≤ A ∧ extra ⊆ A ∧ Algebra.FiniteType ℤ A := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℤ) (A := A₀)
  let T : Set K := (Subtype.val '' (S : Set A₀)) ∪ extra
  have hT : T.Finite := (S.finite_toSet.image Subtype.val).union hextra
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ T
  have hle : A₀ ≤ A := by
    intro x hx
    have hmem : (⟨x, hx⟩ : A₀) ∈ Algebra.adjoin ℤ (S : Set A₀) := hS.symm ▸ trivial
    have hmap : A₀.val ⟨x, hx⟩ ∈ Subalgebra.map A₀.val (Algebra.adjoin ℤ (S : Set A₀)) :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    exact Algebra.adjoin_mono Set.subset_union_left hmap
  exact ⟨A, hle, Set.subset_union_right.trans Algebra.subset_adjoin,
    Algebra.FiniteType.adjoin_of_finite hT⟩

/-- Packaged good prime reduction `p ≥ 41` of a complex satellite pin `pin`: a finitely generated
`ℤ`-subalgebra `domain ⊆ ℂ` over which `pin` descends as an `IntegralMatchedPin`, together with a
prime ideal `Q ⊂ domain` containing `p` that preserves nonzero `squareWordDefect`s in all six
constituent zones, unit eigenvalues on all four shared meridians, and transcendence over `ZMod p`
of all four shared meridian squared traces. -/
structure GoodPrimePinReduction {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)) where
  /-- The good residue prime `p ≥ 41`. -/
  p : ℕ
  hp_prime : Fact p.Prime
  hp_ge : 41 ≤ p
  /-- Finitely generated `ℤ`-subalgebra of `ℂ` over which `pin` and meridian eigenvalues descend. -/
  domain : Subalgebra ℤ ℂ
  hft : Algebra.FiniteType ℤ domain
  /-- Integral matched pin over `domain`. -/
  M : IntegralMatchedPin domain (satelliteBarGroups p₁ p₂ hp₁ hp₂)
  /-- `M` descends `pin.ρ`. -/
  hρ : ∀ i, (SLmap domain.val.toRingHom).comp (M.ρ i) = pin.ρ i
  /-- Prime ideal `Q ⊂ domain` of characteristic `p`. -/
  Q : Ideal domain
  hQ_prime : Q.IsPrime
  hpQ : (p : domain) ∈ Q
  /-- Unit eigenvalues of the four reduced shared meridians in `(domain ⧸ Q)ˣ`. -/
  eigenvalue : Fin 4 → (domain ⧸ Q)ˣ
  hEigen : ∀ j,
    ((M.map (Ideal.Quotient.mk Q)).sharedMeridian j).val.charpoly.IsRoot
      (eigenvalue j : domain ⧸ Q)
  /-- All four reduced shared meridian squared traces remain transcendental over `ZMod p`. -/
  hmeridian :
    letI : CharP (domain ⧸ Q) p := charP_quotient_of_prime_mem Q hpQ
    letI : Algebra (ZMod p) (domain ⧸ Q) := ZMod.algebra (domain ⧸ Q) p
    ∀ j, Transcendental (ZMod p)
      (((M.map (Ideal.Quotient.mk Q)).sharedMeridian j).val.trace ^ 2)
  /-- First zone word of each nonzero-`squareWordDefect` test pair in the six zones. -/
  u : ∀ i : Fin 6, pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i
  /-- Second zone word of each nonzero-`squareWordDefect` test pair in the six zones. -/
  v : ∀ i : Fin 6, pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i
  htest : ∀ i,
    Ideal.Quotient.mk Q (squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i))) ≠ 0

private theorem transcendental_fractionRing_of_subalgebra {A : Subalgebra ℤ ℂ} {a : A}
    (ha : Transcendental ℚ (a : ℂ)) :
    Transcendental ℚ (algebraMap A (FractionRing A) a) := by
  let ιC : FractionRing A →+* ℂ := IsFractionRing.lift (g := A.val.toRingHom) Subtype.val_injective
  have hιC_rat : ιC.comp (algebraMap ℚ (FractionRing A)) = algebraMap ℚ ℂ := by
    ext q
    change ιC (q : FractionRing A) = (q : ℂ)
    exact map_ratCast ιC q
  have hval : ιC (algebraMap A (FractionRing A) a) = (a : ℂ) :=
    IsFractionRing.lift_algebraMap (g := A.val.toRingHom) Subtype.val_injective a
  intro ⟨q, hq0, hq⟩
  refine ha ⟨q, hq0, ?_⟩
  rw [Polynomial.aeval_def] at hq ⊢
  have h1 := congrArg ιC hq
  rw [map_zero, Polynomial.hom_eval₂, hιC_rat, hval] at h1
  exact h1

/-- Every complex satellite pin whose four shared meridian squared traces are transcendental over
`ℚ` admits a `GoodPrimePinReduction` at some prime `p ≥ 41`. -/
theorem exists_good_prime_reduction_of_satellitePin
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hc : Transcendental ℚ (pin.c ^ 2))
    (hgl0 : Transcendental ℚ
      (tr (pin.ρ 0 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 0)) ^ 2))
    (hC : Transcendental ℚ (pin.C ^ 2))
    (hgl1 : Transcendental ℚ
      (tr (pin.ρ 1 ((satelliteBarGroups p₁ p₂ hp₁ hp₂).gluingMeridian 1)) ^ 2)) :
    Nonempty (GoodPrimePinReduction pin) := by
  classical
  let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
  -- Step 1: Produce `(u i, v i)` with nonzero `squareWordDefect` in all six zones via density.
  have hzone_dense (i : Fin 6) :
      ConstituentDense ((pin.ρ (pinZoneBar i)).comp (B.incl (pinZoneBar i) (pinZonePiece i))) := by
    refine pin.dense_constituent (pinZoneBar i) (pinZonePiece i) (Or.inl ?_)
    fin_cases i <;> decide
  choose u v huv_ne using fun i : Fin 6 =>
    exists_squareWordDefect_ne_zero_of_constituentDense (hzone_dense i)
  -- Step 2: Descend `pin` to a finitely generated `ℤ`-subalgebra `A₀ ⊆ ℂ` and adjoin the four
  -- shared meridian eigenvalues `λ : Fin 4 → ℂ`.
  obtain ⟨A₀, hA₀ft, M₀, hR₀, -, -, -, -, -, -⟩ := exists_common_domain_of_satellitePin pin
  have : Algebra.FiniteType ℤ A₀ := hA₀ft
  let merC : Fin 4 → SL ℂ :=
    ![pin.ρ 0 (B.selfA 0 * B.selfB 0), pin.ρ 0 (B.gluingMeridian 0),
      pin.ρ 1 (B.selfA 1 * B.selfB 1), pin.ρ 1 (B.gluingMeridian 1)]
  have hroot_exists (j : Fin 4) : ∃ lam : ℂ, (merC j).val.charpoly.IsRoot lam := by
    have hdeg : (merC j).val.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact OfNat.ofNat_ne_zero 2
    exact IsAlgClosed.exists_root _ hdeg
  choose lam hlam using hroot_exists
  obtain ⟨A, hle, hlam_mem, hAft⟩ :=
    adjoin_finset_subalgebra_finiteType A₀ (Set.range lam) (Set.finite_range lam)
  have : Algebra.FiniteType ℤ A := hAft
  let incl : A₀ →+* A := (Subalgebra.inclusion hle).toRingHom
  let M : IntegralMatchedPin A B := M₀.map incl
  have hρ (i : Fin 3) : (SLmap A.val.toRingHom).comp (M.ρ i) = pin.ρ i := by
    rw [← hR₀ i]
    apply MonoidHom.ext; intro g
    apply Subtype.ext; ext a b; rfl
  have hmer_eq (j : Fin 4) : SLmap A.val.toRingHom (M.sharedMeridian j) = merC j := by
    fin_cases j
    · exact DFunLike.congr_fun (hρ 0) (B.selfA 0 * B.selfB 0)
    · exact DFunLike.congr_fun (hρ 0) (B.gluingMeridian 0)
    · exact DFunLike.congr_fun (hρ 1) (B.selfA 1 * B.selfB 1)
    · exact DFunLike.congr_fun (hρ 1) (B.gluingMeridian 1)
  have htr_mer (j : Fin 4) : A.val (M.sharedMeridian j).val.trace = (merC j).val.trace := by
    rw [← hmer_eq j]
    exact AddMonoidHom.map_trace A.val.toRingHom (M.sharedMeridian j).val
  -- Each `lam j` is a unit in `Aˣ` with inverse `tr (M.sharedMeridian j) - lam j`.
  let lamA (j : Fin 4) : A := ⟨lam j, hlam_mem ⟨j, rfl⟩⟩
  have hlamA_root (j : Fin 4) : (M.sharedMeridian j).val.charpoly.IsRoot (lamA j) := by
    have hpoly : ((M.sharedMeridian j).val.charpoly).map A.val.toRingHom =
        (merC j).val.charpoly := by
      rw [← Matrix.charpoly_map, ← hmer_eq j]; rfl
    apply Subtype.val_injective
    have h1 := Polynomial.eval_map_apply (p := (M.sharedMeridian j).val.charpoly)
      A.val.toRingHom (lamA j)
    change A.val.toRingHom ((M.sharedMeridian j).val.charpoly.eval (lamA j)) = 0
    rw [← h1, hpoly]
    exact hlam j
  have hlamA_eq (j : Fin 4) :
      lamA j * ((M.sharedMeridian j).val.trace - lamA j) = 1 := by
    have hr := hlamA_root j
    simp only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, (M.sharedMeridian j).property,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hr
    linear_combination -hr
  let eigA (j : Fin 4) : Aˣ :=
    ⟨lamA j, (M.sharedMeridian j).val.trace - lamA j,
      hlamA_eq j, by rw [mul_comm]; exact hlamA_eq j⟩
  -- Step 3: Check `d := sixZoneDefectProduct M.zoneRep u v ≠ 0` and transcendence of `f j`.
  let d : A := sixZoneDefectProduct M.zoneRep u v
  have hd_ne : d ≠ 0 := by
    refine sixZoneDefectProduct_ne_zero M.zoneRep u v fun i h0 => huv_ne i ?_
    have h1 := congrArg A.val.toRingHom h0
    rw [map_zero, ProjectiveLine.map_squareWordDefect] at h1
    have hzone_eq (g : pinZoneGroup B i) :
        SLmap A.val.toRingHom (M.zoneRep i g) =
          pin.ρ (pinZoneBar i) (B.incl (pinZoneBar i) (pinZonePiece i) g) :=
      DFunLike.congr_fun (hρ (pinZoneBar i)) (B.incl (pinZoneBar i) (pinZonePiece i) g)
    change squareWordDefect
      (pin.ρ (pinZoneBar i) (B.incl (pinZoneBar i) (pinZonePiece i) (u i)))
      (pin.ρ (pinZoneBar i) (B.incl (pinZoneBar i) (pinZonePiece i) (v i))) = 0
    rw [← hzone_eq (u i), ← hzone_eq (v i)]
    exact h1
  let f : Fin 4 → A := fun j => (M.sharedMeridian j).val.trace ^ 2
  have hf_trans (j : Fin 4) : Transcendental ℚ (algebraMap A (FractionRing A) (f j)) := by
    refine transcendental_fractionRing_of_subalgebra ?_
    have hfj : ((f j : A) : ℂ) = (merC j).val.trace ^ 2 := by
      change A.val ((M.sharedMeridian j).val.trace ^ 2) = _
      rw [map_pow, htr_mer j]
    rw [hfj]
    fin_cases j
    · change Transcendental ℚ ((pin.ρ 0 (B.selfA 0 * B.selfB 0)).val.trace ^ 2)
      rw [pin.tr_c]; exact hc
    · exact hgl0
    · change Transcendental ℚ ((pin.ρ 1 (B.selfA 1 * B.selfB 1)).val.trace ^ 2)
      rw [pin.tr_C]; exact hC
    · exact hgl1
  -- Step 4: Apply `exists_good_prime_ideal` with `N = 41`.
  obtain ⟨p, hp_prime, Q, hQ_prime, hp41, hpQ, hdQ, htrans⟩ :=
    exists_good_prime_ideal 41 d hd_ne f hf_trans
  let q := Ideal.Quotient.mk Q
  refine ⟨⟨p, hp_prime, hp41, A, hAft, M, hρ, Q, hQ_prime, hpQ,
    fun j => Units.map q.toMonoidHom (eigA j), fun j => ?_, ?_, u, v, fun i h0 => ?_⟩⟩
  · have hpoly : ((M.map q).sharedMeridian j).val.charpoly =
        ((M.sharedMeridian j).val.charpoly).map q := by
      rw [← Matrix.charpoly_map]
      fin_cases j <;> rfl
    rw [hpoly]
    exact (hlamA_root j).map q
  · intro j
    let : CharP (A ⧸ Q) p := charP_quotient_of_prime_mem Q hpQ
    let : Algebra (ZMod p) (A ⧸ Q) := ZMod.algebra (A ⧸ Q) p
    have htr : ((M.map q).sharedMeridian j).val.trace ^ 2 = q (f j) := by
      have h1 : ((M.map q).sharedMeridian j).val.trace = q (M.sharedMeridian j).val.trace := by
        fin_cases j <;> exact M.map_trace q _ _
      rw [h1, ← map_pow]
    rw [htr]
    exact htrans hpQ j
  · apply hdQ
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    change q (∏ k : Fin 6, squareWordDefect (M.zoneRep k (u k)) (M.zoneRep k (v k))) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end SatellitePinGoodPrime

end ExoticS4.Characters
