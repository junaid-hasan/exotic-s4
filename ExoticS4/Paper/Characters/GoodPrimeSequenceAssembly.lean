import ExoticS4.Paper.Characters.GoodPrime
import ExoticS4.Paper.Characters.GoodReduction
import ExoticS4.Paper.Characters.PeriodicTwistSequence
import ExoticS4.Paper.Characters.PrimePairFamily
import ExoticS4.Paper.Characters.TransferTwistTail
import ExoticS4.Paper.Characters.QuadraticBranch
import ExoticS4.Paper.Characters.GaussVariable
import ExoticS4.Paper.Characters.CyclotomicReduction
import ExoticS4.Paper.Characters.CyclotomicTrace
import ExoticS4.Paper.Characters.CyclotomicDisjoint
import ExoticS4.Paper.Characters.DetectionPrimes
import ExoticS4.Paper.Characters.ConcretePinIntegralDescent

/-!
# Proposition 3.3 Good-Prime Sequence, Mod-`ℓ` Specialization, and Twist-Cutoff Assembly (C7)

This file assembles the arithmetic, good-reduction, orbit-degree, discrete-valuation, and
concrete mod-41 detection components of Proposition 3.3 (paper X, lines 1327–1417):

1. **Good-prime sequence and twist-cutoff packages (`GoodReductionSequencePackage`,
   `GoodPrimeSequencePackage`):** bundle `GoodReduction.exists_good_prime_pairs`,
   `DoubleTwist.exists_periodic_prime_twist_sequence`, `PrimePairFamily`,
   `PrimePairFamily.tendsto_min_twist_valuation`, and
   `PrimePairFamily.eventually_fixes_finite_twist_words`. For any finite set of nonzero integral
   polynomial tests `T` and any finite family of locally nilpotent transfer words, one theorem
   produces the common residue prime `ℓ`, maximal ideal `Q`, interlaced prime-pair sequence
   `(p_i, q_i)` with `v_ℓ((p_i - 1)/2), v_ℓ((q_i - 1)/2) → ∞`, persistence of the degree-36
   Jacobian and all tests modulo `Q`, and an explicit tail cutoff `N` fixing every transfer word.
2. **Orbit-degree divisibility and discrete-valuation extension (X l.1397–1414):** wire
   `DoubleTwist.exists_field_quadratic_branch`,
   `exists_injective_two_gauss_residue_polynomial`, `isRankOneDiscrete_of_finite_two_gauss`, and
   `pow_dvd_natDegree_minpoly` to prove `ℓ ^ e ∣ Module.finrank E₀ E` across one or two lifted
   quadratic double-twist branches together with rank-one discreteness of every valuation extending
   the two-parameter Gauss valuation.
3. **Concrete `DetectionPrimes` (`279047`, `20173`, `ℓ = 41`) certificate:** bundle
   `DetectionPrimes.admissible`, `DetectionPrimes.periodic`, `DetectionPrimes.orbit_factors`,
   `DetectionPrimes.only_common_twist_prime`, an explicit `PrimePairFamily 41 40 42 7 13` starting
   at `(279047, 20173)`, finite transfer-word cutoff, and mod-41 integral specialization via
   `IntegralMatchedPin.exists_projective_prescriptions_mod_prime`.
-/

namespace ExoticS4.Characters

open Matrix SL2 Polynomial IntermediateField Module IsLocalRing
  KnotBar.Satellite ProjectiveLine Marking
open scoped MatrixGroups

local notation "SL" R => SpecialLinearGroup (Fin 2) R
local notation "SLmap" => SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Good-prime sequence, common mod-`ℓ` reduction, and transfer-word cutoff -/

section GoodPrimeSequence

/-- An arithmetic good-reduction package over a finite free `ℤ`-domain `A`: a common residue prime
`ℓ > max 2 b` coprime to the periods `a₁, a₂`, a maximal ideal `Q` lying over `(ℓ)` preserving all
nonzero integral tests in `T`, and a strictly interlaced `PrimePairFamily` whose `ℓ`-adic half-twist
valuations tend to infinity (paper X, Proposition 3.3, lines 1355–1364). -/
structure GoodReductionSequencePackage {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (T : Finset A) (a₁ a₂ r₁ r₂ b : ℕ) where
  /-- Common residue characteristic `ℓ`. -/
  residuePrime : ℕ
  /-- The residue characteristic `ℓ` is prime. -/
  residuePrimePrime : residuePrime.Prime
  /-- The residue prime exceeds `2` and the prescribed lower bound `b`. -/
  residueLower : max 2 b < residuePrime
  /-- The residue prime does not divide the first period `a₁`. -/
  notDvdLeftPeriod : ¬ residuePrime ∣ a₁
  /-- The residue prime does not divide the second period `a₂`. -/
  notDvdRightPeriod : ¬ residuePrime ∣ a₂
  /-- Maximal ideal `Q` of `A` lying over `(ℓ)`. -/
  maxIdeal : Ideal A
  /-- Maximality of `Q`. -/
  isMaximal : maxIdeal.IsMaximal
  /-- `Q` lies over the prime ideal `(ℓ)` of `ℤ`. -/
  liesOver : maxIdeal.LiesOver (Ideal.span {(residuePrime : ℤ)})
  /-- Every nonzero integral test in `T` remains nonzero modulo `Q`. -/
  testsModNeZero : ∀ a ∈ T, Ideal.Quotient.mk maxIdeal a ≠ 0
  /-- The interlaced prime-pair sequence with prescribed periods and growing `ℓ`-powers. -/
  family : PrimePairFamily residuePrime a₁ a₂ r₁ r₂
  /-- Strict ordering within each pair: `p_i < q_i`. -/
  orderedInPair : ∀ i, family.left i < family.right i
  /-- Strict interlacing between consecutive pairs: `q_i < p_{i+1}`. -/
  interlaced : ∀ i, family.right i < family.left (i + 1)
  /-- The minimum of the two `ℓ`-adic half-twist valuations tends to infinity. -/
  tendstoMinValuation :
    Filter.Tendsto
      (fun i ↦ min (multiplicity residuePrime ((family.left i - 1) / 2))
        (multiplicity residuePrime ((family.right i - 1) / 2)))
      Filter.atTop Filter.atTop

namespace GoodReductionSequencePackage

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  {T : Finset A} {a₁ a₂ r₁ r₂ b : ℕ}

/-- The common residue prime `ℓ` is odd. -/
theorem odd_residuePrime (pkg : GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b) :
    Odd pkg.residuePrime :=
  pkg.residuePrimePrime.odd_of_ne_two (by have := pkg.residueLower; omega)

/-- The `ℓ`-adic valuation of the first bar's half-twist `(p_i - 1)/2` tends to infinity. -/
theorem tendsto_left_twist_valuation (pkg : GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b) :
    Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.left i - 1) / 2))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ min_le_left _ _) pkg.tendstoMinValuation

/-- The `ℓ`-adic valuation of the second bar's half-twist `(q_i - 1)/2` tends to infinity. -/
theorem tendsto_right_twist_valuation (pkg : GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b) :
    Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.right i - 1) / 2))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ min_le_right _ _) pkg.tendstoMinValuation

/-- For any finite collection of locally nilpotent transfer words over rings of characteristic
`pkg.residuePrime`, there is a single tail cutoff `N` after which every signed multiple of either
bar's half-twist fixes all words (X l.1415–1417, M l.1664–1678). -/
theorem exists_transfer_cutoff (pkg : GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b)
    {ι : Type*} [Finite ι] {R V : ι → Type*}
    [∀ j, Ring (R j)] [∀ j, CharP (R j) pkg.residuePrime]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (Tword : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((Tword j : R j) - 1) ^ d • word j = 0) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j (z : ℤ),
      (((pkg.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
        (((pkg.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (Tword j ^ z) • word j = word j := by
  let : Fact pkg.residuePrime.Prime := ⟨pkg.residuePrimePrime⟩
  exact pkg.family.eventually_fixes_finite_twist_words pkg.odd_residuePrime Tword word h

end GoodReductionSequencePackage

/-- Construct a `GoodReductionSequencePackage` over any finite free `ℤ`-domain `A` by wiring
`exists_good_prime_pairs` into `PrimePairFamily` and `tendsto_min_twist_valuation`. -/
theorem exists_goodReductionSequencePackage {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0)
    {a₁ a₂ r₁ r₂ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hr₁ : r₁.Coprime a₁) (hr₂ : r₂.Coprime a₂) (b : ℕ) :
    Nonempty (GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b) := by
  obtain ⟨ℓ, hℓ, hbound, hℓa₁, hℓa₂, Q, hQ, hover, hgood, p, q, hℓp0, hseq⟩ :=
    exists_good_prime_pairs T hT ha₁ ha₂ hr₁ hr₂ b
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun i ↦
    (hseq i).1.trans (hseq i).2.1
  have hℓp1 : max ℓ 4 < p 1 := by
    have h2ℓ : 2 < ℓ := (le_max_left 2 b).trans_lt hbound
    have h0 : p 0 < q 0 := (hseq 0).1
    have h1 : q 0 < p 1 := (hseq 0).2.1
    exact max_lt (by omega) (by omega)
  let fam : PrimePairFamily ℓ a₁ a₂ r₁ r₂ :=
    { left i := p (i + 1)
      right i := q (i + 1)
      lower i := by
        have hle : p 1 ≤ p (i + 1) := hp_mono.monotone (Nat.succ_le_succ (Nat.zero_le i))
        have hpq := (hseq (i + 1)).1
        exact lt_min_iff.mpr ⟨hℓp1.trans_le hle, (hℓp1.trans_le hle).trans hpq⟩
      within_pair i := (hseq (i + 1)).1.ne
      between_pairs i := by
        have h1 := (hseq (i + 1)).1
        have h2 := (hseq (i + 1)).2.1
        have h3 := (hseq (i + 2)).1
        exact lt_min_iff.mpr
          ⟨max_lt (h1.trans h2) h2, max_lt ((h1.trans h2).trans h3) (h2.trans h3)⟩
      prime_left i := (hseq (i + 1)).2.2.1
      prime_right i := (hseq (i + 1)).2.2.2.2.2.1
      period_left i := (hseq (i + 1)).2.2.2.1
      period_right i := (hseq (i + 1)).2.2.2.2.2.2.1
      power_left i := (hseq (i + 1)).2.2.2.2.1
      power_right i := (hseq (i + 1)).2.2.2.2.2.2.2 }
  exact ⟨{
    residuePrime := ℓ
    residuePrimePrime := hℓ
    residueLower := hbound
    notDvdLeftPeriod := hℓa₁
    notDvdRightPeriod := hℓa₂
    maxIdeal := Q
    isMaximal := hQ
    liesOver := hover
    testsModNeZero := hgood
    family := fam
    orderedInPair := fun i ↦ (hseq (i + 1)).1
    interlaced := fun i ↦ (hseq (i + 1)).2.1
    tendstoMinValuation := fam.tendsto_min_twist_valuation hℓ hodd
  }⟩

/-- One-shot good-reduction sequence and transfer-word cutoff over a finite free `ℤ`-domain `A`:
produces the residue prime `ℓ`, maximal ideal `Q`, interlaced prime-pair family with growing
`ℓ`-adic valuations, and a uniform tail cutoff `N` fixing a finite family of locally nilpotent
transfer words at `ℓ`. -/
theorem exists_good_reduction_sequence_with_cutoff {A : Type*} [CommRing A] [IsDomain A]
    [CharZero A] [Module.Free ℤ A] [Module.Finite ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0)
    {a₁ a₂ r₁ r₂ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hr₁ : r₁.Coprime a₁) (hr₂ : r₂.Coprime a₂) (b : ℕ)
    {ι : Type*} [Finite ι] {R V : ℕ → ι → Type*}
    [∀ ℓ j, Ring (R ℓ j)] [∀ ℓ j, CharP (R ℓ j) ℓ]
    [∀ ℓ j, AddCommGroup (V ℓ j)] [∀ ℓ j, Module (R ℓ j) (V ℓ j)]
    (Tword : ∀ ℓ j, (R ℓ j)ˣ) (word : ∀ ℓ j, V ℓ j)
    (hword : ∀ ℓ, ℓ.Prime → ∀ j, ∃ d : ℕ, ((Tword ℓ j : R ℓ j) - 1) ^ d • word ℓ j = 0) :
    ∃ (pkg : GoodReductionSequencePackage T a₁ a₂ r₁ r₂ b) (N : ℕ),
      ∀ i ≥ N, ∀ j (z : ℤ),
        (((pkg.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
          (((pkg.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
          (Tword pkg.residuePrime j ^ z) • word pkg.residuePrime j = word pkg.residuePrime j := by
  obtain ⟨pkg⟩ := exists_goodReductionSequencePackage T hT ha₁ ha₂ hr₁ hr₂ b
  obtain ⟨N, hN⟩ := pkg.exists_transfer_cutoff (Tword pkg.residuePrime) (word pkg.residuePrime)
    (hword pkg.residuePrime pkg.residuePrimePrime)
  exact ⟨pkg, N, hN⟩

/-- At one common good place over a finite free `ℤ`-domain `A`, all prescribed nonzero tests in `T`
survive, all selected primitive roots preserve their orders, and active squared traces
`2 + ξ^i + ξ^(-i)` collide modulo `Q` only for exponents equal up to sign. -/
theorem exists_good_place_distinct_active_traces {A ι : Type*} [CommRing A] [IsDomain A]
    [CharZero A] [Module.Free ℤ A] [Module.Finite ℤ A] [Finite ι] (T : Finset A)
    (hT : ∀ a ∈ T, a ≠ 0) (z : ι → A) (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hz : ∀ i, IsPrimitiveRoot (z i) (n i)) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ ∃ (Q : Ideal A) (_ : Q.IsMaximal),
      Q.LiesOver (Ideal.span {(ℓ : ℤ)}) ∧
      (∀ a ∈ T, Ideal.Quotient.mk Q a ≠ 0) ∧
      (∀ m, IsPrimitiveRoot (Ideal.Quotient.mk Q (z m)) (n m)) ∧
      letI := Ideal.Quotient.field Q
      ∀ m (i j : ℕ),
        2 + (Ideal.Quotient.mk Q (z m) ^ i + (Ideal.Quotient.mk Q (z m) ^ i)⁻¹) =
          2 + (Ideal.Quotient.mk Q (z m) ^ j + (Ideal.Quotient.mk Q (z m) ^ j)⁻¹) ↔
          i ≡ j [MOD n m] ∨ n m ∣ i + j := by
  obtain ⟨ℓ, hℓ, hb, Q, hQ, hover, hgood, hprim⟩ :=
    exists_good_place_preserving_orders T hT z n hn hz b
  refine ⟨ℓ, hℓ, hb, Q, hQ, hover, hgood, hprim, ?_⟩
  let := Ideal.Quotient.field Q
  intro m i j
  have hchar : (n m : A ⧸ Q) ≠ 0 := by
    intro h0
    have hpow := (hprim m).pow_eq_one
    have hdvd : ringChar (A ⧸ Q) ∣ n m := (ringChar.spec (A ⧸ Q) (n m)).mp h0
    have hℓ0 : (ℓ : A ⧸ Q) = 0 := by
      have hmem : (algebraMap ℤ A ℓ) ∈ Q := by
        have : (ℓ : ℤ) ∈ Q.under ℤ := hover.over ▸ Ideal.subset_span (Set.mem_singleton _)
        exact this
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hrc : ringChar (A ⧸ Q) = ℓ := by
      have hd : ringChar (A ⧸ Q) ∣ ℓ := (ringChar.spec (A ⧸ Q) ℓ).mp hℓ0
      rcases hℓ.eq_one_or_self_of_dvd _ hd with h1 | hself
      · exfalso
        have h10 : ((1 : ℕ) : A ⧸ Q) = 0 := by rw [← h1]; exact ringChar.Nat.cast_ringChar
        simp at h10
      · exact hself
    rw [hrc] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h0k : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hk
        exact absurd hk (hn m).ne'
      · exact hpos
    have hlt : k < n m := by
      calc k = 1 * k := (one_mul k).symm
        _ < ℓ * k := Nat.mul_lt_mul_of_pos_right hℓ.one_lt h0k
        _ = n m := hk.symm
    have hzk : Ideal.Quotient.mk Q (z m) ^ k = 1 := by
      let : Fact ℓ.Prime := ⟨hℓ⟩
      let : CharP (A ⧸ Q) ℓ := hrc ▸ ringChar.charP (A ⧸ Q)
      have hp : (Ideal.Quotient.mk Q (z m) ^ k - 1) ^ ℓ = 0 := by
        rw [sub_pow_char_of_commute, one_pow, ← pow_mul, mul_comm, ← hk, hpow, sub_self]
        exact Commute.one_right _
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
    exact (hprim m).pow_ne_one_of_pos_of_lt h0k.ne' hlt hzk
  let : NeZero ((n m : ℕ) : A ⧸ Q) := ⟨hchar⟩
  exact active_sq_trace_specialize_eq_iff (Ideal.Quotient.mk Q) (hz m) i j

/-- Full Proposition 3.3 good-prime sequence package in the double-twist peripheral family:
bundles reference prime knots `(p, q)`, auxiliary word periods `(r, s)`, characteristic-zero
peripheral representations with degree-36 Jacobian and nonvanishing integral tests `T`, a common
finite-type `ℤ`-subalgebra `A` with maximal ideal `Q` of finite residue field of prime
characteristic `ℓ > max (max 6 L) (max r s)`, persistence of the peripheral representations,
word periods, integral tests `T`, and geometric degree-36 Jacobian modulo `Q`, an interlaced
`PrimePairFamily ℓ r s p q` whose signed twists retain both representations on both sides of the
specialization, and divergence `v_ℓ((p_i - 1)/2), v_ℓ((q_i - 1)/2) → ∞`
(paper X, Proposition 3.3, lines 1327–1417). -/
structure GoodPrimeSequencePackage (k : Type) [Field k] (sign power : ℕ → ℤ)
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (N B L : ℕ) where
  /-- First reference knot prime parameter `p`. -/
  refLeft : ℕ
  /-- Second reference knot prime parameter `q`. -/
  refRight : ℕ
  /-- Primality of the first reference parameter `p`. -/
  refLeftPrime : refLeft.Prime
  /-- Primality of the second reference parameter `q`. -/
  refRightPrime : refRight.Prime
  /-- Lower bound `N ≤ p`. -/
  refLeftLower : N ≤ refLeft
  /-- Size bound `5 ≤ p`. -/
  refLeftGeFive : 5 ≤ refLeft
  /-- Strict ordering `p < q`. -/
  refLeftLtRight : refLeft < refRight
  /-- Word period `r` of the first auxiliary point. -/
  periodLeft : ℕ
  /-- Word period `s` of the second auxiliary point. -/
  periodRight : ℕ
  /-- Primality of the first word period `r`. -/
  periodLeftPrime : periodLeft.Prime
  /-- Primality of the second word period `s`. -/
  periodRightPrime : periodRight.Prime
  /-- Lower bound `max q B < r`. -/
  periodLeftLower : max refRight B < periodLeft
  /-- Strict ordering `r < s`. -/
  periodLeftLtRight : periodLeft < periodRight
  /-- First characteristic-zero peripheral representation. -/
  leftRep :
    DoubleTwist.PeripheralRepresentation k (sign refLeft * (2 * (refLeft : ℤ))) (power refLeft)
  /-- Second characteristic-zero peripheral representation. -/
  rightRep :
    DoubleTwist.PeripheralRepresentation k (sign refRight * (2 * (refRight : ℤ))) (power refRight)
  /-- Periodicity of the first auxiliary word with period `r`. -/
  leftPeriodic : leftRep.HasPeriodicWord periodLeft
  /-- Periodicity of the second auxiliary word with period `s`. -/
  rightPeriodic : rightRep.HasPeriodicWord periodRight
  /-- Degree-36 Jacobian condition in characteristic zero. -/
  degree36 : DoubleTwist.HasDegree36Jacobian leftRep.point rightRep.point
  /-- All integral polynomial tests in `T` are nonzero in characteristic zero. -/
  testsHold : ∀ P ∈ T, MvPolynomial.aeval ![leftRep.point.1, rightRep.point.1, leftRep.h,
    rightRep.h] P ≠ 0
  /-- Common finitely generated `ℤ`-subalgebra `A ⊆ k`. -/
  ring : Subalgebra ℤ k
  /-- Finite-type witness for `A` over `ℤ`. -/
  finiteType : Algebra.FiniteType ℤ ring
  /-- Maximal ideal `Q` of `A` defining the common good place. -/
  maxIdeal : Ideal ring
  /-- Maximality of `Q`. -/
  isMaximal : maxIdeal.IsMaximal
  /-- Finiteness of the residue field `A ⧸ Q`. -/
  finiteResidue : Finite (ring ⧸ maxIdeal)
  /-- Common residue prime `ℓ = char(A ⧸ Q)`. -/
  residuePrime : ℕ
  /-- Identification of `residuePrime` with `ringChar (A ⧸ Q)`. -/
  residuePrimeEq : residuePrime = ringChar (ring ⧸ maxIdeal)
  /-- Primality of the residue characteristic `ℓ`. -/
  residuePrimePrime : residuePrime.Prime
  /-- Lower bound `max (max 6 L) (max r s) < ℓ`. -/
  residueLower : max (max 6 L) (max periodLeft periodRight) < residuePrime
  /-- First reduced peripheral representation modulo `Q`. -/
  redLeft :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    DoubleTwist.PeripheralRepresentation (ring ⧸ maxIdeal)
      (sign refLeft * (2 * (refLeft : ℤ))) (power refLeft)
  /-- Second reduced peripheral representation modulo `Q`. -/
  redRight :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    DoubleTwist.PeripheralRepresentation (ring ⧸ maxIdeal)
      (sign refRight * (2 * (refRight : ℤ))) (power refRight)
  /-- Integral reduction witness for the first peripheral representation modulo `Q`. -/
  leftReduction :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    DoubleTwist.IsPeripheralReduction ring (Ideal.Quotient.mk maxIdeal) leftRep redLeft
  /-- Integral reduction witness for the second peripheral representation modulo `Q`. -/
  rightReduction :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    DoubleTwist.IsPeripheralReduction ring (Ideal.Quotient.mk maxIdeal) rightRep redRight
  /-- Periodicity of the first reduced peripheral representation with period `r`. -/
  redLeftPeriodic :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    redLeft.HasPeriodicWord periodLeft
  /-- Periodicity of the second reduced peripheral representation with period `s`. -/
  redRightPeriodic :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    redRight.HasPeriodicWord periodRight
  /-- Persistence of all integral polynomial tests in `T` modulo `Q`. -/
  redTestsHold :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    ∀ P ∈ T, MvPolynomial.aeval ![redLeft.point.1, redRight.point.1, redLeft.h, redRight.h] P ≠ 0
  /-- Geometric persistence of the degree-36 Jacobian over every extension of `A ⧸ Q`. -/
  redDegree36 :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    ∀ (M : Type) [Field M] [Algebra (ring ⧸ maxIdeal) M],
      DoubleTwist.HasDegree36Jacobian
        (redLeft.map (algebraMap (ring ⧸ maxIdeal) M)).point
        (redRight.map (algebraMap (ring ⧸ maxIdeal) M)).point
  /-- Interlaced prime-pair family `(p_i, q_i)` at the common residue prime `ℓ`. -/
  family : PrimePairFamily residuePrime periodLeft periodRight refLeft refRight
  /-- Every pair `(p_i, q_i)` preserves both peripheral representations and their common
  specialization modulo `Q`. -/
  retwist :
    letI : maxIdeal.IsMaximal := isMaximal
    letI := Ideal.Quotient.field maxIdeal
    ∀ i,
      DoubleTwist.IsCommonRetwist ring (Ideal.Quotient.mk maxIdeal) leftRep redLeft periodLeft
        (sign refLeft * (2 * (family.left i : ℤ))) ∧
      DoubleTwist.IsCommonRetwist ring (Ideal.Quotient.mk maxIdeal) rightRep redRight periodRight
        (sign refRight * (2 * (family.right i : ℤ)))
  /-- The minimum of the two `ℓ`-adic half-twist valuations tends to infinity. -/
  tendstoMinValuation :
    Filter.Tendsto
      (fun i ↦ min (multiplicity residuePrime ((family.left i - 1) / 2))
        (multiplicity residuePrime ((family.right i - 1) / 2)))
      Filter.atTop Filter.atTop

namespace GoodPrimeSequencePackage

variable {k : Type} [Field k] {sign power : ℕ → ℤ}
  {T : Finset (MvPolynomial (Fin 4) ℤ)} {N B L : ℕ}

/-- The common residue prime `ℓ` is odd (in fact `ℓ > 6`). -/
theorem odd_residuePrime (pkg : GoodPrimeSequencePackage k sign power T N B L) :
    Odd pkg.residuePrime :=
  pkg.residuePrimePrime.odd_of_ne_two (by have := pkg.residueLower; omega)

/-- The residue field `pkg.ring ⧸ pkg.maxIdeal` has characteristic `pkg.residuePrime`. -/
theorem charP_residue (pkg : GoodPrimeSequencePackage k sign power T N B L) :
    CharP (pkg.ring ⧸ pkg.maxIdeal) pkg.residuePrime := by
  rw [pkg.residuePrimeEq]
  exact ringChar.charP (pkg.ring ⧸ pkg.maxIdeal)

/-- The `ℓ`-adic valuation `v_ℓ((p_i - 1)/2)` on bar `03` tends to infinity. -/
theorem tendsto_left_twist_valuation (pkg : GoodPrimeSequencePackage k sign power T N B L) :
    Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.left i - 1) / 2))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ min_le_left _ _) pkg.tendstoMinValuation

/-- The `ℓ`-adic valuation `v_ℓ((q_i - 1)/2)` on bar `12` tends to infinity. -/
theorem tendsto_right_twist_valuation (pkg : GoodPrimeSequencePackage k sign power T N B L) :
    Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.right i - 1) / 2))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ min_le_right _ _) pkg.tendstoMinValuation

/-- Explicit tail cutoff fixing any finite family of locally nilpotent transfer words over rings of
characteristic `pkg.residuePrime` (X l.1415–1417, M l.1664–1678). -/
theorem exists_transfer_cutoff (pkg : GoodPrimeSequencePackage k sign power T N B L)
    {ι : Type*} [Finite ι] {R V : ι → Type*}
    [∀ j, Ring (R j)] [∀ j, CharP (R j) pkg.residuePrime]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (Tword : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((Tword j : R j) - 1) ^ d • word j = 0) :
    ∃ cutoff : ℕ, ∀ i ≥ cutoff, ∀ j (z : ℤ),
      (((pkg.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
        (((pkg.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (Tword j ^ z) • word j = word j := by
  let : Fact pkg.residuePrime.Prime := ⟨pkg.residuePrimePrime⟩
  exact pkg.family.eventually_fixes_finite_twist_words pkg.odd_residuePrime Tword word h

/-- Tail-family formulation of `exists_transfer_cutoff`: discarding the first `cutoff` pairs yields
a `PrimePairFamily` every index of which fixes all transfer words in the finite family. -/
theorem exists_tail_fixing_transfer_words (pkg : GoodPrimeSequencePackage k sign power T N B L)
    {ι : Type*} [Finite ι] {R V : ι → Type*}
    [∀ j, Ring (R j)] [∀ j, CharP (R j) pkg.residuePrime]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (Tword : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((Tword j : R j) - 1) ^ d • word j = 0) :
    ∃ cutoff : ℕ, ∀ i j (z : ℤ),
      ((((pkg.family.tail cutoff).left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
        ((((pkg.family.tail cutoff).right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (Tword j ^ z) • word j = word j := by
  obtain ⟨cutoff, hcut⟩ := pkg.exists_transfer_cutoff Tword word h
  exact ⟨cutoff, fun i j z hz ↦ hcut (cutoff + i) (Nat.le_add_right cutoff i) j z hz⟩

/-- Specialization of `exists_transfer_cutoff` to locally nilpotent transfer words acting over the
common residue field `pkg.ring ⧸ pkg.maxIdeal` itself. -/
theorem exists_residue_transfer_cutoff (pkg : GoodPrimeSequencePackage k sign power T N B L)
    {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module (pkg.ring ⧸ pkg.maxIdeal) (V j)]
    (Tword : ∀ _j : ι, (pkg.ring ⧸ pkg.maxIdeal)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((Tword j : pkg.ring ⧸ pkg.maxIdeal) - 1) ^ d • word j = 0) :
    ∃ cutoff : ℕ, ∀ i ≥ cutoff, ∀ j (z : ℤ),
      (((pkg.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
        (((pkg.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (Tword j ^ z) • word j = word j := by
  let : CharP (pkg.ring ⧸ pkg.maxIdeal) pkg.residuePrime := pkg.charP_residue
  exact pkg.exists_transfer_cutoff Tword word h

end GoodPrimeSequencePackage

/-- Existence of `GoodPrimeSequencePackage` from `DoubleTwist.exists_periodic_prime_twist_sequence`
given `Field k`, `CharZero k`, `IsAlgClosed k`, signs `±1`, nonzero powers, and nonzero test
polynomials `T` (paper X, Proposition 3.3, lines 1327–1417). -/
theorem exists_goodPrimeSequencePackage (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (N B L : ℕ) (sign power : ℕ → ℤ) (hsign : ∀ p, sign p = 1 ∨ sign p = -1)
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (hT : ∀ P ∈ T, P ≠ 0) :
    Nonempty (GoodPrimeSequencePackage k sign power T N B L) := by
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, r, s, hr, hs, hqr, hrs, x, x', hx, hx', hdeg, htests, hseq⟩ :=
    DoubleTwist.exists_periodic_prime_twist_sequence k N B L sign power hsign hpower T hT
  obtain ⟨A, hA, Q, hQ, hfin, hbound, y, y', hy, hy', hyr, hys, hTred, hjred, S, hretwist, htend⟩ :=
    hseq
  let := Ideal.Quotient.field Q
  have hℓ : (ringChar (A ⧸ Q)).Prime :=
    CharP.char_prime_of_ne_zero (A ⧸ Q) (by omega : ringChar (A ⧸ Q) ≠ 0)
  exact ⟨{
    refLeft := p
    refRight := q
    refLeftPrime := hp
    refRightPrime := hq
    refLeftLower := hN
    refLeftGeFive := hp5
    refLeftLtRight := hpq
    periodLeft := r
    periodRight := s
    periodLeftPrime := hr
    periodRightPrime := hs
    periodLeftLower := hqr
    periodLeftLtRight := hrs
    leftRep := x
    rightRep := x'
    leftPeriodic := hx
    rightPeriodic := hx'
    degree36 := hdeg
    testsHold := htests
    ring := A
    finiteType := hA
    maxIdeal := Q
    isMaximal := hQ
    finiteResidue := hfin
    residuePrime := ringChar (A ⧸ Q)
    residuePrimeEq := rfl
    residuePrimePrime := hℓ
    residueLower := hbound
    redLeft := y
    redRight := y'
    leftReduction := hy
    rightReduction := hy'
    redLeftPeriodic := hyr
    redRightPeriodic := hys
    redTestsHold := hTred
    redDegree36 := hjred
    family := S
    retwist := hretwist
    tendstoMinValuation := htend
  }⟩

/-- **Unified Proposition 3.3 good-prime sequence and transfer-word cutoff theorem:**
for any finite set of nonzero integral polynomial tests `T` and any finite prime-indexed family of
locally nilpotent transfer words, produces a single `GoodPrimeSequencePackage` (common residue
prime `ℓ`, maximal ideal `Q`, interlaced prime-pair sequence `(p_i, q_i)` with
`v_ℓ((p_i - 1)/2), v_ℓ((q_i - 1)/2) → ∞`, persistence of the degree-36 Jacobian and all tests in
`T` modulo `Q`) together with an explicit tail cutoff `cutoff` fixing all transfer words for every
index `i ≥ cutoff` (paper X, Proposition 3.3, lines 1327–1417; M l.1664–1678). -/
theorem exists_good_prime_sequence_with_transfer_cutoff (k : Type) [Field k] [CharZero k]
    [IsAlgClosed k] (N B L : ℕ) (sign power : ℕ → ℤ) (hsign : ∀ p, sign p = 1 ∨ sign p = -1)
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (T : Finset (MvPolynomial (Fin 4) ℤ)) (hT : ∀ P ∈ T, P ≠ 0)
    {ι : Type*} [Finite ι] {R V : ℕ → ι → Type*}
    [∀ ℓ j, Ring (R ℓ j)] [∀ ℓ j, CharP (R ℓ j) ℓ]
    [∀ ℓ j, AddCommGroup (V ℓ j)] [∀ ℓ j, Module (R ℓ j) (V ℓ j)]
    (Tword : ∀ ℓ j, (R ℓ j)ˣ) (word : ∀ ℓ j, V ℓ j)
    (hword : ∀ ℓ, ℓ.Prime → ∀ j, ∃ d : ℕ, ((Tword ℓ j : R ℓ j) - 1) ^ d • word ℓ j = 0) :
    ∃ (pkg : GoodPrimeSequencePackage k sign power T N B L) (cutoff : ℕ),
      (Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.left i - 1) / 2))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun i ↦ multiplicity pkg.residuePrime ((pkg.family.right i - 1) / 2))
        Filter.atTop Filter.atTop) ∧
      ∀ i ≥ cutoff, ∀ j (z : ℤ),
        (((pkg.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
          (((pkg.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
          (Tword pkg.residuePrime j ^ z) • word pkg.residuePrime j = word pkg.residuePrime j := by
  obtain ⟨pkg⟩ := exists_goodPrimeSequencePackage k N B L sign power hsign hpower T hT
  obtain ⟨cutoff, hcut⟩ := pkg.exists_transfer_cutoff (Tword pkg.residuePrime)
    (word pkg.residuePrime) (hword pkg.residuePrime pkg.residuePrimePrime)
  exact ⟨pkg, cutoff, ⟨pkg.tendsto_left_twist_valuation, pkg.tendsto_right_twist_valuation⟩, hcut⟩

end GoodPrimeSequence

/-! ### 2. Orbit-degree divisibility and discrete-valuation extension (X l.1397–1414) -/

section OrbitDegreeAndDiscreteValuation

/-- **Field-degree divisibility from `pow_dvd_natDegree_minpoly`:** in a tower `F₀ → F → E` of
finite field extensions with `ℓ ∤ [F : F₀]`, if `α : E` is integral over `F₀` and
`ℓ ^ e ∣ deg(minpoly F₀ α)`, then `ℓ ^ e` divides `deg(minpoly F α)`, `[E : F]`, and `[E : F₀]`
(paper X, lines 1407–1414). -/
theorem pow_dvd_finrank_of_pow_dvd_natDegree_minpoly
    {F₀ F E : Type*} [Field F₀] [Field F] [Field E]
    [Algebra F₀ F] [Algebra F₀ E] [Algebra F E] [IsScalarTower F₀ F E]
    [FiniteDimensional F₀ F] [FiniteDimensional F E]
    {α : E} (hα : IsIntegral F₀ α) {ℓ e : ℕ} (hℓ : ℓ.Prime)
    (hF : ¬ ℓ ∣ Module.finrank F₀ F) (hdiv : ℓ ^ e ∣ (minpoly F₀ α).natDegree) :
    ℓ ^ e ∣ (minpoly F α).natDegree ∧
      ℓ ^ e ∣ Module.finrank F E ∧
      ℓ ^ e ∣ Module.finrank F₀ E := by
  have hdeg : ℓ ^ e ∣ (minpoly F α).natDegree :=
    pow_dvd_natDegree_minpoly hα hℓ hF hdiv
  have hαF : IsIntegral F α := hα.tower_top
  have hfin : (minpoly F α).natDegree ∣ Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank hαF]
    exact ⟨Module.finrank F⟮α⟯ E, (Module.finrank_mul_finrank F F⟮α⟯ E).symm⟩
  have hFE : ℓ ^ e ∣ Module.finrank F E := hdeg.trans hfin
  have hF₀E : ℓ ^ e ∣ Module.finrank F₀ E := by
    rw [← Module.finrank_mul_finrank F₀ F E]
    exact hFE.mul_left _
  exact ⟨hdeg, hFE, hF₀E⟩

/-- Adjoining the lifted coordinates of two quadratic double-twist branches (3.4) over `F` inside
`K` produces an intermediate field `E` of degree dividing `16` over `F`
(paper X, lines 1403–1411). -/
theorem exists_field_two_quadratic_branches {F K : Type*} [Field F] [Field K] [Algebra F K]
    (s₁ l₁ s₂ l₂ : F) (y₁ t₁ c₁ y₂ t₂ c₂ : K)
    (hy₁ : y₁ ^ 2 - (1 + 2 * algebraMap F K l₁) * y₁ + algebraMap F K l₁ = 0)
    (ht₁ : y₁ * t₁ = 1) (ht₁₂ : t₁ ≠ 2)
    (hc₁ : (t₁ + 2 - c₁ ^ 2) * (t₁ ^ 2 * (t₁ - 2)) = algebraMap F K s₁ - 2)
    (hy₂ : y₂ ^ 2 - (1 + 2 * algebraMap F K l₂) * y₂ + algebraMap F K l₂ = 0)
    (ht₂ : y₂ * t₂ = 1) (ht₂₂ : t₂ ≠ 2)
    (hc₂ : (t₂ + 2 - c₂ ^ 2) * (t₂ ^ 2 * (t₂ - 2)) = algebraMap F K s₂ - 2) :
    ∃ E : IntermediateField F K,
      y₁ ∈ E ∧ t₁ ∈ E ∧ c₁ ∈ E ∧ y₂ ∈ E ∧ t₂ ∈ E ∧ c₂ ∈ E ∧
      Module.finrank F E ∣ 16 := by
  obtain ⟨E₁, hy₁m, ht₁m, hc₁m, hd₁⟩ :=
    DoubleTwist.exists_field_quadratic_branch s₁ l₁ y₁ t₁ c₁ hy₁ ht₁ ht₁₂ hc₁
  have hfin₁ : FiniteDimensional F E₁ :=
    FiniteDimensional.of_finrank_pos (Nat.pos_of_dvd_of_pos hd₁ (by decide))
  obtain ⟨E₂, hy₂m, ht₂m, hc₂m, hd₂⟩ :=
    DoubleTwist.exists_field_quadratic_branch (F := E₁) (K := K)
      (algebraMap F E₁ s₂) (algebraMap F E₁ l₂) y₂ t₂ c₂ hy₂ ht₂ ht₂₂ hc₂
  refine ⟨E₂.restrictScalars F,
    E₂.algebraMap_mem ⟨y₁, hy₁m⟩, E₂.algebraMap_mem ⟨t₁, ht₁m⟩, E₂.algebraMap_mem ⟨c₁, hc₁m⟩,
    hy₂m, ht₂m, hc₂m, ?_⟩
  change Module.finrank F E₂ ∣ 4 * 4
  rw [← Module.finrank_mul_finrank F E₁ E₂]
  exact Nat.mul_dvd_mul hd₁ hd₂

private theorem not_dvd_of_dvd_pow_two {ℓ d k : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (hd : d ∣ 2 ^ k) : ¬ ℓ ∣ d := by
  intro h
  have h2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow (h.trans hd)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)

/-- Over an odd prime `ℓ`, adjoining a single lifted quadratic double-twist branch (degree dividing
`4`) preserves `ℓ ^ e`-divisibility of minimal polynomial degrees and forces `ℓ ^ e ∣ [E : E₀]` for
every finite extension `E / E₀` containing the algebraic element `α`. -/
theorem pow_dvd_finrank_over_quadratic_branch {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (s l : F) (y t c : Ω)
    (hy : y ^ 2 - (1 + 2 * algebraMap F Ω l) * y + algebraMap F Ω l = 0)
    (ht : y * t = 1) (ht₂ : t ≠ 2)
    (hc : (t + 2 - c ^ 2) * (t ^ 2 * (t - 2)) = algebraMap F Ω s - 2) :
    ∃ E₀ : IntermediateField F Ω, y ∈ E₀ ∧ t ∈ E₀ ∧ c ∈ E₀ ∧
      Module.finrank F E₀ ∣ 4 ∧ FiniteDimensional F E₀ ∧
      ∀ {ℓ e : ℕ} (_hℓ : ℓ.Prime) (_hodd : ℓ ≠ 2)
        {E : Type*} [Field E] [Algebra E₀ E] [Algebra E Ω] [IsScalarTower E₀ E Ω]
        [FiniteDimensional E₀ E] {a : E},
        IsIntegral F (algebraMap E Ω a) →
        ℓ ^ e ∣ (minpoly F (algebraMap E Ω a)).natDegree →
        ℓ ^ e ∣ (minpoly E₀ (algebraMap E Ω a)).natDegree ∧
          ℓ ^ e ∣ Module.finrank E₀ E := by
  obtain ⟨E₀, hym, htm, hcm, hd⟩ :=
    DoubleTwist.exists_field_quadratic_branch s l y t c hy ht ht₂ hc
  have hfin₀ : FiniteDimensional F E₀ :=
    FiniteDimensional.of_finrank_pos (Nat.pos_of_dvd_of_pos hd (by decide))
  refine ⟨E₀, hym, htm, hcm, hd, hfin₀, ?_⟩
  intro ℓ e hℓ hodd E _ _ _ _ _ a ha hdiv
  have hndvd : ¬ ℓ ∣ Module.finrank F E₀ :=
    not_dvd_of_dvd_pow_two hℓ hodd (by simpa using hd : Module.finrank F E₀ ∣ 2 ^ 2)
  have hdeg : ℓ ^ e ∣ (minpoly E₀ (algebraMap E Ω a)).natDegree :=
    pow_dvd_natDegree_minpoly ha hℓ hndvd hdiv
  have hmin : minpoly E₀ (algebraMap E Ω a) = minpoly E₀ a :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom E₀ E Ω) (algebraMap E Ω).injective a
  have haE₀ : IsIntegral E₀ a := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom E₀ E Ω) (algebraMap E Ω).injective]
    exact ha.tower_top
  refine ⟨hdeg, ?_⟩
  rw [hmin, ← IntermediateField.adjoin.finrank haE₀] at hdeg
  exact hdeg.trans ⟨Module.finrank E₀⟮a⟯ E, (Module.finrank_mul_finrank E₀ E₀⟮a⟯ E).symm⟩

/-- Every nonzero bivariate polynomial over `ResidueField v.valuationSubring` has nonzero residue
at the two independent Gauss parameters in `RatFunc (RatFunc K)` (paper X, lines 1397–1406). -/
theorem two_gauss_residue_bivariate_ne_zero {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (q : v.valuationSubring[X][X])
    (hq : q.map (mapRingHom (residue v.valuationSubring)) ≠ 0) :
    residue (gaussRatFunc (gaussRatFunc v)).valuationSubring
      (gaussIntegralEval (gaussRatFunc v) (q.map (gaussIntegralEval v))) ≠ 0 := by
  obtain ⟨i, hi, hcomp⟩ := exists_injective_two_gauss_residue_polynomial v
  rw [← hcomp q]
  exact (map_ne_zero_iff i hi).mpr hq

/-- **Proposition 3.3 orbit-degree divisibility and discrete-valuation extension (X l.1397–1414):**
over a field `K` carrying a surjective discrete valuation `v` onto a nontrivial cyclic value group,
form the two-parameter Gauss field `K₂ = RatFunc (RatFunc K)` with
`v₂ = gaussRatFunc (gaussRatFunc v)`, pass to any finite extension `F / K₂` inside `Ω` with
`ℓ ∤ [F : K₂]` (for an odd prime `ℓ`), and
adjoin two lifted quadratic double-twist branches `(y₁, t₁, c₁)` and `(y₂, t₂, c₂)` of (3.4). Then:
1. The bivariate residue-polynomial ring `(ResidueField v.valuationSubring)[X][X]` embeds
   injectively into `ResidueField v₂.valuationSubring` compatibly with `gaussIntegralEval`.
2. There is an intermediate field `E₀ : IntermediateField F Ω` containing all six branch
   coordinates with `Module.finrank F E₀ ∣ 16`, `FiniteDimensional K₂ E₀`, and `¬ ℓ ∣ [E₀ : K₂]`.
3. For every `K₂`-integral element `α` inside any finite extension `E / E₀` with
   `ℓ ^ e ∣ (minpoly K₂ α).natDegree`, we have
   `ℓ ^ e ∣ (minpoly E₀ α).natDegree`, `ℓ ^ e ∣ Module.finrank E₀ E`,
   `ℓ ^ e ∣ Module.finrank F E`, and `ℓ ^ e ∣ Module.finrank K₂ E`.
4. For every finite extension `E / E₀` (in particular `E₀` itself or `E₀⟮α⟯`) and every valuation
   `w : Valuation E Δ` extending `v₂`, `w` is rank-one discrete (`w.IsRankOneDiscrete`) with
   positive ramification index over `K₂`. -/
theorem proposition33_orbit_degree_and_discrete_valuation
    {K Γ₀ F Ω : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [IsCyclic Γ₀ˣ] [Nontrivial Γ₀ˣ] (v : Valuation K Γ₀) (hv : Function.Surjective v)
    [Field F] [Field Ω]
    [Algebra (RatFunc (RatFunc K)) F] [Algebra (RatFunc (RatFunc K)) Ω] [Algebra F Ω]
    [IsScalarTower (RatFunc (RatFunc K)) F Ω] [FiniteDimensional (RatFunc (RatFunc K)) F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (hF : ¬ ℓ ∣ Module.finrank (RatFunc (RatFunc K)) F)
    (s₁ l₁ s₂ l₂ : F) (y₁ t₁ c₁ y₂ t₂ c₂ : Ω)
    (hy₁ : y₁ ^ 2 - (1 + 2 * algebraMap F Ω l₁) * y₁ + algebraMap F Ω l₁ = 0)
    (ht₁ : y₁ * t₁ = 1) (ht₁₂ : t₁ ≠ 2)
    (hc₁ : (t₁ + 2 - c₁ ^ 2) * (t₁ ^ 2 * (t₁ - 2)) = algebraMap F Ω s₁ - 2)
    (hy₂ : y₂ ^ 2 - (1 + 2 * algebraMap F Ω l₂) * y₂ + algebraMap F Ω l₂ = 0)
    (ht₂ : y₂ * t₂ = 1) (ht₂₂ : t₂ ≠ 2)
    (hc₂ : (t₂ + 2 - c₂ ^ 2) * (t₂ ^ 2 * (t₂ - 2)) = algebraMap F Ω s₂ - 2) :
    (∃ i : (ResidueField v.valuationSubring)[X][X] →+*
        ResidueField (gaussRatFunc (gaussRatFunc v)).valuationSubring,
      Function.Injective i ∧ ∀ q : v.valuationSubring[X][X],
        i (q.map (mapRingHom (residue v.valuationSubring))) =
          residue _ (gaussIntegralEval (gaussRatFunc v) (q.map (gaussIntegralEval v)))) ∧
    ∃ E₀ : IntermediateField F Ω,
      y₁ ∈ E₀ ∧ t₁ ∈ E₀ ∧ c₁ ∈ E₀ ∧ y₂ ∈ E₀ ∧ t₂ ∈ E₀ ∧ c₂ ∈ E₀ ∧
      Module.finrank F E₀ ∣ 16 ∧ FiniteDimensional (RatFunc (RatFunc K)) E₀ ∧
      ¬ ℓ ∣ Module.finrank (RatFunc (RatFunc K)) E₀ ∧
      (∀ {E : Type*} [Field E] [Algebra (RatFunc (RatFunc K)) E] [Algebra F E] [Algebra E₀ E]
          [Algebra E Ω] [IsScalarTower (RatFunc (RatFunc K)) F E]
          [IsScalarTower F E₀ E] [IsScalarTower (RatFunc (RatFunc K)) E₀ E]
          [IsScalarTower E₀ E Ω] [IsScalarTower (RatFunc (RatFunc K)) E Ω]
          [FiniteDimensional E₀ E] {e : ℕ} {a : E},
          IsIntegral (RatFunc (RatFunc K)) (algebraMap E Ω a) →
          ℓ ^ e ∣ (minpoly (RatFunc (RatFunc K)) (algebraMap E Ω a)).natDegree →
          ℓ ^ e ∣ (minpoly E₀ (algebraMap E Ω a)).natDegree ∧
            ℓ ^ e ∣ Module.finrank E₀ E ∧
            ℓ ^ e ∣ Module.finrank F E ∧
            ℓ ^ e ∣ Module.finrank (RatFunc (RatFunc K)) E) ∧
      (∀ {E Δ : Type*} [Field E] [LinearOrderedCommGroupWithZero Δ]
          [Algebra (RatFunc (RatFunc K)) E] [Algebra E₀ E]
          [IsScalarTower (RatFunc (RatFunc K)) E₀ E] [FiniteDimensional E₀ E]
          (w : Valuation E Δ) [(gaussRatFunc (gaussRatFunc v)).HasExtension w],
          w.IsRankOneDiscrete ∧ 0 < w.ramificationIdx (RatFunc (RatFunc K))) := by
  refine ⟨exists_injective_two_gauss_residue_polynomial v, ?_⟩
  obtain ⟨E₀, hy₁m, ht₁m, hc₁m, hy₂m, ht₂m, hc₂m, hd16⟩ :=
    exists_field_two_quadratic_branches s₁ l₁ s₂ l₂ y₁ t₁ c₁ y₂ t₂ c₂
      hy₁ ht₁ ht₁₂ hc₁ hy₂ ht₂ ht₂₂ hc₂
  have hfinFE₀ : FiniteDimensional F E₀ :=
    FiniteDimensional.of_finrank_pos (Nat.pos_of_dvd_of_pos hd16 (by decide))
  have hfinK₂E₀ : FiniteDimensional (RatFunc (RatFunc K)) E₀ :=
    Module.Finite.trans F E₀
  have hndvdFE₀ : ¬ ℓ ∣ Module.finrank F E₀ :=
    not_dvd_of_dvd_pow_two hℓ hodd (by simpa using hd16 : Module.finrank F E₀ ∣ 2 ^ 4)
  have hndvdK₂E₀ : ¬ ℓ ∣ Module.finrank (RatFunc (RatFunc K)) E₀ := by
    rw [← Module.finrank_mul_finrank (RatFunc (RatFunc K)) F E₀]
    exact fun h ↦ (hℓ.dvd_mul.mp h).elim hF hndvdFE₀
  refine ⟨E₀, hy₁m, ht₁m, hc₁m, hy₂m, ht₂m, hc₂m, hd16, hfinK₂E₀, hndvdK₂E₀, ?_, ?_⟩
  · intro E _ _ _ _ _ _ _ _ _ _ _ e a ha hdiv
    have hminK₂ : minpoly (RatFunc (RatFunc K)) (algebraMap E Ω a) =
        minpoly (RatFunc (RatFunc K)) a :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom (RatFunc (RatFunc K)) E Ω)
        (algebraMap E Ω).injective a
    have hminE₀ : minpoly E₀ (algebraMap E Ω a) = minpoly E₀ a :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom E₀ E Ω) (algebraMap E Ω).injective a
    have haE : IsIntegral (RatFunc (RatFunc K)) a := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (RatFunc (RatFunc K)) E Ω)
        (algebraMap E Ω).injective]
      exact ha
    rw [hminK₂] at hdiv
    obtain ⟨hdeg, hE₀E, hK₂E⟩ :=
      pow_dvd_finrank_of_pow_dvd_natDegree_minpoly haE hℓ hndvdK₂E₀ hdiv
    have hFE : ℓ ^ e ∣ Module.finrank F E := by
      rw [← Module.finrank_mul_finrank F E₀ E]
      exact hE₀E.mul_left _
    exact ⟨hminE₀.symm ▸ hdeg, hE₀E, hFE, hK₂E⟩
  · intro E Δ _ _ _ _ _ _ w _
    have hfinK₂E : FiniteDimensional (RatFunc (RatFunc K)) E :=
      Module.Finite.trans E₀ E
    have hdisc : w.IsRankOneDiscrete := isRankOneDiscrete_of_finite_two_gauss v hv w
    have hsurj : Function.Surjective (gaussRatFunc (gaussRatFunc v)) := by
      rw [← Set.range_eq_univ, range_gaussRatFunc, range_gaussRatFunc, Set.range_eq_univ]
      exact hv
    have hv₂disc : (gaussRatFunc (gaussRatFunc v)).IsRankOneDiscrete :=
      Valuation.IsRankOneDiscrete.of_surjective hsurj
    exact ⟨hdisc, Valuation.HasExtension.ramificationIdx_pos (gaussRatFunc (gaussRatFunc v)) w⟩

/-- **Cyclotomic orbit-degree divisibility over the two-parameter Gauss tower:**
if `K` is a number field with `ℓ ∤ [K : ℚ]` (for an odd prime `ℓ`), `p > 2` is a prime with
`ℓ ^ e ∣ p - 1`, and `ζ` is a primitive `p`-th root of unity in an extension `Ω` of
`RatFunc (RatFunc K)`, then `ℓ ^ e` divides `deg(minpoly (RatFunc (RatFunc K)) (ζ + ζ⁻¹))`. -/
theorem pow_dvd_natDegree_cyclotomicTrace_two_gauss {K Ω : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra (RatFunc K) Ω] [Algebra (RatFunc (RatFunc K)) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsScalarTower (RatFunc K) (RatFunc (RatFunc K)) Ω]
    {p ℓ e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (hK : ¬ ℓ ∣ Module.finrank ℚ K) (hdiv : ℓ ^ e ∣ p - 1)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) :
    ℓ ^ e ∣ (minpoly (RatFunc (RatFunc K)) (ζ + ζ⁻¹)).natDegree := by
  have hintℚ : IsIntegral ℚ (ζ + ζ⁻¹) :=
    (hζ.isIntegral hp.pos).tower_top.add (hζ.inv.isIntegral hp.pos).tower_top
  have hintK : IsIntegral K (ζ + ζ⁻¹) := hintℚ.tower_top
  have hintK₁ : IsIntegral (RatFunc K) (ζ + ζ⁻¹) := hintK.tower_top
  rw [natDegree_minpoly_ratFunc (K := RatFunc K) hintK₁,
    natDegree_minpoly_ratFunc (K := K) hintK]
  exact pow_dvd_natDegree_cyclotomicTrace hp hp2 hℓ hodd hK hdiv hζ

end OrbitDegreeAndDiscreteValuation

/-! ### 3. Concrete `DetectionPrimes` (`279047`, `20173`, `ℓ = 41`) certificate -/

section ConcreteDetectionPrimes

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- Complete arithmetic and prime-pair-family certificate for X's concrete torus-detection example
`(bar03, bar12, ℓ) = (279047, 20173, 41)` (paper X, lines 442–446, 926–963, 1330–1417): bundles
primality, oddness, size, distinctness, residue periodicities `279047 ≡ 7 (mod 40)` and
`20173 ≡ 13 (mod 42)`, exact orbit factorizations `(279047 - 1)/2 = 41^2 * 83` and
`(20173 - 1)/2 = 41^2 * 6`, uniqueness of the common twist prime `ℓ = 41`, and a full
`PrimePairFamily 41 40 42 7 13` starting at `(279047, 20173)` whose `41`-adic half-twist valuations
tend to infinity. -/
structure DetectionPrimesCertificate where
  /-- Primality of `bar03 = 279047`. -/
  primeBar03 : DetectionPrimes.bar03.Prime
  /-- Primality of `bar12 = 20173`. -/
  primeBar12 : DetectionPrimes.bar12.Prime
  /-- Oddness of `bar03 = 279047`. -/
  oddBar03 : Odd DetectionPrimes.bar03
  /-- Oddness of `bar12 = 20173`. -/
  oddBar12 : Odd DetectionPrimes.bar12
  /-- Size lower bound `5 ≤ bar03`. -/
  geFiveBar03 : 5 ≤ DetectionPrimes.bar03
  /-- Size lower bound `5 ≤ bar12`. -/
  geFiveBar12 : 5 ≤ DetectionPrimes.bar12
  /-- Distinctness `bar03 ≠ bar12`. -/
  distinct : DetectionPrimes.bar03 ≠ DetectionPrimes.bar12
  /-- Primality of the common residue prime `41`. -/
  primeFortyOne : Nat.Prime 41
  /-- Oddness of `41`. -/
  oddFortyOne : Odd 41
  /-- Periodicity `bar03 ≡ 7 [MOD 40]`. -/
  periodicBar03 : DetectionPrimes.bar03 ≡ 7 [MOD 40]
  /-- Periodicity `bar12 ≡ 13 [MOD 42]`. -/
  periodicBar12 : DetectionPrimes.bar12 ≡ 13 [MOD 42]
  /-- Orbit-factor identity `(bar03 - 1) / 2 = 41 ^ 2 * 83`. -/
  orbitFactorBar03 : (DetectionPrimes.bar03 - 1) / 2 = 41 ^ 2 * 83
  /-- Orbit-factor identity `(bar12 - 1) / 2 = 41 ^ 2 * 6`. -/
  orbitFactorBar12 : (DetectionPrimes.bar12 - 1) / 2 = 41 ^ 2 * 6
  /-- Coprimality `¬ 41 ∣ 83` showing exact `41`-adic valuation `2` on bar `03`. -/
  notDvd83 : ¬ 41 ∣ 83
  /-- Coprimality `¬ 41 ∣ 6` showing exact `41`-adic valuation `2` on bar `12`. -/
  notDvd6 : ¬ 41 ∣ 6
  /-- Uniqueness of the common twist prime `ℓ = 41`. -/
  onlyCommonTwistPrime :
    ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ∣ (DetectionPrimes.bar03 - 1) / 2 →
      ℓ ∣ (DetectionPrimes.bar12 - 1) / 2 → ℓ = 41
  /-- Prime-pair sequence at `ℓ = 41` with periods `(40, 42)` and residues `(7, 13)` extending
  `(279047, 20173)`. -/
  family : PrimePairFamily 41 40 42 7 13
  /-- Index `0` on bar `03` is `279047`. -/
  familyZeroLeft : family.left 0 = DetectionPrimes.bar03
  /-- Index `0` on bar `12` is `20173`. -/
  familyZeroRight : family.right 0 = DetectionPrimes.bar12
  /-- Divergence of the minimum `41`-adic half-twist valuation along the family. -/
  tendstoMinValuation :
    Filter.Tendsto
      (fun i ↦ min (multiplicity 41 ((family.left i - 1) / 2))
        (multiplicity 41 ((family.right i - 1) / 2)))
      Filter.atTop Filter.atTop

/-- Concrete certificate for `DetectionPrimes` (`279047`, `20173`, `ℓ = 41`). -/
noncomputable def detectionPrimesCertificate : DetectionPrimesCertificate :=
  have hadm := DetectionPrimes.admissible
  have hper := DetectionPrimes.periodic
  have horb := DetectionPrimes.orbit_factors
  have h41 : Nat.Prime 41 := by decide
  have hodd41 : Odd 41 := by decide
  let fam : PrimePairFamily 41 40 42 7 13 :=
    PrimePairFamily.ofFirstPair (by decide) hadm.2.2.2.2 hadm.1 hadm.2.1 hper.1 hper.2
      (by decide) (by decide) fun i N ↦ by
        obtain ⟨a, hNa, ha, hap, hla⟩ :=
          exists_prime_congruent (pstar := 7) (by decide : 40 ≠ 0) h41 (by decide) (by decide) i N
        obtain ⟨b, hab, hb, hbq, hlb⟩ :=
          exists_prime_congruent (pstar := 13) (by decide : 42 ≠ 0) h41 (by decide) (by decide) i a
        exact ⟨a, b, hNa, hab, ha, hb, hap, hbq, hla, hlb⟩
  { primeBar03 := hadm.1
    primeBar12 := hadm.2.1
    oddBar03 := by decide
    oddBar12 := by decide
    geFiveBar03 := hadm.2.2.1
    geFiveBar12 := hadm.2.2.2.1
    distinct := hadm.2.2.2.2
    primeFortyOne := h41
    oddFortyOne := hodd41
    periodicBar03 := hper.1
    periodicBar12 := hper.2
    orbitFactorBar03 := horb.1
    orbitFactorBar12 := horb.2.1
    notDvd83 := horb.2.2.1
    notDvd6 := horb.2.2.2
    onlyCommonTwistPrime := fun hℓ h₁ h₂ ↦ DetectionPrimes.only_common_twist_prime hℓ h₁ h₂
    family := fam
    familyZeroLeft := rfl
    familyZeroRight := rfl
    tendstoMinValuation := fam.tendsto_min_twist_valuation h41 hodd41 }

/-- The concrete satellite bar groups for `DetectionPrimes` (`279047`, `20173`). -/
def detectionSatelliteBarGroups : BarGroups :=
  satelliteBarGroups DetectionPrimes.bar03 DetectionPrimes.bar12 (by decide) (by decide)

namespace DetectionPrimesCertificate

/-- Explicit tail cutoff fixing any finite collection of locally nilpotent mod-41 transfer words
along the `DetectionPrimes` prime-pair family starting at `(279047, 20173)`. -/
theorem exists_transfer_cutoff (cert : DetectionPrimesCertificate)
    {ι : Type*} [Finite ι] {R V : ι → Type*}
    [∀ j, Ring (R j)] [∀ j, CharP (R j) 41]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (Tword : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (h : ∀ j, ∃ d : ℕ, ((Tword j : R j) - 1) ^ d • word j = 0) :
    ∃ cutoff : ℕ, ∀ i ≥ cutoff, ∀ j (z : ℤ),
      (((cert.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
        (((cert.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
        (Tword j ^ z) • word j = word j := by
  let : Fact (Nat.Prime 41) := ⟨cert.primeFortyOne⟩
  exact cert.family.eventually_fixes_finite_twist_words cert.oddFortyOne Tword word h

/-- Mod-41 integral specialization of an `IntegralMatchedPin` on `detectionSatelliteBarGroups`
modulo a prime ideal `P` equipped with a `ZMod 41`-algebra structure, wired directly into
`IntegralMatchedPin.exists_projective_prescriptions_mod_prime`
(paper X, lines 1397–1405, 1523–1603). -/
theorem exists_projective_prescriptions_mod41
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    (M : IntegralMatchedPin A detectionSatelliteBarGroups)
    (P : Ideal A) [P.IsPrime] [Algebra (ZMod 41) (A ⧸ P)]
    (trace : Fin 6 → A)
    (htrace : ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mk P (trace i)))
    (hmeridian : ∀ j, Transcendental (ZMod 41)
      (((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → (A ⧸ P)ˣ)
    (hEigen : ∀ j,
      ((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.charpoly.IsRoot
        (eigenvalue j : A ⧸ P))
    (u v : ∀ i, pinZoneGroup detectionSatelliteBarGroups i)
    (htest : ∀ i,
      Ideal.Quotient.mk P (squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i))) ≠ 0)
    (openFactor : A) (hopen : Ideal.Quotient.mk P openFactor ≠ 0) :
    ∃ (B₀ : Type) (_ : Field B₀) (_ : Finite B₀) (_ : CharP B₀ 41),
      ∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A ⧸ P →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (Ideal.Quotient.mk P (trace i))} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap ((x j).toRingHom.comp (Ideal.Quotient.mk P)) (M.zoneRep i w))) ∧
          (∀ j, x j (Ideal.Quotient.mk P openFactor) ≠ 0) :=
  M.exists_projective_prescriptions_mod_prime P trace htrace hmeridian eigenvalue hEigen
    u v htest openFactor hopen

/-- Any prime ideal `P` containing `41` equips the quotient `A ⧸ P` with a canonical
`ZMod 41`-algebra structure via `charP_quotient_of_mem_prime`. -/
@[instance_reducible]
noncomputable def zmod41AlgebraOfMemPrime {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (h41 : (41 : A) ∈ P) : Algebra (ZMod 41) (A ⧸ P) :=
  letI := charP_quotient_of_mem_prime P h41
  ZMod.algebra (A ⧸ P) 41

/-- Combined concrete `DetectionPrimes` (`279047`, `20173`, `ℓ = 41`) mod-41 specialization and
transfer-word cutoff certificate: given a prime ideal `P` equipped with a `ZMod 41`-algebra
structure on `A ⧸ P` (such as `zmod41AlgebraOfMemPrime P h41` when `(41 : A) ∈ P`), an integral
matched pin `M` on `detectionSatelliteBarGroups`, and a finite collection of locally nilpotent
mod-41 transfer words, delivers simultaneously:
1. the full `DetectionPrimesCertificate` (admissibility, periodicity, orbit factors, uniqueness of
   `ℓ = 41`, and the `PrimePairFamily 41 40 42 7 13` starting at `(279047, 20173)`),
2. simultaneous odd-degree mod-41 projective prescriptions for all six constituent zones and four
   shared meridians preserving `openFactor` (via `exists_projective_prescriptions_mod_prime`), and
3. an explicit tail cutoff `cutoff` fixing all transfer words in the finite family for all
   `i ≥ cutoff`. -/
theorem exists_mod41_certificate_with_cutoff
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    (M : IntegralMatchedPin A detectionSatelliteBarGroups)
    (P : Ideal A) [P.IsPrime] [Algebra (ZMod 41) (A ⧸ P)]
    (trace : Fin 6 → A)
    (htrace : ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mk P (trace i)))
    (hmeridian : ∀ j, Transcendental (ZMod 41)
      (((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.trace ^ 2))
    (eigenvalue : Fin 4 → (A ⧸ P)ˣ)
    (hEigen : ∀ j,
      ((M.map (Ideal.Quotient.mk P)).sharedMeridian j).val.charpoly.IsRoot
        (eigenvalue j : A ⧸ P))
    (u v : ∀ i, pinZoneGroup detectionSatelliteBarGroups i)
    (htest : ∀ i,
      Ideal.Quotient.mk P (squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i))) ≠ 0)
    (openFactor : A) (hopen : Ideal.Quotient.mk P openFactor ≠ 0)
    {ι : Type*} [Finite ι] {R V : ι → Type*}
    [∀ j, Ring (R j)] [∀ j, CharP (R j) 41]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (R j) (V j)]
    (Tword : ∀ j, (R j)ˣ) (word : ∀ j, V j)
    (hword : ∀ j, ∃ d : ℕ, ((Tword j : R j) - 1) ^ d • word j = 0) :
    ∃ (cert : DetectionPrimesCertificate) (cutoff : ℕ)
      (B₀ : Type) (_ : Field B₀) (_ : Finite B₀) (_ : CharP B₀ 41),
      (∀ (m minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin m) := FiniteField.Extension B₀ 41 (2 * (d + j.val) + 1)
        ∃ x : ∀ j, A ⧸ P →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {x j (Ideal.Quotient.mk P (trace i))} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (x j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          (∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
            (SLmap ((x j).toRingHom.comp (Ideal.Quotient.mk P)) (M.zoneRep i w))) ∧
          (∀ j, x j (Ideal.Quotient.mk P openFactor) ≠ 0)) ∧
      (∀ i ≥ cutoff, ∀ j (z : ℤ),
        (((cert.family.left i - 1) / 2 : ℕ) : ℤ) ∣ z ∨
          (((cert.family.right i - 1) / 2 : ℕ) : ℤ) ∣ z →
          (Tword j ^ z) • word j = word j) := by
  obtain ⟨cutoff, hcut⟩ := detectionPrimesCertificate.exists_transfer_cutoff Tword word hword
  obtain ⟨B₀, hBf, hBfin, hBchar, hpresc⟩ :=
    exists_projective_prescriptions_mod41 M P trace htrace hmeridian eigenvalue hEigen
      u v htest openFactor hopen
  exact ⟨detectionPrimesCertificate, cutoff, B₀, hBf, hBfin, hBchar, hpresc, hcut⟩

end DetectionPrimesCertificate

end ConcreteDetectionPrimes

end ExoticS4.Characters
