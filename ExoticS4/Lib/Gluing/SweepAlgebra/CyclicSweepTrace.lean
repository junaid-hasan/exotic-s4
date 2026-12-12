module

public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionFiltration
public import ExoticS4.Lib.Gluing.SweepAlgebra.Pole
public import ExoticS4.Lib.Gluing.SweepAlgebra.VertexRealization

/-!
# Cyclic sweep coefficient recovery, commutation, and rank-two trace algebra

Algebraic core of Paper F Section 4.4 (F l.2500–2619):
1. Pole-clearing coefficient recovery in the original ring via finite-order polynomial
   reduction modulo `u^M`, uniqueness, base-change functoriality, and total-residue
   extraction (F l.2500–2559).
2. Commutativity of separated sweep operators after clearing the diagonal collision pole
   `(u - v)^d`, construction of the commutative coefficient subalgebra inside an
   endomorphism algebra, Cauchy product convolution, and paired sweeps (F l.2560–2580).
3. Construction of `RankTwoTrace` from cyclic sweep assignments satisfying the Kauffman
   or general-determinant skein relation (in both the normalized `T(1) = 2` and
   unnormalized `2 • T` conventions), compatibility with `VertexRealization`, collar
   conjugation transport, and lift-invariant vacuum evaluation (F l.2581–2619).
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

/-! ## Section 1: Pole-clearing coefficient recovery (F l.2500–2559) -/

/-- A formal Laurent series with a specified finite pole bound over an arbitrary ring `A`
(possibly noncommutative, such as an endomorphism ring `End_R(M)`), representing
`u⁻ᵐ F(u)` by its pole-cleared numerator `F(u) ∈ A⟦X⟧` (F l.2500–2522). -/
structure RegularizedSeries (A : Type*) [Ring A] (m : ℕ) where
  /-- The pole-cleared power-series numerator `uᵐ T(u)` (F l.2505–2522). -/
  numerator : PowerSeries A

namespace RegularizedSeries

variable {A B : Type*} [Ring A] [Ring B] {m n : ℕ}

/-- The recovered Laurent coefficient of `uʲ` in the original ring `A` (F l.2524–2543). -/
def coeff (F : RegularizedSeries A m) (j : ℤ) : A :=
  if 0 ≤ j + m then PowerSeries.coeff (j + m).toNat F.numerator else 0

/-- The leading coefficient at the specified pole bound `u⁻ᵐ`. -/
def leading (F : RegularizedSeries A m) : A :=
  PowerSeries.constantCoeff F.numerator

/-- Interpretation of a regularized series as a Laurent series `u⁻ᵐ F(u)` in `A⸨X⸩`. -/
def toLaurent (F : RegularizedSeries A m) : LaurentSeries A :=
  HahnSeries.single (-(m : ℤ)) 1 * (F.numerator : LaurentSeries A)

/-- The recovered coefficients agree with the Laurent series coefficients (F l.2524–2543). -/
theorem toLaurent_coeff (F : RegularizedSeries A m) (j : ℤ) :
    F.toLaurent.coeff j = F.coeff j := by
  simp only [toLaurent, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    PowerSeries.coeff_coe, coeff]
  cases j + (m : ℤ) <;> simp

/-- Coefficients strictly below the pole bound vanish (F l.2485–2486). -/
theorem coeff_below (F : RegularizedSeries A m) (j : ℤ) (h : j < -(m : ℤ)) :
    F.coeff j = 0 := by
  simp [coeff, show ¬ 0 ≤ j + (m : ℤ) by omega]

/-- The coefficient at the pole bound equals the constant term of the numerator. -/
theorem coeff_neg_bound (F : RegularizedSeries A m) : F.coeff (-(m : ℤ)) = F.leading := by
  simp [coeff, leading, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Increasing the clearing exponent from `m` to `m + d` multiplies the regularized
numerator by `X^d` (F l.2515–2522). -/
def clearShift (F : RegularizedSeries A m) (d : ℕ) : RegularizedSeries A (m + d) :=
  ⟨PowerSeries.X ^ d * F.numerator⟩

/-- Raising the clearing exponent preserves every recovered Laurent coefficient
(F l.2524–2533). -/
theorem clearShift_coeff (F : RegularizedSeries A m) (d : ℕ) (j : ℤ) :
    (F.clearShift d).coeff j = F.coeff j := by
  simp only [clearShift, coeff, Nat.cast_add]
  by_cases h : 0 ≤ j + (m : ℤ)
  · have h' : 0 ≤ j + ((m : ℤ) + (d : ℤ)) := by omega
    have hidx : (j + ((m : ℤ) + (d : ℤ))).toNat = (j + (m : ℤ)).toNat + d := by omega
    rw [ite_eq_left h', ite_eq_left h, hidx, PowerSeries.coeff_X_pow_mul]
  · by_cases h' : 0 ≤ j + ((m : ℤ) + (d : ℤ))
    · rw [ite_eq_left h', ite_eq_right h, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ d ≤ (j + ((m : ℤ) + (d : ℤ))).toNat by omega]
    · rw [ite_eq_right h', ite_eq_right h]

/-- Raising the clearing exponent leaves the underlying Laurent series unchanged. -/
theorem clearShift_toLaurent (F : RegularizedSeries A m) (d : ℕ) :
    (F.clearShift d).toLaurent = F.toLaurent := by
  apply HahnSeries.coeff_injective
  ext j
  rw [toLaurent_coeff, toLaurent_coeff, clearShift_coeff]

/-- Finite-order polynomial reduction of the pole-cleared series `u^N T(u)` modulo
`u^(k + 1)`, for any clearing exponent `N ≥ m` (F l.2524–2543). -/
def clearedTrunc (F : RegularizedSeries A m) (N : ℕ) (_hN : m ≤ N) (k : ℕ) : Polynomial A :=
  PowerSeries.trunc (k + 1) (PowerSeries.X ^ (N - m) * F.numerator)

/-- Clearing poles by `u^N` and reducing modulo `u^(k + 1)` recovers every Laurent
coefficient `c_j` with `0 ≤ j + N ≤ k` in the original ring `A` (F l.2524–2559). -/
theorem coeff_clearedTrunc (F : RegularizedSeries A m) {N : ℕ} (hN : m ≤ N) {k : ℕ} {j : ℤ}
    (hlo : 0 ≤ j + N) (hhi : (j + N).toNat ≤ k) :
    (F.clearedTrunc N hN k).coeff (j + N).toNat = F.coeff j := by
  have hlt : (j + (N : ℤ)).toNat < k + 1 := Nat.lt_succ_of_le hhi
  rw [clearedTrunc, PowerSeries.coeff_trunc, ite_eq_left hlt]
  have hshift := F.clearShift_coeff (N - m) j
  have hm : m + (N - m) = N := Nat.add_sub_of_le hN
  rw [← hshift]
  simp only [clearShift, coeff, Nat.cast_add, show (m : ℤ) + ((N - m : ℕ) : ℤ) = (N : ℤ) by
    exact_mod_cast hm, ite_eq_left hlo]

/-- Taking `k = (j + N).toNat` recovers `c_j` from the minimal finite-order truncation
modulo `u^((j + N).toNat + 1)` (F l.2524–2559). -/
theorem coeff_clearedTrunc_exact (F : RegularizedSeries A m) {N : ℕ} (hN : m ≤ N) {j : ℤ}
    (hlo : 0 ≤ j + N) :
    (F.clearedTrunc N hN (j + N).toNat).coeff (j + N).toNat = F.coeff j :=
  F.coeff_clearedTrunc hN hlo le_rfl

/-- If two cleared numerators agree modulo `X^M`, all recovered Laurent coefficients of
degree strictly below `M - N` agree identically in `A` (F l.2530–2559). -/
theorem coeff_eq_of_cleared_sub_eq_X_pow_mul (F : RegularizedSeries A m)
    (G : RegularizedSeries A n) {N M : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    {H : PowerSeries A}
    (hmod : PowerSeries.X ^ (N - m) * F.numerator - PowerSeries.X ^ (N - n) * G.numerator =
      PowerSeries.X ^ M * H)
    {j : ℤ} (hj : j + N < M) : F.coeff j = G.coeff j := by
  by_cases hlo : 0 ≤ j + N
  · have hcoeff : PowerSeries.coeff (j + (N : ℤ)).toNat
        (PowerSeries.X ^ (N - m) * F.numerator - PowerSeries.X ^ (N - n) * G.numerator) = 0 := by
      rw [hmod, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ M ≤ (j + (N : ℤ)).toNat by omega]
    rw [map_sub, sub_eq_zero] at hcoeff
    have hF := F.coeff_clearedTrunc_exact hm hlo
    have hG := G.coeff_clearedTrunc_exact hn hlo
    rw [clearedTrunc, PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self _)] at hF hG
    rw [← hF, ← hG, hcoeff]
  · rw [F.coeff_below j (by omega), G.coeff_below j (by omega)]

/-- Uniqueness of finite-order recovery: if two regularized series agree modulo `u^M` for
every `M` after clearing to a common bound `N`, all recovered coefficients agree
identically in `A` (F l.2524–2559). -/
theorem coeff_eq_of_forall_cleared_mod_X_pow (F : RegularizedSeries A m)
    (G : RegularizedSeries A n) {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (hmod : ∀ M : ℕ, ∃ H : PowerSeries A,
      PowerSeries.X ^ (N - m) * F.numerator - PowerSeries.X ^ (N - n) * G.numerator =
        PowerSeries.X ^ M * H)
    (j : ℤ) : F.coeff j = G.coeff j := by
  obtain ⟨H, hH⟩ := hmod ((j + N).toNat + 1)
  exact coeff_eq_of_cleared_sub_eq_X_pow_mul F G hm hn hH (by omega)

/-- Uniqueness from finite-order polynomial truncations: agreeing at every truncation
order `k` determines every Laurent coefficient uniquely (F l.2524–2559). -/
theorem coeff_eq_of_forall_clearedTrunc_eq (F : RegularizedSeries A m)
    (G : RegularizedSeries A n) {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (htrunc : ∀ k : ℕ, F.clearedTrunc N hm k = G.clearedTrunc N hn k) (j : ℤ) :
    F.coeff j = G.coeff j := by
  by_cases hlo : 0 ≤ j + N
  · rw [← F.coeff_clearedTrunc_exact hm hlo, ← G.coeff_clearedTrunc_exact hn hlo,
      htrunc (j + N).toNat]
  · rw [F.coeff_below j (by omega), G.coeff_below j (by omega)]

/-- Uniqueness of the Laurent series from agreement at every finite truncation order. -/
theorem toLaurent_eq_of_forall_clearedTrunc_eq (F : RegularizedSeries A m)
    (G : RegularizedSeries A n) {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (htrunc : ∀ k : ℕ, F.clearedTrunc N hm k = G.clearedTrunc N hn k) :
    F.toLaurent = G.toLaurent := by
  apply HahnSeries.coeff_injective
  ext j
  rw [toLaurent_coeff, toLaurent_coeff]
  exact coeff_eq_of_forall_clearedTrunc_eq F G hm hn htrunc j

/-- Agreement after clearing poles implies agreement of all recovered Laurent
coefficients (F l.2524–2559). -/
theorem coeff_eq_of_cleared_eq (F : RegularizedSeries A m) (G : RegularizedSeries A n)
    {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (heq : PowerSeries.X ^ (N - m) * F.numerator = PowerSeries.X ^ (N - n) * G.numerator)
    (j : ℤ) : F.coeff j = G.coeff j :=
  coeff_eq_of_forall_cleared_mod_X_pow F G hm hn
    (fun _ => ⟨0, by rw [heq, sub_self, mul_zero]⟩) j

/-- Functoriality of regularized series under a ring homomorphism `f : A →+* B`. -/
def map (f : A →+* B) (F : RegularizedSeries A m) : RegularizedSeries B m :=
  ⟨PowerSeries.map f F.numerator⟩

/-- Recovered Laurent coefficients commute with any ring homomorphism (F l.2524–2543). -/
theorem coeff_map (f : A →+* B) (F : RegularizedSeries A m) (j : ℤ) :
    (F.map f).coeff j = f (F.coeff j) := by
  by_cases h : 0 ≤ j + (m : ℤ) <;> simp [coeff, map, h]

/-- Leading coefficients commute with any ring homomorphism. -/
theorem leading_map (f : A →+* B) (F : RegularizedSeries A m) :
    (F.map f).leading = f F.leading := by
  simp only [leading, map, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

/-- Raising the pole bound commutes with any ring homomorphism. -/
theorem clearShift_map (f : A →+* B) (F : RegularizedSeries A m) (d : ℕ) :
    (F.clearShift d).map f = (F.map f).clearShift d := by
  simp only [clearShift, map, map_mul, map_pow, PowerSeries.map_X]

/-- Finite-order polynomial truncation commutes with any ring homomorphism (base change). -/
theorem clearedTrunc_map (f : A →+* B) (F : RegularizedSeries A m) {N : ℕ} (hN : m ≤ N)
    (k : ℕ) :
    (F.map f).clearedTrunc N hN k = Polynomial.map f (F.clearedTrunc N hN k) := by
  ext r
  simp only [clearedTrunc, map, Polynomial.coeff_map, PowerSeries.coeff_trunc]
  split_ifs with h
  · rw [← PowerSeries.map_X (f := f), ← map_pow, ← map_mul, PowerSeries.coeff_map]
  · rw [map_zero]

/-- Multiplication of regularized series adds pole bounds (F l.2560–2580). -/
def mul (F : RegularizedSeries A m) (G : RegularizedSeries A n) :
    RegularizedSeries A (m + n) :=
  ⟨F.numerator * G.numerator⟩

/-- The leading coefficient of a product is the product of leading coefficients. -/
theorem leading_mul (F : RegularizedSeries A m) (G : RegularizedSeries A n) :
    (F.mul G).leading = F.leading * G.leading :=
  map_mul PowerSeries.constantCoeff F.numerator G.numerator

/-- Multiplication of regularized series represents multiplication of Laurent series. -/
theorem toLaurent_mul (F : RegularizedSeries A m) (G : RegularizedSeries A n) :
    (F.mul G).toLaurent = F.toLaurent * G.toLaurent := by
  apply HahnSeries.coeff_injective
  ext j
  simp only [toLaurent, mul, PowerSeries.coe_mul, Nat.cast_add, neg_add_rev]
  have hF :
      (F.numerator : LaurentSeries A) * HahnSeries.single (-(n : ℤ)) (1 : A) =
        HahnSeries.single (-(n : ℤ)) (1 : A) * (F.numerator : LaurentSeries A) := by
    apply HahnSeries.coeff_injective
    ext r
    simp [HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single]
  have hsingle :
      HahnSeries.single (-(m : ℤ)) (1 : A) * (F.numerator : LaurentSeries A) *
          (HahnSeries.single (-(n : ℤ)) (1 : A) * (G.numerator : LaurentSeries A)) =
        HahnSeries.single (-(n : ℤ) + -(m : ℤ)) (1 : A) *
          ((F.numerator : LaurentSeries A) * (G.numerator : LaurentSeries A)) := by
    calc
      HahnSeries.single (-(m : ℤ)) (1 : A) * (F.numerator : LaurentSeries A) *
            (HahnSeries.single (-(n : ℤ)) (1 : A) * (G.numerator : LaurentSeries A))
        = HahnSeries.single (-(m : ℤ)) (1 : A) *
            ((F.numerator : LaurentSeries A) * HahnSeries.single (-(n : ℤ)) (1 : A)) *
            (G.numerator : LaurentSeries A) := by
              simp only [mul_assoc]
      _ = HahnSeries.single (-(m : ℤ)) (1 : A) *
            (HahnSeries.single (-(n : ℤ)) (1 : A) * (F.numerator : LaurentSeries A)) *
            (G.numerator : LaurentSeries A) := by
              rw [hF]
      _ = (HahnSeries.single (-(m : ℤ)) (1 : A) * HahnSeries.single (-(n : ℤ)) (1 : A)) *
            ((F.numerator : LaurentSeries A) * (G.numerator : LaurentSeries A)) := by
              simp only [mul_assoc]
      _ = HahnSeries.single (-(n : ℤ) + -(m : ℤ)) (1 : A) *
            ((F.numerator : LaurentSeries A) * (G.numerator : LaurentSeries A)) := by
              rw [HahnSeries.single_mul_single, one_mul, add_comm]
  rw [hsingle]

/-- Cauchy product / convolution formula for the recovered Laurent coefficients of a
product `F * G` (F l.2560–2580). Holds for every integer index `k : ℤ`. -/
theorem coeff_mul (F : RegularizedSeries A m) (G : RegularizedSeries A n) (k : ℤ) :
    (F.mul G).coeff k =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) (k + n), F.coeff i * G.coeff (k - i) := by
  by_cases hk : 0 ≤ k + (m + n : ℕ)
  · simp only [mul, coeff, Nat.cast_add, ite_eq_left (by exact_mod_cast hk : 0 ≤ k + ((m : ℤ) + n)),
      PowerSeries.coeff_mul]
    set N : ℕ := (k + ((m : ℤ) + (n : ℤ))).toNat with hN_def
    have hN : (N : ℤ) = k + (m : ℤ) + (n : ℤ) := by omega
    refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => (p.fst : ℤ) - m) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [Finset.mem_Icc]
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
      have hf : p₁.fst = p₂.fst := by omega
      exact Prod.ext hf (by omega)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨((i + m).toNat, (k - i + n).toNat), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · omega
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : 0 ≤ ((p.fst : ℤ) - m) + m := by omega
      have h2 : 0 ≤ (k - ((p.fst : ℤ) - m)) + n := by omega
      have h1n : (((p.fst : ℤ) - m) + m).toNat = p.fst := by omega
      have h2n : ((k - ((p.fst : ℤ) - m)) + n).toNat = p.snd := by omega
      simp only [ite_eq_left h1, ite_eq_left h2, h1n, h2n]
  · have hemp : Finset.Icc (-(m : ℤ)) (k + n) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hemp, Finset.sum_empty, coeff, ite_eq_right hk]

/-- For regular series (`m = n = 0`), the order-zero coefficient is multiplicative. -/
theorem coeff_mul_zero (F G : RegularizedSeries A 0) :
    (F.mul G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  simpa using F.coeff_mul G 0

end RegularizedSeries

section PoleSeriesBridge

variable {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}

/-- Interpret a `PoleSeries R m` (from `Pole.lean`) as a `RegularizedSeries R m`. -/
def PoleSeries.toRegularized (F : PoleSeries R m) : RegularizedSeries R m :=
  ⟨F.numerator⟩

/-- Interpret a `RegularizedSeries R m` over a commutative ring as a `PoleSeries R m`. -/
def RegularizedSeries.toPoleSeries (F : RegularizedSeries R m) : PoleSeries R m :=
  ⟨F.numerator⟩

/-- `PoleSeries.toRegularized` preserves recovered coefficients. -/
theorem PoleSeries.toRegularized_coeff (F : PoleSeries R m) (j : ℤ) :
    F.toRegularized.coeff j = F.coeff j :=
  rfl

/-- `PoleSeries.toRegularized` preserves the Laurent series interpretation. -/
theorem PoleSeries.toRegularized_toLaurent (F : PoleSeries R m) :
    F.toRegularized.toLaurent = F.toLaurent :=
  rfl

/-- Raise the pole bound of a `PoleSeries` by multiplying its numerator by `X^d`
(F l.2515–2522). -/
def PoleSeries.clearShift (F : PoleSeries R m) (d : ℕ) : PoleSeries R (m + d) :=
  ⟨PowerSeries.X ^ d * F.numerator⟩

/-- Raising the pole bound of a `PoleSeries` leaves all Laurent coefficients unchanged. -/
theorem PoleSeries.clearShift_coeff (F : PoleSeries R m) (d : ℕ) (j : ℤ) :
    (F.clearShift d).coeff j = F.coeff j :=
  F.toRegularized.clearShift_coeff d j

/-- Finite-order quotient class of a pole-cleared `PoleSeries` in `CollisionQuotient (X^M)`
(F l.2524–2533). -/
def PoleSeries.clearedModQuot (F : PoleSeries R m) (N : ℕ) (_hN : m ≤ N) (M : ℕ) :
    CollisionQuotient (Polynomial.X ^ M : Polynomial R) :=
  Submodule.Quotient.mk (PowerSeries.trunc M (PowerSeries.X ^ (N - m) * F.numerator))

/-- Two polynomials representing the same class in `CollisionQuotient (X^M)` have
identical coefficients in all degrees `< M` (F l.2524–2533). -/
theorem coeff_eq_of_collisionQuotient_X_pow_eq {P Q : Polynomial R} {M : ℕ}
    (h : (Submodule.Quotient.mk P : CollisionQuotient (Polynomial.X ^ M : Polynomial R)) =
      Submodule.Quotient.mk Q)
    {r : ℕ} (hr : r < M) : P.coeff r = Q.coeff r := by
  have hmem : P - Q ∈ (Polynomial R ∙ (Polynomial.X ^ M : Polynomial R)) :=
    (Submodule.Quotient.eq _).mp h
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
  have hsub : (P - Q).coeff r = 0 := by
    rw [← hq, smul_eq_mul, mul_comm, Polynomial.coeff_X_pow_mul']
    simp [show ¬ M ≤ r by omega]
  rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
  exact hsub

/-- Recovering a `PoleSeries` coefficient from its class in `CollisionQuotient (X^M)` is
unique whenever `0 ≤ j + N < M` (F l.2524–2559). -/
theorem PoleSeries.coeff_eq_of_clearedModQuot_eq (F : PoleSeries R m) (G : PoleSeries R n)
    {N M : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (h : F.clearedModQuot N hm M = G.clearedModQuot N hn M)
    {j : ℤ} (hj : j + N < M) : F.coeff j = G.coeff j := by
  by_cases hlo : 0 ≤ j + N
  · have hr : (j + (N : ℤ)).toNat < M := by omega
    have hc := coeff_eq_of_collisionQuotient_X_pow_eq h hr
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      ite_eq_left hr, ite_eq_left hr] at hc
    have hF := F.toRegularized.coeff_clearedTrunc_exact hm hlo
    have hG := G.toRegularized.coeff_clearedTrunc_exact hn hlo
    rw [RegularizedSeries.clearedTrunc, PowerSeries.coeff_trunc,
      ite_eq_left (Nat.lt_succ_self _)] at hF hG
    rw [← F.toRegularized_coeff, ← G.toRegularized_coeff, ← hF, ← hG]
    exact hc
  · rw [F.coeff_below j (by omega), G.coeff_below j (by omega)]

/-- For `D = X`, `totalResidue` from `Toolkit.lean` extracts every individual polynomial
coefficient below order `M` (F l.2418–2426, 2524–2543). -/
theorem totalResidue_X_pow_recover (P : Polynomial R) {M r : ℕ} (hr : r < M) :
    totalResidue (Polynomial.X : Polynomial R) M (Polynomial.X ^ (M - 1 - r) * P) =
      P.coeff r := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hdeg : M * (Polynomial.X : Polynomial R).natDegree - 1 = M - 1 := by
    rw [Polynomial.natDegree_X, mul_one]
  unfold totalResidue
  rw [hdeg]
  have hsplit := Polynomial.modByMonic_add_div (Polynomial.X ^ (M - 1 - r) * P) (Polynomial.X ^ M)
  have hcoeff := congrArg (fun Q : Polynomial R => Q.coeff (M - 1)) hsplit
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hlt : ¬ M ≤ M - 1 := by omega
  rw [ite_eq_right hlt, add_zero] at hcoeff
  calc
    ((Polynomial.X ^ (M - 1 - r) * P) %ₘ Polynomial.X ^ M).coeff (M - 1)
      = (Polynomial.X ^ (M - 1 - r) * P).coeff (M - 1) := hcoeff
    _ = (Polynomial.X ^ (M - 1 - r) * P).coeff (r + (M - 1 - r)) := by
          congr 1; omega
    _ = P.coeff r := Polynomial.coeff_X_pow_mul P (M - 1 - r) r

/-- Given a monic divisor `D` and a ring homomorphism `f : R →+* S`, total-residue
extraction commutes with the coefficient map (F l.2425–2426, 2432–2433, 2524–2543).
This is the sweep-algebra form of `ExoticS4.totalResidue_map`. -/
theorem totalResidue_map (f : R →+* S) (D : Polynomial R) (hD : D.Monic) (a : ℕ)
    (F : Polynomial R) :
    totalResidue (D.map f) a (F.map f) = f (totalResidue D a F) :=
  ExoticS4.totalResidue_map f D hD a F

/-- Over a multicolor monic divisor `D`, equal total-residue moments determine the
pole-cleared polynomial uniquely in `CollisionQuotient (D^a)` (F l.2424–2441, 2524–2543). -/
theorem eq_in_collisionQuotient_of_totalResidue_eq (D : Polynomial R) (hD : D.Monic)
    (a : ℕ) (F G : Polynomial R)
    (h : ∀ j < a * D.natDegree,
      totalResidue D a (Polynomial.X ^ j * F) = totalResidue D a (Polynomial.X ^ j * G)) :
    (Submodule.Quotient.mk F : CollisionQuotient (D ^ a)) = Submodule.Quotient.mk G := by
  apply (Submodule.Quotient.eq _).mpr
  have hdvd : D ^ a ∣ F - G := by
    apply dvd_of_totalResidue_eq_zero D hD a (F - G)
    intro j hj
    have hsub :
        totalResidue D a (Polynomial.X ^ j * (F - G)) =
          totalResidue D a (Polynomial.X ^ j * F) - totalResidue D a (Polynomial.X ^ j * G) := by
      unfold totalResidue
      rw [mul_sub, Polynomial.sub_modByMonic, Polynomial.coeff_sub]
    rw [hsub, h j hj, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  exact Submodule.mem_span_singleton.mpr ⟨q, by rw [smul_eq_mul, mul_comm, hq]⟩

end PoleSeriesBridge

/-! ## Section 2: Separated-weight commutation and paired sweeps (F l.2560–2580) -/

section Commutation

variable {A : Type*} [Ring A]

/-- Embed a power series in the first variable `u` into `PowerSeries (PowerSeries A)`
(where `u = C X` and `v = X`). -/
def embedFirst (F : PowerSeries A) : PowerSeries (PowerSeries A) :=
  PowerSeries.C F

/-- Embed a power series in the second variable `v` into `PowerSeries (PowerSeries A)`
(where `u = C X` and `v = X`). -/
def embedSecond (G : PowerSeries A) : PowerSeries (PowerSeries A) :=
  PowerSeries.map PowerSeries.C G

/-- The diagonal collision factor `u - v = C X - X` in `PowerSeries (PowerSeries A)`. -/
def diagDiff : PowerSeries (PowerSeries A) :=
  PowerSeries.C PowerSeries.X - PowerSeries.X

/-- The shifted collision factor `(u + c) - v = C (C c + X) - X` for separated centers
at distance `c : A` in `PowerSeries (PowerSeries A)`. -/
def separatedDiagDiff (c : A) : PowerSeries (PowerSeries A) :=
  PowerSeries.C (PowerSeries.C c + PowerSeries.X) - PowerSeries.X

private theorem powerSeries_X_mul_eq_zero (P : PowerSeries A)
    (h : PowerSeries.X * P = 0) : P = 0 := by
  ext i
  have hi := congrArg (PowerSeries.coeff (i + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hi

private theorem powerSeries_C_add_X_mul_eq_zero {c : A} (hc : IsUnit c) (P : PowerSeries A)
    (h : (PowerSeries.C c + PowerSeries.X) * P = 0) : P = 0 := by
  ext i
  induction i with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp only [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      add_zero, map_zero] at h0
    exact hc.mul_left_cancel (h0.trans (mul_zero c).symm)
  | succ i ih =>
    have hs := congrArg (PowerSeries.coeff (i + 1)) h
    simp only [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      ih, add_zero, map_zero] at hs
    exact hc.mul_left_cancel (hs.trans (mul_zero c).symm)

/-- The diagonal factor `u - v` is left-regular in `PowerSeries (PowerSeries A)` over
every ring `A`, without commutativity or domain hypotheses (F l.2560–2580). -/
theorem diagDiff_mul_eq_zero (H : PowerSeries (PowerSeries A))
    (h : diagDiff * H = 0) : H = 0 := by
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  induction j with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) h
    simp only [diagDiff, sub_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, sub_zero, map_zero] at h0
    exact powerSeries_X_mul_eq_zero _ h0
  | succ j ih =>
    have hs := congrArg (PowerSeries.coeff (j + 1)) h
    simp only [diagDiff, sub_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, ih, sub_zero, map_zero] at hs
    exact powerSeries_X_mul_eq_zero _ hs

/-- Any power `(u - v)^d` is left-regular in `PowerSeries (PowerSeries A)`
(F l.2560–2580). -/
theorem diagDiff_pow_mul_eq_zero (d : ℕ) (H : PowerSeries (PowerSeries A))
    (h : diagDiff ^ d * H = 0) : H = 0 := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    apply diagDiff_mul_eq_zero
    rwa [← mul_assoc, ← pow_succ']

/-- For separated centers whose difference `c` is a unit, `(u + c - v)^d` is left-regular
in `PowerSeries (PowerSeries A)` over every ring `A` (F l.2560–2580). -/
theorem separatedDiagDiff_pow_mul_eq_zero {c : A} (hc : IsUnit c) (d : ℕ)
    (H : PowerSeries (PowerSeries A)) (h : separatedDiagDiff c ^ d * H = 0) : H = 0 := by
  have hstep : ∀ K : PowerSeries (PowerSeries A), separatedDiagDiff c * K = 0 → K = 0 := by
    intro K hK
    apply PowerSeries.ext
    intro j
    rw [map_zero]
    induction j with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hK
      simp only [separatedDiagDiff, sub_mul, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, sub_zero, map_zero] at h0
      exact powerSeries_C_add_X_mul_eq_zero hc _ h0
    | succ j ih =>
      have hs := congrArg (PowerSeries.coeff (j + 1)) hK
      simp only [separatedDiagDiff, sub_mul, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, ih, sub_zero, map_zero] at hs
      exact powerSeries_C_add_X_mul_eq_zero hc _ hs
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    apply hstep
    rwa [← mul_assoc, ← pow_succ']

/-- Extracting the `(j, i)`-coefficient of `embedFirst F * embedSecond G` yields
`coeff i F * coeff j G`. -/
theorem coeff_embedFirst_mul_embedSecond (F G : PowerSeries A) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (embedFirst F * embedSecond G)) =
      PowerSeries.coeff i F * PowerSeries.coeff j G := by
  simp [embedFirst, embedSecond, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]

/-- Extracting the `(j, i)`-coefficient of `embedSecond G * embedFirst F` yields
`coeff j G * coeff i F`. -/
theorem coeff_embedSecond_mul_embedFirst (F G : PowerSeries A) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (embedSecond G * embedFirst F)) =
      PowerSeries.coeff j G * PowerSeries.coeff i F := by
  simp [embedFirst, embedSecond, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul]

/-- **Commutativity of separated sweep operators (coincident center, F l.2560–2580):**
if `T_g(u) T_h(v) = T_h(v) T_g(u)` after clearing the poles `u^m`, `v^n`, and the
diagonal collision pole `(u - v)^d`, then all recovered Laurent coefficients `c_i(g)` and
`c_j(h)` commute in `A` (in particular, in `End_R(M)`). -/
theorem commute_coeff_of_diagDiff_pow_comm {m n : ℕ}
    (F : RegularizedSeries A m) (G : RegularizedSeries A n) (d : ℕ)
    (hcomm : diagDiff ^ d * (embedFirst F.numerator * embedSecond G.numerator) =
      diagDiff ^ d * (embedSecond G.numerator * embedFirst F.numerator))
    (i j : ℤ) : Commute (F.coeff i) (G.coeff j) := by
  have heq : embedFirst F.numerator * embedSecond G.numerator =
      embedSecond G.numerator * embedFirst F.numerator := by
    apply sub_eq_zero.mp
    apply diagDiff_pow_mul_eq_zero d
    rw [mul_sub, hcomm, sub_self]
  simp only [RegularizedSeries.coeff]
  by_cases hi : 0 ≤ i + (m : ℤ)
  · by_cases hj : 0 ≤ j + (n : ℤ)
    · rw [ite_eq_left hi, ite_eq_left hj]
      have hji := congrArg (fun H =>
        PowerSeries.coeff (i + (m : ℤ)).toNat (PowerSeries.coeff (j + (n : ℤ)).toNat H)) heq
      rwa [coeff_embedFirst_mul_embedSecond, coeff_embedSecond_mul_embedFirst] at hji
    · rw [ite_eq_left hi, ite_eq_right hj]
      exact Commute.zero_right _
  · rw [ite_eq_right hi]
    exact Commute.zero_left _

/-- **Commutativity of separated sweep operators (distinct separated centers,
F l.2560–2580):** if `T_g(u)` and `T_h(v)` at centers separated by a unit `c : A` commute
after clearing `(u + c - v)^d`, then all recovered Laurent coefficients commute in `A`. -/
theorem commute_coeff_of_separated_comm {m n : ℕ}
    (F : RegularizedSeries A m) (G : RegularizedSeries A n) {c : A} (hc : IsUnit c) (d : ℕ)
    (hcomm : separatedDiagDiff c ^ d * (embedFirst F.numerator * embedSecond G.numerator) =
      separatedDiagDiff c ^ d * (embedSecond G.numerator * embedFirst F.numerator))
    (i j : ℤ) : Commute (F.coeff i) (G.coeff j) := by
  have heq : embedFirst F.numerator * embedSecond G.numerator =
      embedSecond G.numerator * embedFirst F.numerator := by
    apply sub_eq_zero.mp
    apply separatedDiagDiff_pow_mul_eq_zero hc d
    rw [mul_sub, hcomm, sub_self]
  simp only [RegularizedSeries.coeff]
  by_cases hi : 0 ≤ i + (m : ℤ)
  · by_cases hj : 0 ≤ j + (n : ℤ)
    · rw [ite_eq_left hi, ite_eq_left hj]
      have hji := congrArg (fun H =>
        PowerSeries.coeff (i + (m : ℤ)).toNat (PowerSeries.coeff (j + (n : ℤ)).toNat H)) heq
      rwa [coeff_embedFirst_mul_embedSecond, coeff_embedSecond_mul_embedFirst] at hji
    · rw [ite_eq_left hi, ite_eq_right hj]
      exact Commute.zero_right _
  · rw [ite_eq_right hi]
    exact Commute.zero_left _

/-- The `R`-subalgebra of an `R`-algebra `E` (such as `Module.End R M`) generated by a
pairwise commuting set `S` inherits a `CommRing` structure. -/
@[instance_reducible]
def adjoinCommRingOfComm {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (S : Set E) (hcomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    CommRing (Algebra.adjoin R S) :=
  { (inferInstance : Ring (Algebra.adjoin R S)) with
    mul_comm := fun a b => by
      apply Subtype.ext
      change a.val * b.val = b.val * a.val
      have hmem : ∀ x ∈ Algebra.adjoin R S, ∀ y ∈ Algebra.adjoin R S, Commute x y := by
        intro x hx
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
        · intro s hs y hy
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
          · intro t ht; exact hcomm s hs t ht
          · intro r; exact (Algebra.commutes r s).symm
          · intro _ _ _ _ h1 h2; exact h1.add_right h2
          · intro _ _ _ _ h1 h2; exact h1.mul_right h2
        · intro r y _; exact Algebra.commutes r y
        · intro _ _ _ _ h1 h2 y hy; exact (h1 y hy).add_left (h2 y hy)
        · intro _ _ _ _ h1 h2 y hy; exact (h1 y hy).mul_left (h2 y hy)
      exact (hmem a.val a.property b.val b.property).eq }

/-- The set of all recovered Laurent coefficients of a family of regularized sweep
operators indexed by `Γ`. -/
def sweepCoeffSet {Γ : Type*} {b : Γ → ℕ}
    (T : ∀ g : Γ, RegularizedSeries A (b g)) : Set A :=
  Set.range (fun p : Γ × ℤ => (T p.fst).coeff p.snd)

/-- The `R`-subalgebra of `E` (e.g. `Module.End R M`) generated by all recovered Laurent
coefficients of a family of sweep operators (F l.2560–2580). -/
abbrev sweepCoeffSubalgebra (R : Type*) [CommRing R] {E Γ : Type*} [Ring E] [Algebra R E]
    {b : Γ → ℕ} (T : ∀ g : Γ, RegularizedSeries E (b g)) : Subalgebra R E :=
  Algebra.adjoin R (sweepCoeffSet T)

/-- If a family of regularized sweep operators satisfies pairwise separated-weight
commutation after clearing `(u - v)^d`, the `R`-subalgebra generated by all their
recovered Laurent coefficients is commutative (F l.2560–2580). -/
@[instance_reducible]
def sweepCoeffCommRing (R : Type*) [CommRing R] {E Γ : Type*} [Ring E] [Algebra R E]
    {b : Γ → ℕ} (T : ∀ g : Γ, RegularizedSeries E (b g))
    (hcomm : ∀ g h : Γ, ∃ d : ℕ,
      diagDiff ^ d * (embedFirst (T g).numerator * embedSecond (T h).numerator) =
        diagDiff ^ d * (embedSecond (T h).numerator * embedFirst (T g).numerator)) :
    CommRing (sweepCoeffSubalgebra R T) :=
  adjoinCommRingOfComm (sweepCoeffSet T) (by
    rintro _ ⟨⟨g, i⟩, rfl⟩ _ ⟨⟨h, j⟩, rfl⟩
    obtain ⟨d, hd⟩ := hcomm g h
    exact commute_coeff_of_diagDiff_pow_comm (T g) (T h) d hd i j)

/-- View the recovered Laurent coefficient `(T g).coeff n` as an element of the
coefficient subalgebra `sweepCoeffSubalgebra R T`. -/
def sweepCoeffVal (R : Type*) [CommRing R] {E Γ : Type*} [Ring E] [Algebra R E]
    {b : Γ → ℕ} (T : ∀ g : Γ, RegularizedSeries E (b g)) (g : Γ) (n : ℤ) :
    sweepCoeffSubalgebra R T :=
  ⟨(T g).coeff n, Algebra.subset_adjoin ⟨(g, n), rfl⟩⟩

/-- For a commuting family of regularized sweep operators, all finite-order polynomial
truncations have coefficients lying in the commutative subalgebra and commute with all
other recovered coefficients (F l.2560–2580). -/
theorem commute_clearedTrunc_coeff_of_diagDiff_pow_comm {m n : ℕ}
    (F : RegularizedSeries A m) (G : RegularizedSeries A n) (d : ℕ)
    (hcomm : diagDiff ^ d * (embedFirst F.numerator * embedSecond G.numerator) =
      diagDiff ^ d * (embedSecond G.numerator * embedFirst F.numerator))
    {N₁ N₂ : ℕ} (hN₁ : m ≤ N₁) (hN₂ : n ≤ N₂) (k₁ k₂ r₁ r₂ : ℕ) :
    Commute ((F.clearedTrunc N₁ hN₁ k₁).coeff r₁) ((G.clearedTrunc N₂ hN₂ k₂).coeff r₂) := by
  simp only [RegularizedSeries.clearedTrunc, PowerSeries.coeff_trunc]
  by_cases h1 : r₁ < k₁ + 1
  · by_cases h2 : r₂ < k₂ + 1
    · rw [ite_eq_left h1, ite_eq_left h2]
      have hF : PowerSeries.coeff r₁ (PowerSeries.X ^ (N₁ - m) * F.numerator) =
          F.coeff ((r₁ : ℤ) - N₁) := by
        have := F.coeff_clearedTrunc hN₁ (k := r₁) (j := (r₁ : ℤ) - N₁) (by omega) (by omega)
        simpa [RegularizedSeries.clearedTrunc, PowerSeries.coeff_trunc] using this
      have hG : PowerSeries.coeff r₂ (PowerSeries.X ^ (N₂ - n) * G.numerator) =
          G.coeff ((r₂ : ℤ) - N₂) := by
        have := G.coeff_clearedTrunc hN₂ (k := r₂) (j := (r₂ : ℤ) - N₂) (by omega) (by omega)
        simpa [RegularizedSeries.clearedTrunc, PowerSeries.coeff_trunc] using this
      rw [hF, hG]
      exact commute_coeff_of_diagDiff_pow_comm F G d hcomm ((r₁ : ℤ) - N₁) ((r₂ : ℤ) - N₂)
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact Commute.zero_right _
  · rw [ite_eq_right h1]
    exact Commute.zero_left _

end Commutation

section PairedSweep

variable {A Γ : Type*} [Ring A] [Group Γ] {b : Γ → ℕ}

/-- The paired sweep `P_g(u) = T_g(u) T_{g⁻¹}(u)` as a regularized series with pole bound
`b g + b g⁻¹` (F l.2468, 2560–2580). -/
def pairedSweep (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ) :
    RegularizedSeries A (b g + b g⁻¹) :=
  (T g).mul (T g⁻¹)

/-- Cauchy convolution formula for the coefficients of the paired sweep
`P_g(u) = T_g(u) T_{g⁻¹}(u)` (F l.2560–2580). -/
theorem pairedSweep_coeff (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ) (k : ℤ) :
    (pairedSweep T g).coeff k =
      ∑ i ∈ Finset.Icc (-(b g : ℤ)) (k + b g⁻¹), (T g).coeff i * (T g⁻¹).coeff (k - i) :=
  (T g).coeff_mul (T g⁻¹) k

/-- The leading coefficient of the paired sweep is the product of the oriented leading
coefficients (F l.2817–2824). -/
theorem pairedSweep_leading (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ) :
    (pairedSweep T g).leading = (T g).leading * (T g⁻¹).leading :=
  (T g).leading_mul (T g⁻¹)

/-- The Laurent series of the paired sweep equals `T_g(u) * T_{g⁻¹}(u)`. -/
theorem pairedSweep_toLaurent (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ) :
    (pairedSweep T g).toLaurent = (T g).toLaurent * (T g⁻¹).toLaurent :=
  (T g).toLaurent_mul (T g⁻¹)

omit [Group Γ] in
private theorem coeff_congr (T : ∀ g : Γ, RegularizedSeries A (b g))
    {g₁ g₂ : Γ} (h : g₁ = g₂) (k : ℤ) : (T g₁).coeff k = (T g₂).coeff k := by
  subst h
  rfl

/-- When the coefficients of `T_g` and `T_{g⁻¹}` commute, the paired sweep is invariant
under orientation reversal `g ↦ g⁻¹` at every Laurent order (F l.2461, 2467, 2560–2580). -/
theorem pairedSweep_coeff_inv (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ)
    (hcomm : ∀ i j : ℤ, Commute ((T g).coeff i) ((T g⁻¹).coeff j)) (k : ℤ) :
    (pairedSweep T g⁻¹).coeff k = (pairedSweep T g).coeff k := by
  rw [pairedSweep_coeff, pairedSweep_coeff]
  have hIcc : Finset.Icc (-(b g⁻¹ : ℤ)) (k + b g⁻¹⁻¹) = Finset.Icc (-(b g⁻¹ : ℤ)) (k + b g) := by
    rw [inv_inv]
  rw [hIcc]
  refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨k - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i _
    rw [sub_sub_cancel, coeff_congr T (inv_inv g) (k - i), (hcomm (k - i) i).eq]

/-- When `T_g` and `T_{g⁻¹}` are regular (`b g = b g⁻¹ = 0`), the order-zero coefficient
of the paired sweep is `(T_g).coeff 0 * (T_{g⁻¹}).coeff 0`. -/
theorem pairedSweep_coeff_zero_of_regular (T : ∀ g : Γ, RegularizedSeries A (b g)) (g : Γ)
    (hg : b g = 0) (hgi : b g⁻¹ = 0) :
    (pairedSweep T g).coeff 0 = (T g).coeff 0 * (T g⁻¹).coeff 0 := by
  have hIcc : Finset.Icc (-(b g : ℤ)) (0 + b g⁻¹) = {0} := by
    rw [hg, hgi]
    simp
  rw [pairedSweep_coeff, hIcc]
  simp

/-- At the trivial loop, if `T_1` is regular with `(T_1).coeff 0 = 2`, the paired sweep
has `(P_1).coeff 0 = 4` (matching `SweepTheory.coeff_one`, F l.2462, 2468). -/
theorem pairedSweep_one_coeff_zero (T : ∀ g : Γ, RegularizedSeries A (b g))
    (h1 : b 1 = 0) (ht1 : (T 1).coeff 0 = 2) :
    (pairedSweep T 1).coeff 0 = 4 := by
  rw [pairedSweep_coeff_zero_of_regular T 1 h1 (by simpa using h1), inv_one, ht1]
  norm_num

end PairedSweep

/-! ## Section 3: Polarized skein-trace relation and `RankTwoTrace` (F l.2581–2619) -/

/-- An abstract cyclic sweep assignment `T : Γ → A` in a commutative ring `A` satisfying
normalization `T(1) = 2`, conjugation invariance `T(h g h⁻¹) = T(g)`, and the rank-two
skein / Cayley--Hamilton relation `T(g) T(h) = T(g h) + d(h) T(g h⁻¹)` with central
determinant character `d : Γ →* A` (F l.2581–2619). -/
structure CyclicSkeinTrace (Γ : Type*) [Group Γ] (A : Type*) [CommRing A] where
  /-- The cyclic sweep trace assignment `g ↦ T_g`. -/
  trace : Γ → A
  /-- The multiplicative determinant character `g ↦ d(g)` (equals `1` in the `SL₂` case). -/
  detChar : Γ →* A
  /-- Normalization at the trivial loop `T(1) = 2` (F l.2462, 2609). -/
  one : trace 1 = 2
  /-- Conjugation / collar transport invariance `T(h g h⁻¹) = T(g)` (F l.2458). -/
  conj : ∀ g h, trace (h * g * h⁻¹) = trace g
  /-- Rank-two skein relation `T(g) T(h) = T(g h) + d(h) T(g h⁻¹)` (F l.2581–2619). -/
  skein : ∀ g h, trace g * trace h = trace (g * h) + detChar h * trace (g * h⁻¹)

namespace CyclicSkeinTrace

variable {Γ A B : Type*} [Group Γ] [CommRing A] [CommRing B]

/-- Conjugation invariance is equivalent to cyclic invariance `T(a b) = T(b a)`. -/
theorem cyclic (S : CyclicSkeinTrace Γ A) (a b : Γ) :
    S.trace (a * b) = S.trace (b * a) := by
  have h := S.conj (a * b) b
  simpa [mul_assoc] using h.symm

/-- Relation between `T(g)` and `T(g⁻¹)` induced by the skein relation:
`T(g) = d(g) T(g⁻¹)`. -/
theorem trace_eq_detChar_mul_inv (S : CyclicSkeinTrace Γ A) (g : Γ) :
    S.trace g = S.detChar g * S.trace g⁻¹ := by
  have h := S.skein 1 g
  rw [S.one, one_mul, one_mul] at h
  linear_combination h

/-- **Polarized rank-two identity from the skein relation (F l.2609–2619):**
holds over every commutative ring `A` without inverting `2` or `d`. -/
theorem polarized (S : CyclicSkeinTrace Γ A) (a b c : Γ) :
    S.trace a * S.trace b * S.trace c - S.trace a * S.trace (b * c) -
      S.trace b * S.trace (c * a) - S.trace c * S.trace (a * b) +
      S.trace (a * b * c) + S.trace (a * c * b) = 0 := by
  have h1 := S.skein a b
  have h2 := S.skein (a * b⁻¹) c
  have h3 := S.skein (c * a) b
  have h4 := S.skein a (c * b)
  have hc1 : S.trace (c * a * b) = S.trace (a * b * c) := by
    simpa [mul_assoc] using S.cyclic c (a * b)
  have hc2 : S.trace (c * a * b⁻¹) = S.trace (a * b⁻¹ * c) := by
    simpa [mul_assoc] using S.cyclic c (a * b⁻¹)
  have hc3 : S.trace (c * b) = S.trace (b * c) := S.cyclic c b
  have hd : S.detChar (c * b) = S.detChar b * S.detChar c := by
    rw [map_mul, mul_comm]
  have hinv : a * (c * b)⁻¹ = a * b⁻¹ * c⁻¹ := by
    rw [mul_inv_rev, mul_assoc]
  rw [hc1, hc2] at h3
  rw [hc3, hd, hinv, ← mul_assoc] at h4
  linear_combination S.trace c * h1 + S.detChar b * h2 - h3 - h4

/-- Construct an explicit `SweepAlgebra.RankTwoTrace Γ A` from a cyclic skein trace
(F l.2581–2619). -/
def toRankTwoTrace (S : CyclicSkeinTrace Γ A) : RankTwoTrace Γ A where
  trace := S.trace
  one := S.one
  cyclic := S.cyclic
  polarized := S.polarized

/-- The doubled determinant `twiceDet g` of `S.toRankTwoTrace` equals `2 * d(g)`
(F l.2612). -/
theorem toRankTwoTrace_twiceDet (S : CyclicSkeinTrace Γ A) (g : Γ) :
    S.toRankTwoTrace.twiceDet g = 2 * S.detChar g := by
  change S.trace g ^ 2 - S.trace (g * g) = 2 * S.detChar g
  have h := S.skein g g
  rw [mul_inv_cancel, S.one] at h
  linear_combination h

/-- When `2` is invertible in `A`, the extracted `RankTwoTrace.det` equals `d(g)`
(F l.2612–2618). -/
theorem toRankTwoTrace_det [Invertible (2 : A)] (S : CyclicSkeinTrace Γ A) (g : Γ) :
    S.toRankTwoTrace.det g = S.detChar g := by
  apply (isUnit_of_invertible (2 : A)).mul_left_cancel
  rw [S.toRankTwoTrace.two_mul_det, S.toRankTwoTrace_twiceDet]

/-- The paired sweep `T(g) T(g⁻¹)` satisfies `(T(g) T(g⁻¹)) * d(g) = T(g)^2` over every
commutative ring `A` (F l.2618–2619). -/
theorem paired_mul_detChar (S : CyclicSkeinTrace Γ A) (g : Γ) :
    (S.trace g * S.trace g⁻¹) * S.detChar g = S.trace g ^ 2 := by
  have h := S.trace_eq_detChar_mul_inv g
  linear_combination -S.trace g * h

/-- Cayley--Hamilton recurrence directly from the skein relation, without inverting `2`
(F l.2613–2615). -/
theorem recurrence (S : CyclicSkeinTrace Γ A) (a b : Γ) :
    S.trace (a * b * b) = S.trace b * S.trace (a * b) - S.detChar b * S.trace a := by
  have h := S.skein (a * b) b
  rw [mul_assoc a b b⁻¹, mul_inv_cancel, mul_one] at h
  linear_combination -h

/-- Push forward a `CyclicSkeinTrace` along any ring homomorphism `f : A →+* B`. -/
def map (S : CyclicSkeinTrace Γ A) (f : A →+* B) : CyclicSkeinTrace Γ B where
  trace g := f (S.trace g)
  detChar := f.toMonoidHom.comp S.detChar
  one := by rw [S.one, map_ofNat]
  conj g h := congrArg f (S.conj g h)
  skein g h := by
    have := congrArg f (S.skein g h)
    simpa [map_mul, map_add] using this

/-- Pushing forward a `CyclicSkeinTrace` commutes with `toRankTwoTrace`. -/
theorem map_toRankTwoTrace (S : CyclicSkeinTrace Γ A) (f : A →+* B) :
    (S.map f).toRankTwoTrace = S.toRankTwoTrace.map f :=
  rfl

/-- Pull back a `CyclicSkeinTrace` along a group homomorphism `φ : H →* Γ`
(e.g. lifting from a closed page group along `proj : Lift →* Word`). -/
def comap {H : Type*} [Group H] (S : CyclicSkeinTrace Γ A) (φ : H →* Γ) :
    CyclicSkeinTrace H A where
  trace h := S.trace (φ h)
  detChar := S.detChar.comp φ
  one := by rw [map_one, S.one]
  conj g h := by rw [map_mul, map_mul, map_inv, S.conj]
  skein g h := by
    change S.trace (φ g) * S.trace (φ h) =
      S.trace (φ (g * h)) + S.detChar (φ h) * S.trace (φ (g * h⁻¹))
    rw [map_mul, map_mul, map_inv]
    exact S.skein (φ g) (φ h)

/-- **SL₂ / Kauffman bracket skein construction (F l.2581–2619):**
a cyclic sweep assignment satisfying `T(1) = 2`, `T(h g h⁻¹) = T(g)`, and
`T(g) T(h) = T(g h) + T(g h⁻¹)` yields a `CyclicSkeinTrace` with unit determinant
character `d = 1` (and automatically `T(g⁻¹) = T(g)` and `twiceDet g = 2`). -/
def ofKauffman (T : Γ → A) (hone : T 1 = 2)
    (hconj : ∀ g h, T (h * g * h⁻¹) = T g)
    (hskein : ∀ g h, T g * T h = T (g * h) + T (g * h⁻¹)) :
    CyclicSkeinTrace Γ A where
  trace := T
  detChar := 1
  one := hone
  conj := hconj
  skein g h := by simpa using hskein g h

/-- For a Kauffman skein trace (`d = 1`), inversion invariance `T(g⁻¹) = T(g)` holds
automatically (F l.2461, 2467). -/
theorem ofKauffman_inv (T : Γ → A) (hone : T 1 = 2)
    (hconj : ∀ g h, T (h * g * h⁻¹) = T g)
    (hskein : ∀ g h, T g * T h = T (g * h) + T (g * h⁻¹)) (g : Γ) :
    T g⁻¹ = T g := by
  have h := (ofKauffman T hone hconj hskein).trace_eq_detChar_mul_inv g
  simpa [ofKauffman] using h.symm

/-- For a Kauffman skein trace (`d = 1`), `twiceDet g = 2` for every `g : Γ`, matching
the determinant-one hypothesis of `VertexRealization.lean` (F l.2612). -/
theorem ofKauffman_twiceDet (T : Γ → A) (hone : T 1 = 2)
    (hconj : ∀ g h, T (h * g * h⁻¹) = T g)
    (hskein : ∀ g h, T g * T h = T (g * h) + T (g * h⁻¹)) (g : Γ) :
    (ofKauffman T hone hconj hskein).toRankTwoTrace.twiceDet g = 2 := by
  simpa [ofKauffman] using (ofKauffman T hone hconj hskein).toRankTwoTrace_twiceDet g

/-- For a Kauffman skein trace (`d = 1`), the paired trace equals `T(g)^2`, with
`P(1) = 4`. -/
theorem ofKauffman_paired (T : Γ → A) (hone : T 1 = 2)
    (hconj : ∀ g h, T (h * g * h⁻¹) = T g)
    (hskein : ∀ g h, T g * T h = T (g * h) + T (g * h⁻¹)) (g : Γ) :
    T g * T g⁻¹ = T g ^ 2 := by
  simpa [ofKauffman] using (ofKauffman T hone hconj hskein).paired_mul_detChar g

/-- **Unnormalized `2 • T` convention (`U(1) = 4`, F l.2462, 2468, 2581–2619):**
when `2` is invertible in `A`, an unnormalized cyclic sweep assignment `U : Γ → A`
satisfying `U(1) = 4`, `U(h g h⁻¹) = U(g)`, and
`U(g) U(h) = 2 * (U(g h) + d(h) U(g h⁻¹))` rescales via `T(g) = ⅟2 * U(g)` to a
`CyclicSkeinTrace Γ A`. -/
def ofUnnormalized [Invertible (2 : A)] (U : Γ → A) (d : Γ →* A)
    (hone : U 1 = 4) (hconj : ∀ g h, U (h * g * h⁻¹) = U g)
    (hskein : ∀ g h, U g * U h = 2 * (U (g * h) + d h * U (g * h⁻¹))) :
    CyclicSkeinTrace Γ A where
  trace g := ⅟(2 : A) * U g
  detChar := d
  one := by
    apply (isUnit_of_invertible (2 : A)).mul_left_cancel
    rw [← mul_assoc, mul_invOf_self, one_mul, hone]
    norm_num
  conj g h := by rw [hconj]
  skein g h := by
    apply (isUnit_of_invertible (2 : A)).mul_left_cancel
    apply (isUnit_of_invertible (2 : A)).mul_left_cancel
    have hinv : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self (2 : A)
    have hmul : (2 : A) * ((2 : A) * (⅟(2 : A) * U g * (⅟(2 : A) * U h))) = U g * U h := by
      calc
        (2 : A) * ((2 : A) * (⅟(2 : A) * U g * (⅟(2 : A) * U h)))
          = ((2 : A) * ⅟(2 : A)) * U g * (((2 : A) * ⅟(2 : A)) * U h) := by ring
        _ = U g * U h := by rw [hinv, one_mul, one_mul]
    have hrhs :
        (2 : A) * ((2 : A) * (⅟(2 : A) * U (g * h) + d h * (⅟(2 : A) * U (g * h⁻¹)))) =
          2 * (U (g * h) + d h * U (g * h⁻¹)) := by
      calc
        (2 : A) * ((2 : A) * (⅟(2 : A) * U (g * h) + d h * (⅟(2 : A) * U (g * h⁻¹))))
          = 2 * (((2 : A) * ⅟(2 : A)) * U (g * h) +
              d h * (((2 : A) * ⅟(2 : A)) * U (g * h⁻¹))) := by
              ring
        _ = 2 * (U (g * h) + d h * U (g * h⁻¹)) := by rw [hinv, one_mul, one_mul]
    rw [hmul, hrhs, hskein]

/-- Doubling the normalized trace of `ofUnnormalized` recovers `U`. -/
theorem two_mul_ofUnnormalized [Invertible (2 : A)] (U : Γ → A) (d : Γ →* A)
    (hone : U 1 = 4) (hconj : ∀ g h, U (h * g * h⁻¹) = U g)
    (hskein : ∀ g h, U g * U h = 2 * (U (g * h) + d h * U (g * h⁻¹))) (g : Γ) :
    2 * (ofUnnormalized U d hone hconj hskein).trace g = U g := by
  simp [ofUnnormalized, ← mul_assoc]

/-- **Compatibility with `VertexRealization.lean` (point realization):**
every algebraically closed characteristic-zero point `ψ : A →+* k` of a determinant-one
`CyclicSkeinTrace Γ A` yields a semisimple `SL₂(k)` representation whose trace matches
`ψ ∘ S.trace`. -/
theorem exists_specialLinearRep_of_point {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (S : CyclicSkeinTrace Γ A) (hdet : ∀ g, S.detChar g = 1) (ψ : A →+* k) :
    ∃ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) k).trace = ψ (S.trace g) := by
  have htwo : ∀ g, S.toRankTwoTrace.twiceDet g = 2 := by
    intro g
    rw [S.toRankTwoTrace_twiceDet, hdet g, mul_one]
  exact S.toRankTwoTrace.exists_specialLinearRep_of_point ⊤ (fun _ => trivial)
    (ψ.comp (⊤ : Subring A).subtype) htwo

/-- **Compatibility with `VertexRealization.lean` (square-algebra realization):**
over any characteristic-zero field `K`, every point `χ` of the square algebra of a
determinant-one `CyclicSkeinTrace Γ A` lifts to a semisimple `SL₂(AlgebraicClosure K)`
representation whose squared traces match `χ`. -/
theorem exists_specialLinearRep_of_squarePoint {R K : Type*} [CommRing R] [Algebra R A]
    [Field K] [CharZero K] (S : CyclicSkeinTrace Γ A) (hdet : ∀ g, S.detChar g = 1)
    (χ : squareAlgebra (R := R) S.trace →+* K) :
    ∃ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g).val.trace ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (S.toRankTwoTrace.squareValue (R := R) g)) :=
  S.toRankTwoTrace.exists_specialLinearRep_of_squarePoint χ (fun g => by
    rw [S.toRankTwoTrace_twiceDet, hdet g, mul_one])

end CyclicSkeinTrace

/-! ## Section 4: Assembly from a commuting regularized sweep family -/

/-- A family of regularized sweep operators `T_g(u)` in an `R`-algebra `E` (such as
`Module.End R M`) satisfying separated-weight commutation, vacuum regularity (`b g = 0`
at the vacuum), conjugation transport, and the rank-two skein relation on the recovered
order-zero coefficients (F l.2500–2619). -/
structure CyclicSweepFamily (R : Type*) [CommRing R] (E : Type*) [Ring E] [Algebra R E]
    (Γ : Type*) [Group Γ] where
  /-- Finite pole bound for each loop `g : Γ`. -/
  poleBound : Γ → ℕ
  /-- Regularized sweep operator `T_g(u)` with pole bound `poleBound g`. -/
  op : ∀ g : Γ, RegularizedSeries E (poleBound g)
  /-- Separated-weight commutation after clearing the diagonal collision pole `(u - v)^d`
  (F l.2560–2580). -/
  diagComm : ∀ g h : Γ, ∃ d : ℕ,
    diagDiff ^ d * (embedFirst (op g).numerator * embedSecond (op h).numerator) =
      diagDiff ^ d * (embedSecond (op h).numerator * embedFirst (op g).numerator)
  /-- Conjugation / collar transport invariance on the full Laurent series (F l.2458). -/
  conjLaurent : ∀ g h : Γ, (op (h * g * h⁻¹)).toLaurent = (op g).toLaurent
  /-- Normalization of the order-zero coefficient at the trivial loop `c_0(1) = 2`
  (F l.2462). -/
  coeffZeroOne : (op 1).coeff 0 = 2
  /-- Central determinant character valued in the coefficient subalgebra. -/
  detChar : Γ →* sweepCoeffSubalgebra R op
  /-- Rank-two skein relation on the recovered order-zero coefficients (F l.2581–2619). -/
  coeffZeroSkein : ∀ g h : Γ,
    (op g).coeff 0 * (op h).coeff 0 =
      (op (g * h)).coeff 0 + (detChar h).val * (op (g * h⁻¹)).coeff 0

namespace CyclicSweepFamily

variable {R E Γ : Type*} [CommRing R] [Ring E] [Algebra R E] [Group Γ]

/-- The commutative `R`-subalgebra of `E` generated by all recovered Laurent coefficients
of a `CyclicSweepFamily` (F l.2560–2580). -/
abbrev CoeffAlgebra (F : CyclicSweepFamily R E Γ) : Type _ :=
  sweepCoeffSubalgebra R F.op

/-- Commutative ring structure on `F.CoeffAlgebra`, proved from separated-weight
commutation after clearing `(u - v)^d` (F l.2560–2580). -/
@[instance_reducible]
def coeffCommRing (F : CyclicSweepFamily R E Γ) : CommRing F.CoeffAlgebra :=
  sweepCoeffCommRing R F.op F.diagComm

/-- Conjugation / collar transport invariance holds at every Laurent order `n : ℤ`
(F l.2458, 2524–2559). -/
theorem coeff_conj (F : CyclicSweepFamily R E Γ) (g h : Γ) (n : ℤ) :
    (F.op (h * g * h⁻¹)).coeff n = (F.op g).coeff n := by
  rw [← RegularizedSeries.toLaurent_coeff, ← RegularizedSeries.toLaurent_coeff, F.conjLaurent]

/-- Every pair of recovered Laurent coefficients in a `CyclicSweepFamily` commutes in `E`
(F l.2560–2580). -/
theorem coeff_commute (F : CyclicSweepFamily R E Γ) (g h : Γ) (i j : ℤ) :
    Commute ((F.op g).coeff i) ((F.op h).coeff j) := by
  obtain ⟨d, hd⟩ := F.diagComm g h
  exact commute_coeff_of_diagDiff_pow_comm (F.op g) (F.op h) d hd i j

/-- The paired sweep `P_g(u) = T_g(u) T_{g⁻¹}(u)` is invariant under inversion `g ↦ g⁻¹`
at every Laurent order `n : ℤ` (F l.2461, 2467, 2560–2580). -/
theorem paired_coeff_inv (F : CyclicSweepFamily R E Γ) (g : Γ) (n : ℤ) :
    (pairedSweep F.op g⁻¹).coeff n = (pairedSweep F.op g).coeff n :=
  pairedSweep_coeff_inv F.op g (F.coeff_commute g g⁻¹) n

/-- The paired sweep `P_g(u) = T_g(u) T_{g⁻¹}(u)` is invariant under conjugation
`g ↦ h g h⁻¹` at every Laurent order `n : ℤ` (F l.2458, 2468). -/
theorem paired_coeff_conj (F : CyclicSweepFamily R E Γ) (g h : Γ) (n : ℤ) :
    (pairedSweep F.op (h * g * h⁻¹)).coeff n = (pairedSweep F.op g).coeff n := by
  rw [← RegularizedSeries.toLaurent_coeff, ← RegularizedSeries.toLaurent_coeff,
    pairedSweep_toLaurent, pairedSweep_toLaurent, F.conjLaurent]
  have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by
    simp [mul_assoc]
  rw [hinv, F.conjLaurent]

/-- The cyclic skein trace formed by the recovered order-zero coefficients inside the
commutative subalgebra `F.CoeffAlgebra` (F l.2581–2619). -/
def toCyclicSkeinTrace (F : CyclicSweepFamily R E Γ) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    CyclicSkeinTrace Γ F.CoeffAlgebra :=
  letI : CommRing F.CoeffAlgebra := F.coeffCommRing
  { trace := fun g => sweepCoeffVal R F.op g 0
    detChar := F.detChar
    one := Subtype.ext F.coeffZeroOne
    conj := fun g h => Subtype.ext (F.coeff_conj g h 0)
    skein := fun g h => Subtype.ext (F.coeffZeroSkein g h) }

/-- Explicit `SweepAlgebra.RankTwoTrace` constructed from the recovered order-zero
coefficients of a `CyclicSweepFamily` (F l.2581–2619). -/
def toRankTwoTrace (F : CyclicSweepFamily R E Γ) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    RankTwoTrace Γ F.CoeffAlgebra :=
  letI : CommRing F.CoeffAlgebra := F.coeffCommRing
  F.toCyclicSkeinTrace.toRankTwoTrace

/-- When the family is regular at `1` (`poleBound 1 = 0`), the paired sweep evaluates to
`4` at order zero (matching `SweepTheory.coeff_one`, F l.2462, 2468). -/
theorem paired_coeff_one (F : CyclicSweepFamily R E Γ) (h1 : F.poleBound 1 = 0) :
    (pairedSweep F.op 1).coeff 0 = 4 :=
  pairedSweep_one_coeff_zero F.op h1 F.coeffZeroOne

/-- When the family is regular (`poleBound g = 0` for all `g`), the order-zero paired
sweep satisfies `(P_g).coeff 0 * d(g) = ((T_g).coeff 0)^2` in `E` (F l.2618–2619). -/
theorem paired_coeff_zero_mul_detChar (F : CyclicSweepFamily R E Γ)
    (hreg : ∀ g, F.poleBound g = 0) (g : Γ) :
    (pairedSweep F.op g).coeff 0 * (F.detChar g).val = ((F.op g).coeff 0) ^ 2 := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  have h := F.toCyclicSkeinTrace.paired_mul_detChar g
  have hval := congrArg Subtype.val h
  rw [pairedSweep_coeff_zero_of_regular F.op g (hreg g) (hreg g⁻¹)]
  exact hval

/-- **Realization at an algebraically closed char-0 point of the recovered sweep
coefficient algebra (F l.2581–2619, 3109–3112):**
when `detChar = 1`, every point `ψ : F.CoeffAlgebra →+* k` over an algebraically closed
characteristic-zero field `k` yields a semisimple `SL₂(k)` representation whose trace
equals `ψ` evaluated on the recovered order-zero sweep coefficients. -/
theorem exists_specialLinearRep_of_point {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (F : CyclicSweepFamily R E Γ) (hdet : ∀ g, F.detChar g = 1)
    (ψ : @RingHom F.CoeffAlgebra k (F.coeffCommRing.toNonAssocSemiring) _) :
    ∃ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) k).trace = ψ (sweepCoeffVal R F.op g 0) := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  exact F.toCyclicSkeinTrace.exists_specialLinearRep_of_point hdet ψ

/-- **Lift-invariant descent along a surjective projection `proj : Γ →* W`:**
if a `CyclicSkeinTrace Γ A` is constant on fibers of a surjective group homomorphism
`proj : Γ →* W` (such as filling a puncture `Lift →* Word` in `SweepTheory`, F l.2457,
2468–2470), then it descends uniquely to a `RankTwoTrace W A`. -/
def descendRankTwoTrace {A W : Type*} [CommRing A] [Group W]
    (S : CyclicSkeinTrace Γ A) (proj : Γ →* W) (hsurj : Function.Surjective proj)
    (hinv : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ → S.trace g₁ = S.trace g₂) :
    RankTwoTrace W A where
  trace w := S.trace (Classical.choose (hsurj w))
  one := by
    have h := hinv (Classical.choose (hsurj 1)) 1
      ((Classical.choose_spec (hsurj 1)).trans (map_one proj).symm)
    rw [h, S.one]
  cyclic a b := by
    let ga := Classical.choose (hsurj a)
    let gb := Classical.choose (hsurj b)
    have hga : proj ga = a := Classical.choose_spec (hsurj a)
    have hgb : proj gb = b := Classical.choose_spec (hsurj b)
    have h1 := hinv (Classical.choose (hsurj (a * b))) (ga * gb)
      ((Classical.choose_spec (hsurj (a * b))).trans (by rw [map_mul, hga, hgb]))
    have h2 := hinv (Classical.choose (hsurj (b * a))) (gb * ga)
      ((Classical.choose_spec (hsurj (b * a))).trans (by rw [map_mul, hga, hgb]))
    rw [h1, h2, S.cyclic]
  polarized a b c := by
    let ga := Classical.choose (hsurj a)
    let gb := Classical.choose (hsurj b)
    let gc := Classical.choose (hsurj c)
    have hga : proj ga = a := Classical.choose_spec (hsurj a)
    have hgb : proj gb = b := Classical.choose_spec (hsurj b)
    have hgc : proj gc = c := Classical.choose_spec (hsurj c)
    have hbc := hinv (Classical.choose (hsurj (b * c))) (gb * gc)
      ((Classical.choose_spec (hsurj (b * c))).trans (by rw [map_mul, hgb, hgc]))
    have hca := hinv (Classical.choose (hsurj (c * a))) (gc * ga)
      ((Classical.choose_spec (hsurj (c * a))).trans (by rw [map_mul, hgc, hga]))
    have hab := hinv (Classical.choose (hsurj (a * b))) (ga * gb)
      ((Classical.choose_spec (hsurj (a * b))).trans (by rw [map_mul, hga, hgb]))
    have habc := hinv (Classical.choose (hsurj (a * b * c))) (ga * gb * gc)
      ((Classical.choose_spec (hsurj (a * b * c))).trans (by rw [map_mul, map_mul, hga, hgb, hgc]))
    have hacb := hinv (Classical.choose (hsurj (a * c * b))) (ga * gc * gb)
      ((Classical.choose_spec (hsurj (a * c * b))).trans (by rw [map_mul, map_mul, hga, hgb, hgc]))
    rw [hbc, hca, hab, habc, hacb]
    exact S.polarized ga gb gc

/-- The descended `RankTwoTrace` evaluates on `proj g` identically to `S.trace g`. -/
theorem descendRankTwoTrace_apply {A W : Type*} [CommRing A] [Group W]
    (S : CyclicSkeinTrace Γ A) (proj : Γ →* W) (hsurj : Function.Surjective proj)
    (hinv : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ → S.trace g₁ = S.trace g₂) (g : Γ) :
    (descendRankTwoTrace S proj hsurj hinv).trace (proj g) = S.trace g :=
  hinv (Classical.choose (hsurj (proj g))) g (Classical.choose_spec (hsurj (proj g)))

end CyclicSweepFamily

end ExoticS4.SweepAlgebra
