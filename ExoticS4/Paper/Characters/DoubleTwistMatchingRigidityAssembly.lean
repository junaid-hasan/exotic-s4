/-
Paper X §§3.2–3.3 (Proposition 3.2): unified double-twist character-curve discriminant and
rational constancy, generic peripheral transcendence and abelian-branch specialization,
three-bar matching Weil Jacobian and Laurent/mixed-order regularity, and degree-36
matching-surface rigidity assembly.
-/
module

public import ExoticS4.Paper.Characters.DoubleTwist
public import ExoticS4.Paper.Characters.DoubleTwistCurve
public import ExoticS4.Paper.Characters.DoubleTwistDiscriminant
public import ExoticS4.Paper.Characters.DoubleTwistGeneric
public import ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation
public import ExoticS4.Paper.Characters.DoubleTwistRationalPoint
public import ExoticS4.Paper.Characters.DoubleTwistSpecialization
public import ExoticS4.Paper.Characters.Matching
public import ExoticS4.Paper.Characters.MatchingQuartic
public import ExoticS4.Paper.Characters.MatchingLaurent
public import ExoticS4.Paper.Characters.MatchingPlace
public import ExoticS4.Paper.Characters.MatchingFamily
public import ExoticS4.Paper.Characters.MatchingSpreading
public import ExoticS4.Paper.Characters.MatchingRigidity

/-!
# Double-Twist Character Curve & Three-Bar Matching Rigidity Assembly (Paper X §§3.2–3.3)

This module unifies fourteen character-variety and matching-surface leaves of Paper X §§3.2–3.3
(Proposition 3.2, lines 1035–1313) into four cohesive mathematical packages and a top-level
master assembly:

1. **Double-twist character curve, Chebyshev discriminant, and rational constancy
   (`DoubleTwistCurveDiscriminantPackage`):** bridges `DoubleTwist` (`w_eq_commutator`,
   `trace_commutator_eq`, `tr_w`, `relator_iff`, `curve_of_relation`, `relation_of_curve`,
   `limit_point`, `exists_pair`, `exists_representation`), `DoubleTwistDiscriminant`
   (`natDegree_chebyshevC`, `exists_squarefree_discriminant`), `DoubleTwistRationalPoint`
   (`exists_squarefree_model_point`, `remaining_coordinates_constant`,
   `rational_constant_of_natAbs`), and `DoubleTwistCurve` (`chebS_eq`,
   `DoubleTwist.rational_constant`, `doubleTwistCurve_rational_constant`,
   `doubleTwistCurve_rational_constant_neg`).
2. **Generic peripheral trace transcendence and abelian-branch specialization
   (`DoubleTwistGenericSpecializationPackage`):** bridges `DoubleTwistGeneric`
   (`transcendental_meridianTraceSq`, `transcendental_longitudeTrace`,
   `exists_generic_coordinates`), `DoubleTwistGenericRepresentation`
   (`tr_zpow_eq_chebyshevC`, `transcendental_tr_zpow`, `generic_peripheral_traces`,
   `generic_longitude_parameter_ne_zero`, `exists_generic_peripheral_representation`), and
   `DoubleTwistSpecialization` (`longitudeCoordinate`, `SpecializationBranch`,
   `exists_specializationBranch`, `transcendental_seriesParameter`,
   `exists_eigenvalue_of_trace`, `SpecializationBranch.realize`).
3. **Three-bar matching Weil Jacobian, binary quartic, Laurent bounds, and mixed-order
   regularity (`MatchingEllipticQuarticLaurentPackage`):** bridges `Matching` (`IsMatched`,
   `isMatched_of_representations`, `isMatched_param_iff`, `conic_factor`,
   `second_conic_factor`, `certificate_constants`, `matched_family_constant`, `weilJacobian`,
   `weilJacobian_isElliptic`, `weilJacobian_j`, `j_eq_moebius`, `j_degree_certified`),
   `MatchingQuartic` (`quarticAt`, `jInvariant`, `matchingQuartic`, `quarticAt_invI`,
   `quarticAt_invJ`, `matchingQuartic_disc_ne_zero`), `MatchingLaurent`
   (`matchingI`, `matchingJ`, `matchingI_natDegree_le`, `matchingJ_natDegree_le`,
   `eval_matchingI`, `eval_matchingJ`, `matchingI_J_of_degree`), and `MatchingPlace`
   (`matching_covariant_mixed_ord_nonneg`), including characteristic-zero base change of the
   certified `(2, 3, 1, 2)` degree-36 specialization to every characteristic-zero field.
4. **Transverse coefficient derivations, mixed-pole constancy, and degree-36 matching-surface
   rigidity (`MatchingSurfaceRigidityPackage`):** bridges `MatchingSpreading`
   (`transcendental_other_coordinate`, `exists_transverse_derivation`, `parameterDerivation`,
   `parameterDerivation_eq_zero_iff`, `coefficientDerivation`,
   `exists_transverse_coefficient_derivation`, `coordinates_constant_of_mixed_pole_test`),
   `MatchingFamily` (`eval_quarticAt`, `matching_family_embedding`,
   `matching_covariant_coordinates`, `algebraicIndependent_of_polynomial_test`,
   `constant_Z_of_constant_TU`, `matching_family_constant_of_mixed_pole_test`), and
   `MatchingRigidity` (`matching_family_constant_of_degree`).
5. **Top-level master assembly (`DoubleTwistMatchingRigidityMaster`):** connects all four
   packages across a pair of double-twist knot bars and the degree-36 three-bar matching locus,
   delivering both parametric and certified prime-pair versions of Paper X §§3.2–3.3 / Prop. 3.2.
-/

@[expose] public noncomputable section

open Matrix Polynomial TauCeti
open scoped IntermediateField PowerSeries MatrixGroups

namespace ExoticS4.Characters.DoubleTwistMatchingRigidityAssembly

universe u

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Double-Twist Character Curve, Chebyshev Discriminant & Rational Constancy -/

section DoubleTwistCurveDiscriminantSection

open ExoticS4.Characters.DoubleTwist

/-- A point `(s, t, c²)` on the irreducible locus of the double-twist character equations
(3.2)–(3.3) for twist exponent `n : ℤ` over a field `K`. -/
structure DoubleTwistPoint (K : Type*) [Field K] (n : ℤ) where
  /-- Word trace `s = tr w`. -/
  s : K
  /-- Meridian-product trace `t = tr (u v⁻¹)`. -/
  t : K
  /-- Squared meridian trace `c2 = c²`. -/
  c2 : K
  /-- Equation (3.2): `s = 2 + t² (t - 2) (t + 2 - c²)`. -/
  trace_eq : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2))
  /-- Equation (3.3): `S_{n-2}(s) = S_{n-1}(s) (1 - t (t - 1) (t + 2 - c²))`. -/
  relator_eq :
    (Chebyshev.S K (n - 2)).eval s =
      (Chebyshev.S K (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2))
  /-- Irreducibility condition `d₀ = (t - 2) (t + 2 - c²) ≠ 0`. -/
  irred : (t - 2) * (t + 2 - c2) ≠ 0

namespace DoubleTwistPoint

variable {K F : Type*} [Field K] [Field F] {n : ℤ}

/-- At an irreducible double-twist point, `S_{n-1}(s) ≠ 0`. -/
theorem S_ne_zero (P : DoubleTwistPoint K n) : (Chebyshev.S K (n - 1)).eval P.s ≠ 0 :=
  DoubleTwist.S_eval_ne_zero P.relator_eq

/-- At an irreducible double-twist point, `t ≠ 0`. -/
theorem t_ne_zero (P : DoubleTwistPoint K n) : P.t ≠ 0 :=
  DoubleTwist.t_ne_zero P.trace_eq P.relator_eq

/-- At an irreducible double-twist point, `t ≠ 2`. -/
theorem t_ne_two (P : DoubleTwistPoint K n) : P.t ≠ 2 :=
  fun h => P.irred (by simp [h])

/-- At an irreducible double-twist point, `t + 2 - c² ≠ 0`. -/
theorem factor_ne_zero (P : DoubleTwistPoint K n) : P.t + 2 - P.c2 ≠ 0 :=
  fun h => P.irred (by simp [h])

/-- At an irreducible double-twist point, `s ≠ 2`. -/
theorem s_ne_two (P : DoubleTwistPoint K n) : P.s ≠ 2 :=
  DoubleTwist.s_ne_two P.trace_eq P.relator_eq P.irred

/-- Passing from (3.2)–(3.3) to the reciprocal-trace curve equation (3.4). -/
theorem curve_equations (P : DoubleTwistPoint K n) :
    P.t⁻¹ ^ 2 - (1 + 2 * ((1 - (Chebyshev.S K (n - 2)).eval P.s /
      (Chebyshev.S K (n - 1)).eval P.s) / (P.s - 2))) * P.t⁻¹ +
      (1 - (Chebyshev.S K (n - 2)).eval P.s / (Chebyshev.S K (n - 1)).eval P.s) / (P.s - 2) = 0 ∧
    P.c2 = P.t + 2 - (P.s - 2) / (P.t ^ 2 * (P.t - 2)) :=
  DoubleTwist.curve_of_relation P.trace_eq P.relator_eq P.S_ne_zero P.s_ne_two

/-- Constructing an irreducible `DoubleTwistPoint` from a solution of equation (3.4) with
nondegenerate coordinates (`DoubleTwist.relation_of_curve`). -/
def ofCurve {s t c2 : K} (ht : t ≠ 0) (ht2 : t ≠ 2) (hs : s ≠ 2)
    (hS1 : (Chebyshev.S K (n - 1)).eval s ≠ 0)
    (hy : t⁻¹ ^ 2 - (1 + 2 * ((1 - (Chebyshev.S K (n - 2)).eval s /
      (Chebyshev.S K (n - 1)).eval s) / (s - 2))) * t⁻¹ +
      (1 - (Chebyshev.S K (n - 2)).eval s / (Chebyshev.S K (n - 1)).eval s) / (s - 2) = 0)
    (hc : c2 = t + 2 - (s - 2) / (t ^ 2 * (t - 2))) : DoubleTwistPoint K n :=
  have hrel := DoubleTwist.relation_of_curve ht ht2 hs hS1 hy hc
  { s := s
    t := t
    c2 := c2
    trace_eq := hrel.1
    relator_eq := hrel.2
    irred := fun hd => hs (by simpa [hd] using hrel.1) }

/-- Functorial pushforward of a `DoubleTwistPoint` along a field homomorphism. -/
def map (φ : K →+* F) (P : DoubleTwistPoint K n) : DoubleTwistPoint F n where
  s := φ P.s
  t := φ P.t
  c2 := φ P.c2
  trace_eq := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg φ P.trace_eq
  relator_eq := by
    have hS (j : ℤ) : φ ((Chebyshev.S K j).eval P.s) = (Chebyshev.S F j).eval (φ P.s) := by
      rw [← eval_map_apply, Chebyshev.map_S]
    simpa only [hS, map_mul, map_sub, map_add, map_one, map_ofNat] using congrArg φ P.relator_eq
  irred := by
    have h := (_root_.map_ne_zero φ).mpr P.irred
    simpa only [map_mul, map_sub, map_add, map_ofNat] using h

/-- Every irreducible `SL₂(K)` representation of the double-twist knot group `D(n)` yields a
`DoubleTwistPoint K n`. -/
def ofRepresentation {u v : SL₂ K} (huv : SL2.tr u = SL2.tr v)
    (hrel : DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v)
    (hirr : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2) : DoubleTwistPoint K n :=
  have hd : (SL2.tr (u * v⁻¹) - 2) * (SL2.tr (u * v⁻¹) + 2 - SL2.tr u ^ 2) ≠ 0 := by
    rw [← DoubleTwist.trace_commutator_eq rfl huv.symm]
    exact sub_ne_zero.mpr hirr
  have hne : u ≠ v := by
    rintro rfl
    apply hd
    simp
  { s := SL2.tr (DoubleTwist.w u v)
    t := SL2.tr (u * v⁻¹)
    c2 := SL2.tr u ^ 2
    trace_eq := DoubleTwist.tr_w rfl huv.symm
    relator_eq := (DoubleTwist.relator_iff rfl huv.symm hne n).mp hrel
    irred := hd }

/-- Realizing a `DoubleTwistPoint` as an irreducible `SL₂(K)` representation of `D(n)` given a
meridian eigenvalue `q` with `(q + q⁻¹)² = c²` (`DoubleTwist.exists_representation`), together
with the commutator form of `w` and the longitude trace formula. -/
theorem realize_representation (P : DoubleTwistPoint K n) {q : K} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1)
    (hqc : (q + q⁻¹) ^ 2 = P.c2) :
    ∃ u v : SL₂ K, u ≠ v ∧ SL2.tr u = q + q⁻¹ ∧ SL2.tr v = q + q⁻¹ ∧
      SL2.tr (u * v⁻¹) = P.t ∧ SL2.tr (DoubleTwist.w u v) = P.s ∧
      DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v ∧
      SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
      DoubleTwist.w u v = u * (u⁻¹ * v) ^ 2 * u⁻¹ * ((u⁻¹ * v) ^ 2)⁻¹ ∧
      SL2.tr (DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) =
        DoubleTwist.longitudeCoordinate n P.s P.t := by
  obtain ⟨u, v, huv, hu, hv, ht, hw, hrel⟩ :=
    DoubleTwist.exists_representation hq hq1 (hqc.symm ▸ P.trace_eq) (hqc.symm ▸ P.relator_eq)
  have hcomm : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
    intro h2
    have h := DoubleTwist.trace_commutator_eq hu hv
    rw [h2, sub_self, ht, hqc] at h
    exact P.irred h.symm
  have hlong : SL2.tr (DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) =
      DoubleTwist.longitudeCoordinate n P.s P.t := by
    rw [DoubleTwist.longitude_trace u v (hu.trans hv.symm) n, hw, ht]
    rfl
  exact ⟨u, v, huv, hu, hv, ht, hw, hrel, hcomm, DoubleTwist.w_eq_commutator u v, hlong⟩

/-- Over an algebraically closed field of characteristic zero, any `DoubleTwistPoint` with
`c² ≠ 4` realizes an irreducible `SL₂(K)` representation of `D(n)`. -/
theorem realize_of_algClosed [IsAlgClosed K] [CharZero K] (P : DoubleTwistPoint K n)
    (hc4 : P.c2 ≠ 4) :
    ∃ u v : SL₂ K, u ≠ v ∧ SL2.tr u = SL2.tr v ∧ SL2.tr u ^ 2 = P.c2 ∧
      SL2.tr (u * v⁻¹) = P.t ∧ SL2.tr (DoubleTwist.w u v) = P.s ∧
      DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v ∧
      SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
  obtain ⟨q, hq, hq1, hqc⟩ := exists_trace_parameter hc4
  obtain ⟨u, v, huv, hu, hv, ht, hw, hrel, hcomm, -, -⟩ := P.realize_representation hq hq1 hqc
  exact ⟨u, v, huv, hu.trans hv.symm, by rw [hu, hqc], ht, hw, hrel, hcomm⟩

/-- Constructing a `DoubleTwistPoint` for positive filling sign `n = 2p` from the `chebS`
formulation (`DoubleTwistCurve.chebS_eq`). -/
def ofChebSPos {K : Type} [Field K] {p : ℕ} (hp : 1 ≤ p) {s t c2 : K}
    (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hrel : chebS s (2 * p - 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) : DoubleTwistPoint K (2 * p) where
  s := s
  t := t
  c2 := c2
  trace_eq := hs
  relator_eq := by
    rw [chebS_eq, chebS_eq] at hrel
    have e : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
    rw [e] at hrel
    push_cast at hrel
    rw [show 2 * (p : ℤ) - 2 = 2 * p - 1 - 1 by ring]
    exact hrel
  irred := hirr

/-- Constructing a `DoubleTwistPoint` for negative filling sign `n = -2p` from the `chebS`
formulation (`DoubleTwistCurve.chebS_eq`). -/
def ofChebSNeg {K : Type} [Field K] {p : ℕ} {s t c2 : K}
    (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hrel : chebS s (2 * p + 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) : DoubleTwistPoint K (-(2 * p)) where
  s := s
  t := t
  c2 := c2
  trace_eq := hs
  relator_eq := by
    rw [chebS_eq, chebS_eq] at hrel
    push_cast at hrel
    rw [show -(2 * (p : ℤ)) - 2 = -(2 * p) - 2 by ring, Chebyshev.S_neg_sub_two,
      show -(2 * (p : ℤ)) - 1 = -(2 * p) - 1 by ring, Chebyshev.S_neg_sub_one]
    simp only [eval_neg]
    rw [show 2 * (p : ℤ) + 1 - 1 = 2 * p by ring] at hrel
    rw [hrel]
    ring
  irred := hirr

end DoubleTwistPoint

/-- Abelian limit-point characterization at `(s, t) = (2, 2)` (Paper X l.1106): relation (3.3)
uniquely determines `c² = 4 - 1 / (2n)`, which differs from both `0` and `4` in characteristic
zero for nonzero `n`. -/
theorem abelian_limit_point_properties {K : Type*} [Field K] [CharZero K] {n : ℤ} (hn : n ≠ 0)
    {c2 : K}
    (h33 : (Chebyshev.S K (n - 2)).eval 2 =
      (Chebyshev.S K (n - 1)).eval 2 * (1 - 2 * (2 - 1) * (2 + 2 - c2))) :
    2 * (n : K) * (4 - c2) = 1 ∧ c2 = 4 - 1 / (2 * (n : K)) ∧ c2 ≠ 4 ∧ c2 ≠ 0 := by
  have hlim := DoubleTwist.limit_point h33
  have hn' : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h2n : (2 : K) * (n : K) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have hc2 : c2 = 4 - 1 / (2 * (n : K)) := by
    field_simp [h2n]
    linear_combination -hlim
  have hc4 : c2 ≠ 4 := by
    intro h
    rw [h, sub_self, mul_zero] at hlim
    exact zero_ne_one hlim
  have hc0 : c2 ≠ 0 := by
    intro h
    rw [h, sub_zero] at hlim
    have h8 : (8 : K) * (n : K) = 1 := by linear_combination hlim
    have h8z : (8 : ℤ) * n = 1 := by exact_mod_cast h8
    omega
  exact ⟨hlim, hc2, hc4, hc0⟩

/-- Squarefree discriminant witness for the double-twist character curve (Paper X l.1068–1090),
bundling the Chebyshev degree formula (`natDegree_chebyshevC`) and the squarefree factorization
of the quadratic discriminant (`exists_squarefree_discriminant`). -/
structure SquarefreeDiscriminantWitness (k : Type*) [Field k] (n : ℤ) where
  /-- Square factor `g` removed from the discriminant. -/
  g : k[X]
  /-- Squarefree hyperelliptic branch polynomial `f`. -/
  f : k[X]
  /-- Nonvanishing of the removed square factor `g`. -/
  g_ne_zero : g ≠ 0
  /-- Squarefreeness of `f`. -/
  f_squarefree : Squarefree f
  /-- Lower bound `|n| ≤ deg f + 2`. -/
  degree_bound : n.natAbs ≤ f.natDegree + 2
  /-- Exact degree of the normalized power-trace polynomial `C_n`. -/
  chebC_degree : (Chebyshev.C k n).natDegree = n.natAbs
  /-- Discriminant factorization `((X - 2) S_{n-1})² + (C_n - (X - 2) S_{n-1})² = g² f`. -/
  disc_factorization :
    ((X - 2) * Chebyshev.S k (n - 1)) ^ 2 +
      (Chebyshev.C k n - (X - 2) * Chebyshev.S k (n - 1)) ^ 2 = g ^ 2 * f

namespace SquarefreeDiscriminantWitness

variable {k : Type*} [Field k] {n : ℤ}

/-- The squarefree branch polynomial `f` is nonzero. -/
theorem f_ne_zero (W : SquarefreeDiscriminantWitness k n) : W.f ≠ 0 :=
  W.f_squarefree.ne_zero

/-- For `|n| ≥ 5`, the squarefree hyperelliptic model has degree at least `3` (positive genus). -/
theorem degree_ge_three (W : SquarefreeDiscriminantWitness k n) (hn : 5 ≤ n.natAbs) :
    3 ≤ W.f.natDegree := by
  have := W.degree_bound
  omega

/-- For `|n| ≥ 10` (i.e. `|n| = 2p` with `p ≥ 5`), the squarefree model has degree at least `8`. -/
theorem degree_ge_eight (W : SquarefreeDiscriminantWitness k n) (hn : 10 ≤ n.natAbs) :
    8 ≤ W.f.natDegree := by
  have := W.degree_bound
  omega

/-- In characteristic zero, neither factor `g` nor `f` vanishes at the abelian point `s = 2`
because the discriminant evaluates to `4` there. -/
theorem eval_two_ne_zero [CharZero k] (W : SquarefreeDiscriminantWitness k n) :
    W.g.eval 2 ≠ 0 ∧ W.f.eval 2 ≠ 0 := by
  have he := congrArg (Polynomial.eval (2 : k)) W.disc_factorization
  simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_X, eval_ofNat, sub_self, zero_mul,
    zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, Chebyshev.C_eval_two] at he
  have h4 : (4 : k) ≠ 0 := by norm_num
  have hprod : W.g.eval 2 ^ 2 * W.f.eval 2 ≠ 0 := by
    rw [← he]
    norm_num
  exact ⟨fun hg => hprod (by simp [hg]), fun hf => hprod (by simp [hf])⟩

/-- Existence of a `SquarefreeDiscriminantWitness` over any algebraically closed field of
characteristic zero for every nonzero twist exponent `n`. -/
theorem exists_witness [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : n ≠ 0) :
    Nonempty (SquarefreeDiscriminantWitness k n) := by
  obtain ⟨g, f, hg, hf, hdeg, hfac⟩ := DoubleTwist.exists_squarefree_discriminant (k := k) hn
  exact ⟨⟨g, f, hg, hf, hdeg, DoubleTwist.natDegree_chebyshevC n, hfac⟩⟩

end SquarefreeDiscriminantWitness

/-- **Package 1 (`DoubleTwistCurveDiscriminantPackage`):** unified double-twist character-curve,
Chebyshev discriminant, squarefree hyperelliptic model, and rational constancy package
(Paper X §3.2, l.1035–1078, Node I.17). -/
structure DoubleTwistCurveDiscriminantPackage (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℤ) where
  /-- Size lower bound `|n| ≥ 5` guaranteeing positive genus of the smooth projective model. -/
  size_ge_five : 5 ≤ n.natAbs
  /-- Squarefree discriminant factorization witness and Chebyshev degree identity. -/
  discWitness : SquarefreeDiscriminantWitness k n
  /-- Forward passage from (3.2)–(3.3) to equation (3.4) over any field `K : Type u`. -/
  to_curve : ∀ {K : Type u} [Field K] (P : DoubleTwistPoint K n),
    P.t⁻¹ ^ 2 - (1 + 2 * ((1 - (Chebyshev.S K (n - 2)).eval P.s /
      (Chebyshev.S K (n - 1)).eval P.s) / (P.s - 2))) * P.t⁻¹ +
      (1 - (Chebyshev.S K (n - 2)).eval P.s / (Chebyshev.S K (n - 1)).eval P.s) / (P.s - 2) = 0 ∧
    P.c2 = P.t + 2 - (P.s - 2) / (P.t ^ 2 * (P.t - 2))
  /-- Realization of curve points as `SL₂(K)` representations (`exists_representation`). -/
  realize_point : ∀ {K : Type u} [Field K] (P : DoubleTwistPoint K n) {q : K},
    q ≠ 0 → q ^ 2 ≠ 1 → (q + q⁻¹) ^ 2 = P.c2 →
    ∃ u v : SL₂ K, u ≠ v ∧ SL2.tr u = q + q⁻¹ ∧ SL2.tr v = q + q⁻¹ ∧
      SL2.tr (u * v⁻¹) = P.t ∧ SL2.tr (DoubleTwist.w u v) = P.s ∧
      DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v
  /-- Every point with transcendental `s` lifts to a squarefree hyperelliptic model
  (`exists_squarefree_model_point`). -/
  squarefree_model_point : ∀ {K : Type u} [Field K] [Algebra k K] (P : DoubleTwistPoint K n),
    Transcendental k P.s →
    ∃ (f : k[X]) (y : K), Squarefree f ∧ n.natAbs ≤ f.natDegree + 2 ∧ y ^ 2 = aeval P.s f
  /-- Constancy of `s` forces constancy of `t` and `c²` (`remaining_coordinates_constant`). -/
  remaining_constant : ∀ (P : DoubleTwistPoint (RatFunc k) n) {s₀ : k},
    P.s = RatFunc.C s₀ → ∃ t₀ c₀ : k, P.t = RatFunc.C t₀ ∧ P.c2 = RatFunc.C c₀
  /-- Every `k(τ)`-point in the irreducible locus is constant (`rational_constant_of_natAbs`). -/
  rational_point_constant : ∀ (P : DoubleTwistPoint (RatFunc k) n),
    ∃ s₀ t₀ c₀ : k, P.s = RatFunc.C s₀ ∧ P.t = RatFunc.C t₀ ∧ P.c2 = RatFunc.C c₀

namespace DoubleTwistCurveDiscriminantPackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}

/-- The twist exponent `n` is nonzero. -/
theorem n_ne_zero (pkg : DoubleTwistCurveDiscriminantPackage k n) : n ≠ 0 := by
  intro h
  have := pkg.size_ge_five
  simp [h] at this

/-- Existence of `DoubleTwistCurveDiscriminantPackage k n` given `hn : 5 ≤ |n|` over an
algebraically closed field `k` of characteristic zero. -/
theorem exists_package (hn : 5 ≤ n.natAbs) :
    Nonempty (DoubleTwistCurveDiscriminantPackage k n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨W⟩ := SquarefreeDiscriminantWitness.exists_witness (k := k) hn0
  refine ⟨⟨hn, W, fun P => P.curve_equations, ?_, ?_, ?_, ?_⟩⟩
  · intro K _ P q hq hq1 hqc
    obtain ⟨u, v, huv, hu, hv, ht, hw, hrel, -, -, -⟩ := P.realize_representation hq hq1 hqc
    exact ⟨u, v, huv, hu, hv, ht, hw, hrel⟩
  · intro K _ _ P hs
    exact DoubleTwist.exists_squarefree_model_point hn0 hs P.trace_eq P.relator_eq P.irred
  · intro P s₀ hs₀
    exact DoubleTwist.remaining_coordinates_constant hs₀ P.trace_eq P.relator_eq P.irred
  · intro P
    exact DoubleTwist.rational_constant_of_natAbs hn P.trace_eq P.relator_eq P.irred

/-- For any irreducible `SL₂(k(τ))` representation of `D(n)` (`|n| ≥ 5`), all basic traces —
`tr w`, `tr (u v⁻¹)`, `(tr u)²`, `tr (v u)`, `tr [u, v]`, and the preferred longitude trace —
are constant rational functions in `k`. -/
theorem rational_representation_traces_constant (pkg : DoubleTwistCurveDiscriminantPackage k n)
    {u v : SL₂ (RatFunc k)} (huv : SL2.tr u = SL2.tr v)
    (hrel : DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v)
    (hirr : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2) :
    ∃ s₀ t₀ c₀ vu₀ comm₀ l₀ : k,
      SL2.tr (DoubleTwist.w u v) = RatFunc.C s₀ ∧
      SL2.tr (u * v⁻¹) = RatFunc.C t₀ ∧
      SL2.tr u ^ 2 = RatFunc.C c₀ ∧
      SL2.tr (v * u) = RatFunc.C vu₀ ∧
      SL2.tr (u * v * u⁻¹ * v⁻¹) = RatFunc.C comm₀ ∧
      SL2.tr (DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) = RatFunc.C l₀ := by
  let P := DoubleTwistPoint.ofRepresentation huv hrel hirr
  obtain ⟨s₀, t₀, c₀, hs, ht, hc⟩ := pkg.rational_point_constant P
  change SL2.tr (DoubleTwist.w u v) = RatFunc.C s₀ at hs
  change SL2.tr (u * v⁻¹) = RatFunc.C t₀ at ht
  change SL2.tr u ^ 2 = RatFunc.C c₀ at hc
  have hS (j : ℤ) : (Chebyshev.S (RatFunc k) j).eval (SL2.tr (DoubleTwist.w u v)) =
      RatFunc.C ((Chebyshev.S k j).eval s₀) := by
    rw [← Chebyshev.aeval_S (R := k), hs]
    exact aeval_algebraMap_apply_eq_algebraMap_eval s₀ _
  refine ⟨s₀, t₀, c₀, c₀ - t₀, 2 + (t₀ - 2) * (t₀ + 2 - c₀),
    DoubleTwist.longitudeCoordinate n s₀ t₀, hs, ht, hc, ?_, ?_, ?_⟩
  · rw [DoubleTwist.tr_mul_eq rfl huv.symm, hc, ht, map_sub]
  · have hcomm := DoubleTwist.trace_commutator_eq (u := u) (v := v) rfl huv.symm
    have hcomm' : SL2.tr (u * v * u⁻¹ * v⁻¹) =
        2 + (SL2.tr (u * v⁻¹) - 2) * (SL2.tr (u * v⁻¹) + 2 - SL2.tr u ^ 2) := by
      linear_combination hcomm
    rw [hcomm', ht, hc]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  · rw [DoubleTwist.longitude_trace u v huv n, hS, hs, ht]
    simp only [DoubleTwist.longitudeCoordinate, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Prime-exponent constancy in both filling conventions (`n = ±2p`, `p ≥ 5` prime), bridging
`doubleTwistCurve_rational_constant` and `doubleTwistCurve_rational_constant_neg`. -/
theorem prime_chebS_constancy {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (s t c2 : RatFunc k)
    (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) :
    (chebS s (2 * p - 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)) →
      ∃ a b c : k, s = RatFunc.C a ∧ t = RatFunc.C b ∧ c2 = RatFunc.C c) ∧
    (chebS s (2 * p + 1) = chebS s (2 * p) * (1 - t * (t - 1) * (t + 2 - c2)) →
      ∃ a b c : k, s = RatFunc.C a ∧ t = RatFunc.C b ∧ c2 = RatFunc.C c) :=
  ⟨fun hpos => doubleTwistCurve_rational_constant hp hp5 s t c2 hs hpos hirr,
   fun hneg => doubleTwistCurve_rational_constant_neg hp hp5 s t c2 hs hneg hirr⟩

/-- Signed prime-exponent package constructor: for any `p ≥ 5` and sign `n = 2p` or `n = -2p`,
builds `DoubleTwistCurveDiscriminantPackage k n` with `8 ≤ deg f`. -/
theorem exists_prime_package {p : ℕ} (hp5 : 5 ≤ p) {n : ℤ}
    (hn : n = 2 * p ∨ n = -(2 * p)) :
    ∃ pkg : DoubleTwistCurveDiscriminantPackage k n, 8 ≤ pkg.discWitness.f.natDegree := by
  have h10 : 10 ≤ n.natAbs := by
    rcases hn with rfl | rfl <;>
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
        show (2 : ℤ).natAbs = 2 by decide] <;> omega
  obtain ⟨pkg⟩ := exists_package (k := k) (n := n) (by omega)
  exact ⟨pkg, pkg.discWitness.degree_ge_eight h10⟩

end DoubleTwistCurveDiscriminantPackage

end DoubleTwistCurveDiscriminantSection

/-! ### 2. Generic Peripheral Trace Transcendence & Abelian-Branch Specialization -/

section DoubleTwistGenericSpecializationSection

open ExoticS4.Characters.DoubleTwist

/-- A generic irreducible `SL₂(K)` representation of the double-twist knot group `D(n)` over an
extension `K / k`, characterized by transcendence of the word trace `s = tr (w u v)`. -/
structure GenericPeripheralWitness (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℤ) where
  /-- First meridian generator `u ∈ SL₂(K)`. -/
  u : SL₂ K
  /-- Second meridian generator `v ∈ SL₂(K)`. -/
  v : SL₂ K
  /-- Common meridian trace `tr u = tr v`. -/
  same_meridian_trace : SL2.tr u = SL2.tr v
  /-- Knot-group relator `wⁿ u w⁻ⁿ = v`. -/
  relator : DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v
  /-- Transcendence of the word trace `s = tr (w u v)` over `k`. -/
  transcendental_word : Transcendental k (SL2.tr (DoubleTwist.w u v))

namespace GenericPeripheralWitness

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℤ}

/-- The word trace of a generic witness differs from `2`. -/
theorem word_trace_ne_two (W : GenericPeripheralWitness k K n) :
    SL2.tr (DoubleTwist.w W.u W.v) ≠ 2 := by
  intro h
  exact W.transcendental_word
    (by rw [h]; simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := K) (2 : k)))

/-- Every generic witness is irreducible: `tr [u, v] ≠ 2`. -/
theorem commutator_ne_two (W : GenericPeripheralWitness k K n) :
    SL2.tr (W.u * W.v * W.u⁻¹ * W.v⁻¹) ≠ 2 := by
  intro h2
  have h32 := DoubleTwist.tr_w (u := W.u) (v := W.v) rfl W.same_meridian_trace.symm
  have hcomm := DoubleTwist.trace_commutator_eq (u := W.u) (v := W.v) rfl
    W.same_meridian_trace.symm
  rw [h2, sub_self] at hcomm
  rw [← hcomm, mul_zero, add_zero] at h32
  exact W.word_trace_ne_two h32

/-- The two meridian generators of a generic witness are distinct. -/
theorem u_ne_v (W : GenericPeripheralWitness k K n) : W.u ≠ W.v := by
  intro h
  apply W.commutator_ne_two
  simp [h]

/-- Promotion of a `GenericPeripheralWitness` into a `DoubleTwistPoint K n`. -/
def toDoubleTwistPoint (W : GenericPeripheralWitness k K n) : DoubleTwistPoint K n :=
  DoubleTwistPoint.ofRepresentation W.same_meridian_trace W.relator W.commutator_ne_two

/-- The trace of any integer power `m` of the preferred longitude equals the normalized Chebyshev
polynomial `C_m` evaluated at `longitudeCoordinate`. -/
theorem longitude_zpow_trace_eq (W : GenericPeripheralWitness k K n) (m : ℤ) :
    SL2.tr ((DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n) ^ m) =
      (Chebyshev.C K m).eval
        (DoubleTwist.longitudeCoordinate n (SL2.tr (DoubleTwist.w W.u W.v))
          (SL2.tr (W.u * W.v⁻¹))) := by
  rw [DoubleTwist.tr_zpow_eq_chebyshevC,
    DoubleTwist.longitude_trace W.u W.v W.same_meridian_trace n]
  rfl

variable [IsAlgClosed k] [CharZero k]

/-- Transcendence of both the squared meridian trace and every nonzero power of the preferred
longitude (`DoubleTwist.generic_peripheral_traces`). -/
theorem peripheral_traces_transcendental (W : GenericPeripheralWitness k K n)
    (hn : 5 ≤ n.natAbs) :
    Transcendental k (SL2.tr W.u ^ 2) ∧
    ∀ m : ℤ, m ≠ 0 →
      Transcendental k (SL2.tr ((DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n) ^ m)) :=
  DoubleTwist.generic_peripheral_traces hn W.same_meridian_trace W.relator W.transcendental_word

/-- The meridian trace `tr u` itself is transcendental over `k`. -/
theorem meridian_trace_transcendental (W : GenericPeripheralWitness k K n) (hn : 5 ≤ n.natAbs) :
    Transcendental k (SL2.tr W.u) := by
  intro halg
  exact (W.peripheral_traces_transcendental hn).1 (halg.pow 2)

/-- The preferred longitude trace `tr (w(v,u)ⁿ w(u,v)ⁿ)` is transcendental over `k`. -/
theorem longitude_trace_transcendental (W : GenericPeripheralWitness k K n) (hn : 5 ≤ n.natAbs) :
    Transcendental k (SL2.tr (DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n)) := by
  simpa only [zpow_one] using (W.peripheral_traces_transcendental hn).2 1 one_ne_zero

/-- Nonvanishing of the meridian denominator `(tr u)² - 4` and the longitude parameter `h` of
(3.5) for every nonzero power `m` (`DoubleTwist.generic_longitude_parameter_ne_zero`). -/
theorem longitude_parameter_ne_zero (W : GenericPeripheralWitness k K n) (hn : 5 ≤ n.natAbs)
    {m : ℤ} (hm : m ≠ 0) :
    SL2.tr W.u ^ 2 ≠ 4 ∧
    (SL2.tr ((DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n) ^ m) ^ 2 - 4) /
      (SL2.tr W.u ^ 2 - 4) ≠ 0 :=
  DoubleTwist.generic_longitude_parameter_ne_zero hn hm W.same_meridian_trace W.relator
    W.transcendental_word

/-- Over an algebraically closed ambient field `K`, a generic witness has a meridian eigenvalue
`q ∈ K×` with `q² ≠ 1` and `q + q⁻¹ = tr u` (`exists_eigenvalue_of_trace`). -/
theorem exists_meridian_eigenvalue [IsAlgClosed K] (W : GenericPeripheralWitness k K n)
    (hn : 5 ≤ n.natAbs) :
    ∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = SL2.tr W.u := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact DoubleTwist.exists_eigenvalue_of_trace (W.longitude_parameter_ne_zero hn one_ne_zero).1

/-- Every generic witness produces a point on a squarefree hyperelliptic model of degree at least
`|n| - 2`, connecting Section 2 back to Section 1. -/
theorem exists_squarefree_model (W : GenericPeripheralWitness k K n) (hn : 5 ≤ n.natAbs) :
    ∃ (f : k[X]) (y : K), Squarefree f ∧ n.natAbs ≤ f.natDegree + 2 ∧
      y ^ 2 = aeval (SL2.tr (DoubleTwist.w W.u W.v)) f := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let P := W.toDoubleTwistPoint
  exact DoubleTwist.exists_squarefree_model_point hn0 W.transcendental_word
    P.trace_eq P.relator_eq P.irred

/-- Existence of a `GenericPeripheralWitness` with any prescribed transcendental word trace `s`
in an algebraically closed ambient field `K` (`exists_generic_peripheral_representation`). -/
theorem exists_with_word_trace [IsAlgClosed K] (hn : 5 ≤ n.natAbs) {s : K}
    (hs : Transcendental k s) :
    ∃ W : GenericPeripheralWitness k K n, SL2.tr (DoubleTwist.w W.u W.v) = s := by
  obtain ⟨u, v, huv, hw, hrel, -, -, -⟩ :=
    DoubleTwist.exists_generic_peripheral_representation (k := k) (K := K) hn hs
  exact ⟨⟨u, v, huv, hrel, hw ▸ hs⟩, hw⟩

end GenericPeripheralWitness

/-- Realization of a formal abelian specialization branch `DoubleTwist.SpecializationBranch k n m`
along an injective `k`-algebra embedding `φ : k⟦X⟧ →ₐ[k] K` into an algebraically closed field. -/
structure AbelianSpecializationRealization (k K : Type*) [Field k] [Field K] [Algebra k K]
    (n m : ℤ) where
  /-- The underlying `k⟦X⟧` formal branch through `(s, t) = (2, 2)`. -/
  branch : DoubleTwist.SpecializationBranch k n m
  /-- Injective `k`-algebra embedding of formal power series into `K`. -/
  embed : k⟦X⟧ →ₐ[k] K
  /-- Injectivity of the embedding. -/
  embed_injective : Function.Injective embed
  /-- Realized first meridian `u ∈ SL₂(K)`. -/
  u : SL₂ K
  /-- Realized second meridian `v ∈ SL₂(K)`. -/
  v : SL₂ K
  /-- Meridian trace of `u` equals the embedded formal meridian coordinate. -/
  tr_u_eq : SL2.tr u = embed branch.c
  /-- Meridian trace of `v` equals the embedded formal meridian coordinate. -/
  tr_v_eq : SL2.tr v = embed branch.c
  /-- Word trace equals the embedded formal parameter `2 + X`. -/
  tr_w_eq : SL2.tr (DoubleTwist.w u v) = embed (2 + PowerSeries.X)
  /-- Double-twist relator `wⁿ u w⁻ⁿ = v`. -/
  relator : DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v
  /-- Irreducibility of the generic fiber representation. -/
  commutator_ne_two : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2
  /-- Realization of the longitude parameter `h` of (3.5). -/
  longitude_param_eq :
    (SL2.tr ((DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) ^ m) ^ 2 - 4) /
      (SL2.tr u ^ 2 - 4) = embed branch.h
  /-- Nonvanishing of the generic longitude parameter. -/
  longitude_param_ne_zero : embed branch.h ≠ 0

namespace AbelianSpecializationRealization

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℤ}

/-- The realized generic fiber promotes to a `GenericPeripheralWitness k K n`. -/
def toGenericPeripheralWitness (R : AbelianSpecializationRealization k K n m) :
    GenericPeripheralWitness k K n where
  u := R.u
  v := R.v
  same_meridian_trace := R.tr_u_eq.trans R.tr_v_eq.symm
  relator := R.relator
  transcendental_word := by
    rw [R.tr_w_eq]
    exact (TauCeti.transcendental_algHom_iff R.embed R.embed_injective).mpr
      DoubleTwist.transcendental_seriesParameter

/-- The formal branch specializes at `X = 0` to the abelian limit identity
`2n (4 - c(0)²) = 1`, `t(0) = 2`, `h(0) = 0`, and `l(0) = 2`. -/
theorem specialization_at_zero [CharZero k] (R : AbelianSpecializationRealization k K n m)
    (hn : n ≠ 0) :
    PowerSeries.constantCoeff R.branch.t = 2 ∧
    (PowerSeries.constantCoeff R.branch.c) ^ 2 = 4 - 1 / (2 * (n : k)) ∧
    2 * (n : k) * (4 - (PowerSeries.constantCoeff R.branch.c) ^ 2) = 1 ∧
    PowerSeries.constantCoeff R.branch.h = 0 ∧
    PowerSeries.constantCoeff
      (DoubleTwist.longitudeCoordinate n (2 + PowerSeries.X) R.branch.t) = 2 := by
  have hn' : (n : k) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h2n : (2 : k) * (n : k) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have hlim : 2 * (n : k) * (4 - (PowerSeries.constantCoeff R.branch.c) ^ 2) = 1 := by
    rw [R.branch.c_zero_sq]
    field_simp [h2n]
    ring
  have hl : PowerSeries.constantCoeff
      (DoubleTwist.longitudeCoordinate n (2 + PowerSeries.X) R.branch.t) = 2 := by
    simp [DoubleTwist.longitudeCoordinate, map_ofNat]
  exact ⟨R.branch.t_zero, R.branch.c_zero_sq, hlim, R.branch.h_zero, hl⟩

/-- Because `h(0) = 0` while `embed h ≠ 0`, the formal longitude parameter `branch.h` is
nonzero and nonconstant in `k⟦X⟧`. -/
theorem branch_h_ne_zero_and_nonconstant (R : AbelianSpecializationRealization k K n m) :
    R.branch.h ≠ 0 ∧ ∀ a : k, R.branch.h ≠ PowerSeries.C a := by
  refine ⟨fun h0 => R.longitude_param_ne_zero (by simp [h0]), fun a ha => ?_⟩
  have h0 : a = 0 := by
    have := congrArg (PowerSeries.constantCoeff (R := k)) ha
    simpa [R.branch.h_zero] using this.symm
  rw [h0, map_zero] at ha
  exact R.longitude_param_ne_zero (by simp [ha])

/-- Realizing a given formal `SpecializationBranch` along any injective embedding
`φ : k⟦X⟧ →ₐ[k] K` (`SpecializationBranch.realize`). -/
theorem exists_of_branch [CharZero k] [IsAlgClosed k] [IsAlgClosed K]
    (b : DoubleTwist.SpecializationBranch k n m) (hn : 5 ≤ n.natAbs) (hm : m ≠ 0)
    (φ : k⟦X⟧ →ₐ[k] K) (hφ : Function.Injective φ) :
    ∃ R : AbelianSpecializationRealization k K n m, R.branch = b ∧ R.embed = φ := by
  obtain ⟨u, v, hu, hv, hw, hrel, hcomm, hH, hH0⟩ := b.realize hn hm φ hφ
  exact ⟨⟨b, φ, hφ, u, v, hu, hv, hw, hrel, hcomm, hH, hH0⟩, rfl, rfl⟩

end AbelianSpecializationRealization

/-- **Package 2 (`DoubleTwistGenericSpecializationPackage`):** unified generic peripheral trace
transcendence, generic representation realization, and abelian-branch specialization package
(Paper X §3.2, l.1079–1110, Node I.18). -/
structure DoubleTwistGenericSpecializationPackage (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (n m : ℤ) where
  /-- Size lower bound `5 ≤ |n|`. -/
  size_ge_five : 5 ≤ n.natAbs
  /-- Nonzero longitude power `m ≠ 0`. -/
  m_ne_zero : m ≠ 0
  /-- Formal `k⟦X⟧` specialization branch through `(s, t) = (2, 2)`. -/
  branch : DoubleTwist.SpecializationBranch k n m
  /-- The word-trace parameter `2 + X ∈ k⟦X⟧` is transcendental over `k`. -/
  transcendental_param : Transcendental k (2 + PowerSeries.X : k⟦X⟧)
  /-- Squared meridian trace transcendence at generic points (`transcendental_meridianTraceSq`). -/
  meridian_sq_transcendental : ∀ {K : Type u} [Field K] [Algebra k K] (P : DoubleTwistPoint K n),
    Transcendental k P.s → Transcendental k P.c2
  /-- Longitude trace transcendence at generic points (`transcendental_longitudeTrace`). -/
  longitude_transcendental : ∀ {K : Type u} [Field K] [Algebra k K] (P : DoubleTwistPoint K n),
    Transcendental k P.s → Transcendental k (DoubleTwist.longitudeCoordinate n P.s P.t)
  /-- Existence of a generic `SL₂(K)` representation with any prescribed transcendental word trace
  (`exists_generic_peripheral_representation`). -/
  exists_generic_representation : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {s : K},
    Transcendental k s →
    ∃ W : GenericPeripheralWitness k K n, SL2.tr (DoubleTwist.w W.u W.v) = s
  /-- Realization of the formal abelian specialization branch over any algebraically closed
  ambient field containing `k⟦X⟧` (`SpecializationBranch.realize`). -/
  realize_branch : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (φ : k⟦X⟧ →ₐ[k] K), Function.Injective φ →
    ∃ R : AbelianSpecializationRealization k K n m, R.branch = branch ∧ R.embed = φ

namespace DoubleTwistGenericSpecializationPackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℤ}

/-- Existence of `DoubleTwistGenericSpecializationPackage k n m` given `hn : 5 ≤ |n|` and
`hm : m ≠ 0` over an algebraically closed field `k` of characteristic zero. -/
theorem exists_package (hn : 5 ≤ n.natAbs) (hm : m ≠ 0) :
    Nonempty (DoubleTwistGenericSpecializationPackage k n m) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨b⟩ := DoubleTwist.exists_specializationBranch (k := k) hn0 m
  refine ⟨⟨hn, hm, b, DoubleTwist.transcendental_seriesParameter, ?_, ?_, ?_, ?_⟩⟩
  · intro K _ _ P hs
    exact DoubleTwist.transcendental_meridianTraceSq hn hs P.trace_eq P.relator_eq P.irred
  · intro K _ _ P hs
    exact DoubleTwist.transcendental_longitudeTrace hn hs P.trace_eq P.relator_eq P.irred
  · intro K _ _ _ s hs
    exact GenericPeripheralWitness.exists_with_word_trace hn hs
  · intro K _ _ _ φ hφ
    exact AbelianSpecializationRealization.exists_of_branch b hn hm φ hφ

/-- Realizing the package's abelian branch in any universe yields simultaneously:
(a) specialization at `X = 0` to `(t, c², h) = (2, 4 - 1/(2n), 0)`,
(b) a generic `SL₂(K)` representation with transcendental meridian trace `tr u` and
transcendental `m`-th longitude power trace, and
(c) a nonzero longitude parameter `h = φ branch.h` together with a meridian eigenvalue `q`. -/
theorem realize_branch_full_properties (pkg : DoubleTwistGenericSpecializationPackage k n m)
    {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (φ : k⟦X⟧ →ₐ[k] K) (hφ : Function.Injective φ) :
    ∃ R : AbelianSpecializationRealization k K n m,
      R.branch = pkg.branch ∧
      R.embed = φ ∧
      PowerSeries.constantCoeff pkg.branch.t = 2 ∧
      (PowerSeries.constantCoeff pkg.branch.c) ^ 2 = 4 - 1 / (2 * (n : k)) ∧
      PowerSeries.constantCoeff pkg.branch.h = 0 ∧
      Transcendental k (SL2.tr R.u) ∧
      Transcendental k (SL2.tr R.u ^ 2) ∧
      Transcendental k (SL2.tr ((DoubleTwist.w R.v R.u ^ n * DoubleTwist.w R.u R.v ^ n) ^ m)) ∧
      (∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = SL2.tr R.u) := by
  obtain ⟨R, hRb, hRφ⟩ := AbelianSpecializationRealization.exists_of_branch pkg.branch
    pkg.size_ge_five pkg.m_ne_zero φ hφ
  let W := R.toGenericPeripheralWitness
  have htr := W.peripheral_traces_transcendental pkg.size_ge_five
  refine ⟨R, hRb, hRφ, pkg.branch.t_zero, pkg.branch.c_zero_sq, pkg.branch.h_zero,
    W.meridian_trace_transcendental pkg.size_ge_five, htr.1, htr.2 m pkg.m_ne_zero,
    W.exists_meridian_eigenvalue pkg.size_ge_five⟩

end DoubleTwistGenericSpecializationPackage

end DoubleTwistGenericSpecializationSection

/-! ### 3. Three-Bar Matching: Weil Jacobian, Binary Quartic, Laurent & Mixed-Order Regularity -/

section MatchingEllipticQuarticLaurentSection

open ExoticS4.Characters ExoticS4.Characters.External

/-- Nondegenerate matching parameters `(q, Q, h, H')` for the two knot-bar conics of
Proposition 3.2 (Paper X §3.3, l.1171–1177). -/
structure MatchingParameters (k : Type*) [Field k] where
  /-- First knot-bar meridian eigenvalue `q`. -/
  q : k
  /-- Second knot-bar meridian eigenvalue `Q`. -/
  Q : k
  /-- First knot-bar longitude parameter `h`. -/
  h : k
  /-- Second knot-bar longitude parameter `H'`. -/
  H' : k
  /-- `q ≠ 0`. -/
  q_ne_zero : q ≠ 0
  /-- `q² ≠ 1` (two distinct points at infinity on the first conic). -/
  q_sq_ne_one : q ^ 2 ≠ 1
  /-- `Q ≠ 0`. -/
  Q_ne_zero : Q ≠ 0
  /-- `Q² ≠ 1` (two distinct points at infinity on the second conic). -/
  Q_sq_ne_one : Q ^ 2 ≠ 1
  /-- `h ≠ 0`. -/
  h_ne_zero : h ≠ 0
  /-- `H' ≠ 0`. -/
  H'_ne_zero : H' ≠ 0

namespace MatchingParameters

variable {k : Type*} [Field k]

/-- The certified specialization `(q, Q, h, H') = (2, 3, 1, 2)` in any field with `2 ≠ 0, 3 ≠ 0`. -/
def certified (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : MatchingParameters k where
  q := 2
  Q := 3
  h := 1
  H' := 2
  q_ne_zero := h2
  q_sq_ne_one := Certificate.two_sq_ne_one h3
  Q_ne_zero := h3
  Q_sq_ne_one := Certificate.three_sq_ne_one h2
  h_ne_zero := one_ne_zero
  H'_ne_zero := h2

/-- Pushforward of `MatchingParameters` along a field homomorphism `φ : k →+* F`. -/
def map {F : Type*} [Field F] (φ : k →+* F) (P : MatchingParameters k) : MatchingParameters F where
  q := φ P.q
  Q := φ P.Q
  h := φ P.h
  H' := φ P.H'
  q_ne_zero := (_root_.map_ne_zero φ).mpr P.q_ne_zero
  q_sq_ne_one := fun h => P.q_sq_ne_one (φ.injective (by simpa only [map_pow, map_one] using h))
  Q_ne_zero := (_root_.map_ne_zero φ).mpr P.Q_ne_zero
  Q_sq_ne_one := fun h => P.Q_sq_ne_one (φ.injective (by simpa only [map_pow, map_one] using h))
  h_ne_zero := (_root_.map_ne_zero φ).mpr P.h_ne_zero
  H'_ne_zero := (_root_.map_ne_zero φ).mpr P.H'_ne_zero

/-- The first-conic constants `x₀, y₀, b` satisfy the cleared relations of `conic_factor`. -/
theorem conic_constants (P : MatchingParameters k) (h2 : (2 : k) ≠ 0) :
    2 * Certificate.y₀ P.q P.h = (P.q + P.q⁻¹) * Certificate.x₀ P.q P.h ∧
    P.h * Certificate.x₀ P.q P.h * (4 - (P.q + P.q⁻¹) ^ 2) = 2 ∧
    P.h * Certificate.b P.q P.h = Certificate.x₀ P.q P.h - 2 -
      P.h * (Certificate.x₀ P.q P.h ^ 2 + Certificate.y₀ P.q P.h ^ 2 +
        (P.q + P.q⁻¹) ^ 2 - (P.q + P.q⁻¹) * Certificate.x₀ P.q P.h *
        Certificate.y₀ P.q P.h - 4) :=
  certificate_constants h2 P.q_ne_zero P.q_sq_ne_one P.h_ne_zero

/-- On the conic parametrization `(T, U)`, the matching system `IsMatched` is equivalent to the
binary-quartic double cover `(U Z)² = (quarticAt ...).dehomogenize.eval U`. -/
theorem isMatched_iff_quartic (P : MatchingParameters k) (h2 : (2 : k) ≠ 0)
    {T U Z : k} (hT : T ≠ 0) (hU : U ≠ 0) :
    IsMatched (Certificate.tr P.q) P.h (Certificate.tr P.Q) P.H'
      (Certificate.x P.q P.h T) (Certificate.y P.q P.h T)
      (Certificate.X P.q P.Q P.h P.H' T U) (Certificate.Y P.q P.Q P.h P.H' T U) Z ↔
    (U * Z) ^ 2 = (External.quarticAt P.q P.Q P.h P.H' T).dehomogenize.eval U := by
  rw [External.eval_quarticAt]
  exact isMatched_param_iff h2 P.q_ne_zero P.q_sq_ne_one P.Q_ne_zero P.Q_sq_ne_one
    P.h_ne_zero P.H'_ne_zero hT hU

/-- Every polynomial family `(x, y, X, Y, Z) ∈ k[τ]⁵` on the affine line satisfying `IsMatched`
with smooth nondegenerate conics (`b ≠ 0` and nondegenerate second conic) is constant
(`matched_family_constant`, Paper X Prop. 3.2(3), l.1307–1311). -/
theorem affine_line_family_constant (P : MatchingParameters k) (h2 : (2 : k) ≠ 0)
    (hb : Certificate.b P.q P.h ≠ 0) {x y X Y Z : k[X]}
    (hm : IsMatched (C (P.q + P.q⁻¹)) (C P.h) (C (P.Q + P.Q⁻¹)) (C P.H') x y X Y Z)
    (hB : y ≠ C (2 + P.H' * ((P.Q + P.Q⁻¹) ^ 2 - 4))) :
    ∃ x₁ y₁ X₁ Y₁ Z₁ : k,
      x = C x₁ ∧ y = C y₁ ∧ X = C X₁ ∧ Y = C Y₁ ∧ Z = C Z₁ := by
  obtain ⟨r1, r2, r3⟩ := P.conic_constants h2
  exact matched_family_constant h2 P.q_ne_zero P.q_sq_ne_one P.Q_ne_zero P.Q_sq_ne_one
    P.h_ne_zero P.H'_ne_zero r1 r2 r3 hb hm hB

end MatchingParameters

/-- Parameters `(q, Q, h, H')` over a field `k` lying in the degree-36 locus of the matching
`j`-invariant (Paper X §3.3, l.1229–1252). -/
structure Degree36MatchingData (k : Type*) [Field k] where
  /-- First meridian eigenvalue `q`. -/
  q : k
  /-- Second meridian eigenvalue `Q`. -/
  Q : k
  /-- First longitude parameter `h`. -/
  h : k
  /-- Second longitude parameter `H'`. -/
  H' : k
  /-- Degree-36 condition on `jInvariant q Q h H' ∈ k(T)`. -/
  j_degree_eq_36 :
    max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36

namespace Degree36MatchingData

variable {k : Type*} [Field k]

/-- The generic binary quartic `F_T(U)` over `k(T)`. -/
def quartic (D : Degree36MatchingData k) : BinaryQuartic (RatFunc k) :=
  External.matchingQuartic D.q D.Q D.h D.H'

/-- The `j`-invariant rational function `j(T) ∈ k(T)`. -/
def jFunc (D : Degree36MatchingData k) : RatFunc k :=
  External.jInvariant D.q D.Q D.h D.H'

/-- The generic binary quartic has nonzero discriminant (`matchingQuartic_disc_ne_zero`). -/
theorem quartic_disc_ne_zero (D : Degree36MatchingData k) : D.quartic.disc ≠ 0 :=
  External.matchingQuartic_disc_ne_zero D.j_degree_eq_36

/-- The quadratic invariant `I` of the generic matching quartic is nonzero. -/
theorem invI_ne_zero (D : Degree36MatchingData k) : D.quartic.invI ≠ 0 := by
  intro hz
  have hI : D.quartic.invI =
      Certificate.invI (RatFunc.C D.q) (RatFunc.C D.Q) (RatFunc.C D.h) (RatFunc.C D.H')
        RatFunc.X :=
    External.quarticAt_invI ..
  rw [hI] at hz
  have hj : External.jInvariant D.q D.Q D.h D.H' = 0 := by
    simp [External.jInvariant, hz]
  have hdeg := D.j_degree_eq_36
  simp [hj, RatFunc.num_zero, RatFunc.denom_zero] at hdeg

/-- The cubic invariant `J₄` of the generic matching quartic is nonzero. -/
theorem invJ_ne_zero (D : Degree36MatchingData k) : D.quartic.invJ ≠ 0 := by
  intro hz
  have hI0 := D.invI_ne_zero
  have hI : D.quartic.invI =
      Certificate.invI (RatFunc.C D.q) (RatFunc.C D.Q) (RatFunc.C D.h) (RatFunc.C D.H')
        RatFunc.X :=
    External.quarticAt_invI ..
  have hJ : D.quartic.invJ =
      Certificate.invJ (RatFunc.C D.q) (RatFunc.C D.Q) (RatFunc.C D.h) (RatFunc.C D.H')
        RatFunc.X :=
    External.quarticAt_invJ ..
  rw [hI] at hI0
  rw [hJ] at hz
  have hj : External.jInvariant D.q D.Q D.h D.H' = RatFunc.C 1728 := by
    unfold External.jInvariant
    rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
    by_cases h4 : (4 : RatFunc k) = 0
    · simp only [h4, zero_mul, mul_zero, div_zero, map_ofNat]
      linear_combination -432 * h4
    · rw [mul_div_cancel_right₀ _ (mul_ne_zero h4 (pow_ne_zero 3 hI0))]
      exact (map_ofNat RatFunc.C 1728).symm
  have hdeg := D.j_degree_eq_36
  simp [hj, RatFunc.num_C, RatFunc.denom_C] at hdeg

/-- In characteristic zero, `4 I³ - J₄² ≠ 0` for the generic matching quartic. -/
theorem four_invI_cube_sub_invJ_sq_ne_zero [CharZero k] (D : Degree36MatchingData k) :
    4 * D.quartic.invI ^ 3 - D.quartic.invJ ^ 2 ≠ 0 := by
  rw [← TauCeti.BinaryQuartic.disc_relation]
  exact mul_ne_zero (by norm_num) D.quartic_disc_ne_zero

/-- The Weil Jacobian elliptic curve of the generic matching quartic over `k(T)` is elliptic
(`weilJacobian_isElliptic`). -/
theorem jacobian_isElliptic [CharZero k] (D : Degree36MatchingData k) :
    (weilJacobian D.quartic.invI D.quartic.invJ).IsElliptic :=
  weilJacobian_isElliptic (by norm_num) D.four_invI_cube_sub_invJ_sq_ne_zero

/-- The `j`-invariant of the Weil Jacobian coincides with `External.jInvariant` and with the
Möbius transformation `6912 / (4 - J₄² / I³)` (`weilJacobian_j`, `j_eq_moebius`). -/
theorem jacobian_j_eq_jInvariant_and_moebius [CharZero k] (D : Degree36MatchingData k) :
    haveI := D.jacobian_isElliptic
    (weilJacobian D.quartic.invI D.quartic.invJ).j = D.jFunc ∧
    D.jFunc = 6912 / (4 - D.quartic.invJ ^ 2 / D.quartic.invI ^ 3) := by
  have := D.jacobian_isElliptic
  have hj := weilJacobian_j (I := D.quartic.invI) (J := D.quartic.invJ)
    (by norm_num) D.four_invI_cube_sub_invJ_sq_ne_zero
  have hI : D.quartic.invI =
      Certificate.invI (RatFunc.C D.q) (RatFunc.C D.Q) (RatFunc.C D.h) (RatFunc.C D.H')
        RatFunc.X :=
    External.quarticAt_invI ..
  have hJ : D.quartic.invJ =
      Certificate.invJ (RatFunc.C D.q) (RatFunc.C D.Q) (RatFunc.C D.h) (RatFunc.C D.H')
        RatFunc.X :=
    External.quarticAt_invJ ..
  have hmoeb := j_eq_moebius (J := D.quartic.invJ) D.invI_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hj, hI, hJ]
    rfl
  · rw [← hmoeb, hI, hJ]
    rfl

/-- Degree bounds, coprimality, and degree saturation of the cleared Laurent representatives
`matchingI` and `matchingJ` (`matchingI_natDegree_le`, `matchingJ_natDegree_le`,
`matchingI_J_of_degree`). -/
theorem laurent_invariants_summary (D : Degree36MatchingData k) :
    (External.matchingI D.q D.Q D.h D.H').natDegree ≤ 12 ∧
    (External.matchingJ D.q D.Q D.h D.H').natDegree ≤ 18 ∧
    IsCoprime (External.matchingI D.q D.Q D.h D.H') (External.matchingJ D.q D.Q D.h D.H') ∧
    ((External.matchingI D.q D.Q D.h D.H').natDegree = 12 ∨
      (External.matchingJ D.q D.Q D.h D.H').natDegree = 18) :=
  ⟨External.matchingI_natDegree_le D.q D.Q D.h D.H',
   External.matchingJ_natDegree_le D.q D.Q D.h D.H',
   External.matchingI_J_of_degree D.j_degree_eq_36⟩

/-- Auxiliary numerator degree bounds for the finite-chart Laurent clearing
(Paper X l.1229–1233). -/
theorem laurent_numerator_degree_bounds (D : Degree36MatchingData k) :
    (∀ i : Fin 2, (External.conicNumerator D.q D.h i).natDegree ≤ 2) ∧
    (External.conicANumerator D.q D.h).natDegree ≤ 4 ∧
    (External.conicBNumerator D.q D.Q D.h D.H').natDegree ≤ 2 ∧
    (External.middleNumerator D.q D.Q D.h D.H').natDegree ≤ 6 :=
  ⟨External.conicNumerator_degree D.q D.h, External.conicANumerator_degree D.q D.h,
   External.conicBNumerator_degree D.q D.Q D.h D.H',
   External.middleNumerator_degree D.q D.Q D.h D.H'⟩

/-- Field-extension evaluation identities `matchingI(t) = t⁶ I(t)` and `matchingJ(t) = t⁹ J₄(t)`
away from `t = 0` (`eval_matchingI`, `eval_matchingJ`). -/
theorem eval_laurent_invariants (D : Degree36MatchingData k) {F : Type*} [Field F] (φ : k →+* F)
    {t : F} (ht : t ≠ 0) :
    (External.matchingI D.q D.Q D.h D.H').eval₂ φ t =
      t ^ 6 * Certificate.invI (φ D.q) (φ D.Q) (φ D.h) (φ D.H') t ∧
    (External.matchingJ D.q D.Q D.h D.H').eval₂ φ t =
      t ^ 9 * Certificate.invJ (φ D.q) (φ D.Q) (φ D.h) (φ D.H') t :=
  ⟨External.eval_matchingI φ D.q D.Q D.h D.H' ht, External.eval_matchingJ φ D.q D.Q D.h D.H' ht⟩

/-- Mixed-order regularity at every place `P : Place L F` whose two derivations preserve the local
ring (`matching_covariant_mixed_ord_nonneg`, Paper X l.1257–1265). -/
theorem covariant_mixed_ord_nonneg [IsAlgClosed k] (D : Degree36MatchingData k)
    {L F : Type*} [Field L] [Field F] [Algebra k L] [Algebra L F] [Algebra k F]
    [IsScalarTower k L F] [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y i j : F}
    (ht : Transcendental k t)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    (hi : i ≠ 0) (hj : j ≠ 0) (hΔ : 4 * i ^ 3 - j ^ 2 ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j))
    (hI : i = Certificate.invI (algebraMap k F D.q) (algebraMap k F D.Q)
      (algebraMap k F D.h) (algebraMap k F D.H') t)
    (hJ : j = Certificate.invJ (algebraMap k F D.q) (algebraMap k F D.Q)
      (algebraMap k F D.h) (algebraMap k F D.H') t) :
    0 ≤ P.ord (mixedDerivation d c t x / y) :=
  External.matching_covariant_mixed_ord_nonneg P d c D.j_degree_eq_36 ht hd hc hi hj hΔ hy
    hcurve hI hJ

/-- The certified specialization `(q, Q, h, H') = (2, 3, 1, 2)` over `ℚ`, bridged directly from
`Matching.j_degree_certified`. -/
def certifiedRat : Degree36MatchingData ℚ where
  q := 2
  Q := 3
  h := 1
  H' := 2
  j_degree_eq_36 := by
    have hcert := j_degree_certified
    have heq : External.jInvariant (2 : ℚ) 3 1 2 =
        1728 * (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3) /
          (4 * Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3 -
            Certificate.invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2) := by
      simp only [External.jInvariant, map_ofNat, map_one]
    rw [heq, hcert.1]
    exact max_eq_left hcert.2

/-- Base change of the certified `(2, 3, 1, 2)` degree-36 specialization to EVERY field `k` of
characteristic zero, proving `deg num = 36`, `deg denom ≤ 36`, and `max = 36` in `k(T)`. -/
theorem j_degree_certified_charZero (k : Type*) [Field k] [CharZero k] :
    (External.jInvariant (2 : k) 3 1 2).num.natDegree = 36 ∧
    (External.jInvariant (2 : k) 3 1 2).denom.natDegree ≤ 36 ∧
    max (External.jInvariant (2 : k) 3 1 2).num.natDegree
      (External.jInvariant (2 : k) 3 1 2).denom.natDegree = 36 := by
  obtain ⟨-, -, hdi, hdj, hcopQ, -, -, -⟩ := Certificate.certificate_char_zero
  let φ : ℚ →+* k := algebraMap ℚ k
  have hφ : Function.Injective φ := φ.injective
  let iK : k[X] := Certificate.iQ.map φ
  let jK : k[X] := Certificate.jQ.map φ
  have h2 : (2 : k) ≠ 0 := by norm_num
  have h3 : (3 : k) ≠ 0 := by norm_num
  have hi : ExoticS4.ListPoly.ofList k Certificate.iZ = C (Certificate.Di : k) * iK := by
    have h1 := congrArg (Polynomial.map φ) Certificate.ofList_iZ_rat
    simpa only [ExoticS4.ListPoly.ofList_map, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_natCast, map_natCast, iK] using h1
  have hj : ExoticS4.ListPoly.ofList k Certificate.jZ = C (Certificate.Dj : k) * jK := by
    have h1 := congrArg (Polynomial.map φ) Certificate.ofList_jZ_rat
    simpa only [ExoticS4.ListPoly.ofList_map, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_natCast, map_natCast, jK] using h1
  have hI : (RatFunc.X : RatFunc k) ^ 6 * Certificate.invI 2 3 1 2 RatFunc.X =
      algebraMap k[X] (RatFunc k) iK :=
    Certificate.X_pow_mul_invI h2 h3 hi
  have hJ : (RatFunc.X : RatFunc k) ^ 9 * Certificate.invJ 2 3 1 2 RatFunc.X =
      algebraMap k[X] (RatFunc k) jK :=
    Certificate.X_pow_mul_invJ h2 h3 hj
  have hdiK : iK.natDegree = 12 := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ, hdi]
  have hdjK : jK.natDegree = 18 := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ, hdj]
  have hcopK : IsCoprime iK jK := hcopQ.map (Polynomial.mapRingHom φ)
  have hne := Certificate.four_invI_cube_sub_invJ_sq_ne_zero h2 h3 hi hj hcopK hdiK
  set I := Certificate.invI 2 3 1 2 (RatFunc.X : RatFunc k)
  set J := Certificate.invJ 2 3 1 2 (RatFunc.X : RatFunc k)
  have hX : (RatFunc.X : RatFunc k) ^ 18 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : algebraMap k[X] (RatFunc k) (6912 * iK ^ 3) =
      RatFunc.X ^ 18 * (1728 * (4 * I ^ 3)) := by
    rw [map_mul, map_pow, ← hI, map_ofNat]
    ring
  have e2 : algebraMap k[X] (RatFunc k) (4 * iK ^ 3 - jK ^ 2) =
      RatFunc.X ^ 18 * (4 * I ^ 3 - J ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← hI, ← hJ, map_ofNat]
    ring
  have e : External.jInvariant (2 : k) 3 1 2 =
      algebraMap k[X] (RatFunc k) (6912 * iK ^ 3) /
        algebraMap k[X] (RatFunc k) (4 * iK ^ 3 - jK ^ 2) := by
    have hdef : External.jInvariant (2 : k) 3 1 2 =
        1728 * (4 * I ^ 3) / (4 * I ^ 3 - J ^ 2) := by
      simp only [External.jInvariant, map_ofNat, map_one, I, J]
    rw [hdef, e1, e2, mul_div_mul_left _ _ hX]
  have hq : 4 * iK ^ 3 - jK ^ 2 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at e2
    exact mul_ne_zero hX hne e2.symm
  have hcop : IsCoprime (6912 * iK ^ 3) (4 * iK ^ 3 - jK ^ 2) := by
    have hu : IsUnit (6912 : k[X]) := by
      rw [← C_ofNat]
      exact isUnit_C.mpr (IsUnit.mk0 _ (by norm_num))
    rw [isCoprime_mul_unit_left_left hu]
    have h0 : IsCoprime (iK ^ 3) (-jK ^ 2) := (hcopK.pow (m := 3) (n := 2)).neg_right
    have := h0.add_mul_left_right 4
    convert this using 1
    ring
  obtain ⟨hnum, hden⟩ := Certificate.natDegree_num_denom_of_isCoprime hcop hq
  rw [e, hnum, hden]
  have hnum36 : (6912 * iK ^ 3).natDegree = 36 := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num), natDegree_pow, hdiK]
  have hden36 : (4 * iK ^ 3 - jK ^ 2).natDegree ≤ 36 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← C_ofNat, natDegree_C_mul (by norm_num), natDegree_pow, hdiK]
    · rw [natDegree_pow, hdjK]
  exact ⟨hnum36, hden36, by rw [hnum36]; exact max_eq_left hden36⟩

/-- The certified degree-36 matching datum `(q, Q, h, H') = (2, 3, 1, 2)` over ANY field `k` of
characteristic zero. -/
def certifiedCharZero (k : Type*) [Field k] [CharZero k] : Degree36MatchingData k where
  q := 2
  Q := 3
  h := 1
  H' := 2
  j_degree_eq_36 := (j_degree_certified_charZero k).2.2

end Degree36MatchingData

/-- **Package 3 (`MatchingEllipticQuarticLaurentPackage`):** unified three-bar matching Weil
Jacobian, binary quartic nonsingularity, Möbius `j`-invariant degree 36, Laurent invariant
bounds/coprimality, and mixed-order regularity package (Paper X §3.3, l.1118–1265). -/
structure MatchingEllipticQuarticLaurentPackage (k : Type u) [Field k] [CharZero k] where
  /-- Degree-36 matching parameters `(q, Q, h, H')`. -/
  degreeData : Degree36MatchingData k
  /-- Nonvanishing of the generic binary quartic discriminant (`matchingQuartic_disc_ne_zero`). -/
  quartic_disc_ne_zero : degreeData.quartic.disc ≠ 0
  /-- Nonvanishing of the Weierstrass discriminant `4 I³ - J₄²`. -/
  weierstrass_disc_ne_zero : 4 * degreeData.quartic.invI ^ 3 - degreeData.quartic.invJ ^ 2 ≠ 0
  /-- Ellipticity of the Weil Jacobian curve (`weilJacobian_isElliptic`). -/
  jacobian_elliptic : (weilJacobian degreeData.quartic.invI degreeData.quartic.invJ).IsElliptic
  /-- Identification of the Weil Jacobian `j`-invariant with `jInvariant` and the Möbius formula
  (`weilJacobian_j`, `j_eq_moebius`). -/
  jacobian_j_moebius :
    haveI := jacobian_elliptic
    (weilJacobian degreeData.quartic.invI degreeData.quartic.invJ).j = degreeData.jFunc ∧
    degreeData.jFunc = 6912 / (4 - degreeData.quartic.invJ ^ 2 / degreeData.quartic.invI ^ 3)
  /-- Coprimality, degree bounds, and saturation of the finite-chart Laurent representatives
  (`matchingI_natDegree_le`, `matchingJ_natDegree_le`, `matchingI_J_of_degree`). -/
  laurent_bounds :
    (External.matchingI degreeData.q degreeData.Q degreeData.h degreeData.H').natDegree ≤ 12 ∧
    (External.matchingJ degreeData.q degreeData.Q degreeData.h degreeData.H').natDegree ≤ 18 ∧
    IsCoprime (External.matchingI degreeData.q degreeData.Q degreeData.h degreeData.H')
      (External.matchingJ degreeData.q degreeData.Q degreeData.h degreeData.H') ∧
    ((External.matchingI degreeData.q degreeData.Q degreeData.h degreeData.H').natDegree = 12 ∨
      (External.matchingJ degreeData.q degreeData.Q degreeData.h degreeData.H').natDegree = 18)
  /-- Mixed-order regularity of covariant differentials at every place
  (`matching_covariant_mixed_ord_nonneg`). -/
  mixed_ord_regular : ∀ [IsAlgClosed k] {L F : Type u} [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y i j : F},
    Transcendental k t →
    (∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f)) →
    (∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f)) →
    i ≠ 0 → j ≠ 0 → 4 * i ^ 3 - j ^ 2 ≠ 0 → y ≠ 0 →
    y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j) →
    i = Certificate.invI (algebraMap k F degreeData.q) (algebraMap k F degreeData.Q)
      (algebraMap k F degreeData.h) (algebraMap k F degreeData.H') t →
    j = Certificate.invJ (algebraMap k F degreeData.q) (algebraMap k F degreeData.Q)
      (algebraMap k F degreeData.h) (algebraMap k F degreeData.H') t →
    0 ≤ P.ord (mixedDerivation d c t x / y)

namespace MatchingEllipticQuarticLaurentPackage

variable {k : Type u} [Field k] [CharZero k]

/-- Construct `MatchingEllipticQuarticLaurentPackage` from any `Degree36MatchingData k`. -/
def ofDegree36 (D : Degree36MatchingData k) : MatchingEllipticQuarticLaurentPackage k where
  degreeData := D
  quartic_disc_ne_zero := D.quartic_disc_ne_zero
  weierstrass_disc_ne_zero := D.four_invI_cube_sub_invJ_sq_ne_zero
  jacobian_elliptic := D.jacobian_isElliptic
  jacobian_j_moebius := D.jacobian_j_eq_jInvariant_and_moebius
  laurent_bounds := D.laurent_invariants_summary
  mixed_ord_regular := fun {_} {_} {_} _ _ _ _ _ _ _ P d c _ _ _ _ _ ht hd hc hi hj hΔ hy hcv
    hI hJ => D.covariant_mixed_ord_nonneg P d c ht hd hc hi hj hΔ hy hcv hI hJ

/-- The certified `(2, 3, 1, 2)` elliptic-quartic-Laurent package over any field `k` of
characteristic zero. -/
def certified (k : Type u) [Field k] [CharZero k] : MatchingEllipticQuarticLaurentPackage k :=
  ofDegree36 (Degree36MatchingData.certifiedCharZero k)

/-- Matched `SL₂` representations of the three bars (two knot bars and handle bar 45) produce a
solution of `IsMatched`, linking `isMatched_of_representations` directly to the conic/quartic
parametrization (`isMatched_param_iff`). -/
theorem matched_representations_to_quartic {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    (a b lam a' b' lam' g₁ g₂ : SL₂ R) (α β α' β' : R)
    (hlam : (lam : Matrix (Fin 2) (Fin 2) R) =
      α • (1 : Matrix (Fin 2) (Fin 2) R) +
        β • ((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R)))
    (hlam' : (lam' : Matrix (Fin 2) (Fin 2) R) =
      α' • (1 : Matrix (Fin 2) (Fin 2) R) +
        β' • ((a' : Matrix (Fin 2) (Fin 2) R) * (b' : Matrix (Fin 2) (Fin 2) R)))
    (h0 : SL2.tr (a * lam * a⁻¹ * lam⁻¹) = SL2.tr a) (h0' : SL2.tr g₂ = SL2.tr a)
    (h1 : SL2.tr (a' * lam' * a'⁻¹ * lam'⁻¹) = SL2.tr b)
    (h2' : SL2.tr g₁ = SL2.tr a')
    (h3 : SL2.tr (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = SL2.tr b')
    (P : MatchingParameters R) {T U : R} (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : SL2.tr (a * b) = Certificate.tr P.q) (hh : β ^ 2 = P.h)
    (hC : SL2.tr (a' * b') = Certificate.tr P.Q) (hH' : β' ^ 2 = P.H')
    (hx : SL2.tr a = Certificate.x P.q P.h T) (hy : SL2.tr b = Certificate.y P.q P.h T)
    (hX : SL2.tr a' = Certificate.X P.q P.Q P.h P.H' T U)
    (hY : SL2.tr b' = Certificate.Y P.q P.Q P.h P.H' T U) :
    (U * (2 * SL2.tr (g₁ * g₂) - SL2.tr a' * SL2.tr a)) ^ 2 =
      (External.quarticAt P.q P.Q P.h P.H' T).dehomogenize.eval U := by
  have hm := isMatched_of_representations a b lam a' b' lam' g₁ g₂ α β α' β'
    hlam hlam' h0 h0' h1 h2' h3
  rw [hc, hh, hC, hH', hx, hy, hX, hY] at hm
  rw [hx, hX]
  exact (P.isMatched_iff_quartic h2 hT hU).mp hm

end MatchingEllipticQuarticLaurentPackage

end MatchingEllipticQuarticLaurentSection

/-! ### 4. Transverse Coefficient Derivations, Mixed-Pole Test & Matching-Surface Rigidity -/

section MatchingSurfaceRigiditySection

open ExoticS4.Characters ExoticS4.Characters.External

/-- A rational family `(t, u, z) ∈ L(τ)³` on the matching surface over base parameters
`(q, Q, h, H') ∈ k⁴` whose first two coordinates pass the polynomial algebraic-independence test
(Paper X §3.3, l.1253–1265, 1308–1309). -/
structure MatchingRationalFamily (k L : Type*) [Field k] [Field L] [Algebra k L]
    (q Q h H' : k) where
  /-- First conic multiplicative coordinate `t ∈ L(τ)`. -/
  t : RatFunc L
  /-- Second conic multiplicative coordinate `u ∈ L(τ)`. -/
  u : RatFunc L
  /-- Handle-bar Fricke discriminant coordinate `z ∈ L(τ)`. -/
  z : RatFunc L
  /-- Polynomial independence test on `(t, u)` over `k`. -/
  poly_indep : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
    MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![t, u] P ≠ 0
  /-- The matching surface double-cover equation `(u z)² = F_t(u)`. -/
  surface_eq : (u * z) ^ 2 =
    (External.quarticAt (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
      (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') t).dehomogenize.eval u

namespace MatchingRationalFamily

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {q Q h H' : k}

/-- The coordinate pair `(t, u)` is algebraically independent over `k`
(`algebraicIndependent_of_polynomial_test`). -/
theorem algebraicIndependent (F : MatchingRationalFamily k L q Q h H') :
    AlgebraicIndependent k ![F.t, F.u] :=
  External.algebraicIndependent_of_polynomial_test F.poly_indep

/-- The first coordinate `t` is transcendental over `k` (hence nonzero). -/
theorem transcendental_t (F : MatchingRationalFamily k L q Q h H') : Transcendental k F.t :=
  F.algebraicIndependent.transcendental 0

/-- The second coordinate `u` is transcendental over `k` (hence nonzero). -/
theorem transcendental_u (F : MatchingRationalFamily k L q Q h H') : Transcendental k F.u :=
  F.algebraicIndependent.transcendental 1

/-- Each coordinate is transcendental over the subfield generated by the other
(`transcendental_other_coordinate`). -/
theorem transcendental_each_over_other (F : MatchingRationalFamily k L q Q h H') :
    Transcendental k⟮F.t⟯ F.u ∧ Transcendental k⟮F.u⟯ F.t := by
  have h1 := transcendental_other_coordinate (v := ![F.t, F.u]) F.algebraicIndependent
    (by decide : (0 : Fin 2) ≠ 1)
  have h2 := transcendental_other_coordinate (v := ![F.t, F.u]) F.algebraicIndependent
    (by decide : (1 : Fin 2) ≠ 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  exact ⟨h1, h2⟩

/-- Construct a `MatchingRationalFamily` from `IsMatched` on the conic parametrization over
`RatFunc L` (`isMatched_param_iff`). -/
def ofIsMatched (P : MatchingParameters k) (h2 : (2 : RatFunc L) ≠ 0)
    {t u z : RatFunc L}
    (htu : ∀ Q : MvPolynomial (Fin 2) k, Q ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![t, u] Q ≠ 0)
    (hm : IsMatched (Certificate.tr (algebraMap k (RatFunc L) P.q))
      (algebraMap k (RatFunc L) P.h)
      (Certificate.tr (algebraMap k (RatFunc L) P.Q))
      (algebraMap k (RatFunc L) P.H')
      (Certificate.x (algebraMap k (RatFunc L) P.q) (algebraMap k (RatFunc L) P.h) t)
      (Certificate.y (algebraMap k (RatFunc L) P.q) (algebraMap k (RatFunc L) P.h) t)
      (Certificate.X (algebraMap k (RatFunc L) P.q) (algebraMap k (RatFunc L) P.Q)
        (algebraMap k (RatFunc L) P.h) (algebraMap k (RatFunc L) P.H') t u)
      (Certificate.Y (algebraMap k (RatFunc L) P.q) (algebraMap k (RatFunc L) P.Q)
        (algebraMap k (RatFunc L) P.h) (algebraMap k (RatFunc L) P.H') t u) z) :
    MatchingRationalFamily k L P.q P.Q P.h P.H' :=
  have hind := External.algebraicIndependent_of_polynomial_test htu
  have hφ : Function.Injective (algebraMap k (RatFunc L)) := (algebraMap k (RatFunc L)).injective
  have hq0 : algebraMap k (RatFunc L) P.q ≠ 0 := (_root_.map_ne_zero _).mpr P.q_ne_zero
  have hq1 : algebraMap k (RatFunc L) P.q ^ 2 ≠ 1 :=
    fun h => P.q_sq_ne_one (hφ (by simpa only [map_pow, map_one] using h))
  have hQ0 : algebraMap k (RatFunc L) P.Q ≠ 0 := (_root_.map_ne_zero _).mpr P.Q_ne_zero
  have hQ1 : algebraMap k (RatFunc L) P.Q ^ 2 ≠ 1 :=
    fun h => P.Q_sq_ne_one (hφ (by simpa only [map_pow, map_one] using h))
  have hh0 : algebraMap k (RatFunc L) P.h ≠ 0 := (_root_.map_ne_zero _).mpr P.h_ne_zero
  have hH0 : algebraMap k (RatFunc L) P.H' ≠ 0 := (_root_.map_ne_zero _).mpr P.H'_ne_zero
  have ht0 : t ≠ 0 := (hind.transcendental 0).ne_zero
  have hu0 : u ≠ 0 := (hind.transcendental 1).ne_zero
  { t := t
    u := u
    z := z
    poly_indep := htu
    surface_eq := by
      rw [External.eval_quarticAt]
      exact (isMatched_param_iff h2 hq0 hq1 hQ0 hQ1 hh0 hH0 ht0 hu0).mp hm }

/-- On the degree-36 locus, the matching function field embeds into `RatFunc L` sending the
generators to `(t, u, u z)` (`matching_family_embedding`). -/
theorem functionField_embedding (F : MatchingRationalFamily k L q Q h H')
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    let f := External.matchingQuartic q Q h H'
    ∃ e : QuarticFiber.FunctionField f →ₐ[k] RatFunc L,
      Function.Injective e ∧
      e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f)
        (RatFunc.C RatFunc.X)) = F.t ∧
      e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f) RatFunc.X) = F.u ∧
      e (QuarticFiber.root f) = F.u * F.z :=
  External.matching_family_embedding hdeg F.algebraicIndependent F.surface_eq

/-- On the degree-36 locus in characteristic zero, the covariant Weierstrass coordinates `(x, y)`
lie in `RatFunc L` and satisfy `D x / y = (2 / 3 / (u z)) * D u` for every derivation killing `t`
(`matching_covariant_coordinates`). -/
theorem covariant_weierstrass_point [CharZero k] (F : MatchingRationalFamily k L q Q h H')
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    let i := Certificate.invI (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
      (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t
    let j := Certificate.invJ (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
      (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t
    F.u * F.z ≠ 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ 4 * i ^ 3 - j ^ 2 ≠ 0 ∧
    ∃ x y : RatFunc L, y ≠ 0 ∧ y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j) ∧
      ∀ D : Derivation k (RatFunc L) (RatFunc L),
        D F.t = 0 → D x / y = (2 / 3 / (F.u * F.z)) * D F.u :=
  External.matching_covariant_coordinates hdeg F.algebraicIndependent F.surface_eq

/-- If either coordinate `t` or `u` has nonzero parameter derivative, there exists a coefficient
derivation `δ : Derivation k L L` with nonzero mixed Jacobian
(`exists_transverse_coefficient_derivation`). -/
theorem exists_transverse_coeff_derivation [CharZero k] (F : MatchingRationalFamily k L q Q h H')
    (hD : parameterDerivation L F.t ≠ 0 ∨ parameterDerivation L F.u ≠ 0) :
    ∃ δ : Derivation k L L,
      parameterDerivation L F.t * coefficientDerivation δ F.u -
        parameterDerivation L F.u * coefficientDerivation δ F.t ≠ 0 :=
  exists_transverse_coefficient_derivation F.algebraicIndependent hD

/-- Constancy from the mixed-pole regularity test
(`matching_family_constant_of_mixed_pole_test`). -/
theorem constant_of_mixed_pole_test [CharZero k] [CharZero L]
    (F : MatchingRationalFamily k L q Q h H') {g : RatFunc L} (hg : g ≠ 0)
    (hregular : ∀ δ : Derivation k L L,
      let b := g * (parameterDerivation L F.t * coefficientDerivation δ F.u -
        parameterDerivation L F.u * coefficientDerivation δ F.t)
      (∀ (p : L[X]) (hp : Irreducible p), 0 ≤ (Place.adicOfIrreducible hp).ord b) ∧
        0 ≤ (Place.infty L).ord (RatFunc.X ^ 2 * b)) :
    ∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀ :=
  External.matching_family_constant_of_mixed_pole_test F.poly_indep F.surface_eq hg hregular

/-- **Matching-surface rigidity (Paper X Prop. 3.2, l.1253–1265, 1308–1309):** on the degree-36
locus over an algebraically closed field of characteristic zero, every algebraically independent
rational family `(t, u, z)` on the matching surface is constant
(`matching_family_constant_of_degree`). -/
theorem constant_of_degree36 [IsAlgClosed k] [CharZero k]
    (F : MatchingRationalFamily k L q Q h H')
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    ∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀ :=
  External.matching_family_constant_of_degree hdeg F.poly_indep F.surface_eq

/-- Equivalently, all three rational parameter derivatives `d/dτ` vanish on the degree-36 locus
(`parameterDerivation_eq_zero_iff`). -/
theorem param_derivatives_zero_of_degree36 [IsAlgClosed k] [CharZero k]
    (F : MatchingRationalFamily k L q Q h H')
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    parameterDerivation L F.t = 0 ∧ parameterDerivation L F.u = 0 ∧
      parameterDerivation L F.z = 0 := by
  have : CharZero L := Algebra.charZero_of_charZero k L
  obtain ⟨t₀, u₀, z₀, ht, hu, hz⟩ := F.constant_of_degree36 hdeg
  exact ⟨(parameterDerivation_eq_zero_iff L F.t).mpr ⟨t₀, ht⟩,
    (parameterDerivation_eq_zero_iff L F.u).mpr ⟨u₀, hu⟩,
    (parameterDerivation_eq_zero_iff L F.z).mpr ⟨z₀, hz⟩⟩

/-- On the degree-36 locus, all five conic-parametrized matching traces `(x, y, X, Y, Z)` of the
three-bar system are constant rational functions in `RatFunc L`. -/
theorem matched_conic_traces_constant_of_degree36 [IsAlgClosed k] [CharZero k]
    (F : MatchingRationalFamily k L q Q h H')
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    ∃ x₀ y₀ X₀ Y₀ Z₀ : L,
      Certificate.x (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) h) F.t =
        RatFunc.C x₀ ∧
      Certificate.y (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) h) F.t =
        RatFunc.C y₀ ∧
      Certificate.X (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t F.u = RatFunc.C X₀ ∧
      Certificate.Y (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t F.u = RatFunc.C Y₀ ∧
      F.z = RatFunc.C Z₀ := by
  obtain ⟨t₀, u₀, z₀, ht, hu, hz⟩ := F.constant_of_degree36 hdeg
  let qL := algebraMap k L q
  let QL := algebraMap k L Q
  let hL := algebraMap k L h
  let HL := algebraMap k L H'
  have hmap (a : k) : algebraMap k (RatFunc L) a = RatFunc.C (algebraMap k L a) := by
    rw [IsScalarTower.algebraMap_apply k L (RatFunc L), RatFunc.algebraMap_eq_C]
  have hxy (i : Fin 2) :
      Certificate.xy (RatFunc.C qL) (RatFunc.C hL) (RatFunc.C t₀) i =
        RatFunc.C (Certificate.xy qL hL t₀ i) := by
    fin_cases i <;>
      simp [Certificate.xy, Certificate.x₀, Certificate.y₀, Certificate.b, Certificate.tr,
        External.map_inv_matrix_entry, map_ofNat]
  have hx : Certificate.x (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) h) F.t =
      RatFunc.C (Certificate.x qL hL t₀) := by
    rw [hmap, hmap, ht]
    exact hxy 0
  have hy : Certificate.y (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) h) F.t =
      RatFunc.C (Certificate.y qL hL t₀) := by
    rw [hmap, hmap, ht]
    exact hxy 1
  have hB : Certificate.B (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
      (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t =
      RatFunc.C (Certificate.B qL QL hL HL t₀) := by
    unfold Certificate.B
    rw [hy, hmap, hmap]
    simp [Certificate.tr, qL, QL, hL, HL, map_ofNat]
  have hXY (i : Fin 2) :
      Certificate.XY (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') F.t F.u i =
        RatFunc.C (Certificate.XY qL QL hL HL t₀ u₀ i) := by
    unfold Certificate.XY
    rw [hB, hu, hmap Q]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, External.map_inv_matrix_entry, QL]
  exact ⟨Certificate.x qL hL t₀, Certificate.y qL hL t₀,
    Certificate.XY qL QL hL HL t₀ u₀ 0, Certificate.XY qL QL hL HL t₀ u₀ 1, z₀,
    hx, hy, hXY 0, hXY 1, hz⟩

end MatchingRationalFamily

/-- **Package 4 (`MatchingSurfaceRigidityPackage`):** unified transverse coefficient derivations,
mixed-pole constancy criteria, function-field embedding, covariant Weierstrass differential, and
degree-36 matching-surface rigidity theorem (Paper X §§3.2–3.3 / Prop. 3.2). -/
structure MatchingSurfaceRigidityPackage (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] where
  /-- Degree-36 matching datum `(q, Q, h, H')`. -/
  degreeData : Degree36MatchingData k
  /-- Transverse coefficient derivation existence (`exists_transverse_coefficient_derivation`). -/
  transverse_derivation : ∀ {L : Type u} [Field L] [Algebra k L] {t u : RatFunc L},
    AlgebraicIndependent k ![t, u] →
    (parameterDerivation L t ≠ 0 ∨ parameterDerivation L u ≠ 0) →
    ∃ δ : Derivation k L L,
      parameterDerivation L t * coefficientDerivation δ u -
        parameterDerivation L u * coefficientDerivation δ t ≠ 0
  /-- Mixed-pole test forces constancy of independent coordinates
  (`coordinates_constant_of_mixed_pole_test`). -/
  coordinates_constant_of_mixed_pole : ∀ {L : Type u} [Field L] [Algebra k L] [CharZero L]
    {t u g : RatFunc L}, AlgebraicIndependent k ![t, u] → g ≠ 0 →
    (∀ δ : Derivation k L L,
      let b := g * (parameterDerivation L t * coefficientDerivation δ u -
        parameterDerivation L u * coefficientDerivation δ t)
      (∀ (p : L[X]) (hp : Irreducible p), 0 ≤ (Place.adicOfIrreducible hp).ord b) ∧
        0 ≤ (Place.infty L).ord (RatFunc.X ^ 2 * b)) →
    ∃ t₀ u₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀
  /-- Mixed-pole test forces constancy of the entire matching-surface family
  (`matching_family_constant_of_mixed_pole_test`). -/
  family_constant_of_mixed_pole : ∀ {L : Type u} [Field L] [Algebra k L] [CharZero L]
    (F : MatchingRationalFamily k L degreeData.q degreeData.Q degreeData.h degreeData.H')
    {g : RatFunc L}, g ≠ 0 →
    (∀ δ : Derivation k L L,
      let b := g * (parameterDerivation L F.t * coefficientDerivation δ F.u -
        parameterDerivation L F.u * coefficientDerivation δ F.t)
      (∀ (p : L[X]) (hp : Irreducible p), 0 ≤ (Place.adicOfIrreducible hp).ord b) ∧
        0 ≤ (Place.infty L).ord (RatFunc.X ^ 2 * b)) →
    ∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀
  /-- Degree-36 matching-surface rigidity (`matching_family_constant_of_degree`). -/
  family_constant_of_degree36 : ∀ {L : Type u} [Field L] [Algebra k L]
    (F : MatchingRationalFamily k L degreeData.q degreeData.Q degreeData.h degreeData.H'),
    ∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀
  /-- Function-field embedding of the generic quartic fiber (`matching_family_embedding`). -/
  family_embedding : ∀ {L : Type u} [Field L] [Algebra k L]
    (F : MatchingRationalFamily k L degreeData.q degreeData.Q degreeData.h degreeData.H'),
    let f := degreeData.quartic
    ∃ e : QuarticFiber.FunctionField f →ₐ[k] RatFunc L,
      Function.Injective e ∧
      e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f)
        (RatFunc.C RatFunc.X)) = F.t ∧
      e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f) RatFunc.X) = F.u ∧
      e (QuarticFiber.root f) = F.u * F.z

namespace MatchingSurfaceRigidityPackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Construct `MatchingSurfaceRigidityPackage` from any `Degree36MatchingData k`. -/
def ofDegree36 (D : Degree36MatchingData k) : MatchingSurfaceRigidityPackage k where
  degreeData := D
  transverse_derivation := fun htu hD => exists_transverse_coefficient_derivation htu hD
  coordinates_constant_of_mixed_pole := fun htu hg hreg =>
    coordinates_constant_of_mixed_pole_test htu hg hreg
  family_constant_of_mixed_pole := by
    intro L _ _ _ F g hg hreg
    exact F.constant_of_mixed_pole_test hg hreg
  family_constant_of_degree36 := fun F => F.constant_of_degree36 D.j_degree_eq_36
  family_embedding := fun F => F.functionField_embedding D.j_degree_eq_36

/-- The certified `(2, 3, 1, 2)` matching-surface rigidity package over any algebraically closed
field `k` of characteristic zero. -/
def certified (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    MatchingSurfaceRigidityPackage k :=
  ofDegree36 (Degree36MatchingData.certifiedCharZero k)

/-- Non-uniruledness obstruction (contrapositive of Prop. 3.2): on the degree-36 locus, no
algebraically independent rational family on the matching surface can have a nonzero parameter
derivative in any of its three coordinates `(t, u, z)`. -/
theorem no_nonconstant_independent_rational_curve (pkg : MatchingSurfaceRigidityPackage k)
    {L : Type*} [Field L] [Algebra k L]
    (F : MatchingRationalFamily k L
      pkg.degreeData.q pkg.degreeData.Q pkg.degreeData.h pkg.degreeData.H')
    (hnonconst : parameterDerivation L F.t ≠ 0 ∨ parameterDerivation L F.u ≠ 0 ∨
      parameterDerivation L F.z ≠ 0) : False := by
  have hzero := F.param_derivatives_zero_of_degree36 pkg.degreeData.j_degree_eq_36
  rcases hnonconst with ht | hu | hz
  · exact ht hzero.1
  · exact hu hzero.2.1
  · exact hz hzero.2.2

/-- Recovery of constancy of the third coordinate `z` from constancy of `(t, u)`
(`constant_Z_of_constant_TU`), verified directly inside the package. -/
theorem constant_Z_of_constant_coordinates (pkg : MatchingSurfaceRigidityPackage k)
    {L : Type*} [Field L] [Algebra k L]
    (F : MatchingRationalFamily k L
      pkg.degreeData.q pkg.degreeData.Q pkg.degreeData.h pkg.degreeData.H')
    {t₀ u₀ : L} (ht : F.t = RatFunc.C t₀) (hu : F.u = RatFunc.C u₀) :
    ∃ z₀ : L, F.z = RatFunc.C z₀ :=
  External.constant_Z_of_constant_TU F.algebraicIndependent F.surface_eq ht hu

omit [IsAlgClosed k] [CharZero k] in
/-- Coefficient derivations preserve constants and annihilate the rational parameter `X`
(`coefficientDerivation_C`, `coefficientDerivation_X`). -/
theorem coefficient_derivation_laws {L : Type*} [Field L] [Algebra k L]
    (δ : Derivation k L L) (a : L) :
    coefficientDerivation δ (RatFunc.C a) = RatFunc.C (δ a) ∧
    coefficientDerivation δ (RatFunc.X : RatFunc L) = 0 :=
  ⟨coefficientDerivation_C δ a, coefficientDerivation_X δ⟩

end MatchingSurfaceRigidityPackage

end MatchingSurfaceRigiditySection

/-! ### 5. Top-Level Unifying Master Assembly (Paper X §§3.2–3.3 / Proposition 3.2) -/

section MasterAssemblySection

open ExoticS4.Characters ExoticS4.Characters.DoubleTwist ExoticS4.Characters.External

/-- **Master Assembly (`DoubleTwistMatchingRigidityMaster`):** unifies all four packages across
the fourteen character-variety and matching-surface modules for a pair of double-twist knot bars
`(n₁, m₁)`, `(n₂, m₂)` glued along the degree-36 three-bar matching locus. -/
structure DoubleTwistMatchingRigidityMaster (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (n₁ n₂ m₁ m₂ : ℤ) where
  /-- Package 1 for the first double-twist knot bar `D(n₁)`. -/
  bar1Curve : DoubleTwistCurveDiscriminantPackage k n₁
  /-- Package 1 for the second double-twist knot bar `D(n₂)`. -/
  bar2Curve : DoubleTwistCurveDiscriminantPackage k n₂
  /-- Package 2 for the first knot bar `(n₁, m₁)`. -/
  bar1Spec : DoubleTwistGenericSpecializationPackage k n₁ m₁
  /-- Package 2 for the second knot bar `(n₂, m₂)`. -/
  bar2Spec : DoubleTwistGenericSpecializationPackage k n₂ m₂
  /-- Package 3 for the three-bar matching Weil Jacobian, quartic, Laurent & mixed regularity. -/
  ellipticLaurent : MatchingEllipticQuarticLaurentPackage k
  /-- Package 4 for transverse derivations, mixed-pole constancy, and matching-surface rigidity. -/
  surfaceRigidity : MatchingSurfaceRigidityPackage k
  /-- Coherence: Packages 3 and 4 share the exact same degree-36 matching locus. -/
  matching_locus_eq : ellipticLaurent.degreeData = surfaceRigidity.degreeData

namespace DoubleTwistMatchingRigidityMaster

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n₁ n₂ m₁ m₂ : ℤ}

/-- Parametric constructor: for any twist exponents `|n₁|, |n₂| ≥ 5`, nonzero longitude powers
`m₁, m₂ ≠ 0`, and any degree-36 matching datum `D : Degree36MatchingData k`, builds a coherent
`DoubleTwistMatchingRigidityMaster`. -/
theorem exists_master (hn₁ : 5 ≤ n₁.natAbs) (hn₂ : 5 ≤ n₂.natAbs)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (D : Degree36MatchingData k) :
    ∃ M : DoubleTwistMatchingRigidityMaster k n₁ n₂ m₁ m₂,
      M.ellipticLaurent.degreeData = D ∧ M.surfaceRigidity.degreeData = D := by
  obtain ⟨c1⟩ := DoubleTwistCurveDiscriminantPackage.exists_package (k := k) hn₁
  obtain ⟨c2⟩ := DoubleTwistCurveDiscriminantPackage.exists_package (k := k) hn₂
  obtain ⟨s1⟩ := DoubleTwistGenericSpecializationPackage.exists_package (k := k) hn₁ hm₁
  obtain ⟨s2⟩ := DoubleTwistGenericSpecializationPackage.exists_package (k := k) hn₂ hm₂
  exact ⟨⟨c1, c2, s1, s2, MatchingEllipticQuarticLaurentPackage.ofDegree36 D,
    MatchingSurfaceRigidityPackage.ofDegree36 D, rfl⟩, rfl, rfl⟩

/-- Certified constructor: given twist exponents `5 ≤ |n₁|`, `5 ≤ |n₂|` and nonzero longitude
powers `m₁ ≠ 0`, `m₂ ≠ 0`, constructs `DoubleTwistMatchingRigidityMaster` at the certified
specialization `(q, Q, h, H') = (2, 3, 1, 2)`. -/
theorem exists_certified_master (hn₁ : 5 ≤ n₁.natAbs) (hn₂ : 5 ≤ n₂.natAbs)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    ∃ M : DoubleTwistMatchingRigidityMaster k n₁ n₂ m₁ m₂,
      M.ellipticLaurent.degreeData = Degree36MatchingData.certifiedCharZero k ∧
      M.surfaceRigidity.degreeData = Degree36MatchingData.certifiedCharZero k :=
  exists_master hn₁ hn₂ hm₁ hm₂ (Degree36MatchingData.certifiedCharZero k)

/-- **Double-Twist Rigidity & Generic Specialization (Packages 1 + 2):**
given `hn : 5 ≤ |n|` and `hm : m ≠ 0` over an algebraically closed characteristic-zero field `k`:
1. the discriminant has a squarefree hyperelliptic factor `f` with `3 ≤ deg f` and
   `deg C_n = |n|`;
2. every `k(τ)`-point on the irreducible locus of (3.2)–(3.3) is constant;
3. every irreducible `SL₂(K)` representation with transcendental word trace has transcendental
   squared meridian trace, transcendental `m`-th longitude power trace, and nonzero longitude
   parameter `h`;
4. there exists a formal `k⟦X⟧` abelian specialization branch through `(s, t) = (2, 2)` with
   `c(0)² = 4 - 1/(2n)` and `h(0) = 0` whose generic fiber over any algebraically closed
   ambient field `K` containing `k⟦X⟧` realizes an irreducible `SL₂(K)` representation with
   nonzero longitude parameter. -/
theorem master_doubleTwist_constancy_and_generic_realization {n m : ℤ}
    (hn : 5 ≤ n.natAbs) (hm : m ≠ 0) :
    (∃ W : SquarefreeDiscriminantWitness k n,
      3 ≤ W.f.natDegree ∧ W.g.eval 2 ≠ 0 ∧ W.f.eval 2 ≠ 0) ∧
    (∀ P : DoubleTwistPoint (RatFunc k) n,
      ∃ s₀ t₀ c₀ : k, P.s = RatFunc.C s₀ ∧ P.t = RatFunc.C t₀ ∧ P.c2 = RatFunc.C c₀) ∧
    (∀ {K : Type*} [Field K] [Algebra k K] (W : GenericPeripheralWitness k K n),
      Transcendental k (SL2.tr W.u ^ 2) ∧
      Transcendental k (SL2.tr ((DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n) ^ m)) ∧
      (SL2.tr ((DoubleTwist.w W.v W.u ^ n * DoubleTwist.w W.u W.v ^ n) ^ m) ^ 2 - 4) /
        (SL2.tr W.u ^ 2 - 4) ≠ 0) ∧
    (∃ b : DoubleTwist.SpecializationBranch k n m,
      PowerSeries.constantCoeff b.t = 2 ∧
      (PowerSeries.constantCoeff b.c) ^ 2 = 4 - 1 / (2 * (n : k)) ∧
      PowerSeries.constantCoeff b.h = 0 ∧
      ∀ {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
        (φ : k⟦X⟧ →ₐ[k] K), Function.Injective φ →
        ∃ R : AbelianSpecializationRealization k K n m, R.branch = b ∧ R.embed = φ) := by
  obtain ⟨pkg1⟩ := DoubleTwistCurveDiscriminantPackage.exists_package (k := k) hn
  obtain ⟨pkg2⟩ := DoubleTwistGenericSpecializationPackage.exists_package (k := k) hn hm
  have hev := pkg1.discWitness.eval_two_ne_zero
  refine ⟨⟨pkg1.discWitness, pkg1.discWitness.degree_ge_three hn, hev.1, hev.2⟩,
    pkg1.rational_point_constant, ?_,
    ⟨pkg2.branch, pkg2.branch.t_zero, pkg2.branch.c_zero_sq, pkg2.branch.h_zero,
      fun φ hφ => AbelianSpecializationRealization.exists_of_branch pkg2.branch hn hm φ hφ⟩⟩
  intro K _ _ W
  have htr := W.peripheral_traces_transcendental hn
  have hpar := W.longitude_parameter_ne_zero hn hm
  exact ⟨htr.1, htr.2 m hm, hpar.2⟩

/-- **Matching Elliptic-Laurent & Surface Rigidity (Packages 3 + 4):**
given `Degree36MatchingData k`:
1. the generic binary quartic has nonzero discriminant and its Weil Jacobian is an elliptic curve
   whose `j`-invariant equals `jInvariant` and the Möbius formula `6912 / (4 - J₄² / I³)` of
   degree `36`;
2. the finite-chart Laurent representatives `matchingI`, `matchingJ` have degrees at most `12`
   and `18`, are coprime, and saturate at least one degree bound;
3. covariant mixed differentials are regular at every place with local-ring-preserving
   derivations;
4. every algebraically independent rational family `(t, u, z) ∈ L(τ)³` on the matching surface
   is constant in `(t, u, z)`, has vanishing parameter derivatives, and induces constant conic
   matching traces `(x, y, X, Y, Z)`. -/
theorem master_matching_elliptic_laurent_and_rigidity (D : Degree36MatchingData k) :
    D.quartic.disc ≠ 0 ∧
    (∃ _ : (weilJacobian D.quartic.invI D.quartic.invJ).IsElliptic,
      haveI := D.jacobian_isElliptic
      (weilJacobian D.quartic.invI D.quartic.invJ).j = D.jFunc ∧
      D.jFunc = 6912 / (4 - D.quartic.invJ ^ 2 / D.quartic.invI ^ 3)) ∧
    ((External.matchingI D.q D.Q D.h D.H').natDegree ≤ 12 ∧
      (External.matchingJ D.q D.Q D.h D.H').natDegree ≤ 18 ∧
      IsCoprime (External.matchingI D.q D.Q D.h D.H') (External.matchingJ D.q D.Q D.h D.H') ∧
      ((External.matchingI D.q D.Q D.h D.H').natDegree = 12 ∨
        (External.matchingJ D.q D.Q D.h D.H').natDegree = 18)) ∧
    (∀ {L : Type*} [Field L] [Algebra k L]
      (F : MatchingRationalFamily k L D.q D.Q D.h D.H'),
      (∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀) ∧
      parameterDerivation L F.t = 0 ∧ parameterDerivation L F.u = 0 ∧
      parameterDerivation L F.z = 0 ∧
      (∃ x₀ y₀ X₀ Y₀ Z₀ : L,
        Certificate.x (algebraMap k (RatFunc L) D.q) (algebraMap k (RatFunc L) D.h) F.t =
          RatFunc.C x₀ ∧
        Certificate.y (algebraMap k (RatFunc L) D.q) (algebraMap k (RatFunc L) D.h) F.t =
          RatFunc.C y₀ ∧
        Certificate.X (algebraMap k (RatFunc L) D.q) (algebraMap k (RatFunc L) D.Q)
          (algebraMap k (RatFunc L) D.h) (algebraMap k (RatFunc L) D.H') F.t F.u =
          RatFunc.C X₀ ∧
        Certificate.Y (algebraMap k (RatFunc L) D.q) (algebraMap k (RatFunc L) D.Q)
          (algebraMap k (RatFunc L) D.h) (algebraMap k (RatFunc L) D.H') F.t F.u =
          RatFunc.C Y₀ ∧
        F.z = RatFunc.C Z₀)) := by
  let pkg3 := MatchingEllipticQuarticLaurentPackage.ofDegree36 D
  refine ⟨pkg3.quartic_disc_ne_zero, ⟨pkg3.jacobian_elliptic, pkg3.jacobian_j_moebius⟩,
    pkg3.laurent_bounds, fun F => ?_⟩
  have hder := F.param_derivatives_zero_of_degree36 D.j_degree_eq_36
  exact ⟨F.constant_of_degree36 D.j_degree_eq_36, hder.1, hder.2.1, hder.2.2,
    F.matched_conic_traces_constant_of_degree36 D.j_degree_eq_36⟩

/-- **Capstone Theorem (Paper X §§3.2–3.3 / Proposition 3.2):** unifying all four packages from a
single coherent `DoubleTwistMatchingRigidityMaster k n₁ n₂ m₁ m₂` instance. -/
theorem capstone_doubleTwist_matching_rigidity
    (M : DoubleTwistMatchingRigidityMaster k n₁ n₂ m₁ m₂) :
    let D := M.surfaceRigidity.degreeData
    -- (1) Positive-genus squarefree discriminants and rational constancy on both knot bars
    (3 ≤ M.bar1Curve.discWitness.f.natDegree ∧ 3 ≤ M.bar2Curve.discWitness.f.natDegree) ∧
    (∀ P : DoubleTwistPoint (RatFunc k) n₁,
      ∃ s₀ t₀ c₀ : k, P.s = RatFunc.C s₀ ∧ P.t = RatFunc.C t₀ ∧ P.c2 = RatFunc.C c₀) ∧
    (∀ P : DoubleTwistPoint (RatFunc k) n₂,
      ∃ s₀ t₀ c₀ : k, P.s = RatFunc.C s₀ ∧ P.t = RatFunc.C t₀ ∧ P.c2 = RatFunc.C c₀) ∧
    -- (2) Abelian specialization branches and generic peripheral transcendence on both knot bars
    ((PowerSeries.constantCoeff M.bar1Spec.branch.c) ^ 2 = 4 - 1 / (2 * (n₁ : k)) ∧
      PowerSeries.constantCoeff M.bar1Spec.branch.h = 0 ∧
      (PowerSeries.constantCoeff M.bar2Spec.branch.c) ^ 2 = 4 - 1 / (2 * (n₂ : k)) ∧
      PowerSeries.constantCoeff M.bar2Spec.branch.h = 0) ∧
    (∀ {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
      (φ : k⟦X⟧ →ₐ[k] K), Function.Injective φ →
      (∃ R₁ : AbelianSpecializationRealization k K n₁ m₁,
        R₁.branch = M.bar1Spec.branch ∧ R₁.embed = φ ∧
        Transcendental k (SL2.tr R₁.u ^ 2) ∧ R₁.embed R₁.branch.h ≠ 0) ∧
      (∃ R₂ : AbelianSpecializationRealization k K n₂ m₂,
        R₂.branch = M.bar2Spec.branch ∧ R₂.embed = φ ∧
        Transcendental k (SL2.tr R₂.u ^ 2) ∧ R₂.embed R₂.branch.h ≠ 0)) ∧
    -- (3) Elliptic Weil Jacobian, degree-36 Möbius j-invariant, and coprime Laurent bounds
    (D.quartic.disc ≠ 0 ∧
      (weilJacobian D.quartic.invI D.quartic.invJ).IsElliptic ∧
      IsCoprime (External.matchingI D.q D.Q D.h D.H') (External.matchingJ D.q D.Q D.h D.H')) ∧
    -- (4) Degree-36 matching-surface rigidity: every independent rational family is constant
    (∀ {L : Type*} [Field L] [Algebra k L]
      (F : MatchingRationalFamily k L D.q D.Q D.h D.H'),
      (∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀) ∧
      ¬ (parameterDerivation L F.t ≠ 0 ∨ parameterDerivation L F.u ≠ 0 ∨
        parameterDerivation L F.z ≠ 0)) := by
  dsimp only
  let D := M.surfaceRigidity.degreeData
  have hD : M.ellipticLaurent.degreeData = D := M.matching_locus_eq
  refine ⟨⟨M.bar1Curve.discWitness.degree_ge_three M.bar1Curve.size_ge_five,
      M.bar2Curve.discWitness.degree_ge_three M.bar2Curve.size_ge_five⟩,
    M.bar1Curve.rational_point_constant, M.bar2Curve.rational_point_constant,
    ⟨M.bar1Spec.branch.c_zero_sq, M.bar1Spec.branch.h_zero,
      M.bar2Spec.branch.c_zero_sq, M.bar2Spec.branch.h_zero⟩,
    ?_, ?_, ?_⟩
  · intro K _ _ _ φ hφ
    obtain ⟨R₁, hR₁b, hR₁φ, -, -, -, -, htr₁, -, -⟩ :=
      M.bar1Spec.realize_branch_full_properties φ hφ
    obtain ⟨R₂, hR₂b, hR₂φ, -, -, -, -, htr₂, -, -⟩ :=
      M.bar2Spec.realize_branch_full_properties φ hφ
    exact ⟨⟨R₁, hR₁b, hR₁φ, htr₁, R₁.longitude_param_ne_zero⟩,
      ⟨R₂, hR₂b, hR₂φ, htr₂, R₂.longitude_param_ne_zero⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [hD] using M.ellipticLaurent.quartic_disc_ne_zero
    · simpa only [hD] using M.ellipticLaurent.jacobian_elliptic
    · simpa only [hD] using M.ellipticLaurent.laurent_bounds.2.2.1
  · intro L _ _ F
    exact ⟨F.constant_of_degree36 D.j_degree_eq_36,
      fun hnc => M.surfaceRigidity.no_nonconstant_independent_rational_curve F hnc⟩

/-- **Prime-Pair Certified Rigidity Theorem:** given `5 ≤ p₁`, `5 ≤ p₂` (with either sign
convention `nᵢ = ±2pᵢ`) and nonzero longitude powers `m₁, m₂ ≠ 0`, over any algebraically closed
field `k` of characteristic zero:
- both double-twist curves have squarefree discriminants of degree at least `8`, constant
  irreducible `k(τ)`-curves, and formal abelian specialization branches realizing generic
  irreducible `SL₂` representations;
- at the certified matching specialization `(q, Q, h, H') = (2, 3, 1, 2)`, the Weil Jacobian is
  elliptic with degree-36 Möbius `j`-invariant, the Laurent invariants are coprime, every
  independent rational family `(t, u, z)` on the matching surface is constant, and every
  nondegenerate polynomial family on the affine line is constant. -/
theorem master_prime_pair_certified_rigidity {p₁ p₂ : ℕ}
    (hp₁5 : 5 ≤ p₁) (hp₂5 : 5 ≤ p₂)
    {n₁ n₂ : ℤ} (hn₁ : n₁ = 2 * p₁ ∨ n₁ = -(2 * p₁)) (hn₂ : n₂ = 2 * p₂ ∨ n₂ = -(2 * p₂))
    {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    (∃ M : DoubleTwistMatchingRigidityMaster k n₁ n₂ m₁ m₂,
      8 ≤ M.bar1Curve.discWitness.f.natDegree ∧
      8 ≤ M.bar2Curve.discWitness.f.natDegree ∧
      M.ellipticLaurent.degreeData = Degree36MatchingData.certifiedCharZero k ∧
      M.surfaceRigidity.degreeData = Degree36MatchingData.certifiedCharZero k) ∧
    (∀ {L : Type*} [Field L] [Algebra k L]
      (F : MatchingRationalFamily k L (2 : k) 3 1 2),
      ∃ t₀ u₀ z₀ : L, F.t = RatFunc.C t₀ ∧ F.u = RatFunc.C u₀ ∧ F.z = RatFunc.C z₀) ∧
    (∀ {x y X Y Z : k[X]},
      IsMatched (C ((2 : k) + (2 : k)⁻¹)) (C (1 : k)) (C ((3 : k) + (3 : k)⁻¹)) (C (2 : k))
        x y X Y Z →
      y ≠ C (2 + (2 : k) * (((3 : k) + (3 : k)⁻¹) ^ 2 - 4)) →
      ∃ x₁ y₁ X₁ Y₁ Z₁ : k, x = C x₁ ∧ y = C y₁ ∧ X = C X₁ ∧ Y = C Y₁ ∧ Z = C Z₁) := by
  have h10₁ : 10 ≤ n₁.natAbs := by
    rcases hn₁ with rfl | rfl <;>
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
        show (2 : ℤ).natAbs = 2 by decide] <;> omega
  have h10₂ : 10 ≤ n₂.natAbs := by
    rcases hn₂ with rfl | rfl <;>
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
        show (2 : ℤ).natAbs = 2 by decide] <;> omega
  have h5₁ : 5 ≤ n₁.natAbs := by omega
  have h5₂ : 5 ≤ n₂.natAbs := by omega
  obtain ⟨M, hM1, hM2⟩ := exists_certified_master (k := k) h5₁ h5₂ hm₁ hm₂
  refine ⟨⟨M, M.bar1Curve.discWitness.degree_ge_eight h10₁,
      M.bar2Curve.discWitness.degree_ge_eight h10₂, hM1, hM2⟩, ?_, ?_⟩
  · intro L _ _ F
    exact F.constant_of_degree36 (Degree36MatchingData.certifiedCharZero k).j_degree_eq_36
  · intro x y X Y Z hm hB
    let P := MatchingParameters.certified (k := k) (by norm_num) (by norm_num)
    have hb : Certificate.b (2 : k) 1 ≠ 0 := by
      simp only [Certificate.b, Certificate.x₀, Certificate.y₀, Certificate.tr]
      norm_num
    exact P.affine_line_family_constant (by norm_num) hb hm hB

end DoubleTwistMatchingRigidityMaster

end MasterAssemblySection

end ExoticS4.Characters.DoubleTwistMatchingRigidityAssembly
