/-
Small algebraic lemmas used repeatedly in papers X and F: local nilpotence, central
involutions, total residues, transcendence, and the linear-algebra form of detection.
-/
module

public import Mathlib

/-!
# Algebraic toolkit

Blueprint nodes: F.19 (Lemma F:4.3), the local nilpotence toolkit (blueprint 4.1 item 11),
the sector algebra of Section 13.1 (item 10, part of IV.11), transcendence (item 12, part of
G.2) and the detection lemma that assembles Theorem 1.2 (G.2).
-/

@[expose] public section

namespace ExoticS4

open Polynomial

/-- **Detection lemma** (the linear algebra of X l.8156-8180; Astra's "detection interface").
If `L (c j) = R (a j)` for linear maps `L : V → W`, `R : A → W` with `R` injective, and the
`a j` are linearly independent, then the `c j` are linearly independent. No injectivity of `L`
is needed ("We need no injectivity assertion for the map from `H^* V(X_i)`", X l.324). -/
theorem linearIndependent_of_detection {k : Type*} [Field k] {ι V W A : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
    (L : V →ₗ[k] W) (R : A →ₗ[k] W) (hR : Function.Injective R)
    (c : ι → V) (a : ι → A) (ha : LinearIndependent k a) (h : ∀ j, L (c j) = R (a j)) :
    LinearIndependent k c := by
  have h1 : LinearIndependent k (R ∘ a) := ha.map' R (LinearMap.ker_eq_bot.mpr hR)
  have h2 : L ∘ c = R ∘ a := funext h
  exact LinearIndependent.of_comp L (h2 ▸ h1)

/-- A family that is linearly independent over a field extension, for the module structure
restricted to the smaller field, is linearly independent over the smaller field. -/
theorem LinearIndependent.restrictScalars_field {k K V ι : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {v : ι → V} (hv : LinearIndependent K v) : LinearIndependent k v := by
  refine hv.restrict_scalars ?_
  simpa [Algebra.smul_def] using (algebraMap k K).injective

/-- **Transcendental powers** (X l.8177-8180; blueprint 4.1 item 12). The powers of a
transcendental element are linearly independent. -/
theorem linearIndependent_pow_of_transcendental {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (t : A) (ht : Transcendental k t) :
    LinearIndependent k (fun j : ℕ => t ^ j) := by
  have h := (Polynomial.basisMonomials k).linearIndependent
  have h2 := h.map' (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  convert h2 using 1
  ext j
  simp

/-- In a domain over an algebraically closed field, an element that is algebraic over the
field is a constant (X l.8177-8178: a function with nonzero differential on an integral chart
is therefore transcendental over the constants). -/
theorem algebraMap_surjective_of_isAlgebraic {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] (t : A) (ht : IsAlgebraic k t) :
    ∃ c : k, algebraMap k A c = t := by
  have hint : IsIntegral k t := ht.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  have h := minpoly.aeval k t
  rw [eq_X_add_C_of_degree_eq_one hdeg, (minpoly.monic hint).leadingCoeff, map_one, one_mul] at h
  simp only [map_add, aeval_X, aeval_C] at h
  exact ⟨-(minpoly k t).coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩

/-- **Local nilpotence** (blueprint 4.1 item 11; F l.2770-2787; X l.6955-6957). A module with
an endomorphism that is both bijective and locally nilpotent is zero. -/
theorem subsingleton_of_bijective_of_locallyNilpotent {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (hf : Function.Injective f)
    (hnil : ∀ x, ∃ n : ℕ, (f ^ n) x = 0) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨n, hn⟩ := hnil x
  have : Function.Injective (f ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]; exact hf.iterate n
  exact this (by simpa using hn)

/-- **Difference with a scalar operator** (paper F, Lemma F:5.3 core; F l.3161-3176;
M l.2414-2416, 2649). If `L` is an endomorphism of an `R`-module acting as the scalar `lam`
on `M`, and `N := L - mu • id` is locally nilpotent with `lam - mu` a unit, then `M = 0`.

This is the form used in F:5.3 for comparing the scalar action of one end with the other when
`lam - mu` is inverted: the difference is locally nilpotent, so the module must vanish. -/
theorem subsingleton_of_locallyNilpotent_sub_of_commute_smul {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {lam mu : R} (L : M →ₗ[R] M) (hL : ∀ m, L m = lam • m)
    (hN : ∀ m, ∃ n : ℕ, ((L - mu • (LinearMap.id : M →ₗ[R] M)) ^ n) m = 0)
    (hunit : IsUnit (lam - mu)) : Subsingleton M := by
  have hEq : (L - mu • (LinearMap.id : M →ₗ[R] M)) = (lam - mu) • (LinearMap.id : M →ₗ[R] M) := by
    ext m
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hL m]
    rw [sub_smul]
  have hunitN : IsUnit ((lam - mu) • (LinearMap.id : M →ₗ[R] M)) := by
    have h1 : algebraMap R (Module.End R M) (lam - mu) =
        (lam - mu) • (LinearMap.id : M →ₗ[R] M) :=
      Module.algebraMap_end_eq_smul_id (R := R) (S := R) (M := M) (lam - mu)
    rw [← h1]
    exact IsUnit.map _ hunit
  rw [← hEq] at hunitN
  exact subsingleton_of_bijective_of_locallyNilpotent _
    ((Module.End.isUnit_iff _).mp hunitN).1 hN

/-- The right factor of a commuting pair with a locally nilpotent left factor: the product
is locally nilpotent. Paper F, Lemma F:5.3, F l.3155-3158 ("their product acts locally
unipotently as well"). -/
theorem locallyNilpotent_mul_of_commute_left {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {N₁ N₂ : M →ₗ[R] M} (hcomm : Commute N₁ N₂)
    (h₁ : ∀ x, ∃ n : ℕ, (N₁ ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((N₁ * N₂) ^ n) x = 0 := by
  intro x
  obtain ⟨n, hn⟩ := h₁ x
  refine ⟨n, ?_⟩
  have hrep : (N₁ * N₂) ^ n = N₂ ^ n * N₁ ^ n := by
    rw [hcomm.mul_pow n, (hcomm.pow_pow n n).eq]
  rw [hrep, mul_apply_eq_comp, hn, map_zero]

/-- The mirrored form: a nilpotent right factor suffices. -/
theorem locallyNilpotent_mul_of_commute_right {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {N₁ N₂ : M →ₗ[R] M} (hcomm : Commute N₁ N₂)
    (h₂ : ∀ x, ∃ n : ℕ, (N₂ ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((N₁ * N₂) ^ n) x = 0 := by
  intro x
  obtain ⟨n, hn⟩ := h₂ x
  refine ⟨n, ?_⟩
  rw [hcomm.mul_pow n, mul_apply_eq_comp, hn, map_zero]

/-- The sum of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem locallyNilpotent_add {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) (hfg : Commute f g) (hf : ∀ x, ∃ n : ℕ, (f ^ n) x = 0)
    (hg : ∀ x, ∃ n : ℕ, (g ^ n) x = 0) : ∀ x, ∃ n : ℕ, ((f + g) ^ n) x = 0 := by
  intro x
  obtain ⟨n, hn⟩ := hf x
  -- a uniform exponent for `g` on `x, f x, ..., f^(n-1) x`
  have hbound : ∀ N : ℕ, ∃ m : ℕ, ∀ i < N, (g ^ m) ((f ^ i) x) = 0 := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := hg ((f ^ N) x)
      refine ⟨m + m', fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [add_comm, pow_add, mul_apply_eq_comp, hm i h, map_zero]
      · rw [pow_add, mul_apply_eq_comp, hm', map_zero]
  obtain ⟨m, hm⟩ := hbound n
  refine ⟨n + m, ?_⟩
  rw [hfg.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcomm : Commute (f ^ i) (g ^ (n + m - i)) := hfg.pow_pow _ _
  suffices h : (f ^ i * g ^ (n + m - i)) x = 0 by
    rw [← Nat.cast_comm, mul_apply_eq_comp, h, map_zero]
  by_cases hin : i < n
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m ≤ n + m - i by omega)
    rw [hcomm.eq, hd, add_comm m d, pow_add, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
      hm i hin, map_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.mp hin)
    rw [hd, add_comm n d, pow_add, mul_assoc, (hfg.pow_pow n _).eq, ← mul_assoc,
      mul_apply_eq_comp, hn, map_zero]

/-- **Central involutions** (part of node IV.11; X l.8073-8094). If `u² = 1`, `2` is invertible
and `ad u` is locally nilpotent, then `u` is central. -/
theorem central_of_sq_eq_one_of_ad_locallyNilpotent {R : Type*} [Ring R] [Invertible (2 : R)]
    (u : R) (hu : u * u = 1)
    (hnil : ∀ x : R, ∃ n : ℕ, (fun y => u * y - y * u)^[n] x = 0) (x : R) : u * x = x * u := by
  -- `ad u` of anything anticommutes with `u`
  have anti : ∀ y : R, u * (u * y - y * u) = -((u * y - y * u) * u) := by
    intro y
    rw [mul_sub, sub_mul, ← mul_assoc, hu, mul_assoc y u u, hu]
    noncomm_ring
  -- on elements anticommuting with `u`, `ad u` is `y ↦ 2 u y`, which is injective
  have key : ∀ (n : ℕ) (y : R), u * y = -(y * u) →
      (fun y => u * y - y * u)^[n] y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y _ h; simpa using h
    | succ n ih =>
      intro y hy h
      rw [Function.iterate_succ_apply] at h
      have h4 := ih _ (anti y) h
      have h2 : u * y - y * u = 2 * (u * y) := by rw [hy]; noncomm_ring
      rw [h2] at h4
      have h5 : u * y = 0 := by
        have := congrArg (fun z => ⅟(2 : R) * z) h4
        simpa [← mul_assoc] using this
      have := congrArg (fun z => u * z) h5
      simpa [← mul_assoc, hu] using this
  obtain ⟨n, hn⟩ := hnil x
  cases n with
  | zero => simp only [Function.iterate_zero, id] at hn; simp [hn]
  | succ n =>
    rw [Function.iterate_succ_apply] at hn
    exact sub_eq_zero.mp (key n _ (anti x) hn)

/-- **Invertibility criterion** (paper F, Lemma F:5.3; `blueprint/notes-F-companion.md`
item F.6(b)). If `u` is a unit of `R` and `N : M →ₗ[R] M` is locally nilpotent, then
`u • 1 + N` has trivial kernel: on any element `x`, some power `N ^ n` kills `x`, and then
iterating `y ↦ N y` reduces `y` to an element annihilated by `N`, on which `u • y = -N y = 0`,
so `y = 0` since `u` is a unit. -/
theorem ker_smul_add_locallyNilpotent_eq_bot {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {u : R} (hu : IsUnit u)
    (N : M →ₗ[R] M) (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) :
    LinearMap.ker (u • (LinearMap.id : M →ₗ[R] M) + N) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hx0 : u • x + N x = 0 := by
    simpa [LinearMap.smul_apply, LinearMap.id_apply] using hx
  have hx0' : u • x = -N x := by
    rw [eq_neg_iff_add_eq_zero]; exact hx0
  obtain ⟨n, hn⟩ := hN x
  obtain ⟨u', hu'⟩ := hu
  have hkey : ∀ (y : M) (m : ℕ), (N ^ m) y = 0 → u • y = -N y → y = 0 := by
    intro y m
    induction m generalizing y with
    | zero => intro hym _; simpa using hym
    | succ m ih =>
        intro hym hy
        have hy0 : N y = 0 := by
          have h1 : (N ^ m) (N y) = 0 := by
            have h2 : (N ^ (m + 1)) y = 0 := hym
            rw [pow_succ, mul_apply_eq_comp] at h2
            exact h2
          have hy' : u • N y = -N (N y) := by
            rw [← map_smul, hy, map_neg]
          exact ih (N y) h1 hy'
        have hu0 : u • y = 0 := by rw [hy, hy0, neg_zero]
        have hmul : ((u'⁻¹ : Rˣ) : R) • (u • y) = 0 := by rw [hu0, smul_zero]
        rw [← mul_smul] at hmul
        have hu2 : ((u'⁻¹ : Rˣ) : R) * (u : R) = 1 := by
          rw [← hu']
          simp
        rw [hu2, one_smul] at hmul
        exact hmul
  exact hkey x n hn hx0'

/-- **Kernel formulation of injectivity**: with the same hypotheses, `u • 1 + N` is injective. -/
theorem injective_smul_add_locallyNilpotent {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {u : R} (hu : IsUnit u)
    (N : M →ₗ[R] M) (hN : ∀ x, ∃ n : ℕ, (N ^ n) x = 0) :
    Function.Injective (u • (LinearMap.id : M →ₗ[R] M) + N) := by
  intro x y hxy
  have hsub : x - y ∈ LinearMap.ker (u • (LinearMap.id : M →ₗ[R] M) + N) := by
    rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
  rw [ker_smul_add_locallyNilpotent_eq_bot hu N hN] at hsub
  exact sub_eq_zero.mp (by simpa using hsub)

/-- **Commuting locally nilpotent operators sum to a locally nilpotent operator**, iterated
over a finset (the "telescope" closure used in the proof of F:5.3, F l.3161-3176). -/
theorem locallyNilpotent_sum {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (f : ι → M →ₗ[R] M)
    (hcomm : ∀ i j, Commute (f i) (f j)) (hf : ∀ i x, ∃ n : ℕ, ((f i) ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((∑ i ∈ s, f i) ^ n) x = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact fun x => ⟨1, by simp⟩
  | insert i s his ih =>
      rw [Finset.sum_insert his]
      exact locallyNilpotent_add (f i) (∑ j ∈ s, f j)
        (Commute.sum_right s _ _ fun j _ => hcomm i j) (hf i) ih

/-- The idempotent `(1 + u)/2` of a central involution: the projection to the `+1` sector
(node IV.11; X l.8073-8094). -/
theorem isIdempotentElem_half_one_add {R : Type*} [Ring R] [Invertible (2 : R)]
    (u : R) (hu : u * u = 1) : IsIdempotentElem (⅟(2 : R) * (1 + u)) := by
  have hc : Commute (⅟(2 : R)) (1 + u) := (Commute.ofNat_left 2 (1 + u)).invOf_left
  have hsq : (1 + u) * (1 + u) = 2 * (1 + u) := by
    rw [mul_add, add_mul, add_mul, hu]; noncomm_ring
  change ⅟(2 : R) * (1 + u) * (⅟(2 : R) * (1 + u)) = ⅟(2 : R) * (1 + u)
  rw [mul_assoc, ← mul_assoc (1 + u), ← hc.eq, mul_assoc (⅟(2 : R)) (1 + u), hsq,
    invOf_mul_cancel_left]

/-- The total residue of `F / D^a` (Lemma F:4.3, F l.2418-2421): the coefficient of
`u^{a·deg D - 1}` in the remainder of `F` modulo `D^a`. -/
noncomputable def totalResidue {R : Type*} [CommRing R] (D : R[X]) (a : ℕ) (F : R[X]) : R :=
  (F %ₘ D ^ a).coeff (a * D.natDegree - 1)

/-- **Lemma F:4.3**, additivity in the numerator, without degree hypotheses
(F l.2418–2428). -/
theorem map_add_totalResidue {R : Type*} [CommRing R] (D : R[X]) (a : ℕ) (F G : R[X]) :
    totalResidue D a (F + G) = totalResidue D a F + totalResidue D a G := by
  unfold totalResidue
  rw [add_modByMonic, coeff_add]

/-- **Lemma F:4.3**, additivity over a finite sum (F l.2418–2428). -/
theorem sum_totalResidue {R : Type*} [CommRing R] (D : R[X]) (a : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) :
    totalResidue D a (∑ i ∈ s, g i) = ∑ i ∈ s, totalResidue D a (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [totalResidue]
  | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, map_add_totalResidue, ih]

/-- **Lemma F:4.3**, independence of the clearing exponent (node F.19; F l.2422, 2428-2430):
"If `A` represents `F` modulo `D^a` with `deg A < n`, then `D A` is the representative of
`D F` modulo `D^{a+1}`. Its top coefficient is the top coefficient of `A`, since `D` is monic." -/
theorem totalResidue_mul {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (hdeg : 0 < D.natDegree) (a : ℕ) (ha : 1 ≤ a) (F : R[X]) :
    totalResidue D (a + 1) (D * F) = totalResidue D a F := by
  nontriviality R
  have hDa : (D ^ a).Monic := hD.pow a
  have hnat : (D ^ a).natDegree = a * D.natDegree := hD.natDegree_pow a
  have hpos : 0 < a * D.natDegree := Nat.mul_pos ha hdeg
  have hne : D ^ a ≠ 1 := fun h => by rw [h, natDegree_one] at hnat; omega
  have hA : (F %ₘ D ^ a).natDegree ≤ a * D.natDegree - 1 := by
    have := natDegree_modByMonic_lt F hDa hne
    omega
  have hmod : (D * F) %ₘ D ^ (a + 1) = (F %ₘ D ^ a) * D := by
    refine (div_modByMonic_unique (F /ₘ D ^ a) _ (hD.pow (a + 1)) ⟨?_, ?_⟩).2
    · conv_rhs => rw [← modByMonic_add_div F (D ^ a)]
      ring
    · rw [pow_succ, hD.degree_mul, hD.degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hD.ne_zero)
        (degree_modByMonic_lt F hDa)
  unfold totalResidue
  rw [hmod, show (a + 1) * D.natDegree - 1 = (a * D.natDegree - 1) + D.natDegree by
    rw [add_mul, one_mul]; omega, coeff_mul_add_eq_of_natDegree_le hA le_rfl, hD.coeff_natDegree,
    mul_one]

/-- **Lemma F:4.3**, the moments determine the principal part (node F.19; F l.2424-2426,
2436-2441): if all moments `Res_D(u^j f du)`, `0 ≤ j < a·deg D`, vanish, then `D^a` divides
`F`. (The paper uses the basis `(u - z)^j`, which is a unitriangular change of the monomial
basis.) -/
theorem dvd_of_totalResidue_eq_zero {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (a : ℕ) (F : R[X]) (h : ∀ j < a * D.natDegree, totalResidue D a (X ^ j * F) = 0) :
    D ^ a ∣ F := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim F 0]; exact dvd_zero _
  have hDa : (D ^ a).Monic := hD.pow a
  have hnat : (D ^ a).natDegree = a * D.natDegree := hD.natDegree_pow a
  rcases Nat.eq_zero_or_pos (a * D.natDegree) with h0 | hpos
  · rw [hDa.natDegree_eq_zero.mp (hnat.trans h0)]; exact one_dvd F
  have hne : D ^ a ≠ 1 := fun h => by rw [h, natDegree_one] at hnat; omega
  rw [← modByMonic_eq_zero_iff_dvd hDa]
  have hF := modByMonic_add_div F (D ^ a)
  have hlt := natDegree_modByMonic_lt F hDa hne
  generalize F %ₘ D ^ a = A at hF hlt h ⊢
  by_contra hA
  -- shift the remainder so that its leading coefficient sits in degree `a·deg D - 1`
  obtain ⟨j, hj⟩ : ∃ j, A.natDegree + j = a * D.natDegree - 1 :=
    ⟨a * D.natDegree - 1 - A.natDegree, by omega⟩
  have hmod : (X ^ j * F) %ₘ D ^ a = X ^ j * A := by
    refine (div_modByMonic_unique (X ^ j * (F /ₘ D ^ a)) _ hDa ⟨?_, ?_⟩).2
    · linear_combination X ^ j * hF
    · rw [degree_eq_natDegree hDa.ne_zero, hnat]
      refine degree_le_natDegree.trans_lt ?_
      have : (X ^ j * A).natDegree ≤ j + A.natDegree :=
        natDegree_mul_le.trans (by rw [natDegree_X_pow])
      exact_mod_cast (show (X ^ j * A).natDegree < a * D.natDegree by omega)
  have := h j (by omega)
  unfold totalResidue at this
  rw [hmod, ← hj, coeff_X_pow_mul] at this
  exact hA (leadingCoeff_eq_zero.mp this)

/-!
## Lemma F:4.3: specialization and the shifted moment basis

Paper F, l.2425–2428 and 2432–2442: the finite free polynomial quotient is compatible
with specialization, including to coincident roots. The `n` moments
`Res_D((u - z_{i0})^j f du)`, `0 ≤ j < n`, determine the principal part.
The statements below concern polynomial numerators; the completed-module version
of Lemma F:4.3 remains separate.
-/

/-- **Lemma F:4.3**, specialization of weights (node F.19; F l.2425–2426, 2432–2433).
Given a ring homomorphism `φ : R →+* S` and a monic `D : R[X]`, the total residue
of the coefficientwise images is the image of the total residue:
`Res_{φ(D)}(φ(F)/φ(D)^a) = φ(Res_D(F/D^a))`.

No injectivity hypothesis on `φ` is needed: the remainder is computed inside the finite free
quotient `R[X]/(D^a)`, and `map_modByMonic` identifies it with the remainder after mapping. -/
theorem totalResidue_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (D : R[X]) (hD : D.Monic) (a : ℕ) (F : R[X]) :
    totalResidue (D.map φ) a (F.map φ) = φ (totalResidue D a F) := by
  nontriviality S
  unfold totalResidue
  rw [hD.natDegree_map φ]
  have hmod : (F.map φ) %ₘ (D.map φ) ^ a = (F %ₘ D ^ a).map φ := by
    have h := (map_modByMonic (f := φ) (p := F) (q := D ^ a) (hD.pow a)).symm
    rwa [Polynomial.map_pow] at h
  rw [hmod, coeff_map]

/-- **Lemma F:4.3**, the shifted-moment criterion (node F.19; F l.2427–2428, 2436–2442).
Given a monic `D`, a shift `z`, and vanishing of all `n = a·deg D` shifted moments
`Res_D((u - z)^j f du)` for `0 ≤ j < n`, we have `D^a ∣ F`. The paper uses the basis
`(u - z_{i0})^j` in place of the monomial basis; the change is unitriangular over `R`. -/
theorem dvd_of_totalResidue_sub_C_pow_eq_zero {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (a : ℕ) (z : R) (F : R[X])
    (h : ∀ j < a * D.natDegree, totalResidue D a ((X - C z) ^ j * F) = 0) :
    D ^ a ∣ F := by
  apply dvd_of_totalResidue_eq_zero D hD a F
  intro j hj
  -- Expand `X ^ j` in the binomial basis `{(X - C z)^k : k ≤ j}`; the coefficients are
  -- scalars in `R` (binomial coefficients times powers of `z`), so the vanishing of the shifted
  -- moments gives the vanishing of the monomial moment.
  have hexp : (X : R[X]) ^ j =
      ∑ k ∈ Finset.range (j + 1),
        ((Nat.choose j k : R[X]) * C z ^ (j - k) * (X - C z) ^ k) := by
    have hXz : (X : R[X]) = C z + (X - C z) := by ring
    rw [hXz, add_comm (C z) (X - C z), add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- Rewrite the monomial basis in terms of the shifted basis and split the sum.
  have hexpand : (X : R[X]) ^ j * F
      = ∑ k ∈ Finset.range (j + 1),
          ((Nat.choose j k : R) * z ^ (j - k)) • ((X - C z) ^ k * F) := by
    rw [hexp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, map_mul, map_pow, map_natCast]
    ring
  rw [hexpand, sum_totalResidue]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkj : k < a * D.natDegree := lt_of_lt_of_le hk (Nat.succ_le_of_lt hj)
  have htmp : ∀ s : R, ∀ G : R[X],
      totalResidue D a (s • G) = s * totalResidue D a G := by
    intro s0 G
    unfold totalResidue
    rw [smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [htmp ((Nat.choose j k : R) * z ^ (j - k)) ((X - C z) ^ k * F), h k hkj, mul_zero]

end ExoticS4
