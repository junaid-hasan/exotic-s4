/-
Unified algebraic assembly bridging square-root extensions, integrality, quadratic splitting,
separability idempotents, balancing summands, sign/sector idempotents, Chebyshev power sums,
residues, local nilpotence, and support persistence.
-/
module

public import ExoticS4.Lib.Algebra.SquareRootExtension
public import ExoticS4.Lib.Algebra.MultiSquareRootExtension
public import ExoticS4.Lib.Algebra.SquareRootIntegral
public import ExoticS4.Lib.Algebra.SquareSplit
public import ExoticS4.Lib.Algebra.QuadraticSeparability
public import ExoticS4.Lib.Algebra.SeparabilityTranslation
public import ExoticS4.Lib.Algebra.BalancingSummand
public import ExoticS4.Lib.Algebra.SignIdempotents
public import ExoticS4.Lib.Algebra.SectorIdempotents
public import ExoticS4.Lib.Algebra.ChebyshevCharacter
public import ExoticS4.Lib.Algebra.ChebyshevPowerSums
public import ExoticS4.Lib.Algebra.Support
public import ExoticS4.Lib.Algebra.Toolkit

/-!
# Square-Root, Sector, Separability, and Chebyshev-Support Assembly

This module unifies thirteen algebraic modules in `ExoticS4.Lib.Algebra` into four
algebraic summary structures and combined theorems:

1. **`MultiSquareRootIntegralitySplitPackage`** (`SquareRootExtension`,
   `MultiSquareRootExtension`, `SquareRootIntegral`, `SquareSplit`):
   * Proves `algebraMap` injectivity, `FaithfulSMul`, `Algebra.IsIntegral`, and prime lying-over
     for every `SquareRootExt` and `MultiRootExt` (and their tensor products).
   * Bridges `SquareRootExt A S (c ^ 2)` and `MultiRootExt A S (fun i => c i ^ 2)` to explicit
     product splittings `S ≃ₐ[A] A × A` (extending `SquareSplit.evalProdEquiv`) and
     `S ≃ₐ[A] ((ι → ℤˣ) → A)` (and `S ≃ₐ[A] SignIdempotents.ProfileAlgebra A ι`), intertwining
     the sign-change involutions with coordinate flips.
   * Packages integrality, prime lifting, zero-detection, idempotent descent, and factorization
     descent for finite families of square-root adjunctions.

2. **`QuadraticSeparabilityBalancingPackage`** (`QuadraticSeparability`,
   `SeparabilityTranslation`, `BalancingSummand`):
   * Constructs base change `multiRootExtBaseChange` of a multi-square-root extension along
     any `A → A'`, and proves compatibility of separability idempotents with base change and
     spanning ring homomorphisms via uniqueness.
   * Proves uniqueness of `balancingSection` independent of the separability idempotent,
     complementary diagonal splitting of `S ⊗[A] S`, naturality of 1- and 2-position balancing
     summands, and explicit identification of the `SquareSplit` separability idempotent under
     `evalProdEquiv ⊗ evalProdEquiv`.

3. **`SignSectorIdempotentPackage`** (`SignIdempotents`, `SectorIdempotents`, `Toolkit`):
   * Proves exact equality of `SignIdempotents.signIdempotent` and
     `SectorIdempotents.sectorIdempotent` in `ProfileAlgebra`, proves simultaneous eigenspace
     internal direct-sum decomposition of any module over a ring with commuting involutions,
     and establishes the separability idempotent and formal unramifiedness of `ProfileAlgebra`.
   * Lifts noncommutative involutions with locally nilpotent `ad u_i` into `Subring.center R`
     via `Toolkit.central_of_sq_eq_one_of_ad_locallyNilpotent`, yielding central orthogonal
     sector idempotents and simultaneous eigenspace decompositions in noncommutative rings.
   * Bridges `SignIdempotents.collision` with constant-in-`I` sector families and characterizes
     collision vanishing, diagonal survival, and the kernel of collision.

4. **`ChebyshevSupportToolkitPackage`** (`ChebyshevCharacter`, `ChebyshevPowerSums`,
   `Support`, `Toolkit`):
   * Bridges `Chebyshev.S`, `ChebyshevCharacter.binomS`, and `Chebyshev.C` via
     `C_{r+2} = binomS (r + 2) - binomS r`, proves evaluation of `binomS` at `z + z⁻¹`,
     proves monicity and degree of `C_n` and `C_n - 2`, and couples this with
     `Toolkit.totalResidue` and `Toolkit.dvd_of_totalResidue_eq_zero` to obtain a residue
     vanishing criterion for divisibility by `(C_a - 2) ^ m` and vanishing at roots of unity.
   * Bridges `Toolkit` local-nilpotence closure (finite sums, differences, scalar actions),
     `Support` persistence through exact sequences and exhaustive filtrations, cohomology
     `LinearEquiv` and support equality from `Support.quasiIso_of_stages`, and linear
     independence of Chebyshev powers of a transcendental element via detection.

5. **Combined Algebraic Theorems**:
   * Connects all four packages: support and local-nilpotence transfer across `MultiRootExt`
     scalar extension and balancing summands; isomorphism of split multi-square-root
     extensions with `ProfileAlgebra` matching separability idempotents, balancing summands,
     and sector supports; and sector-filtered quasi-isomorphism decomposition for central
     involutions together with Chebyshev-residue detection.
-/

@[expose] public noncomputable section

namespace ExoticS4.Algebra.SquareRootSectorSeparabilityAssembly

open TensorProduct Polynomial Finset

/-!
## Section 1: `MultiSquareRootIntegralitySplitPackage`

Integrality, faithfulness, prime lying-over, and product/profile splitting for single and
multiple square-root extensions.
-/

section IntegralityAndSplit

/-! ### 1.1 Integrality, faithfulness, and prime lifting for `SquareRootExt` -/

section SingleRootIntegral

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {D : A}

/-- In a `SquareRootExt A S D`, the structure map `algebraMap A S` is injective because `1`
is the `0`-th basis element. -/
theorem squareRootExt_algebraMap_injective (R : SquareRootExt A S D) :
    Function.Injective (algebraMap A S) := by
  intro a b h
  have hrepr := congrArg (fun s => R.basis.repr s 0) h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← R.basis_zero,
    map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hrepr
  exact hrepr

/-- Every `SquareRootExt A S D` has faithful scalar multiplication over `A`. -/
theorem squareRootExt_faithfulSMul (R : SquareRootExt A S D) : FaithfulSMul A S :=
  (faithfulSMul_iff_algebraMap_injective A S).mpr (squareRootExt_algebraMap_injective R)

/-- The adjoined square root `R.d` is integral over `A`. -/
theorem squareRootExt_isIntegral_d (R : SquareRootExt A S D) : IsIntegral A R.d :=
  ExoticS4.SquareRootIntegral.isIntegral_of_sq_mem_algebraMap (by
    rw [sq]; exact R.d_mul_self)

/-- The `A`-subalgebra generated by `R.d` is all of `S`. -/
theorem squareRootExt_adjoin_d_eq_top (R : SquareRootExt A S D) :
    Algebra.adjoin A ({R.d} : Set S) = ⊤ := by
  refine eq_top_iff.mpr fun s _ => ?_
  have hs : s = R.basis.repr s 0 • (1 : S) + R.basis.repr s 1 • R.d := by
    conv_lhs => rw [← R.basis.sum_repr s]
    rw [Fin.sum_univ_two, R.basis_zero, R.basis_one]
  rw [hs]
  refine add_mem ?_ ?_
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton R.d)) _

/-- Every `SquareRootExt A S D` is an integral `A`-algebra. -/
theorem squareRootExt_isIntegral (R : SquareRootExt A S D) : Algebra.IsIntegral A S := by
  have : Algebra.IsIntegral A (Algebra.adjoin A ({R.d} : Set S)) :=
    ExoticS4.SquareRootIntegral.isIntegral_adjoin_of_sq (by rw [sq]; exact R.d_mul_self)
  refine ⟨fun s => ?_⟩
  have hs : s ∈ Algebra.adjoin A ({R.d} : Set S) := by
    rw [squareRootExt_adjoin_d_eq_top R]; trivial
  have hint := Algebra.IsIntegral.isIntegral (R := A)
    (⟨s, hs⟩ : Algebra.adjoin A ({R.d} : Set S))
  exact hint.map (Algebra.adjoin A ({R.d} : Set S)).val

/-- Lying-over for `SquareRootExt A S D`: every prime ideal of `A` lifts to a prime of `S`. -/
theorem squareRootExt_exists_prime_liesOver (R : SquareRootExt A S D) (p : Ideal A)
    [p.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.under A = p := by
  have : Algebra.IsIntegral A S := squareRootExt_isIntegral R
  have : FaithfulSMul A S := squareRootExt_faithfulSMul R
  exact _root_.exists_prime_liesOver p

end SingleRootIntegral

/-! ### 1.2 Integrality, faithfulness, and prime lifting for `MultiRootExt` -/

section MultiRootIntegral

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι] {D : ι → A}

/-- In a `MultiRootExt A S D`, `algebraMap A S` is injective because `1 = R.basis ∅`. -/
theorem multiRootExt_algebraMap_injective (R : MultiRootExt A S D) :
    Function.Injective (algebraMap A S) := by
  intro a b h
  have hrepr := congrArg (fun s => R.basis.repr s ∅) h
  have h1 : (1 : S) = R.basis ∅ := by rw [R.basis_eq, Finset.prod_empty]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, h1,
    map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hrepr
  exact hrepr

/-- Every `MultiRootExt A S D` has faithful scalar multiplication over `A`. -/
theorem multiRootExt_faithfulSMul (R : MultiRootExt A S D) : FaithfulSMul A S :=
  (faithfulSMul_iff_algebraMap_injective A S).mpr (multiRootExt_algebraMap_injective R)

/-- Each adjoined root `R.d i` is integral over `A`. -/
theorem multiRootExt_isIntegral_d (R : MultiRootExt A S D) (i : ι) :
    IsIntegral A (R.d i) :=
  ExoticS4.SquareRootIntegral.isIntegral_of_sq_mem_algebraMap (by
    rw [sq]; exact R.d_mul_self i)

/-- Every square-free basis monomial `R.mono I` is integral over `A`. -/
theorem multiRootExt_isIntegral_mono (R : MultiRootExt A S D) (I : Finset ι) :
    IsIntegral A (R.mono I) :=
  ExoticS4.SquareRootIntegral.isIntegral_of_sq_mem_algebraMap (by
    rw [sq]; exact R.mono_mul_self I)

/-- The `A`-subalgebra generated by `{R.d i | i : ι}` is all of `S`. -/
theorem multiRootExt_adjoin_range_d_eq_top (R : MultiRootExt A S D) :
    Algebra.adjoin A (Set.range R.d) = ⊤ := by
  refine eq_top_iff.mpr fun s _ => ?_
  rw [← R.basis.linearCombination_repr s, Finsupp.linearCombination_apply]
  refine sum_mem fun I _ => Subalgebra.smul_mem _ ?_ _
  rw [R.basis_eq]
  exact prod_mem fun i _ => Algebra.subset_adjoin ⟨i, rfl⟩

/-- Every `MultiRootExt A S D` is an integral `A`-algebra. -/
theorem multiRootExt_isIntegral (R : MultiRootExt A S D) : Algebra.IsIntegral A S := by
  have : Algebra.IsIntegral A (Algebra.adjoin A (Set.range R.d)) :=
    ExoticS4.SquareRootIntegral.isIntegral_adjoin_range R.d (multiRootExt_isIntegral_d R)
  refine ⟨fun s => ?_⟩
  have hs : s ∈ Algebra.adjoin A (Set.range R.d) := by
    rw [multiRootExt_adjoin_range_d_eq_top R]; trivial
  have hint := Algebra.IsIntegral.isIntegral (R := A)
    (⟨s, hs⟩ : Algebra.adjoin A (Set.range R.d))
  exact hint.map (Algebra.adjoin A (Set.range R.d)).val

/-- Lying-over for `MultiRootExt A S D`: every prime ideal of `A` lifts to a prime of `S`. -/
theorem multiRootExt_exists_prime_liesOver (R : MultiRootExt A S D) (p : Ideal A)
    [p.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.under A = p := by
  have : Algebra.IsIntegral A S := multiRootExt_isIntegral R
  have : FaithfulSMul A S := multiRootExt_faithfulSMul R
  exact _root_.exists_prime_liesOver p

/-- Prime lying-over stability for tensor products of `MultiRootExt`. -/
theorem multiRootExt_exists_prime_liesOver_tensor {T : Type*} [CommRing T] [Algebra A T]
    {κ : Type*} [DecidableEq κ] {D' : κ → A}
    (R : MultiRootExt A S D) (R' : MultiRootExt A T D') (p : Ideal A) [p.IsPrime] :
    ∃ Q : Ideal (S ⊗[A] T), Q.IsPrime ∧ Q.under A = p :=
  multiRootExt_exists_prime_liesOver (R.tensor R') p

end MultiRootIntegral

/-! ### 1.3 Product splitting of `SquareRootExt` and `MultiRootExt` when `D = c ^ 2` -/

section ProductSplit

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Evaluation `S →ₐ[A] A × A` for any `SquareRootExt A S (c ^ 2)` sending `d ↦ (c, -c)`. -/
def evalProdOfSq {c : A} (R : SquareRootExt A S (c ^ 2)) : S →ₐ[A] A × A :=
  AlgHom.ofLinearMap
    (LinearMap.prod (R.basis.constr A ![1, c]) (R.basis.constr A ![1, -c]))
    (by
      ext <;> change R.basis.constr A _ 1 = 1 <;>
        rw [← R.basis_zero, Module.Basis.constr_basis] <;> rfl)
    (by
      intro x y
      have hdecomp : ∀ z : S, z = R.basis.repr z 0 • (1 : S) + R.basis.repr z 1 • R.d := fun z => by
        conv_lhs => rw [← R.basis.sum_repr z]
        rw [Fin.sum_univ_two, R.basis_zero, R.basis_one]
      have hdd : R.d * R.d = (c ^ 2) • (1 : S) := by
        rw [R.d_mul_self, Algebra.algebraMap_eq_smul_one]
      have h0 : ∀ f : Fin 2 → A, R.basis.constr A f (1 : S) = f 0 := fun f => by
        rw [← R.basis_zero, Module.Basis.constr_basis]
      have h1 : ∀ f : Fin 2 → A, R.basis.constr A f R.d = f 1 := fun f => by
        rw [← R.basis_one, Module.Basis.constr_basis]
      have hxy : x * y =
          (R.basis.repr x 0 * R.basis.repr y 0 +
            R.basis.repr x 1 * R.basis.repr y 1 * c ^ 2) • (1 : S) +
          (R.basis.repr x 0 * R.basis.repr y 1 + R.basis.repr x 1 * R.basis.repr y 0) • R.d := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, hdd, smul_smul, add_smul, add_smul]
        simp only [one_mul, mul_one]
        abel
      ext
      · change R.basis.constr A ![1, c] (x * y) =
          R.basis.constr A ![1, c] x * R.basis.constr A ![1, c] y
        rw [hxy]
        conv_rhs => rw [hdecomp x, hdecomp y]
        simp only [map_add, map_smul, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        ring
      · change R.basis.constr A ![1, -c] (x * y) =
          R.basis.constr A ![1, -c] x * R.basis.constr A ![1, -c] y
        rw [hxy]
        conv_rhs => rw [hdecomp x, hdecomp y]
        simp only [map_add, map_smul, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        ring)

@[simp]
theorem evalProdOfSq_d {c : A} (R : SquareRootExt A S (c ^ 2)) :
    evalProdOfSq R R.d = (c, -c) := by
  ext <;> change R.basis.constr A _ R.d = _ <;>
    rw [← R.basis_one, Module.Basis.constr_basis] <;> rfl

/-- Explicit inverse of `evalProdOfSq` when `2` and `c` are invertible. -/
def invProdOfSq {c : A} (R : SquareRootExt A S (c ^ 2))
    [Invertible (2 : A)] [Invertible c] (p : A × A) : S :=
  (⅟(2 : A) * (p.1 + p.2)) • (1 : S) + (⅟(2 : A) * (p.1 - p.2) * ⅟c) • R.d

theorem evalProdOfSq_invProdOfSq {c : A} (R : SquareRootExt A S (c ^ 2))
    [Invertible (2 : A)] [Invertible c] (p : A × A) :
    evalProdOfSq R (invProdOfSq R p) = p := by
  rw [invProdOfSq, map_add, map_smul, map_smul, map_one, evalProdOfSq_d]
  have h2 : ⅟(2 : A) * 2 = 1 := invOf_mul_self 2
  have hc : ⅟c * c = 1 := invOf_mul_self c
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_one, smul_eq_mul, mul_one]
    calc ⅟(2 : A) * (p.1 + p.2) + ⅟(2 : A) * (p.1 - p.2) * ⅟c * c
        = ⅟(2 : A) * (p.1 + p.2) + ⅟(2 : A) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = (⅟(2 : A) * 2) * p.1 := by rw [hc]; ring
      _ = p.1 := by rw [h2, one_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_one, smul_eq_mul, mul_one]
    calc ⅟(2 : A) * (p.1 + p.2) + ⅟(2 : A) * (p.1 - p.2) * ⅟c * -c
        = ⅟(2 : A) * (p.1 + p.2) - ⅟(2 : A) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = (⅟(2 : A) * 2) * p.2 := by rw [hc]; ring
      _ = p.2 := by rw [h2, one_mul]

theorem invProdOfSq_evalProdOfSq {c : A} (R : SquareRootExt A S (c ^ 2))
    [Invertible (2 : A)] [Invertible c] (s : S) :
    invProdOfSq R (evalProdOfSq R s) = s := by
  have hs : s = R.basis.repr s 0 • (1 : S) + R.basis.repr s 1 • R.d := by
    conv_lhs => rw [← R.basis.sum_repr s]
    rw [Fin.sum_univ_two, R.basis_zero, R.basis_one]
  set a := R.basis.repr s 0
  set b := R.basis.repr s 1
  have hval : evalProdOfSq R s = (a + b * c, a - b * c) := by
    conv_lhs => rw [hs]
    rw [map_add, map_smul, map_smul, map_one, evalProdOfSq_d]
    ext <;> simp [sub_eq_add_neg]
  rw [hval, invProdOfSq, hs]
  have h2 : ⅟(2 : A) * 2 = 1 := invOf_mul_self 2
  have hc : c * ⅟c = 1 := mul_invOf_self c
  congr 1
  · congr 1
    calc ⅟(2 : A) * (a + b * c + (a - b * c)) = (⅟(2 : A) * 2) * a := by ring
      _ = a := by rw [h2, one_mul]
  · congr 1
    calc ⅟(2 : A) * (a + b * c - (a - b * c)) * ⅟c
        = (⅟(2 : A) * 2) * b * (c * ⅟c) := by ring
      _ = b := by rw [h2, hc, one_mul, mul_one]

/-- Algebra equivalence `S ≃ₐ[A] A × A` for any `SquareRootExt A S (c ^ 2)` when `2` and `c`
are invertible. -/
def evalProdEquivOfSq {c : A} (R : SquareRootExt A S (c ^ 2))
    [Invertible (2 : A)] [Invertible c] : S ≃ₐ[A] A × A :=
  AlgEquiv.ofBijective (evalProdOfSq R)
    ⟨Function.LeftInverse.injective (invProdOfSq_evalProdOfSq R),
      Function.RightInverse.surjective (evalProdOfSq_invProdOfSq R)⟩

/-- Under `evalProdOfSq`, the sign-change automorphism `R.conj` corresponds to `Prod.swap`. -/
theorem evalProdOfSq_conj {c : A} (R : SquareRootExt A S (c ^ 2)) (s : S) :
    evalProdOfSq R (R.conj s) = (evalProdOfSq R s).swap := by
  have hs : s = R.basis.repr s 0 • (1 : S) + R.basis.repr s 1 • R.d := by
    conv_lhs => rw [← R.basis.sum_repr s]
    rw [Fin.sum_univ_two, R.basis_zero, R.basis_one]
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  simp only [map_add, map_smul, map_neg, map_one, R.conj_d, evalProdOfSq_d]
  ext <;> simp

/-- For `SquareRootExt.adjoinRoot (c ^ 2)`, `evalProdEquivOfSq` agrees with
`SquareSplit.evalProdEquiv c`. -/
theorem adjoinRoot_evalProdEquiv_eq [Nontrivial A] (c : A)
    [Invertible (2 : A)] [Invertible c] (x : SquareSplit.adjoinRoot c) :
    evalProdEquivOfSq (SquareRootExt.adjoinRoot (c ^ 2)) x =
      SquareSplit.evalProdEquiv c x := by
  have hmap : (evalProdEquivOfSq (SquareRootExt.adjoinRoot (c ^ 2))).toAlgHom =
      SquareSplit.evalProd c := by
    apply AdjoinRoot.algHom_ext
    change evalProdOfSq (SquareRootExt.adjoinRoot (c ^ 2))
        (SquareRootExt.adjoinRoot (c ^ 2)).d = SquareSplit.evalProd c (SquareSplit.root c)
    rw [evalProdOfSq_d, SquareSplit.evalProd_root]
  exact AlgHom.congr_fun hmap x

end ProductSplit

/-! ### 1.4 Multi-root splitting and identification with `ProfileAlgebra` -/

section MultiSplit

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι]

/-- In a `MultiRootExt A S (fun i => c i ^ 2)` with every `c i` invertible, the normalized
roots `u i = c i⁻¹ • d i` are involutions. -/
def normRoot {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] (i : ι) : S :=
  ⅟(c i) • R.d i

theorem normRoot_mul_self {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] (i : ι) : normRoot R i * normRoot R i = 1 := by
  rw [normRoot, smul_mul_smul_comm, R.d_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul]
  have h : ⅟(c i) * ⅟(c i) * c i ^ 2 = 1 := by
    calc ⅟(c i) * ⅟(c i) * c i ^ 2
        = (⅟(c i) * c i) * (⅟(c i) * c i) := by ring
      _ = 1 := by rw [invOf_mul_self, one_mul]
  rw [h, one_smul]

theorem normRoot_sq {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] (i : ι) : normRoot R i ^ 2 = 1 := by
  rw [sq]; exact normRoot_mul_self R i

/-- The canonical algebra map `ProfileAlgebra A ι →ₐ[A] S` sending `v i ↦ c i⁻¹ • d i`. -/
def ofProfileAlgebra {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] : SignIdempotents.ProfileAlgebra A ι →ₐ[A] S :=
  SignIdempotents.ProfileAlgebra.lift (normRoot R) (normRoot_sq R)

@[simp]
theorem ofProfileAlgebra_v {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] (i : ι) :
    ofProfileAlgebra R (SignIdempotents.ProfileAlgebra.v i) = normRoot R i :=
  SignIdempotents.ProfileAlgebra.lift_v (normRoot R) (normRoot_sq R) i

/-- The evaluation map `S →ₐ[A] ((ι → ℤˣ) → A)` sending `d_i ↦ (χ ↦ χ_i * c_i)`. -/
def evalPiOfSq {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2)) :
    S →ₐ[A] ((ι → ℤˣ) → A) :=
  AlgHom.ofLinearMap
    (R.basis.constr A fun I χ => ∏ i ∈ I, (χ i : A) * c i)
    (by
      funext χ
      have h1 : (1 : S) = R.basis ∅ := by rw [R.basis_eq, Finset.prod_empty]
      rw [h1, Module.Basis.constr_basis, Finset.prod_empty]; rfl)
    (by
      intro x y
      have hmono : ∀ I J : Finset ι,
          (fun χ : ι → ℤˣ => ∏ i ∈ I, (χ i : A) * c i) *
            (fun χ : ι → ℤˣ => ∏ i ∈ J, (χ i : A) * c i) =
          MultiRootExt.discr (fun i => c i ^ 2) (I ∩ J) •
            (fun χ : ι → ℤˣ => ∏ i ∈ symmDiff I J, (χ i : A) * c i) := by
        intro I J
        funext χ
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, MultiRootExt.discr]
        have hI : ∏ i ∈ I, (χ i : A) * c i =
            (∏ i ∈ I \ J, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i) := by
          rw [← Finset.prod_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
        have hJ : ∏ i ∈ J, (χ i : A) * c i =
            (∏ i ∈ J \ I, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i) := by
          rw [Finset.inter_comm I J, ← Finset.prod_union (Finset.disjoint_sdiff_inter J I),
            Finset.sdiff_union_inter]
        have hS : ∏ i ∈ symmDiff I J, (χ i : A) * c i =
            (∏ i ∈ I \ J, (χ i : A) * c i) * (∏ i ∈ J \ I, (χ i : A) * c i) := by
          rw [symmDiff_def, ← Finset.prod_union disjoint_sdiff_sdiff]
        have hsq : (∏ i ∈ I ∩ J, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i) =
            ∏ i ∈ I ∩ J, c i ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          calc (χ i : A) * c i * ((χ i : A) * c i)
              = ((χ i : A) * (χ i : A)) * c i ^ 2 := by ring
            _ = c i ^ 2 := by rw [SectorIdempotents.units_int_sq (R := A) (χ i), one_mul]
        rw [hI, hJ, hS]
        calc (∏ i ∈ I \ J, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i) *
              ((∏ i ∈ J \ I, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i))
            = ((∏ i ∈ I ∩ J, (χ i : A) * c i) * (∏ i ∈ I ∩ J, (χ i : A) * c i)) *
              ((∏ i ∈ I \ J, (χ i : A) * c i) * (∏ i ∈ J \ I, (χ i : A) * c i)) := by ring
          _ = (∏ i ∈ I ∩ J, c i ^ 2) *
              ((∏ i ∈ I \ J, (χ i : A) * c i) * (∏ i ∈ J \ I, (χ i : A) * c i)) := by rw [hsq]
      conv_lhs =>
        rw [← R.basis.linearCombination_repr x, ← R.basis.linearCombination_repr y]
      conv_rhs =>
        rw [← R.basis.linearCombination_repr x, ← R.basis.linearCombination_repr y]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, Module.Basis.constr_basis,
        Module.Basis.constr_basis, smul_mul_smul_comm, hmono I J]
      rw [R.basis_apply, R.basis_apply, R.mono_mul_mono, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, ← R.basis_apply, map_smul, Module.Basis.constr_basis,
        smul_comm])

@[simp]
theorem evalPiOfSq_d {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    (i : ι) (χ : ι → ℤˣ) : evalPiOfSq R (R.d i) χ = (χ i : A) * c i := by
  have h : R.d i = R.basis {i} := by rw [R.basis_eq, Finset.prod_singleton]
  change (R.basis.constr A fun I χ => ∏ j ∈ I, (χ j : A) * c j) (R.d i) χ = _
  rw [h, Module.Basis.constr_basis, Finset.prod_singleton]

@[simp]
theorem evalPiOfSq_normRoot {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [∀ i, Invertible (c i)] (i : ι) (χ : ι → ℤˣ) :
    evalPiOfSq R (normRoot R i) χ = (χ i : A) := by
  rw [normRoot, map_smul, Pi.smul_apply, smul_eq_mul, evalPiOfSq_d,
    mul_left_comm, invOf_mul_self, mul_one]

/-- The composition `evalPiOfSq R ∘ ofProfileAlgebra R` equals `SignIdempotents.eval`. -/
theorem evalPiOfSq_comp_ofProfileAlgebra {c : ι → A}
    (R : MultiRootExt A S (fun i => c i ^ 2)) [∀ i, Invertible (c i)] :
    (evalPiOfSq R).comp (ofProfileAlgebra R) = SignIdempotents.eval := by
  ext i χ
  simp

/-- `ofProfileAlgebra R` is surjective because every `R.d i = c i • normRoot R i` lies in its
range, which contains the basis `R.mono I`. -/
theorem ofProfileAlgebra_surjective {c : ι → A}
    (R : MultiRootExt A S (fun i => c i ^ 2)) [∀ i, Invertible (c i)] :
    Function.Surjective (ofProfileAlgebra R) := by
  intro s
  have hd : ∀ i, R.d i ∈ (ofProfileAlgebra R).range := fun i =>
    ⟨c i • SignIdempotents.ProfileAlgebra.v i, by
      change ofProfileAlgebra R (c i • SignIdempotents.ProfileAlgebra.v i) = R.d i
      rw [map_smul, ofProfileAlgebra_v, normRoot, smul_smul, mul_invOf_self, one_smul]⟩
  have hmem : s ∈ (ofProfileAlgebra R).range := by
    rw [← R.basis.linearCombination_repr s, Finsupp.linearCombination_apply]
    refine sum_mem fun I _ => Subalgebra.smul_mem _ ?_ _
    rw [R.basis_eq]
    exact prod_mem fun i _ => hd i
  exact hmem

/-- For finite `ι` with `2` and all `c i` invertible, `ofProfileAlgebra R` is an algebra
isomorphism `ProfileAlgebra A ι ≃ₐ[A] S`. -/
def profileAlgebraEquiv {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [Finite ι] [Invertible (2 : A)] [∀ i, Invertible (c i)] :
    SignIdempotents.ProfileAlgebra A ι ≃ₐ[A] S :=
  AlgEquiv.ofBijective (ofProfileAlgebra R)
    ⟨fun x y h => SignIdempotents.eval_injective (by
      have h1 := AlgHom.congr_fun (evalPiOfSq_comp_ofProfileAlgebra R) x
      have h2 := AlgHom.congr_fun (evalPiOfSq_comp_ofProfileAlgebra R) y
      simp only [AlgHom.comp_apply] at h1 h2
      rw [← h1, ← h2, h]),
      ofProfileAlgebra_surjective R⟩

/-- For finite `ι` with `2` and all `c i` invertible, `evalPiOfSq R` is an algebra isomorphism
`S ≃ₐ[A] ((ι → ℤˣ) → A)`. -/
def evalPiEquivOfSq {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    [Finite ι] [Invertible (2 : A)] [∀ i, Invertible (c i)] :
    S ≃ₐ[A] ((ι → ℤˣ) → A) :=
  (profileAlgebraEquiv R).symm.trans (SignIdempotents.evalEquiv A ι)

@[simp]
theorem evalPiEquivOfSq_apply {c : ι → A}
    (R : MultiRootExt A S (fun i => c i ^ 2))
    [Finite ι] [Invertible (2 : A)] [∀ i, Invertible (c i)] (s : S) :
    evalPiEquivOfSq R s = evalPiOfSq R s := by
  obtain ⟨x, rfl⟩ := (profileAlgebraEquiv R).surjective s
  simp only [evalPiEquivOfSq, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    SignIdempotents.evalEquiv_apply]
  have h := AlgHom.congr_fun (evalPiOfSq_comp_ofProfileAlgebra R) x
  exact h.symm

/-- Under `evalPiOfSq R`, the sign change `R.conj j` flips the `j`-th coordinate of the sign
character `χ`. -/
theorem evalPiOfSq_conj {c : ι → A} (R : MultiRootExt A S (fun i => c i ^ 2))
    (j : ι) (s : S) (χ : ι → ℤˣ) :
    evalPiOfSq R (R.conj j s) χ = evalPiOfSq R s (Function.update χ j (-χ j)) := by
  have hB : ∀ (I : Finset ι) (η : ι → ℤˣ),
      evalPiOfSq R (R.basis I) η = ∏ i ∈ I, (η i : A) * c i := fun I η => by
    change (R.basis.constr A fun K (ζ : ι → ℤˣ) => ∏ i ∈ K, (ζ i : A) * c i) (R.basis I) η = _
    rw [Module.Basis.constr_basis]
  conv_lhs => rw [← R.basis.linearCombination_repr s]
  conv_rhs => rw [← R.basis.linearCombination_repr s]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, R.basis_apply, R.conj_mono]
  have hprod : ∏ i ∈ I, ((Function.update χ j (-χ j) i : ℤˣ) : A) * c i =
      if j ∈ I then -(∏ i ∈ I, (χ i : A) * c i) else ∏ i ∈ I, (χ i : A) * c i := by
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]
      rw [← Finset.mul_prod_erase I
          (fun i => ((Function.update χ j (-χ j) i : ℤˣ) : A) * c i) hj,
        ← Finset.mul_prod_erase I (fun i => (χ i : A) * c i) hj]
      simp only [Function.update_self, Units.val_neg, Int.cast_neg, neg_mul]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · simp only [hj, ↓reduceIte]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
  split_ifs with hj
  · rw [map_neg, Pi.neg_apply, smul_neg, ← R.basis_apply, hB I χ, hB I, hprod]
    simp only [hj, ↓reduceIte, smul_neg]
  · rw [← R.basis_apply, hB I χ, hB I, hprod]
    simp only [hj, ↓reduceIte]

end MultiSplit

/-! ### 1.5 `MultiSquareRootIntegralitySplitPackage` -/

/-- Unified package for a multi-square-root extension `MultiRootExt A S D` combining
integrality, faithfulness, prime lying-over, zero-detection, and descent. -/
structure MultiSquareRootIntegralitySplitPackage (A S : Type*) [CommRing A] [CommRing S]
    [Algebra A S] {ι : Type*} [DecidableEq ι] (D : ι → A) where
  /-- The underlying multi-square-root extension. -/
  ext : MultiRootExt A S D
  /-- `algebraMap A S` is injective. -/
  algebraMap_inj : Function.Injective (algebraMap A S)
  /-- `S` is a faithful `A`-module. -/
  faithful : FaithfulSMul A S
  /-- `S` is integral over `A`. -/
  integral : Algebra.IsIntegral A S
  /-- Every prime ideal of `A` has a prime ideal of `S` lying over it. -/
  prime_liesOver : ∀ (p : Ideal A) [p.IsPrime], ∃ Q : Ideal S, Q.IsPrime ∧ Q.under A = p

namespace MultiSquareRootIntegralitySplitPackage

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι] {D : ι → A}

/-- Construct a `MultiSquareRootIntegralitySplitPackage` from any `MultiRootExt`. -/
def ofMultiRootExt (R : MultiRootExt A S D) :
    MultiSquareRootIntegralitySplitPackage A S D where
  ext := R
  algebraMap_inj := multiRootExt_algebraMap_injective R
  faithful := multiRootExt_faithfulSMul R
  integral := multiRootExt_isIntegral R
  prime_liesOver := fun p _ => multiRootExt_exists_prime_liesOver R p

/-- Construct a `MultiSquareRootIntegralitySplitPackage` from a single `SquareRootExt`. -/
def ofSquareRootExt {d0 : A} (R : SquareRootExt A S d0) :
    MultiSquareRootIntegralitySplitPackage A S (fun _ : Fin 1 => d0) :=
  ofMultiRootExt (MultiRootExt.ofSquareRootExt R)

/-- Tensor two `MultiSquareRootIntegralitySplitPackage`s into a joint package over `ι ⊕ κ`. -/
def tensor {T : Type*} [CommRing T] [Algebra A T] {κ : Type*} [DecidableEq κ] {D' : κ → A}
    (P : MultiSquareRootIntegralitySplitPackage A S D)
    (P' : MultiSquareRootIntegralitySplitPackage A T D') :
    MultiSquareRootIntegralitySplitPackage A (S ⊗[A] T) (Sum.elim D D') :=
  ofMultiRootExt (P.ext.tensor P'.ext)

/-- Zero-module detection along the extension `S / A`. -/
theorem subsingleton_tensor_iff (P : MultiSquareRootIntegralitySplitPackage A S D)
    (M : Type*) [AddCommGroup M] [Module A M] :
    Subsingleton (S ⊗[A] M) ↔ Subsingleton M :=
  P.ext.subsingleton_tensor_iff

/-- Sign-invariant elements recover the base module `M` when `2` is a unit. -/
theorem forall_sign_eq_self_iff (P : MultiSquareRootIntegralitySplitPackage A S D)
    (h2 : IsUnit (2 : A)) {M : Type*} [AddCommGroup M] [Module A M] (z : S ⊗[A] M) :
    (∀ j, P.ext.sign j z = z) ↔ ∃ m : M, z = (1 : S) ⊗ₜ[A] m :=
  P.ext.forall_sign_eq_self_iff h2 z

/-- Orthogonal idempotent sums permuted by every sign change descend to `A`. -/
theorem exists_descent_of_orthogonal_sum (P : MultiSquareRootIntegralitySplitPackage A S D)
    (h2 : IsUnit (2 : A)) {M : Type*} [AddCommGroup M] [Module A M] (μ : M →ₗ[A] M →ₗ[A] M)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → S ⊗[A] M) (π : ι → Equiv.Perm κ)
    (hsign : ∀ j k, P.ext.sign j (p k) = p (π j k))
    (horth : ∀ k l, MultiRootExt.rootComp μ (p k) (p l) = if k = l then p k else 0) :
    ∃ e : M, ∑ k, p k = (1 : S) ⊗ₜ[A] e ∧ μ e e = e :=
  P.ext.exists_descent_of_orthogonal_sum h2 μ p π hsign horth

/-- Factorization descent through `2 ^ |ι|` copies over `A`. -/
theorem exists_factorization [Fintype ι] (P : MultiSquareRootIntegralitySplitPackage A S D)
    {N P' Q : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P'] [Module A P']
    [AddCommGroup Q] [Module A Q] (μ : N →ₗ[A] P' →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P')
    (q : Q) (h : MultiRootExt.rootComp μ g f = (1 : S) ⊗ₜ[A] q) :
    ∃ (g' : Finset ι → N) (f' : Finset ι → P'), ∑ I, μ (g' I) (f' I) = q :=
  P.ext.exists_factorization μ g f q h

/-- Existence of a full `MultiSquareRootIntegralitySplitPackage` for any finite family of
scalars over a nontrivial commutative ring. -/
theorem exists_of_finite {B : Type u} [CommRing B] [Nontrivial B] {κ : Type*}
    [DecidableEq κ] [Finite κ] (D' : κ → B) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra B T),
      Nonempty (MultiSquareRootIntegralitySplitPackage B T D') := by
  obtain ⟨T, hT, hAlg, ⟨R⟩⟩ := MultiRootExt.exists_of_finite D'
  exact ⟨T, hT, hAlg, ⟨ofMultiRootExt R⟩⟩

/-- When `D i = c i ^ 2` with `2` and all `c i` invertible and `ι` finite, the package
produces the product-splitting equivalence `S ≃ₐ[A] ((ι → ℤˣ) → A)`. -/
def splitEquiv {c : ι → A} (P : MultiSquareRootIntegralitySplitPackage A S (fun i => c i ^ 2))
    [Finite ι] [Invertible (2 : A)] [∀ i, Invertible (c i)] :
    S ≃ₐ[A] ((ι → ℤˣ) → A) :=
  evalPiEquivOfSq P.ext

end MultiSquareRootIntegralitySplitPackage

end IntegralityAndSplit

/-!
## Section 2: `QuadraticSeparabilityBalancingPackage`

Base change of `MultiRootExt`, uniqueness and translation invariance of separability
idempotents, complementary diagonal splittings, and natural 1- and 2-position balancing
summands.
-/

section SeparabilityAndBalancing

/-! ### 2.1 Base change of `MultiRootExt` and compatibility of `sepIdem` -/

section MultiRootBaseChange

variable {A S A' : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [CommRing A'] [Algebra A A'] {ι : Type*} [DecidableEq ι] {D : ι → A}

/-- The `A'`-algebra sign change on `A' ⊗[A] S` induced by `R.conj j`. -/
def multiRootExtBaseChangeConj (R : MultiRootExt A S D) (A' : Type*) [CommRing A']
    [Algebra A A'] (j : ι) : A' ⊗[A] S →ₐ[A'] A' ⊗[A] S where
  toRingHom := (Algebra.TensorProduct.map (AlgHom.id A A') (R.conj j)).toRingHom
  commutes' a' := by
    change Algebra.TensorProduct.map (AlgHom.id A A') (R.conj j) (a' ⊗ₜ[A] (1 : S)) =
      a' ⊗ₜ[A] (1 : S)
    simp

/-- Base change of a `MultiRootExt A S D` along `A → A'`: the adjoined roots `1 ⊗ d_i` give
a `MultiRootExt A' (A' ⊗[A] S) (algebraMap A A' ∘ D)`. -/
def multiRootExtBaseChange (R : MultiRootExt A S D) (A' : Type*) [CommRing A'] [Algebra A A'] :
    MultiRootExt A' (A' ⊗[A] S) (fun i => algebraMap A A' (D i)) where
  d i := (1 : A') ⊗ₜ[A] R.d i
  d_mul_self i := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, R.d_mul_self,
      ← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply A A' (A' ⊗[A] S)]
  basis := R.basis.baseChange A'
  basis_eq I := by
    rw [Module.Basis.baseChange_apply, R.basis_eq]
    exact map_prod (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := S)) R.d I
  conj j := multiRootExtBaseChangeConj R A' j
  conj_d j i := by
    change Algebra.TensorProduct.map (AlgHom.id A A') (R.conj j) ((1 : A') ⊗ₜ[A] R.d i) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, R.conj_d]
    split_ifs <;> simp [TensorProduct.tmul_neg]

/-- The base-changed separability idempotent of `R : MultiRootExt A S D` equals the intrinsic
separability idempotent of `multiRootExtBaseChange R A'`, by uniqueness of separability
idempotents. -/
theorem tensorRingHom_sepIdem_eq_baseChange [Fintype ι]
    (R : MultiRootExt A S D) [Invertible (2 : A)] [∀ i, Invertible (D i)] :
    letI : Invertible (2 : A') := (Invertible.map (algebraMap A A') 2).copy 2 (map_ofNat _ 2).symm
    letI : ∀ i, Invertible (algebraMap A A' (D i)) :=
      fun i => Invertible.map (algebraMap A A') (D i)
    ExoticS4.tensorRingHom (algebraMap A A')
      (Algebra.TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S).toRingHom
      ExoticS4.includeRight_comp_algebraMap R.sepIdem =
    (multiRootExtBaseChange R A').sepIdem := by
  let _ : Invertible (2 : A') := (Invertible.map (algebraMap A A') 2).copy 2 (map_ofNat _ 2).symm
  let _ : ∀ i, Invertible (algebraMap A A' (D i)) :=
    fun i => Invertible.map (algebraMap A A') (D i)
  exact R.isSeparabilityIdempotent.baseChange.unique
    (multiRootExtBaseChange R A').isSeparabilityIdempotent

end MultiRootBaseChange

/-! ### 2.2 Diagonal complement, balancing uniqueness, and naturality -/

section BalancingBridges

variable {T S : Type*} [CommRing T] [CommRing S] [Algebra T S]

/-- Multiplication `S ⊗[T] S →ₗ[S] S` as an `S`-linear map for the left `S`-action. -/
def lmulLinearS (T S : Type*) [CommRing T] [CommRing S] [Algebra T S] : S ⊗[T] S →ₗ[S] S where
  toFun := Algebra.TensorProduct.lmul' T
  map_add' := map_add _
  map_smul' s z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    | add x y hx hy =>
      simp only [smul_add, map_add, RingHom.id_apply] at hx hy ⊢
      rw [hx, hy]

@[simp]
theorem lmulLinearS_apply (z : S ⊗[T] S) :
    lmulLinearS T S z = Algebra.TensorProduct.lmul' T z := rfl

/-- For any separability idempotent `e`, `lmulLinearS T S ∘ₗ diagonalSection e = id` as
`S`-linear maps. -/
theorem lmulLinearS_comp_diagonalSection {e : S ⊗[T] S} (he : IsSeparabilityIdempotent T e) :
    lmulLinearS T S ∘ₗ ExoticS4.diagonalSection e = LinearMap.id :=
  LinearMap.ext fun s => he.lmul'_diagonalSection s

/-- The diagonal splitting of `S ⊗[T] S` as complementary `S`-submodules:
`ker μ ⊕ range (diagonalSection e) = S ⊗[T] S`. -/
theorem isCompl_ker_lmulLinearS_range_diagonalSection {e : S ⊗[T] S}
    (he : IsSeparabilityIdempotent T e) :
    IsCompl (LinearMap.ker (lmulLinearS T S))
      (LinearMap.range (ExoticS4.diagonalSection e)) :=
  ExoticS4.isCompl_ker_range_of_comp_eq_id (lmulLinearS_comp_diagonalSection he)

/-- Independence of `balancingSection` from the choice of separability idempotent: any two
separability idempotents define the exact same section `X ⊗[S] Y →ₗ[S] X ⊗[T] Y`. -/
theorem balancingSection_eq_of_isSeparabilityIdempotent {X Y : Type*}
    [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y]
    {e e' : S ⊗[T] S} (he : IsSeparabilityIdempotent T e)
    (he' : IsSeparabilityIdempotent T e') :
    ExoticS4.balancingSection (X := X) (Y := Y) he =
      ExoticS4.balancingSection (X := X) (Y := Y) he' := by
  have h : e = e' := he.unique he'
  subst h
  rfl

/-- On `S ⊗[S] S`, the balancing section of `s ⊗ₜ 1` recovers `diagonalSection e s`. -/
theorem balancingSection_tmul_one_eq_diagonalSection {e : S ⊗[T] S}
    (he : IsSeparabilityIdempotent T e) (s : S) :
    ExoticS4.balancingSection (X := S) (Y := S) he (s ⊗ₜ[S] (1 : S)) =
      ExoticS4.diagonalSection e s := by
  rw [ExoticS4.balancingSection_tmul, ExoticS4.diagonalSection_apply]
  have hact : ∀ z : S ⊗[T] S,
      ExoticS4.pairAction T S S S z (s ⊗ₜ[T] (1 : S)) = (s ⊗ₜ[T] (1 : S)) * z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [ExoticS4.pairAction_tmul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        smul_eq_mul, smul_eq_mul, mul_comm a s, one_mul, mul_one]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  exact hact e

/-- Naturality of `balancingMap₂` in three `S`-linear maps `f, g, h`. -/
theorem map_comp_balancingMap₂ {X Y Z X' Y' Z' : Type*}
    [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y]
    [AddCommGroup Z] [Module S Z] [Module T Z] [IsScalarTower T S Z]
    [AddCommGroup X'] [Module S X'] [Module T X'] [IsScalarTower T S X']
    [AddCommGroup Y'] [Module S Y'] [Module T Y'] [IsScalarTower T S Y']
    [AddCommGroup Z'] [Module S Z'] [Module T Z'] [IsScalarTower T S Z']
    (f : X →ₗ[S] X') (g : Y →ₗ[S] Y') (h : Z →ₗ[S] Z') :
    TensorProduct.map (TensorProduct.map f g) h ∘ₗ ExoticS4.balancingMap₂ T S X Y Z =
      ExoticS4.balancingMap₂ T S X' Y' Z' ∘ₗ
        AlgebraTensorModule.map (AlgebraTensorModule.map f (g.restrictScalars T))
          (h.restrictScalars T) := by
  ext x y z
  rfl

/-- Naturality of `balancingSection₂` in three `S`-linear maps `f, g, h`. -/
theorem balancingSection₂_comp_map {X Y Z X' Y' Z' : Type*}
    [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y]
    [AddCommGroup Z] [Module S Z] [Module T Z] [IsScalarTower T S Z]
    [AddCommGroup X'] [Module S X'] [Module T X'] [IsScalarTower T S X']
    [AddCommGroup Y'] [Module S Y'] [Module T Y'] [IsScalarTower T S Y']
    [AddCommGroup Z'] [Module S Z'] [Module T Z'] [IsScalarTower T S Z']
    {e : S ⊗[T] S} (he : IsSeparabilityIdempotent T e)
    (f : X →ₗ[S] X') (g : Y →ₗ[S] Y') (h : Z →ₗ[S] Z') :
    ExoticS4.balancingSection₂ (X := X') (M := Y') (D := Z') he ∘ₗ
        TensorProduct.map (TensorProduct.map f g) h =
      AlgebraTensorModule.map (AlgebraTensorModule.map f (g.restrictScalars T))
        (h.restrictScalars T) ∘ₗ ExoticS4.balancingSection₂ (X := X) (M := Y) (D := Z) he := by
  have h1 : ExoticS4.balancingSection (X := X' ⊗[S] Y') (Y := Z') he ∘ₗ
      TensorProduct.map (TensorProduct.map f g) h =
      AlgebraTensorModule.map (TensorProduct.map f g) (h.restrictScalars T) ∘ₗ
        ExoticS4.balancingSection (X := X ⊗[S] Y) (Y := Z) he :=
    ExoticS4.balancingSection_comp_map he (TensorProduct.map f g) h
  have h2 : AlgebraTensorModule.rTensor T Z' (ExoticS4.balancingSection (X := X') (Y := Y') he) ∘ₗ
      AlgebraTensorModule.map (TensorProduct.map f g) (h.restrictScalars T) =
      AlgebraTensorModule.map (AlgebraTensorModule.map f (g.restrictScalars T))
        (h.restrictScalars T) ∘ₗ
        AlgebraTensorModule.rTensor T Z (ExoticS4.balancingSection (X := X) (Y := Y) he) := by
    ext x y z
    change ExoticS4.balancingSection he (f x ⊗ₜ[S] g y) ⊗ₜ[T] h z =
      AlgebraTensorModule.map f (g.restrictScalars T)
        (ExoticS4.balancingSection he (x ⊗ₜ[S] y)) ⊗ₜ[T] h z
    have hsec := LinearMap.congr_fun (ExoticS4.balancingSection_comp_map he f g) (x ⊗ₜ[S] y)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hsec
    rw [hsec]
  rw [ExoticS4.balancingSection₂, ExoticS4.balancingSection₂, LinearMap.comp_assoc, h1,
    ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]

/-- The explicit diagonal separability idempotent of `A × A` over `A`. -/
def prodDiagIdem (A : Type*) [CommRing A] : (A × A) ⊗[A] (A × A) :=
  (1, 0) ⊗ₜ[A] (1, 0) + (0, 1) ⊗ₜ[A] (0, 1)

theorem isSeparabilityIdempotent_prodDiagIdem (A : Type*) [CommRing A] :
    IsSeparabilityIdempotent A (prodDiagIdem A) where
  tmul_one_mul s := by
    rcases s with ⟨a, b⟩
    simp only [prodDiagIdem, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk,
      mul_one, one_mul, mul_zero]
    have ha : (a, (0 : A)) = a • (1, 0) := by ext <;> simp
    have hb : ((0 : A), b) = b • (0, 1) := by ext <;> simp
    rw [ha, hb, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  lmul'_eq_one := by
    simp [prodDiagIdem]

/-- Under `SquareSplit.evalProdEquiv c`, the quadratic separability idempotent of
`SquareRootExt.adjoinRoot (c ^ 2)` maps to `prodDiagIdem A` (by uniqueness of separability
idempotents). -/
theorem tensorRingHom_evalProd_sepIdem {A : Type*} [CommRing A] [Nontrivial A] (c : A)
    [Invertible (2 : A)] [Invertible c] :
    letI : Invertible (c ^ 2) := invertiblePow c 2
    ExoticS4.tensorRingHom (RingHom.id A) (SquareSplit.evalProd c).toRingHom
      (RingHom.ext fun a => (SquareSplit.evalProd c).commutes a)
      (SquareRootExt.adjoinRoot (c ^ 2)).sepIdem = prodDiagIdem A := by
  let _ : Invertible (c ^ 2) := invertiblePow c 2
  have hspan : Submodule.span A (Set.range (SquareSplit.evalProd c).toRingHom) = ⊤ := by
    refine eq_top_iff.mpr fun p _ => ?_
    obtain ⟨x, hx⟩ := SquareSplit.evalProd_surjective c p
    exact Submodule.subset_span ⟨x, hx⟩
  exact ((SquareRootExt.adjoinRoot (c ^ 2)).isSeparabilityIdempotent.tensorRingHom
    (RingHom.id A) (SquareSplit.evalProd c).toRingHom
    (RingHom.ext fun a => (SquareSplit.evalProd c).commutes a) hspan).unique
    (isSeparabilityIdempotent_prodDiagIdem A)

end BalancingBridges

/-! ### 2.3 `QuadraticSeparabilityBalancingPackage` -/

/-- Combined separability, formal unramifiedness, translation invariance, and direct-summand
balancing data for a commutative `T`-algebra `S`. -/
structure QuadraticSeparabilityBalancingPackage (T S : Type*) [CommRing T] [CommRing S]
    [Algebra T S] where
  /-- The unique separability idempotent `e ∈ S ⊗[T] S`. -/
  sepIdem : S ⊗[T] S
  /-- Proof that `sepIdem` is a separability idempotent. -/
  isSep : IsSeparabilityIdempotent T sepIdem
  /-- `sepIdem` is idempotent in `S ⊗[T] S`. -/
  isIdem : IsIdempotentElem sepIdem
  /-- Finite-type / essentially finite-type witness. -/
  essFinite : Algebra.EssFiniteType T S
  /-- Formal unramifiedness of `S / T`. -/
  unramified : Algebra.FormallyUnramified T S

namespace QuadraticSeparabilityBalancingPackage

variable {T S : Type*} [CommRing T] [CommRing S] [Algebra T S]

/-- Construct the package from any `SquareRootExt T S D` with `2` and `D` invertible. -/
def ofSquareRootExt {D : T} (R : SquareRootExt T S D)
    [Invertible (2 : T)] [Invertible D] :
    QuadraticSeparabilityBalancingPackage T S :=
  letI : Module.Finite T S := Module.Finite.of_basis R.basis
  { sepIdem := R.sepIdem
    isSep := R.isSeparabilityIdempotent
    isIdem := R.isIdempotentElem_sepIdem
    essFinite := inferInstance
    unramified := R.formallyUnramified }

/-- Construct the package from any finite `MultiRootExt T S D` with `2` and all `D i`
invertible. -/
def ofMultiRootExt {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → T}
    (R : MultiRootExt T S D) [Invertible (2 : T)] [∀ i, Invertible (D i)] :
    QuadraticSeparabilityBalancingPackage T S :=
  letI : Module.Finite T S := Module.Finite.of_basis R.basis
  { sepIdem := R.sepIdem
    isSep := R.isSeparabilityIdempotent
    isIdem := R.isIdempotentElem_sepIdem
    essFinite := inferInstance
    unramified := R.formallyUnramified }

/-- Base change of a `QuadraticSeparabilityBalancingPackage` along any `T → T'`. -/
def baseChange (P : QuadraticSeparabilityBalancingPackage T S) (T' : Type*) [CommRing T']
    [Algebra T T'] :
    QuadraticSeparabilityBalancingPackage T' (T' ⊗[T] S) :=
  letI : Algebra.EssFiniteType T S := P.essFinite
  letI : Algebra.EssFiniteType T' (T' ⊗[T] S) := inferInstance
  let e' := ExoticS4.tensorRingHom (algebraMap T T')
    (Algebra.TensorProduct.includeRight : S →ₐ[T] T' ⊗[T] S).toRingHom
    ExoticS4.includeRight_comp_algebraMap P.sepIdem
  let hsep : IsSeparabilityIdempotent T' e' := P.isSep.baseChange
  { sepIdem := e'
    isSep := hsep
    isIdem := hsep.isIdempotentElem
    essFinite := inferInstance
    unramified := hsep.formallyUnramified }

/-- Transport of a `QuadraticSeparabilityBalancingPackage` along a spanning ring map `τ`
lying over `ψ`. -/
def ofTensorRingHom (P : QuadraticSeparabilityBalancingPackage T S)
    {T' S' : Type*} [CommRing T'] [CommRing S'] [Algebra T' S'] [Algebra.EssFiniteType T' S']
    (ψ : T →+* T') (τ : S →+* S')
    (h : τ.comp (algebraMap T S) = (algebraMap T' S').comp ψ)
    (hτ : Submodule.span T' (Set.range τ) = ⊤) :
    QuadraticSeparabilityBalancingPackage T' S' :=
  let hsep := P.isSep.tensorRingHom ψ τ h hτ
  { sepIdem := ExoticS4.tensorRingHom ψ τ h P.sepIdem
    isSep := hsep
    isIdem := hsep.isIdempotentElem
    essFinite := inferInstance
    unramified := hsep.formallyUnramified }

/-- Uniqueness of the separability idempotent across any two packages for `S / T`. -/
theorem sepIdem_eq (P₁ P₂ : QuadraticSeparabilityBalancingPackage T S) :
    P₁.sepIdem = P₂.sepIdem :=
  P₁.isSep.unique P₂.isSep

/-- Translation equivariance: any two spanning maps `τ₁, τ₂ : S →+* S'` send `P.sepIdem` to
the exact same element. -/
theorem translation_invariant (P : QuadraticSeparabilityBalancingPackage T S)
    {T' S' : Type*} [CommRing T'] [CommRing S'] [Algebra T' S']
    (ψ₁ ψ₂ : T →+* T') (τ₁ τ₂ : S →+* S')
    (h₁ : τ₁.comp (algebraMap T S) = (algebraMap T' S').comp ψ₁)
    (h₂ : τ₂.comp (algebraMap T S) = (algebraMap T' S').comp ψ₂)
    (hτ₁ : Submodule.span T' (Set.range τ₁) = ⊤)
    (hτ₂ : Submodule.span T' (Set.range τ₂) = ⊤) :
    ExoticS4.tensorRingHom ψ₁ τ₁ h₁ P.sepIdem =
      ExoticS4.tensorRingHom ψ₂ τ₂ h₂ P.sepIdem :=
  P.isSep.tensorRingHom_eq_tensorRingHom ψ₁ ψ₂ τ₁ τ₂ h₁ h₂ hτ₁ hτ₂

/-- Intertwining of diagonal sections along any spanning map `τ : S →+* S'`. -/
theorem diagonalSection_natural (P : QuadraticSeparabilityBalancingPackage T S)
    {T' S' : Type*} [CommRing T'] [CommRing S'] [Algebra T' S']
    (P' : QuadraticSeparabilityBalancingPackage T' S')
    (ψ : T →+* T') (τ : S →+* S')
    (h : τ.comp (algebraMap T S) = (algebraMap T' S').comp ψ)
    (hτ : Submodule.span T' (Set.range τ) = ⊤) (s : S) :
    ExoticS4.tensorRingHom ψ τ h (ExoticS4.diagonalSection P.sepIdem s) =
      ExoticS4.diagonalSection P'.sepIdem (τ s) :=
  P.isSep.tensorRingHom_diagonalSection P'.isSep ψ τ h hτ s

/-- The diagonal complementary splitting of `S ⊗[T] S`. -/
theorem isCompl_diagonal (P : QuadraticSeparabilityBalancingPackage T S) :
    IsCompl (LinearMap.ker (lmulLinearS T S))
      (LinearMap.range (ExoticS4.diagonalSection P.sepIdem)) :=
  isCompl_ker_lmulLinearS_range_diagonalSection P.isSep

/-- Single-position balancing section and direct-summand splitting of `X ⊗[S] Y` inside
`X ⊗[T] Y`. -/
def balancingSection (P : QuadraticSeparabilityBalancingPackage T S)
    (X Y : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y] :
    X ⊗[S] Y →ₗ[S] X ⊗[T] Y :=
  ExoticS4.balancingSection P.isSep

theorem balancingMap_comp_section (P : QuadraticSeparabilityBalancingPackage T S)
    (X Y : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y] :
    ExoticS4.balancingMap T S X Y ∘ₗ P.balancingSection X Y = LinearMap.id :=
  ExoticS4.balancingMap_comp_balancingSection P.isSep

theorem isCompl_balancing (P : QuadraticSeparabilityBalancingPackage T S)
    (X Y : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y] :
    IsCompl (LinearMap.ker (ExoticS4.balancingMap T S X Y))
      (LinearMap.range (P.balancingSection X Y)) :=
  ExoticS4.isCompl_ker_balancingMap_range_balancingSection P.isSep

/-- Two-position balancing section and direct-summand splitting of `(X ⊗[S] M) ⊗[S] D` inside
`(X ⊗[T] M) ⊗[T] D`. -/
def balancingSection₂ (P : QuadraticSeparabilityBalancingPackage T S)
    (X M D : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower T S M]
    [AddCommGroup D] [Module S D] [Module T D] [IsScalarTower T S D] :
    (X ⊗[S] M) ⊗[S] D →ₗ[S] (X ⊗[T] M) ⊗[T] D :=
  ExoticS4.balancingSection₂ P.isSep

theorem isCompl_balancing₂ (P : QuadraticSeparabilityBalancingPackage T S)
    (X M D : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower T S M]
    [AddCommGroup D] [Module S D] [Module T D] [IsScalarTower T S D] :
    IsCompl (LinearMap.ker (ExoticS4.balancingMap₂ T S X M D))
      (LinearMap.range (P.balancingSection₂ X M D)) :=
  ExoticS4.isCompl_ker_balancingMap₂_range_balancingSection₂ P.isSep

end QuadraticSeparabilityBalancingPackage

end SeparabilityAndBalancing

/-!
## Section 3: `SignSectorIdempotentPackage`

Exact identification of `SignIdempotents` with `SectorIdempotents`, simultaneous eigenspace
direct-sum decompositions, lifting of noncommutative involutions with locally nilpotent
adjoint action into `Subring.center R`, collision orthogonality, and separability of
`ProfileAlgebra`.
-/

section SignAndSector

/-! ### 3.1 Identification of `signIdempotent` with `sectorIdempotent` and eigenspaces -/

section CommutativeSectors

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {σ : Type*}

/-- Lifting `SignIdempotents.signIdempotent` along `ProfileAlgebra.lift u` produces
`SectorIdempotents.sectorIdempotent u`. -/
theorem lift_signIdempotent_eq_sectorIdempotent [Fintype σ] [Invertible (2 : k)]
    [Invertible (2 : R)] (u : σ → R) (hu : ∀ s, u s * u s = 1) (ω : σ → ℤˣ) :
    SignIdempotents.ProfileAlgebra.lift (k := k) u (fun s => by rw [sq, hu s])
      (SignIdempotents.signIdempotent (k := k) ω) =
    SectorIdempotents.sectorIdempotent u ω := by
  rw [SignIdempotents.signIdempotent, map_prod, SectorIdempotents.sectorIdempotent]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_smul, map_add, map_one, map_zsmul, SignIdempotents.ProfileAlgebra.lift_v,
    Algebra.smul_def, zsmul_eq_mul]
  have h2 : algebraMap k R (⅟(2 : k)) = ⅟(2 : R) :=
    (invOf_eq_right_inv (by
      rw [← map_ofNat (algebraMap k R) 2, ← map_mul, mul_invOf_self, map_one])).symm
  rw [h2]

/-- Inside `ProfileAlgebra k σ`, `signIdempotent ω` coincides identically with
`sectorIdempotent ProfileAlgebra.v ω`. -/
theorem signIdempotent_eq_sectorIdempotent [Fintype σ] [Invertible (2 : k)] (ω : σ → ℤˣ) :
    letI : Invertible (2 : SignIdempotents.ProfileAlgebra k σ) :=
      (Invertible.map (algebraMap k _) 2).copy 2 (map_ofNat _ 2).symm
    SignIdempotents.signIdempotent (k := k) ω =
      SectorIdempotents.sectorIdempotent (SignIdempotents.ProfileAlgebra.v (k := k)) ω := by
  let _ : Invertible (2 : SignIdempotents.ProfileAlgebra k σ) :=
    (Invertible.map (algebraMap k _) 2).copy 2 (map_ofNat _ 2).symm
  rw [SignIdempotents.signIdempotent, SectorIdempotents.sectorIdempotent]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, zsmul_eq_mul]
  rfl

/-- Eigenvalue equation for general `SectorIdempotents.sectorIdempotent`:
`u s * p_χ = χ s * p_χ`. -/
theorem mul_sectorIdempotent [Fintype σ] [Invertible (2 : R)] (u : σ → R)
    (hu : ∀ s, u s * u s = 1) (s : σ) (χ : σ → ℤˣ) :
    u s * SectorIdempotents.sectorIdempotent u χ =
      (χ s : R) * SectorIdempotents.sectorIdempotent u χ := by
  classical
  rw [SectorIdempotents.sectorIdempotent, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← mul_assoc]
  have hfac : u s * (⅟(2 : R) * (1 + (χ s : R) * u s)) =
      (χ s : R) * (⅟(2 : R) * (1 + (χ s : R) * u s)) := by
    have hsq := hu s
    have hchi := SectorIdempotents.units_int_sq (R := R) (χ s)
    calc u s * (⅟(2 : R) * (1 + (χ s : R) * u s))
        = ⅟(2 : R) * (u s + (χ s : R) * (u s * u s)) := by ring
      _ = ⅟(2 : R) * (u s + (χ s : R)) := by rw [hsq, mul_one]
      _ = ⅟(2 : R) * (((χ s : R) * (χ s : R)) * u s + (χ s : R)) := by rw [hchi, one_mul]
      _ = (χ s : R) * (⅟(2 : R) * (1 + (χ s : R) * u s)) := by ring
  rw [hfac, mul_assoc]

/-- Unified orthogonality formula `p_χ * p_χ' = if χ = χ' then p_χ else 0`. -/
theorem sectorIdempotent_mul_eq_ite [Fintype σ] [Invertible (2 : R)]
    (u : σ → R) (hu : ∀ s, u s * u s = 1) (χ χ' : σ → ℤˣ) :
    SectorIdempotents.sectorIdempotent u χ * SectorIdempotents.sectorIdempotent u χ' =
      if χ = χ' then SectorIdempotents.sectorIdempotent u χ else 0 := by
  split_ifs with h
  · subst h
    exact SectorIdempotents.sectorIdempotent_mul_self u hu χ
  · have hne : ∃ s, χ s ≠ χ' s := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact SectorIdempotents.sectorIdempotent_mul_eq_zero_of_ne u hu hne

/-- The simultaneous `χ`-eigenspace of the commuting involutions `u` on an `R`-module `M`. -/
def sectorSubmodule (u : σ → R) (M : Type*) [AddCommGroup M] [Module R M]
    (χ : σ → ℤˣ) : Submodule R M where
  carrier := { m : M | ∀ s, u s • m = (χ s : R) • m }
  add_mem' ha hb s := by rw [smul_add, smul_add, ha s, hb s]
  zero_mem' s := by simp
  smul_mem' r m hm s := by rw [smul_comm, hm s, smul_comm]

/-- A vector lies in the simultaneous `χ`-eigenspace if and only if `p_χ • m = m`. -/
theorem mem_sectorSubmodule_iff [Fintype σ] [Invertible (2 : R)] (u : σ → R)
    (hu : ∀ s, u s * u s = 1) {M : Type*} [AddCommGroup M] [Module R M]
    (χ : σ → ℤˣ) (m : M) :
    m ∈ sectorSubmodule u M χ ↔ SectorIdempotents.sectorIdempotent u χ • m = m := by
  constructor
  · intro hm
    rw [SectorIdempotents.sectorIdempotent]
    have hfac : ∀ (t : Finset σ),
        (∏ s ∈ t, (⅟(2 : R) * (1 + (χ s : R) * u s))) • m = m := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert s t hs ih =>
        rw [Finset.prod_insert hs, mul_smul, ih, mul_smul, add_smul, mul_smul,
          hm s, ← mul_smul, SectorIdempotents.units_int_sq (R := R) (χ s),
          ← add_smul, one_add_one_eq_two, ← mul_smul, invOf_mul_self, one_smul]
    exact hfac Finset.univ
  · intro hp s
    rw [← hp, ← mul_smul, mul_sectorIdempotent u hu s χ, mul_smul]

/-- Every element of an `R`-module decomposes as `m = ∑ χ, p_χ • m`. -/
theorem sum_sectorIdempotent_smul [Fintype σ] [DecidableEq σ] [Invertible (2 : R)]
    (u : σ → R) {M : Type*} [AddCommGroup M] [Module R M] (m : M) :
    ∑ χ : σ → ℤˣ, SectorIdempotents.sectorIdempotent u χ • m = m := by
  rw [← Finset.sum_smul, SectorIdempotents.sum_sectorIdempotent u, one_smul]

/-- The simultaneous eigenspaces `sectorSubmodule u M χ` form an internal direct sum
decomposition of `M`. -/
theorem isInternal_sectorSubmodule [Fintype σ] [Invertible (2 : R)]
    (u : σ → R) (hu : ∀ s, u s * u s = 1) (M : Type*) [AddCommGroup M] [Module R M] :
    DirectSum.IsInternal (sectorSubmodule u M) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro χ
    rw [Submodule.disjoint_def]
    intro m hm hsup
    have hp : SectorIdempotents.sectorIdempotent u χ • m = m :=
      (mem_sectorSubmodule_iff u hu χ m).mp hm
    have hzero : SectorIdempotents.sectorIdempotent u χ • m = 0 := by
      have hle : (⨆ χ' ≠ χ, sectorSubmodule u M χ') ≤
          LinearMap.ker (Algebra.lsmul R R M (SectorIdempotents.sectorIdempotent u χ)) := by
        refine iSup₂_le fun χ' hne x hx => ?_
        change SectorIdempotents.sectorIdempotent u χ • x = 0
        rw [← (mem_sectorSubmodule_iff u hu χ' x).mp hx, ← mul_smul,
          sectorIdempotent_mul_eq_ite u hu χ χ']
        simp [Ne.symm hne]
      exact hle hsup
    exact hp.symm.trans hzero
  · refine eq_top_iff.mpr fun m _ => ?_
    rw [← sum_sectorIdempotent_smul u m]
    refine sum_mem fun χ _ => Submodule.mem_iSup_of_mem χ ?_
    rw [mem_sectorSubmodule_iff u hu χ, ← mul_smul,
      SectorIdempotents.sectorIdempotent_mul_self u hu χ]

end CommutativeSectors

/-! ### 3.2 Separability and formal unramifiedness of `ProfileAlgebra` -/

section ProfileSeparability

variable {k : Type*} [CommRing k] {σ : Type*} [Fintype σ] [Invertible (2 : k)]

/-- The canonical separability idempotent `∑ ω, e_ω ⊗ e_ω` of `ProfileAlgebra k σ`. -/
def profileSepIdem (k σ : Type*) [CommRing k] [Fintype σ] [DecidableEq σ] [Invertible (2 : k)] :
    SignIdempotents.ProfileAlgebra k σ ⊗[k] SignIdempotents.ProfileAlgebra k σ :=
  ∑ ω : σ → ℤˣ, SignIdempotents.signIdempotent (k := k) ω ⊗ₜ[k]
    SignIdempotents.signIdempotent (k := k) ω

/-- `profileSepIdem k σ` is a separability idempotent of `ProfileAlgebra k σ` over `k`. -/
theorem isSeparabilityIdempotent_profileSepIdem [DecidableEq σ] :
    IsSeparabilityIdempotent k (profileSepIdem k σ) where
  tmul_one_mul s := by
    rw [profileSepIdem, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, SignIdempotents.mul_signIdempotent, TensorProduct.smul_tmul]
  lmul'_eq_one := by
    rw [profileSepIdem, map_sum]
    simp only [Algebra.TensorProduct.lmul'_apply_tmul,
      SignIdempotents.signIdempotent_mul_self, SignIdempotents.sum_signIdempotent]

omit [Fintype σ] in
/-- `ProfileAlgebra k σ` is formally unramified over `k` when `σ` is finite and `2` is
invertible. -/
theorem formallyUnramified_profileAlgebra [Finite σ] :
    Algebra.FormallyUnramified k (SignIdempotents.ProfileAlgebra k σ) := by
  classical
  let _ := Fintype.ofFinite σ
  have : Module.Finite k (SignIdempotents.ProfileAlgebra k σ) :=
    Module.Finite.of_basis (SignIdempotents.signBasis k σ)
  exact (isSeparabilityIdempotent_profileSepIdem (k := k) (σ := σ)).formallyUnramified

end ProfileSeparability

/-! ### 3.3 Noncommutative central involutions via locally nilpotent adjoint action -/

section NoncommutativeCentralSectors

variable {R : Type*} [Ring R] [Invertible (2 : R)] {ι : Type*}

/-- If `u : ι → R` are involutions in a (possibly noncommutative) ring `R` with `2` invertible
and locally nilpotent adjoint actions `y ↦ u i * y - y * u i`, then every `u i` lies in
`Subring.center R`. -/
theorem mem_center_of_sq_eq_one_of_ad_locallyNilpotent {u : ι → R}
    (hu : ∀ i, u i * u i = 1)
    (hnil : ∀ i (x : R), ∃ n : ℕ, (fun y => u i * y - y * u i)^[n] x = 0) (i : ι) :
    u i ∈ Subring.center R :=
  Subring.mem_center_iff.mpr fun x =>
    (ExoticS4.central_of_sq_eq_one_of_ad_locallyNilpotent (u i) (hu i) (hnil i) x).symm

/-- `2` is invertible in `Subring.center R` whenever `2` is invertible in `R`. -/
@[instance_reducible]
def invertibleTwoCenter (R : Type*) [Ring R] [Invertible (2 : R)] :
    Invertible (2 : Subring.center R) where
  invOf := ⟨⅟(2 : R), Subring.mem_center_iff.mpr fun x =>
    ((Commute.ofNat_left 2 x).invOf_left).eq.symm⟩
  invOf_mul_self := Subtype.ext (invOf_mul_self (2 : R))
  mul_invOf_self := Subtype.ext (mul_invOf_self (2 : R))

/-- Package lifting a finite family of involutions with locally nilpotent adjoint action in a
possibly noncommutative ring `R` to central orthogonal sector idempotents in
`Subring.center R`. -/
structure CentralInvolutionSectorPackage (R : Type*) [Ring R] [Invertible (2 : R)]
    (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The family of involutions in `R`. -/
  u : ι → R
  /-- Each `u i` squares to `1`. -/
  u_mul_self : ∀ i, u i * u i = 1
  /-- Each adjoint derivation `ad (u i)` is locally nilpotent on `R`. -/
  ad_locallyNilpotent : ∀ i (x : R), ∃ n : ℕ, (fun y => u i * y - y * u i)^[n] x = 0

namespace CentralInvolutionSectorPackage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : CentralInvolutionSectorPackage R ι)

/-- The involutions lifted into the commutative ring `Subring.center R`. -/
def uCenter (i : ι) : Subring.center R :=
  ⟨P.u i, mem_center_of_sq_eq_one_of_ad_locallyNilpotent P.u_mul_self P.ad_locallyNilpotent i⟩

theorem uCenter_mul_self (i : ι) : P.uCenter i * P.uCenter i = 1 :=
  Subtype.ext (P.u_mul_self i)

/-- The central sector idempotent `p_χ ∈ Subring.center R`. -/
def centerIdem (χ : ι → ℤˣ) : Subring.center R :=
  letI := invertibleTwoCenter R
  SectorIdempotents.sectorIdempotent P.uCenter χ

/-- The central sector idempotent viewed as an element of `R`. -/
def idem (χ : ι → ℤˣ) : R := (P.centerIdem χ).val

theorem idem_mem_center (χ : ι → ℤˣ) : P.idem χ ∈ Subring.center R :=
  (P.centerIdem χ).property

theorem idem_commute (χ : ι → ℤˣ) (x : R) : P.idem χ * x = x * P.idem χ :=
  (Subring.mem_center_iff.mp (P.idem_mem_center χ) x).symm

theorem idem_mul_self (χ : ι → ℤˣ) : P.idem χ * P.idem χ = P.idem χ := by
  let _ := invertibleTwoCenter R
  exact congrArg Subtype.val
    (SectorIdempotents.sectorIdempotent_mul_self P.uCenter P.uCenter_mul_self χ)

theorem isIdempotentElem_idem (χ : ι → ℤˣ) : IsIdempotentElem (P.idem χ) :=
  P.idem_mul_self χ

theorem idem_mul_eq_ite (χ χ' : ι → ℤˣ) :
    P.idem χ * P.idem χ' = if χ = χ' then P.idem χ else 0 := by
  let _ := invertibleTwoCenter R
  have h := congrArg Subtype.val
    (sectorIdempotent_mul_eq_ite P.uCenter P.uCenter_mul_self χ χ')
  split_ifs at h ⊢ <;> simpa [idem, centerIdem] using h

theorem sum_idem : ∑ χ : ι → ℤˣ, P.idem χ = 1 := by
  let _ := invertibleTwoCenter R
  have h := congrArg Subtype.val
    (SectorIdempotents.sum_sectorIdempotent P.uCenter)
  simpa [idem, centerIdem] using h

theorem u_mul_idem (i : ι) (χ : ι → ℤˣ) :
    P.u i * P.idem χ = (χ i : R) * P.idem χ := by
  let _ := invertibleTwoCenter R
  have h := congrArg Subtype.val
    (mul_sectorIdempotent P.uCenter P.uCenter_mul_self i χ)
  simpa [idem, centerIdem, uCenter] using h

/-- For each individual involution `P.u i`, the `+1`-sector projector `(1 + u i)/2` is a
central idempotent (bridging to `Toolkit.isIdempotentElem_half_one_add`). -/
theorem isIdempotentElem_half_one_add (i : ι) :
    IsIdempotentElem (⅟(2 : R) * (1 + P.u i)) :=
  ExoticS4.isIdempotentElem_half_one_add (P.u i) (P.u_mul_self i)

/-- Simultaneous `P.u`-eigenspace as an `R`-submodule (preserved by `R` via centrality). -/
def sectorSubmoduleR (M : Type*) [AddCommGroup M] [Module R M] (χ : ι → ℤˣ) :
    Submodule R M where
  carrier := { m : M | ∀ i, P.u i • m = (χ i : R) • m }
  add_mem' ha hb i := by rw [smul_add, smul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' r m hm i := by
    have hcomm : P.u i * r = r * P.u i :=
      (Subring.mem_center_iff.mp (P.uCenter i).property r).symm
    have hchi : (χ i : R) * r = r * (χ i : R) := by
      rcases Int.units_eq_one_or (χ i) with h | h <;> simp [h]
    rw [← mul_smul, hcomm, mul_smul, hm i, ← mul_smul, ← hchi, mul_smul]

theorem mem_sectorSubmoduleR_iff {M : Type*} [AddCommGroup M] [Module R M]
    (χ : ι → ℤˣ) (m : M) :
    m ∈ P.sectorSubmoduleR M χ ↔ P.idem χ • m = m := by
  let _ := invertibleTwoCenter R
  let _ : Module (Subring.center R) M := Module.compHom M (Subring.center R).subtype
  exact mem_sectorSubmodule_iff P.uCenter P.uCenter_mul_self (M := M) χ m

theorem isInternal_sectorSubmoduleR (M : Type*) [AddCommGroup M] [Module R M] :
    DirectSum.IsInternal (P.sectorSubmoduleR M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro χ
    rw [Submodule.disjoint_def]
    intro m hm hsup
    have hp : P.idem χ • m = m := (P.mem_sectorSubmoduleR_iff χ m).mp hm
    let f : M →ₗ[R] M :=
      { toFun := fun x => P.idem χ • x
        map_add' := fun x y => smul_add (P.idem χ) x y
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, ← mul_smul]
          rw [P.idem_commute χ r] }
    have hle : (⨆ χ' ≠ χ, P.sectorSubmoduleR M χ') ≤ LinearMap.ker f := by
      refine iSup₂_le fun χ' hne x hx => ?_
      change P.idem χ • x = 0
      rw [← (P.mem_sectorSubmoduleR_iff χ' x).mp hx, ← mul_smul, P.idem_mul_eq_ite χ χ']
      simp [Ne.symm hne]
    have hzero : P.idem χ • m = 0 := hle hsup
    exact hp.symm.trans hzero
  · refine eq_top_iff.mpr fun m _ => ?_
    have hsum : ∑ χ : ι → ℤˣ, P.idem χ • m = m := by
      rw [← Finset.sum_smul, P.sum_idem, one_smul]
    rw [← hsum]
    refine sum_mem fun χ _ => Submodule.mem_iSup_of_mem χ ?_
    rw [P.mem_sectorSubmoduleR_iff, ← mul_smul, P.idem_mul_self]

end CentralInvolutionSectorPackage

end NoncommutativeCentralSectors

/-! ### 3.4 Collision orthogonality and `SignSectorIdempotentPackage` -/

section CollisionAndPackage

variable {k : Type*} [CommRing k]

/-- For any commutative `k`-algebra `R` with involutions `u : J → R`, pulling back along
`Prod.snd : I × J → J` factors through `SignIdempotents.collision`. -/
theorem lift_comp_snd_eq_comp_collision {R : Type*} [CommRing R] [Algebra k R] {I J : Type*}
    (u : J → R) (hu : ∀ j, u j ^ 2 = 1) :
    SignIdempotents.ProfileAlgebra.lift (k := k) (fun p : I × J => u p.2) (fun p => hu p.2) =
      (SignIdempotents.ProfileAlgebra.lift (k := k) u hu).comp SignIdempotents.collision := by
  ext p
  simp

/-- Collision vanishing for general sector idempotents: if `u' : I × J → R` depends only on
`J`, then `sectorIdempotent u' ω = 0` whenever `ω` is not constant in `I`. -/
theorem sectorIdempotent_comp_snd_eq_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    {I J : Type*} [Fintype I] [Fintype J]
    (u : J → R) (hu : ∀ j, u j * u j = 1)
    {ω : I × J → ℤˣ} {i i' : I} {j : J} (h : ω (i, j) ≠ ω (i', j)) :
    SectorIdempotents.sectorIdempotent (fun p : I × J => u p.2) ω = 0 := by
  let _ : Algebra R R := Algebra.id R
  have h1 := lift_signIdempotent_eq_sectorIdempotent (k := R) (R := R)
    (fun p : I × J => u p.2) (fun p => hu p.2) ω
  rw [← h1, lift_comp_snd_eq_comp_collision (k := R) u (fun j => by rw [sq, hu j]),
    AlgHom.comp_apply, SignIdempotents.collision_signIdempotent_eq_zero h, map_zero]

/-- Diagonal survival for general sector idempotents: if `I` is nonempty and `u' (i, j) = u j`,
then `sectorIdempotent u' (diag η) = sectorIdempotent u η`. -/
theorem sectorIdempotent_comp_snd_diag {R : Type*} [CommRing R] [Invertible (2 : R)]
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (u : J → R) (hu : ∀ j, u j * u j = 1) (η : J → ℤˣ) :
    SectorIdempotents.sectorIdempotent (fun p : I × J => u p.2)
      (SignIdempotents.diag (I := I) η) =
    SectorIdempotents.sectorIdempotent u η := by
  let _ : Algebra R R := Algebra.id R
  have h1 := lift_signIdempotent_eq_sectorIdempotent (k := R) (R := R)
    (fun p : I × J => u p.2) (fun p => hu p.2) (SignIdempotents.diag (I := I) η)
  have h2 := lift_signIdempotent_eq_sectorIdempotent (k := R) (R := R) u hu η
  rw [← h1, ← h2, lift_comp_snd_eq_comp_collision (k := R) u (fun j => by rw [sq, hu j]),
    AlgHom.comp_apply, SignIdempotents.collision_signIdempotent_diag η]

/-- When `I` is nonempty, `SignIdempotents.collision` is surjective. -/
theorem collision_surjective {I J : Type*} [Nonempty I] :
    Function.Surjective (SignIdempotents.collision (k := k) (I := I) (J := J)) := by
  intro y
  have i₀ : I := Classical.arbitrary I
  let sec : SignIdempotents.ProfileAlgebra k J →ₐ[k] SignIdempotents.ProfileAlgebra k (I × J) :=
    SignIdempotents.ProfileAlgebra.lift (fun j => SignIdempotents.ProfileAlgebra.v (i₀, j))
      (fun j => SignIdempotents.ProfileAlgebra.v_sq (i₀, j))
  refine ⟨sec y, ?_⟩
  have hcomp : (SignIdempotents.collision (k := k) (I := I) (J := J)).comp sec = AlgHom.id k _ := by
    ext j; simp [sec]
  exact AlgHom.congr_fun hcomp y

/-- Kernel characterization for `collision`: an element `x` lies in `ker collision` iff its
evaluation vanishes on the diagonal `diag η` for every `η : J → ℤˣ`. -/
theorem collision_eq_zero_iff_eval_diag_eq_zero [Invertible (2 : k)]
    {I J : Type*} [Finite J] (x : SignIdempotents.ProfileAlgebra k (I × J)) :
    SignIdempotents.collision x = 0 ↔
      ∀ η : J → ℤˣ, SignIdempotents.eval x (SignIdempotents.diag η) = 0 := by
  constructor
  · intro h η
    rw [← SignIdempotents.eval_collision, h, map_zero, Pi.zero_apply]
  · intro h
    apply SignIdempotents.eval_injective
    funext η
    rw [SignIdempotents.eval_collision, h η, map_zero, Pi.zero_apply]

/-- Complete orthogonal sign/sector idempotent package for `ProfileAlgebra k σ`. -/
structure SignSectorIdempotentPackage (k σ : Type*) [CommRing k] [Invertible (2 : k)]
    [Fintype σ] [DecidableEq σ] where
  /-- Evaluation isomorphism `ProfileAlgebra k σ ≃ₐ[k] ((σ → ℤˣ) → k)`. -/
  evalEquiv : SignIdempotents.ProfileAlgebra k σ ≃ₐ[k] ((σ → ℤˣ) → k)
  /-- Basis of sign idempotents. -/
  basis : Module.Basis (σ → ℤˣ) k (SignIdempotents.ProfileAlgebra k σ)
  /-- Exact match between `signIdempotent` and `sectorIdempotent`. -/
  sign_eq_sector :
    letI : Invertible (2 : SignIdempotents.ProfileAlgebra k σ) :=
      (Invertible.map (algebraMap k _) 2).copy 2 (map_ofNat _ 2).symm
    ∀ ω : σ → ℤˣ, SignIdempotents.signIdempotent (k := k) ω =
      SectorIdempotents.sectorIdempotent (SignIdempotents.ProfileAlgebra.v (k := k)) ω
  /-- Pairwise orthogonality and idempotence. -/
  orth : ∀ ω ω' : σ → ℤˣ,
    SignIdempotents.signIdempotent (k := k) ω * SignIdempotents.signIdempotent (k := k) ω' =
      if ω = ω' then SignIdempotents.signIdempotent (k := k) ω else 0
  /-- Completeness: sum of sign idempotents is `1`. -/
  sum_one : ∑ ω : σ → ℤˣ, SignIdempotents.signIdempotent (k := k) ω = 1
  /-- Separability and balancing package of `ProfileAlgebra k σ` over `k`. -/
  sepPackage : QuadraticSeparabilityBalancingPackage k (SignIdempotents.ProfileAlgebra k σ)

/-- Canonical instance of `SignSectorIdempotentPackage k σ`. -/
def SignSectorIdempotentPackage.canonical (k σ : Type*) [CommRing k] [Invertible (2 : k)]
    [Fintype σ] [DecidableEq σ] : SignSectorIdempotentPackage k σ :=
  letI : Module.Finite k (SignIdempotents.ProfileAlgebra k σ) :=
    Module.Finite.of_basis (SignIdempotents.signBasis k σ)
  { evalEquiv := SignIdempotents.evalEquiv k σ
    basis := SignIdempotents.signBasis k σ
    sign_eq_sector := signIdempotent_eq_sectorIdempotent
    orth := SignIdempotents.signIdempotent_mul_signIdempotent
    sum_one := SignIdempotents.sum_signIdempotent
    sepPackage :=
      { sepIdem := profileSepIdem k σ
        isSep := isSeparabilityIdempotent_profileSepIdem
        isIdem := isSeparabilityIdempotent_profileSepIdem.isIdempotentElem
        essFinite := inferInstance
        unramified := formallyUnramified_profileAlgebra } }

/-- Collision-orthogonality package pairing `ProfileAlgebra k (I × J)` with
`ProfileAlgebra k J`. -/
structure CollisionSectorPackage (k I J : Type*) [CommRing k] [Invertible (2 : k)]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] where
  /-- Source sign-sector package on `I × J`. -/
  source : SignSectorIdempotentPackage k (I × J)
  /-- Target sign-sector package on `J`. -/
  target : SignSectorIdempotentPackage k J
  /-- Diagonal survival of sign idempotents under `collision`. -/
  diag_survival : ∀ η : J → ℤˣ,
    SignIdempotents.collision (SignIdempotents.signIdempotent (k := k)
      (SignIdempotents.diag (I := I) η)) = SignIdempotents.signIdempotent (k := k) η
  /-- Vanishing of non-diagonal sign idempotents under `collision`. -/
  off_diag_vanishing : ∀ {ω : I × J → ℤˣ} {i i' : I} {j : J},
    ω (i, j) ≠ ω (i', j) →
      SignIdempotents.collision (SignIdempotents.signIdempotent (k := k) ω) = 0
  /-- Surjectivity of `collision`. -/
  surj : Function.Surjective (SignIdempotents.collision (k := k) (I := I) (J := J))

/-- Canonical instance of `CollisionSectorPackage k I J`. -/
def CollisionSectorPackage.canonical (k I J : Type*) [CommRing k] [Invertible (2 : k)]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] :
    CollisionSectorPackage k I J where
  source := SignSectorIdempotentPackage.canonical k (I × J)
  target := SignSectorIdempotentPackage.canonical k J
  diag_survival := SignIdempotents.collision_signIdempotent_diag
  off_diag_vanishing := SignIdempotents.collision_signIdempotent_eq_zero
  surj := collision_surjective

end CollisionAndPackage

end SignAndSector

/-!
## Section 4: `ChebyshevSupportToolkitPackage`

Chebyshev character/power-sum bridges, monic degree/leading-coefficient data, total-residue
divisibility criteria, local-nilpotence algebra, support persistence along exact triangles
and filtrations, cohomology equivalence from `quasiIso_of_stages`, and transcendental
Chebyshev detection.
-/

section ChebyshevSupportToolkit

/-! ### 4.1 Chebyshev `S`, `binomS`, and `C` character & power-sum identities -/

section ChebyshevBridges

/-- Over any commutative ring `R`, `C_{r+2} = S_{r+2} - S_r`. -/
theorem chebyshev_C_eq_S_sub_S {R : Type*} [CommRing R] (r : ℕ) :
    Polynomial.Chebyshev.C R ((r + 2 : ℕ) : ℤ) =
      Polynomial.Chebyshev.S R ((r + 2 : ℕ) : ℤ) - Polynomial.Chebyshev.S R (r : ℤ) := by
  have hC2 : Polynomial.Chebyshev.C R 2 = X ^ 2 - 2 := by
    have := Polynomial.Chebyshev.C_add_two R 0
    simp only [zero_add, Polynomial.Chebyshev.C_one, Polynomial.Chebyshev.C_zero] at this
    rw [this]; ring
  have hS2 : Polynomial.Chebyshev.S R 2 = X ^ 2 - 1 := by
    have := Polynomial.Chebyshev.S_add_two R 0
    simp only [zero_add, Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_zero] at this
    rw [this]; ring
  induction r using Nat.twoStepInduction with
  | zero =>
    change Polynomial.Chebyshev.C R 2 =
      Polynomial.Chebyshev.S R 2 - Polynomial.Chebyshev.S R 0
    rw [hC2, hS2, Polynomial.Chebyshev.S_zero]
    ring
  | one =>
    have hC3 : Polynomial.Chebyshev.C R 3 = X * (X ^ 2 - 2) - X := by
      have := Polynomial.Chebyshev.C_add_two R 1
      norm_num [Polynomial.Chebyshev.C_one] at this
      rw [this, hC2]
    have hS3 : Polynomial.Chebyshev.S R 3 = X * (X ^ 2 - 1) - X := by
      have := Polynomial.Chebyshev.S_add_two R 1
      norm_num [Polynomial.Chebyshev.S_one] at this
      rw [this, hS2]
    change Polynomial.Chebyshev.C R 3 =
      Polynomial.Chebyshev.S R 3 - Polynomial.Chebyshev.S R 1
    rw [hC3, hS3, Polynomial.Chebyshev.S_one]
    ring
  | more r ih0 ih1 =>
    have hc4 : ((r + 2 + 2 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) + 2 := by push_cast; ring
    have hc3 : ((r + 1 + 2 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) + 1 := by push_cast; ring
    have hc2 : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 2 := by push_cast; ring
    have hc1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
    rw [hc4, Polynomial.Chebyshev.C_add_two, Polynomial.Chebyshev.S_add_two,
      ← hc3, ih1, ih0, hc2, Polynomial.Chebyshev.S_add_two, ← hc1]
    ring

/-- Closed binomial formula for `C_{r+2}` via `ChebyshevCharacter.binomS`:
`C_{r+2}(X) = binomS (r + 2) - binomS r`. -/
theorem chebyshev_C_eq_binomS_sub {R : Type*} [CommRing R] (r : ℕ) :
    Polynomial.Chebyshev.C R ((r + 2 : ℕ) : ℤ) =
      ChebyshevCharacter.binomS R (r + 2) - ChebyshevCharacter.binomS R r := by
  rw [chebyshev_C_eq_S_sub_S, ChebyshevCharacter.S_nat_eq_binomS,
    ChebyshevCharacter.S_nat_eq_binomS]

/-- Evaluation of `binomS R r` at `z + z⁻¹` satisfies the Weyl character denominator formula
`(z - z⁻¹) * binomS_r(z + z⁻¹) = z ^ (r + 1) - (z⁻¹) ^ (r + 1)`. -/
theorem mul_aeval_binomS {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (r : ℕ) :
    (z - z⁻¹) * aeval (z + z⁻¹) (ChebyshevCharacter.binomS K r) =
      z ^ (r + 1) - (z⁻¹) ^ (r + 1) := by
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [← ChebyshevCharacter.S_nat_eq_binomS, Nat.cast_zero, Polynomial.Chebyshev.S_zero]
    simp
  | one =>
    rw [← ChebyshevCharacter.S_nat_eq_binomS, Nat.cast_one, Polynomial.Chebyshev.S_one]
    simp only [aeval_X]
    ring
  | more r ih0 ih1 =>
    rw [ChebyshevCharacter.binomS_add_two, map_sub, map_mul, aeval_X]
    have hzinv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc (z - z⁻¹) * ((z + z⁻¹) * aeval (z + z⁻¹) (ChebyshevCharacter.binomS K (r + 1)) -
            aeval (z + z⁻¹) (ChebyshevCharacter.binomS K r))
        = (z + z⁻¹) * ((z - z⁻¹) * aeval (z + z⁻¹) (ChebyshevCharacter.binomS K (r + 1))) -
            (z - z⁻¹) * aeval (z + z⁻¹) (ChebyshevCharacter.binomS K r) := by ring
      _ = (z + z⁻¹) * (z ^ (r + 2) - (z⁻¹) ^ (r + 2)) -
            (z ^ (r + 1) - (z⁻¹) ^ (r + 1)) := by rw [ih1, ih0]
      _ = z ^ (r + 3) - (z⁻¹) ^ (r + 3) +
            (z * z⁻¹ - 1) * (z ^ (r + 1) - (z⁻¹) ^ (r + 1)) := by ring
      _ = z ^ (r + 3) - (z⁻¹) ^ (r + 3) := by rw [hzinv, sub_self, zero_mul, add_zero]

/-- Public degree and leading-coefficient theorem for `Polynomial.Chebyshev.C R n` over any
nontrivial commutative ring `R`. -/
theorem chebyshev_C_natDegree_and_leadingCoeff {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (Polynomial.Chebyshev.C R (n : ℤ)).natDegree = n ∧
      (1 ≤ n → (Polynomial.Chebyshev.C R (n : ℤ)).leadingCoeff = 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨by simp [Polynomial.Chebyshev.C_zero], fun h => absurd h (by omega)⟩
  | one =>
    exact ⟨by simp [Polynomial.Chebyshev.C_one], fun _ => by simp [Polynomial.Chebyshev.C_one]⟩
  | more n ih0 ih1 =>
    have hc2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have ih1_deg : (Polynomial.Chebyshev.C R ((n : ℤ) + 1)).natDegree = n + 1 := by
      simpa [hc1] using ih1.1
    have ih1_lc : (Polynomial.Chebyshev.C R ((n : ℤ) + 1)).leadingCoeff = 1 := by
      simpa [hc1] using ih1.2 (by omega)
    have hmonic : (Polynomial.Chebyshev.C R ((n : ℤ) + 1)).Monic := ih1_lc
    have hXmonic : (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)).Monic :=
      monic_X.mul hmonic
    have hXdeg : (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul hmonic.ne_zero, ih1_deg]
    have hlt_nat : (Polynomial.Chebyshev.C R (n : ℤ)).natDegree <
        (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)).natDegree := by
      rw [ih0.1, hXdeg]; omega
    have hlt_deg : (Polynomial.Chebyshev.C R (n : ℤ)).degree <
        (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)).degree :=
      degree_lt_degree hlt_nat
    rw [hc2]
    refine ⟨?_, fun _ => ?_⟩
    · rw [Polynomial.Chebyshev.C_add_two, natDegree_sub_eq_left_of_natDegree_lt hlt_nat, hXdeg]
    · rw [Polynomial.Chebyshev.C_add_two, leadingCoeff_sub_of_degree_lt hlt_deg]
      exact hXmonic.leadingCoeff

/-- `Polynomial.Chebyshev.C R a` is monic of degree `a` for `a ≥ 1` over any nontrivial
commutative ring `R`. -/
theorem chebyshev_C_monic {R : Type*} [CommRing R] [Nontrivial R] {a : ℕ} (ha : 1 ≤ a) :
    (Polynomial.Chebyshev.C R (a : ℤ)).Monic :=
  (chebyshev_C_natDegree_and_leadingCoeff a).2 ha

/-- `Polynomial.Chebyshev.C R a - 2` is monic of degree `a` for `a ≥ 1`. -/
theorem chebyshev_C_sub_two_monic {R : Type*} [CommRing R] [Nontrivial R] {a : ℕ} (ha : 1 ≤ a) :
    (Polynomial.Chebyshev.C R (a : ℤ) - 2).Monic := by
  have hdeg : (Polynomial.Chebyshev.C R (a : ℤ)).natDegree = a :=
    (chebyshev_C_natDegree_and_leadingCoeff a).1
  have hlt : (2 : R[X]).degree < (Polynomial.Chebyshev.C R (a : ℤ)).degree := by
    refine degree_lt_degree ?_
    rw [natDegree_ofNat, hdeg]; exact ha
  rw [Polynomial.Monic, leadingCoeff_sub_of_degree_lt hlt]
  exact chebyshev_C_monic ha

theorem chebyshev_C_sub_two_natDegree {R : Type*} [CommRing R] [Nontrivial R] {a : ℕ}
    (ha : 1 ≤ a) :
    (Polynomial.Chebyshev.C R (a : ℤ) - 2).natDegree = a := by
  have hdeg : (Polynomial.Chebyshev.C R (a : ℤ)).natDegree = a :=
    (chebyshev_C_natDegree_and_leadingCoeff a).1
  have hlt : (2 : R[X]).natDegree < (Polynomial.Chebyshev.C R (a : ℤ)).natDegree := by
    rw [natDegree_ofNat, hdeg]; exact ha
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]

/-- Root-of-unity detection via `ChebyshevPowerSums.norm_sub_one`: for `z ≠ 0` in a field `K`,
`z ^ a = 1` iff `(C_a - 2).eval (z + z⁻¹) = 0`. -/
theorem zpow_eq_one_iff_eval_chebyshev_C_sub_two_eq_zero {K : Type*} [Field K]
    {z : K} (hz : z ≠ 0) (a : ℤ) :
    z ^ a = 1 ↔ (Polynomial.Chebyshev.C K a - 2).eval (z + z⁻¹) = 0 := by
  have hnorm := ChebyshevPowerSums.norm_sub_one z hz a
  have hneg : (Polynomial.Chebyshev.C K a - 2).eval (z + z⁻¹) =
      -(2 - (Polynomial.Chebyshev.C K a).eval (z + z⁻¹)) := by
    simp [sub_eq_add_neg]
  rw [hneg, neg_eq_zero, ← hnorm, mul_eq_zero]
  constructor
  · intro h
    left; exact sub_eq_zero.mpr h
  · rintro (h | h)
    · exact sub_eq_zero.mp h
    · have hinv : (z⁻¹) ^ a = 1 := sub_eq_zero.mp h
      rw [inv_zpow, inv_eq_one] at hinv
      exact hinv

/-- Power-sum trace invariance: if `a, b ≠ 0` have the same trace `a + a⁻¹ = b + b⁻¹`, then
`b = a ∨ b = a⁻¹` and all Chebyshev power sums agree. -/
theorem pow_sum_eq_of_add_inv_eq {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) :
    (b = a ∨ b = a⁻¹) ∧ ∀ n : ℤ, a ^ n + (a⁻¹) ^ n = b ^ n + (b⁻¹) ^ n := by
  refine ⟨ExoticS4.eq_or_eq_inv_of_add_inv_eq ha hb h, fun n => ?_⟩
  rw [← ChebyshevPowerSums.aeval_chebyshev_C a ha n,
    ← ChebyshevPowerSums.aeval_chebyshev_C b hb n, h]

/-! ### 4.2 Total residue invariance, Chebyshev divisibility, and transcendental detection -/

/-- Iterated invariance of `Toolkit.totalResidue` under multiplication by `D ^ k`. -/
theorem totalResidue_mul_pow {R : Type*} [CommRing R] (D : R[X]) (hD : D.Monic)
    (hdeg : 0 < D.natDegree) (a : ℕ) (ha : 1 ≤ a) (k : ℕ) (F : R[X]) :
    ExoticS4.totalResidue D (a + k) (D ^ k * F) = ExoticS4.totalResidue D a F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, pow_succ', mul_assoc,
      ExoticS4.totalResidue_mul D hD hdeg (a + k) (by omega), ih]

/-- Chebyshev residue divisibility criterion: if all `m * a` moments
`totalResidue (C_a - 2) m (X ^ j * F)` vanish, then `(C_a - 2) ^ m ∣ F`. -/
theorem chebyshev_dvd_of_totalResidue_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {a : ℕ} (ha : 1 ≤ a) (m : ℕ) (F : R[X])
    (h : ∀ j < m * a,
      ExoticS4.totalResidue (Polynomial.Chebyshev.C R (a : ℤ) - 2) m (X ^ j * F) = 0) :
    (Polynomial.Chebyshev.C R (a : ℤ) - 2) ^ m ∣ F := by
  apply ExoticS4.dvd_of_totalResidue_eq_zero _ (chebyshev_C_sub_two_monic ha) m F
  rwa [chebyshev_C_sub_two_natDegree ha]

/-- Root-of-unity vanishing from vanishing Chebyshev total residues: if `m ≥ 1`, `a ≥ 1`,
and all `m * a` moments of `F` modulo `(C_a - 2) ^ m` vanish over a field `K`, then
`F.eval (z + z⁻¹) = 0` for every `a`-th root of unity `z`. -/
theorem eval_eq_zero_at_root_of_unity_of_totalResidue_eq_zero {K : Type*} [Field K]
    {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (F : K[X])
    (h : ∀ j < m * a,
      ExoticS4.totalResidue (Polynomial.Chebyshev.C K (a : ℤ) - 2) m (X ^ j * F) = 0)
    {z : K} (hz : z ≠ 0) (hza : z ^ (a : ℤ) = 1) :
    F.eval (z + z⁻¹) = 0 := by
  obtain ⟨G, hG⟩ := chebyshev_dvd_of_totalResidue_eq_zero ha m F h
  have hroot : (Polynomial.Chebyshev.C K (a : ℤ) - 2).eval (z + z⁻¹) = 0 :=
    (zpow_eq_one_iff_eval_chebyshev_C_sub_two_eq_zero hz (a : ℤ)).mp hza
  rw [hG, eval_mul, eval_pow, hroot, zero_pow (by omega), zero_mul]

/-- Characteristic-free transcendental Chebyshev independence for positive degrees `n + 1`
(valid over ANY field `k`, including characteristic `2`). -/
theorem linearIndependent_chebyshev_C_succ_of_transcendental {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (t : A) (ht : Transcendental k t) :
    LinearIndependent k
      (fun n : ℕ => aeval t (Polynomial.Chebyshev.C k ((n + 1 : ℕ) : ℤ))) := by
  have hpoly : LinearIndependent k (fun n : ℕ => Polynomial.Chebyshev.C k ((n + 1 : ℕ) : ℤ)) := by
    classical
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_contra hgi
    let s' := s.filter (fun j => g j ≠ 0)
    have hne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    obtain ⟨m, hm, hmax⟩ := s'.exists_max_image id hne
    have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hsum_eq : ∑ j ∈ s, g j • Polynomial.Chebyshev.C k ((j + 1 : ℕ) : ℤ) =
        ∑ j ∈ s', g j • Polynomial.Chebyshev.C k ((j + 1 : ℕ) : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => g j ≠ 0)]
      have h0 : ∑ j ∈ s.filter (fun j => ¬ g j ≠ 0),
          g j • Polynomial.Chebyshev.C k ((j + 1 : ℕ) : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have : g j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [this]
      rw [h0, add_zero]
    rw [hsum_eq] at hg
    have hcoeff := congrArg (Polynomial.lcoeff k (m + 1)) hg
    rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ hm] at hcoeff
    simp only [map_smul, Polynomial.lcoeff_apply, smul_eq_mul] at hcoeff
    have herase : ∑ j ∈ s'.erase m,
        g j * (Polynomial.Chebyshev.C k ((j + 1 : ℕ) : ℤ)).coeff (m + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j + 1 < m + 1 := Nat.add_lt_add_right
        (lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)) 1
      rw [coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [(chebyshev_C_natDegree_and_leadingCoeff (j + 1)).1]; exact hjm
    rw [herase, add_zero] at hcoeff
    have hcm : (Polynomial.Chebyshev.C k ((m + 1 : ℕ) : ℤ)).coeff (m + 1) = 1 := by
      have hdeg := (chebyshev_C_natDegree_and_leadingCoeff (R := k) (m + 1)).1
      have hlc := (chebyshev_C_natDegree_and_leadingCoeff (R := k) (m + 1)).2 (by omega)
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      exact hlc
    rw [hcm, mul_one] at hcoeff
    exact hgm hcoeff
  exact hpoly.map' (aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))

/-- Detection of linear independence via positive-degree Chebyshev evaluations of a
transcendental element `t`. -/
theorem linearIndependent_of_chebyshev_detection {k A V W : Type*} [Field k] [CommRing A]
    [Algebra k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (L : V →ₗ[k] W) (R : A →ₗ[k] W) (hR : Function.Injective R)
    (t : A) (ht : Transcendental k t) (c : ℕ → V)
    (h : ∀ n : ℕ, L (c n) = R (aeval t (Polynomial.Chebyshev.C k ((n + 1 : ℕ) : ℤ)))) :
    LinearIndependent k c :=
  ExoticS4.linearIndependent_of_detection L R hR c
    (fun n => aeval t (Polynomial.Chebyshev.C k ((n + 1 : ℕ) : ℤ)))
    (linearIndependent_chebyshev_C_succ_of_transcendental t ht) h

end ChebyshevBridges

/-! ### 4.3 Local nilpotence closure, support persistence, and staged cohomology equivalence -/

section SupportAndStages

variable {R : Type*} [CommRing R]

/-- A finite sum of pairwise commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem locallyNilpotent_finset_sum {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[R] M)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (f j))
    (hnil : ∀ i ∈ s, ∀ x, ∃ n : ℕ, (f i ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((∑ i ∈ s, f i) ^ n) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x
    exact ⟨1, by simp⟩
  | insert a s ha ih =>
    have hcomm_s : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (f j) :=
      fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hnil_s : ∀ i ∈ s, ∀ x, ∃ n : ℕ, (f i ^ n) x = 0 :=
      fun i hi => hnil i (Finset.mem_insert_of_mem hi)
    have hcomm_sum : Commute (f a) (∑ i ∈ s, f i) :=
      Commute.sum_right s _ _ fun i hi =>
        hcomm a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    exact ExoticS4.locallyNilpotent_add (f a) (∑ i ∈ s, f i) hcomm_sum
      (hnil a (Finset.mem_insert_self a s)) (ih hcomm_s hnil_s)

/-- The difference of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem locallyNilpotent_sub {M : Type*} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) (hfg : Commute f g)
    (hf : ∀ x, ∃ n : ℕ, (f ^ n) x = 0) (hg : ∀ x, ∃ n : ℕ, (g ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, ((f - g) ^ n) x = 0 := by
  rw [sub_eq_add_neg]
  refine ExoticS4.locallyNilpotent_add f (-g) hfg.neg_right hf fun x => ?_
  obtain ⟨n, hn⟩ := hg x
  refine ⟨n, ?_⟩
  rw [neg_pow, mul_apply_eq_comp, hn, map_zero]

/-- Equivalence between `Toolkit` endomorphism local nilpotence of `lsmul r` and `Support`
membership of `r` in every prime of `Module.support R M`. -/
theorem locallyNilpotent_lsmul_iff_forall_mem_support {M : Type*} [AddCommGroup M] [Module R M]
    {r : R} :
    (∀ m : M, ∃ n : ℕ, ((Algebra.lsmul R R M r) ^ n) m = 0) ↔
      ∀ p ∈ Module.support R M, r ∈ p.asIdeal := by
  rw [← ExoticS4.locallyNilpotent_iff_forall_mem_support]
  constructor <;> intro h m <;> obtain ⟨n, hn⟩ := h m <;> refine ⟨n, ?_⟩
  · simpa [← map_pow] using hn
  · simpa [← map_pow] using hn

/-- Support of an exhaustively filtered module is contained in the union of the supports of
the filtration pieces. -/
theorem support_subset_iUnion_of_filtration {M : Type*} [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ x : M, ∃ n, x ∈ F n) :
    Module.support R M ⊆ ⋃ n, Module.support R (F n) := by
  intro p hp
  obtain ⟨m, hm⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  obtain ⟨n, hn⟩ := hF m
  refine Set.mem_iUnion.mpr ⟨n, Module.mem_support_iff_exists_annihilator.mpr ⟨⟨m, hn⟩, ?_⟩⟩
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton] at hr
  refine hm ?_
  rw [Submodule.mem_annihilator_span_singleton]
  exact congrArg Subtype.val hr

/-- Exact-triangle transfer of the support-prime containment criterion: if `M → N → P` is
exact at `N` and `r` lies in every support prime of `M` and `P`, then `r` acts locally
nilpotently on `N` and lies in every support prime of `N`. -/
theorem locallyNilpotent_and_mem_support_of_exact {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hex : Function.Exact f g) {r : R}
    (hM : ∀ p ∈ Module.support R M, r ∈ p.asIdeal)
    (hP : ∀ p ∈ Module.support R P, r ∈ p.asIdeal) :
    (∀ y : N, ∃ n : ℕ, r ^ n • y = 0) ∧ (∀ p ∈ Module.support R N, r ∈ p.asIdeal) := by
  have h1 := ExoticS4.locallyNilpotent_of_exact f g hex
    (ExoticS4.locallyNilpotent_iff_forall_mem_support.mpr hM)
    (ExoticS4.locallyNilpotent_iff_forall_mem_support.mpr hP)
  exact ⟨h1, ExoticS4.locallyNilpotent_iff_forall_mem_support.mp h1⟩

/-- If an exhaustively filtered module `M` has an endomorphism `L` acting as scalar `lam`
whose difference with `mu • id` (with `lam - mu` a unit) is locally nilpotent on `F 0` and
on each quotient step `F (n + 1) / F n`, then `M` vanishes. -/
theorem subsingleton_of_filtration_of_scalar_diff_unit {M : Type*} [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ x : M, ∃ n, x ∈ F n)
    {lam mu : R} (L : M →ₗ[R] M) (hL : ∀ m, L m = lam • m) (hunit : IsUnit (lam - mu))
    (h0 : ∀ x ∈ F 0, ∃ n : ℕ, (lam - mu) ^ n • x = 0)
    (hstep : ∀ n, ∀ x ∈ F (n + 1), ∃ a : ℕ, (lam - mu) ^ a • x ∈ F n) :
    Subsingleton M := by
  have hnil := ExoticS4.locallyNilpotent_of_filtration F hF h0 hstep
  refine ExoticS4.subsingleton_of_locallyNilpotent_sub_of_commute_smul L hL ?_ hunit
  intro m
  obtain ⟨n, hn⟩ := hnil m
  refine ⟨n, ?_⟩
  have hEq : L - mu • (LinearMap.id : M →ₗ[R] M) =
      Algebra.lsmul R R M (lam - mu) := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hL x,
      Algebra.lsmul_coe, sub_smul]
  rw [hEq, ← map_pow]
  exact hn

/-- Cohomology module `ker d / im d` of a differential `d : V →ₗ[R] V` with `d ∘ d = 0`. -/
abbrev cohomMod {V : Type*} [AddCommGroup V] [Module R V] (d : V →ₗ[R] V)
    (_hd : ∀ x, d (d x) = 0) : Type _ :=
  LinearMap.ker d ⧸
    Submodule.comap (LinearMap.ker d).subtype (LinearMap.range d)

/-- Restriction of a differential `d : V →ₗ[R] V` to a `d`-stable subcomplex `W ≤ V`. -/
def restrictDiff {V : Type*} [AddCommGroup V] [Module R V] (d : V →ₗ[R] V)
    (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W) : W →ₗ[R] W :=
  LinearMap.restrict d fun x hx => hW x hx

theorem restrictDiff_sq {V : Type*} [AddCommGroup V] [Module R V] (d : V →ₗ[R] V)
    (hd : ∀ x, d (d x) = 0) (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W) (x : W) :
    restrictDiff d W hW (restrictDiff d W hW x) = 0 :=
  Subtype.ext (hd x.val)

/-- The canonical map on cohomology induced by a subcomplex inclusion `W ≤ V`. -/
def cohomInclusion {V : Type*} [AddCommGroup V] [Module R V] (d : V →ₗ[R] V)
    (hd : ∀ x, d (d x) = 0) (W : Submodule R V) (hW : ∀ x ∈ W, d x ∈ W) :
    cohomMod (restrictDiff d W hW) (restrictDiff_sq d hd W hW) →ₗ[R] cohomMod d hd :=
  Submodule.mapQ _ _
    { toFun := fun x => ⟨x.val.val, by
        have hx := x.property
        rw [LinearMap.mem_ker] at hx ⊢
        exact congrArg Subtype.val hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro ⟨⟨x, hxW⟩, hxker⟩ ⟨⟨y, hyW⟩, hy⟩
      refine ⟨y, ?_⟩
      exact congrArg Subtype.val hy)

/-- `Support.quasiIso_of_stages` promoted to an actual `LinearEquiv` on cohomology
`H(F 0) ≃ₗ[R] H(V)`. -/
def cohomEquivOfStages {V : Type*} [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) (hd : ∀ x, d (d x) = 0)
    (F : ℕ → Submodule R V) (hmono : Monotone F) (hF : ∀ x : V, ∃ n, x ∈ F n)
    (hF0 : ∀ x ∈ F 0, d x ∈ F 0)
    (hinj : ∀ n, ∀ x ∈ F n, ∀ y ∈ F (n + 1), d y = x → ∃ y' ∈ F n, d y' = x)
    (hsurj : ∀ n, ∀ x ∈ F (n + 1), d x = 0 →
      ∃ x' ∈ F n, ∃ y ∈ F (n + 1), d x' = 0 ∧ x - x' = d y) :
    cohomMod (restrictDiff d (F 0) hF0) (restrictDiff_sq d hd (F 0) hF0) ≃ₗ[R]
      cohomMod d hd := by
  have hqi := ExoticS4.quasiIso_of_stages d F hmono hF hinj hsurj
  refine LinearEquiv.ofBijective (cohomInclusion d hd (F 0) hF0) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨⟨⟨x, hxF⟩, hxker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, cohomInclusion, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq
    obtain ⟨y', hy'F, hy'⟩ := hqi.1 x hxF y hy
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨⟨y', hy'F⟩, Subtype.ext hy'⟩
  · intro q
    obtain ⟨⟨x, hxker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x', hx'F, y, hdx', hsub⟩ := hqi.2 x hxker
    refine ⟨Submodule.Quotient.mk ⟨⟨x', hx'F⟩, Subtype.ext hdx'⟩, ?_⟩
    rw [cohomInclusion, Submodule.mapQ_apply, Submodule.Quotient.eq]
    refine ⟨-y, ?_⟩
    change d (-y) = x' - x
    rw [map_neg, ← hsub]
    abel

/-- Equality of module supports `Module.support R H(F 0) = Module.support R H(V)` from
staged quasi-isomorphisms. -/
theorem support_cohom_eq_of_stages {V : Type*} [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) (hd : ∀ x, d (d x) = 0)
    (F : ℕ → Submodule R V) (hmono : Monotone F) (hF : ∀ x : V, ∃ n, x ∈ F n)
    (hF0 : ∀ x ∈ F 0, d x ∈ F 0)
    (hinj : ∀ n, ∀ x ∈ F n, ∀ y ∈ F (n + 1), d y = x → ∃ y' ∈ F n, d y' = x)
    (hsurj : ∀ n, ∀ x ∈ F (n + 1), d x = 0 →
      ∃ x' ∈ F n, ∃ y ∈ F (n + 1), d x' = 0 ∧ x - x' = d y) :
    Module.support R (cohomMod (restrictDiff d (F 0) hF0) (restrictDiff_sq d hd (F 0) hF0)) =
      Module.support R (cohomMod d hd) := by
  let e := cohomEquivOfStages d hd F hmono hF hF0 hinj hsurj
  ext p
  simp only [Module.mem_support_iff_exists_annihilator]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨e m, fun r hr => hm ?_⟩
    rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
    exact e.injective (by simpa [map_smul] using hr)
  · rintro ⟨m, hm⟩
    refine ⟨e.symm m, fun r hr => hm ?_⟩
    rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
    exact e.symm.injective (by simpa [map_smul] using hr)

/-- Acyclicity transfer through stages: if `F 0` is acyclic and every stage inclusion is a
quasi-isomorphism, then `V` is acyclic. -/
theorem acyclic_of_stages {V : Type*} [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) (F : ℕ → Submodule R V) (hmono : Monotone F) (hF : ∀ x : V, ∃ n, x ∈ F n)
    (hinj : ∀ n, ∀ x ∈ F n, ∀ y ∈ F (n + 1), d y = x → ∃ y' ∈ F n, d y' = x)
    (hsurj : ∀ n, ∀ x ∈ F (n + 1), d x = 0 →
      ∃ x' ∈ F n, ∃ y ∈ F (n + 1), d x' = 0 ∧ x - x' = d y)
    (hacyc0 : ∀ x ∈ F 0, d x = 0 → ∃ y ∈ F 0, d y = x) :
    ∀ x : V, d x = 0 → ∃ y : V, d y = x := by
  have hqi := ExoticS4.quasiIso_of_stages d F hmono hF hinj hsurj
  intro x hx
  obtain ⟨x', hx'F, y, hdx', hsub⟩ := hqi.2 x hx
  obtain ⟨y₀, -, hy₀⟩ := hacyc0 x' hx'F hdx'
  refine ⟨y + y₀, ?_⟩
  rw [map_add, ← hsub, hy₀]
  abel

end SupportAndStages

/-! ### 4.4 `ChebyshevResiduePackage` and `ChebyshevSupportToolkitPackage` -/

/-- Package unifying Chebyshev power-sum/character identities, residue divisibility, and
transcendental detection over a field `K`. -/
structure ChebyshevResiduePackage (K : Type*) [Field K] where
  /-- Closed binomial form of `Chebyshev.S`. -/
  S_eq_binomS : ∀ r : ℕ, Polynomial.Chebyshev.S K (r : ℤ) = ChebyshevCharacter.binomS K r
  /-- Difference identity `C_{r+2} = binomS (r + 2) - binomS r`. -/
  C_eq_binomS_sub : ∀ r : ℕ,
    Polynomial.Chebyshev.C K ((r + 2 : ℕ) : ℤ) =
      ChebyshevCharacter.binomS K (r + 2) - ChebyshevCharacter.binomS K r
  /-- Power-sum evaluation `C_n(z + z⁻¹) = z ^ n + (z⁻¹) ^ n`. -/
  eval_C_powSum : ∀ {z : K}, z ≠ 0 → ∀ n : ℤ,
    aeval (z + z⁻¹) (Polynomial.Chebyshev.C K n) = z ^ n + (z⁻¹) ^ n
  /-- Degree of `2 - C_a` equals `a` for `a ≥ 1`. -/
  deg_two_sub_C : ∀ {a : ℕ}, 1 ≤ a → (2 - Polynomial.Chebyshev.C K (a : ℤ)).natDegree = a
  /-- Monic total-residue divisibility criterion for `(C_a - 2) ^ m`. -/
  residue_dvd : ∀ {a : ℕ}, 1 ≤ a → ∀ (m : ℕ) (F : K[X]),
    (∀ j < m * a,
      ExoticS4.totalResidue (Polynomial.Chebyshev.C K (a : ℤ) - 2) m (X ^ j * F) = 0) →
    (Polynomial.Chebyshev.C K (a : ℤ) - 2) ^ m ∣ F
  /-- Root-of-unity vanishing from vanishing Chebyshev total residues. -/
  residue_root_vanishing : ∀ {a m : ℕ}, 1 ≤ a → 1 ≤ m → ∀ (F : K[X]),
    (∀ j < m * a,
      ExoticS4.totalResidue (Polynomial.Chebyshev.C K (a : ℤ) - 2) m (X ^ j * F) = 0) →
    ∀ {z : K}, z ≠ 0 → z ^ (a : ℤ) = 1 → F.eval (z + z⁻¹) = 0

/-- Canonical `ChebyshevResiduePackage K` for any field `K`. -/
theorem ChebyshevResiduePackage.canonical (K : Type*) [Field K] : ChebyshevResiduePackage K where
  S_eq_binomS := ChebyshevCharacter.S_nat_eq_binomS
  C_eq_binomS_sub := chebyshev_C_eq_binomS_sub
  eval_C_powSum := fun hz n => ChebyshevPowerSums.aeval_chebyshev_C _ hz n
  deg_two_sub_C := ChebyshevPowerSums.natDegree_two_sub_chebyshev_C
  residue_dvd := chebyshev_dvd_of_totalResidue_eq_zero
  residue_root_vanishing := eval_eq_zero_at_root_of_unity_of_totalResidue_eq_zero

/-- Package unifying a filtered differential module `(V, d, F)` with staged quasi-isomorphism,
cohomology equivalence, support equality, and local-nilpotence transfer. -/
structure ChebyshevSupportToolkitPackage (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] where
  /-- Differential on `V`. -/
  d : V →ₗ[R] V
  /-- `d ∘ d = 0`. -/
  d_sq : ∀ x, d (d x) = 0
  /-- Increasing exhaustive filtration `F`. -/
  F : ℕ → Submodule R V
  /-- Monotonicity of `F`. -/
  mono : Monotone F
  /-- Exhaustiveness of `F`. -/
  exhaustive : ∀ x : V, ∃ n, x ∈ F n
  /-- `F 0` is a subcomplex. -/
  F0_stable : ∀ x ∈ F 0, d x ∈ F 0
  /-- Stagewise injectivity on cohomology. -/
  stage_inj : ∀ n, ∀ x ∈ F n, ∀ y ∈ F (n + 1), d y = x → ∃ y' ∈ F n, d y' = x
  /-- Stagewise surjectivity on cohomology. -/
  stage_surj : ∀ n, ∀ x ∈ F (n + 1), d x = 0 →
    ∃ x' ∈ F n, ∃ y ∈ F (n + 1), d x' = 0 ∧ x - x' = d y

namespace ChebyshevSupportToolkitPackage

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (P : ChebyshevSupportToolkitPackage R V)

/-- Linear equivalence `H(F 0) ≃ₗ[R] H(V)` induced by the stagewise quasi-isomorphisms. -/
def cohomEquiv :
    cohomMod (restrictDiff P.d (P.F 0) P.F0_stable)
      (restrictDiff_sq P.d P.d_sq (P.F 0) P.F0_stable) ≃ₗ[R]
    cohomMod P.d P.d_sq :=
  cohomEquivOfStages P.d P.d_sq P.F P.mono P.exhaustive P.F0_stable P.stage_inj P.stage_surj

/-- Equality of supports of `H(F 0)` and `H(V)`. -/
theorem support_cohom_eq :
    Module.support R (cohomMod (restrictDiff P.d (P.F 0) P.F0_stable)
      (restrictDiff_sq P.d P.d_sq (P.F 0) P.F0_stable)) =
    Module.support R (cohomMod P.d P.d_sq) :=
  support_cohom_eq_of_stages P.d P.d_sq P.F P.mono P.exhaustive P.F0_stable
    P.stage_inj P.stage_surj

/-- Local nilpotence of a scalar `r : R` on `H(V)` is equivalent to local nilpotence on
`H(F 0)`. -/
theorem locallyNilpotent_cohom_iff {r : R} :
    (∀ x : cohomMod P.d P.d_sq, ∃ n : ℕ, r ^ n • x = 0) ↔
      (∀ x : cohomMod (restrictDiff P.d (P.F 0) P.F0_stable)
        (restrictDiff_sq P.d P.d_sq (P.F 0) P.F0_stable), ∃ n : ℕ, r ^ n • x = 0) := by
  rw [ExoticS4.locallyNilpotent_iff_forall_mem_support,
    ExoticS4.locallyNilpotent_iff_forall_mem_support, P.support_cohom_eq]

/-- Filtration transfer of local nilpotence on `V` itself. -/
theorem locallyNilpotent_of_stages {r : R}
    (h0 : ∀ x ∈ P.F 0, ∃ n : ℕ, r ^ n • x = 0)
    (hstep : ∀ n, ∀ x ∈ P.F (n + 1), ∃ a : ℕ, r ^ a • x ∈ P.F n) :
    ∀ x : V, ∃ n : ℕ, r ^ n • x = 0 :=
  ExoticS4.locallyNilpotent_of_filtration P.F P.exhaustive h0 hstep

/-- Acyclicity of `F 0` transfers to acyclicity of `V`. -/
theorem acyclic_of_F0_acyclic (h0 : ∀ x ∈ P.F 0, P.d x = 0 → ∃ y ∈ P.F 0, P.d y = x) :
    ∀ x : V, P.d x = 0 → ∃ y : V, P.d y = x :=
  acyclic_of_stages P.d P.F P.mono P.exhaustive P.stage_inj P.stage_surj h0

end ChebyshevSupportToolkitPackage

end ChebyshevSupportToolkit

/-!
## Section 5: Combined Algebraic Theorems

Cross-package theorems linking all four packages:
1. Support & local-nilpotence transfer across `MultiRootExt` scalar extension and balancing
   summands.
2. Split-extension comparison: `MultiRootExt A S (c · ^ 2) ≃ₐ[A] ProfileAlgebra A ι`
   matching separability idempotents, balancing summands, and sector supports.
3. Sector-filtered quasi-isomorphism decomposition for central involutions combined with
   Chebyshev-residue detection and the unified `SquareRootSectorSeparabilityMasterPackage`.
-/

section MasterTheorems

/-! ### 5.1 Local-nilpotence & support transfer across `MultiRootExt` -/

section MasterTransfer

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι] {D : ι → A}

/-- An element `a : A` acts locally nilpotently on an `A`-module `M` if and only if
`algebraMap A S a` acts locally nilpotently on `S ⊗[A] M` for any `MultiRootExt A S D`. -/
theorem locallyNilpotent_tensor_iff [Finite ι] (R : MultiRootExt A S D)
    {M : Type*} [AddCommGroup M] [Module A M] (a : A) :
    (∀ z : S ⊗[A] M, ∃ n : ℕ, (algebraMap A S a) ^ n • z = 0) ↔
      (∀ m : M, ∃ n : ℕ, a ^ n • m = 0) := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro h m
    obtain ⟨n, hn⟩ := h ((1 : S) ⊗ₜ[A] m)
    refine ⟨n, R.one_tmul_injective ?_⟩
    change (1 : S) ⊗ₜ[A] (a ^ n • m) = (1 : S) ⊗ₜ[A] (0 : M)
    rw [TensorProduct.tmul_zero, ← hn, ← map_pow, algebraMap_smul, TensorProduct.tmul_smul]
  · intro h z
    rw [R.eq_decomp z]
    have hbound : ∀ (t : Finset (Finset ι)),
        ∃ n : ℕ, ∀ I ∈ t, a ^ n • R.coeff I z = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert I t hI ih =>
        obtain ⟨n₁, hn₁⟩ := ih
        obtain ⟨n₂, hn₂⟩ := h (R.coeff I z)
        refine ⟨n₁ + n₂, fun K hK => ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hKt
        · rw [pow_add, mul_smul, hn₂, smul_zero]
        · rw [add_comm, pow_add, mul_smul, hn₁ K hKt, smul_zero]
    obtain ⟨n, hn⟩ := hbound Finset.univ
    refine ⟨n, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [← map_pow, algebraMap_smul, ← TensorProduct.tmul_smul, hn I (Finset.mem_univ I),
      TensorProduct.tmul_zero]

/-- Support transfer along any split balancing summand `X ⊗[S] Y ↪ X ⊗[T] Y`:
`Module.support S (X ⊗[S] Y) ⊆ Module.support S (X ⊗[T] Y)`. -/
theorem support_balancing_subset {T S : Type*} [CommRing T] [CommRing S] [Algebra T S]
    (P : QuadraticSeparabilityBalancingPackage T S)
    (X Y : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y] :
    Module.support S (X ⊗[S] Y) ⊆ Module.support S (X ⊗[T] Y) := by
  intro p hp
  obtain ⟨w, hw⟩ := Module.mem_support_iff_exists_annihilator.mp hp
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨P.balancingSection X Y w, fun s hs => ?_⟩
  rw [Submodule.mem_annihilator_span_singleton] at hs
  refine hw ?_
  rw [Submodule.mem_annihilator_span_singleton]
  have h1 := congrArg (ExoticS4.balancingMap T S X Y) hs
  dsimp only [QuadraticSeparabilityBalancingPackage.balancingSection] at h1
  rw [map_smul, map_zero, ExoticS4.balancingMap_balancingSection P.isSep] at h1
  exact h1

/-- Local-nilpotence transfer along any split balancing summand `X ⊗[S] Y ↪ X ⊗[T] Y`. -/
theorem locallyNilpotent_balancing_of_base {T S : Type*} [CommRing T] [CommRing S] [Algebra T S]
    (P : QuadraticSeparabilityBalancingPackage T S)
    {X Y : Type*} [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
    [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y]
    {s : S} (h : ∀ w : X ⊗[T] Y, ∃ n : ℕ, s ^ n • w = 0) :
    ∀ w : X ⊗[S] Y, ∃ n : ℕ, s ^ n • w = 0 := by
  rw [ExoticS4.locallyNilpotent_iff_forall_mem_support] at h ⊢
  exact fun p hp => h p (support_balancing_subset P X Y hp)

/-- Given a finite `MultiRootExt A S D` with `2` and all `D i` invertible, combines
integrality, formal unramifiedness, prime lying-over, equivalence of local nilpotence
across `S ⊗[A] M`, and split balancing summands with support inclusion. -/
theorem master_multiRootExt_integrality_separability_support [Fintype ι]
    (R : MultiRootExt A S D) [Invertible (2 : A)] [∀ i, Invertible (D i)] :
    let P_sep := QuadraticSeparabilityBalancingPackage.ofMultiRootExt R
    Algebra.IsIntegral A S ∧
    Algebra.FormallyUnramified A S ∧
    (∀ (p : Ideal A) [p.IsPrime], ∃ Q : Ideal S, Q.IsPrime ∧ Q.under A = p) ∧
    (∀ {M : Type} [AddCommGroup M] [Module A M] (a : A),
      (∀ z : S ⊗[A] M, ∃ n : ℕ, (algebraMap A S a) ^ n • z = 0) ↔
        (∀ m : M, ∃ n : ℕ, a ^ n • m = 0)) ∧
    (∀ (X Y : Type) [AddCommGroup X] [Module S X] [Module A X] [IsScalarTower A S X]
      [AddCommGroup Y] [Module S Y] [Module A Y] [IsScalarTower A S Y],
      IsCompl (LinearMap.ker (ExoticS4.balancingMap A S X Y))
        (LinearMap.range (P_sep.balancingSection X Y)) ∧
      Module.support S (X ⊗[S] Y) ⊆ Module.support S (X ⊗[A] Y)) := by
  intro P_sep
  let P_int := MultiSquareRootIntegralitySplitPackage.ofMultiRootExt R
  refine ⟨P_int.integral, P_sep.unramified, fun p _ => P_int.prime_liesOver p,
    fun a => locallyNilpotent_tensor_iff R a,
    fun X Y _ _ _ _ _ _ _ _ => ⟨P_sep.isCompl_balancing X Y,
      support_balancing_subset P_sep X Y⟩⟩

end MasterTransfer

/-! ### 5.2 Split `MultiRootExt` ↔ `ProfileAlgebra` ↔ Sector Support -/

section MasterSplitProfile

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Under `ofProfileAlgebra R : ProfileAlgebra A ι →ₐ[A] S`, the canonical separability
idempotent `profileSepIdem A ι` maps to `R.sepIdem`. -/
theorem tensorRingHom_profileSepIdem_eq_sepIdem {c : ι → A}
    (R : MultiRootExt A S (fun i => c i ^ 2)) [Invertible (2 : A)] [∀ i, Invertible (c i)] :
    letI : ∀ i, Invertible (c i ^ 2) := fun i => invertiblePow (c i) 2
    ExoticS4.tensorRingHom (RingHom.id A) (ofProfileAlgebra R).toRingHom
      (RingHom.ext fun a => by simp) (profileSepIdem A ι) = R.sepIdem := by
  let _ : ∀ i, Invertible (c i ^ 2) := fun i => invertiblePow (c i) 2
  have hspan : Submodule.span A (Set.range (ofProfileAlgebra R).toRingHom) = ⊤ := by
    refine eq_top_iff.mpr fun s _ => ?_
    obtain ⟨x, hx⟩ := ofProfileAlgebra_surjective R s
    exact Submodule.subset_span ⟨x, hx⟩
  exact (isSeparabilityIdempotent_profileSepIdem.tensorRingHom
    (RingHom.id A) (ofProfileAlgebra R).toRingHom
    (RingHom.ext fun a => by simp) hspan).unique R.isSeparabilityIdempotent

omit [DecidableEq ι] [Fintype ι] in
/-- Support decomposition across sector eigenspaces: for any `R`-module `M` with commuting
involutions `u : ι → R`, `Module.support R M = ⋃ χ, Module.support R (sectorSubmodule u M χ)`. -/
theorem support_eq_iUnion_sectorSubmodule [Finite ι] {R : Type*} [CommRing R] [Invertible (2 : R)]
    (u : ι → R) (hu : ∀ i, u i * u i = 1) (M : Type*) [AddCommGroup M] [Module R M] :
    Module.support R M = ⋃ χ : ι → ℤˣ, Module.support R (sectorSubmodule u M χ) := by
  classical
  let _ := Fintype.ofFinite ι
  ext p
  simp only [Set.mem_iUnion, Module.mem_support_iff_exists_annihilator]
  constructor
  · rintro ⟨m, hm⟩
    by_contra hnone
    push Not at hnone
    have hex : ∀ χ : ι → ℤˣ, ∃ r : R, r ∉ p.asIdeal ∧
        r • (SectorIdempotents.sectorIdempotent u χ • m) = 0 := by
      intro χ
      have hmem : SectorIdempotents.sectorIdempotent u χ • m ∈ sectorSubmodule u M χ := by
        rw [mem_sectorSubmodule_iff u hu χ, ← mul_smul,
          SectorIdempotents.sectorIdempotent_mul_self u hu χ]
      have hnotle := hnone χ ⟨SectorIdempotents.sectorIdempotent u χ • m, hmem⟩
      obtain ⟨r, hr, hrp⟩ := Set.not_subset.mp hnotle
      rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton] at hr
      exact ⟨r, hrp, congrArg Subtype.val hr⟩
    choose r hrp hr0 using hex
    let rprod : R := ∏ χ : ι → ℤˣ, r χ
    have hrprod_notMem : rprod ∉ p.asIdeal := by
      intro hmem
      have hfin : ∃ χ ∈ (Finset.univ : Finset (ι → ℤˣ)), r χ ∈ p.asIdeal :=
        p.isPrime.prod_mem_iff.mp hmem
      obtain ⟨χ, -, hχ⟩ := hfin
      exact hrp χ hχ
    have hrprod_ann : rprod • m = 0 := by
      rw [← sum_sectorIdempotent_smul u m, Finset.smul_sum]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [show rprod = (∏ χ' ∈ Finset.univ.erase χ, r χ') * r χ by
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ χ)]]
      rw [mul_smul, hr0 χ, smul_zero]
    exact hrprod_notMem (hm (by simpa [Submodule.mem_annihilator_span_singleton] using hrprod_ann))
  · rintro ⟨χ, ⟨m, hm⟩, hann⟩
    refine ⟨m, fun r hr => hann ?_⟩
    rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
    exact Subtype.ext hr

omit [DecidableEq ι] [Fintype ι] in
/-- An element `r : R` acts locally nilpotently on `M` iff it acts locally nilpotently on
every simultaneous eigenspace `sectorSubmodule u M χ`. -/
theorem locallyNilpotent_iff_forall_sectorSubmodule [Finite ι] {R : Type*} [CommRing R]
    [Invertible (2 : R)] (u : ι → R) (hu : ∀ i, u i * u i = 1)
    (M : Type*) [AddCommGroup M] [Module R M] (r : R) :
    (∀ m : M, ∃ n : ℕ, r ^ n • m = 0) ↔
      ∀ χ : ι → ℤˣ, ∀ m : sectorSubmodule u M χ, ∃ n : ℕ, r ^ n • m = 0 := by
  simp_rw [ExoticS4.locallyNilpotent_iff_forall_mem_support]
  rw [support_eq_iUnion_sectorSubmodule u hu M]
  simp only [Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h χ p hp => h p χ hp, fun h p χ hp => h χ p hp⟩

/-- Given `R : MultiRootExt A S (fun i => c i ^ 2)` with `2` and all `c i` invertible,
`ofProfileAlgebra R ⊗ ofProfileAlgebra R` transports `profileSepIdem A ι` to `R.sepIdem`
and intertwines diagonal sections, while every `S`-module splits internally into sector
eigenspaces whose union of supports equals `Module.support S M`. -/
theorem master_split_profile_sector_separability {c : ι → A}
    (R : MultiRootExt A S (fun i => c i ^ 2)) [Invertible (2 : A)] [∀ i, Invertible (c i)] :
    letI : Invertible (2 : S) :=
      (Invertible.map (algebraMap A S) 2).copy 2 (map_ofNat _ 2).symm
    letI : ∀ i, Invertible (c i ^ 2) := fun i => invertiblePow (c i) 2
    (ExoticS4.tensorRingHom (RingHom.id A) (ofProfileAlgebra R).toRingHom
      (RingHom.ext fun a => by simp) (profileSepIdem A ι) = R.sepIdem) ∧
    (∀ x : SignIdempotents.ProfileAlgebra A ι,
      ExoticS4.tensorRingHom (RingHom.id A) (ofProfileAlgebra R).toRingHom
        (RingHom.ext fun a => by simp)
        (ExoticS4.diagonalSection (profileSepIdem A ι) x) =
      ExoticS4.diagonalSection R.sepIdem (ofProfileAlgebra R x)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module S M],
      DirectSum.IsInternal (sectorSubmodule (normRoot R) M) ∧
      Module.support S M =
        ⋃ χ : ι → ℤˣ, Module.support S (sectorSubmodule (normRoot R) M χ)) := by
  let _ : Invertible (2 : S) :=
    (Invertible.map (algebraMap A S) 2).copy 2 (map_ofNat _ 2).symm
  let _ : ∀ i, Invertible (c i ^ 2) := fun i => invertiblePow (c i) 2
  have hspan : Submodule.span A (Set.range (ofProfileAlgebra R).toRingHom) = ⊤ := by
    refine eq_top_iff.mpr fun s _ => ?_
    obtain ⟨x, hx⟩ := ofProfileAlgebra_surjective R s
    exact Submodule.subset_span ⟨x, hx⟩
  refine ⟨tensorRingHom_profileSepIdem_eq_sepIdem R,
    fun x => isSeparabilityIdempotent_profileSepIdem.tensorRingHom_diagonalSection
      R.isSeparabilityIdempotent (RingHom.id A) (ofProfileAlgebra R).toRingHom
      (RingHom.ext fun a => by simp) hspan x,
    fun M _ _ => ⟨isInternal_sectorSubmodule (normRoot R) (normRoot_mul_self R) M,
      support_eq_iUnion_sectorSubmodule (normRoot R) (normRoot_mul_self R) M⟩⟩

end MasterSplitProfile

/-! ### 5.3 Sector-Filtered Quasi-Isomorphism & Summary Bundle -/

section MasterFilteredSectors

/-- Given commuting involutions `u : ι → R` with `2` invertible and a filtered complex
`P : ChebyshevSupportToolkitPackage R V`, `H(V)` splits internally into sector eigenspaces,
`Module.support R H(F 0)` equals the union of the sector supports of `H(V)`, and scalar
local nilpotence on `H(F 0)` is equivalent to local nilpotence on every sector of `H(V)`. -/
theorem master_sector_filtered_cohomology_support {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] {ι : Type*} [Fintype ι]
    (u : ι → R) (hu : ∀ i, u i * u i = 1) (P : ChebyshevSupportToolkitPackage R V) :
    DirectSum.IsInternal (sectorSubmodule u (cohomMod P.d P.d_sq)) ∧
    Module.support R (cohomMod (restrictDiff P.d (P.F 0) P.F0_stable)
      (restrictDiff_sq P.d P.d_sq (P.F 0) P.F0_stable)) =
      ⋃ χ : ι → ℤˣ, Module.support R (sectorSubmodule u (cohomMod P.d P.d_sq) χ) ∧
    (∀ r : R, (∀ x : cohomMod (restrictDiff P.d (P.F 0) P.F0_stable)
        (restrictDiff_sq P.d P.d_sq (P.F 0) P.F0_stable), ∃ n : ℕ, r ^ n • x = 0) ↔
      ∀ χ : ι → ℤˣ, ∀ x : sectorSubmodule u (cohomMod P.d P.d_sq) χ, ∃ n : ℕ, r ^ n • x = 0) := by
  refine ⟨isInternal_sectorSubmodule u hu (cohomMod P.d P.d_sq),
    P.support_cohom_eq.trans (support_eq_iUnion_sectorSubmodule u hu _), fun r => ?_⟩
  rw [← P.locallyNilpotent_cohom_iff,
    locallyNilpotent_iff_forall_sectorSubmodule u hu (cohomMod P.d P.d_sq) r]

/-- Top-level master assembly bundle combining all four packages over a field `K` and a
finite family `c : ι → K` of nonzero scalars with `2` invertible in `K`. -/
structure SquareRootSectorSeparabilityMasterPackage (K S : Type*) [Field K] [Invertible (2 : K)]
    [CommRing S] [Algebra K S] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (c : ι → K) [∀ i, Invertible (c i)] where
  /-- Package 1: Multi-square-root integrality, faithfulness, prime lying-over, and splitting. -/
  integralitySplit : MultiSquareRootIntegralitySplitPackage K S (fun i => c i ^ 2)
  /-- Package 2: Separability idempotent, formal unramifiedness, and balancing summands. -/
  separabilityBalancing : QuadraticSeparabilityBalancingPackage K S
  /-- Package 3: Orthogonal sign/sector idempotents of `ProfileAlgebra K ι`. -/
  signSector : SignSectorIdempotentPackage K ι
  /-- Package 4: Chebyshev character/power-sum and total-residue divisibility toolkit. -/
  chebyshevResidue : ChebyshevResiduePackage K
  /-- Compatibility isomorphism `ProfileAlgebra K ι ≃ₐ[K] S`. -/
  profileEquiv : SignIdempotents.ProfileAlgebra K ι ≃ₐ[K] S
  /-- Separability idempotent compatibility across `profileEquiv`. -/
  sepIdem_compat :
    ExoticS4.tensorRingHom (RingHom.id K) profileEquiv.toAlgHom.toRingHom
      (RingHom.ext fun a => by simp) signSector.sepPackage.sepIdem =
    separabilityBalancing.sepIdem

/-- Canonical construction of `SquareRootSectorSeparabilityMasterPackage` from any
`MultiRootExt K S (fun i => c i ^ 2)` over a field `K` with `2` and all `c i` invertible. -/
def SquareRootSectorSeparabilityMasterPackage.ofMultiRootExt {K S : Type*} [Field K]
    [Invertible (2 : K)] [CommRing S] [Algebra K S] {ι : Type*} [DecidableEq ι] [Fintype ι]
    {c : ι → K} [∀ i, Invertible (c i)] (R : MultiRootExt K S (fun i => c i ^ 2)) :
    SquareRootSectorSeparabilityMasterPackage K S c :=
  letI : ∀ i, Invertible (c i ^ 2) := fun i => invertiblePow (c i) 2
  { integralitySplit := MultiSquareRootIntegralitySplitPackage.ofMultiRootExt R
    separabilityBalancing := QuadraticSeparabilityBalancingPackage.ofMultiRootExt R
    signSector := SignSectorIdempotentPackage.canonical K ι
    chebyshevResidue := ChebyshevResiduePackage.canonical K
    profileEquiv := profileAlgebraEquiv R
    sepIdem_compat := tensorRingHom_profileSepIdem_eq_sepIdem R }

/-- Existence of a complete `SquareRootSectorSeparabilityMasterPackage` for any finite family
of invertible elements `c : ι → K` in a field `K` with `2` invertible. -/
theorem SquareRootSectorSeparabilityMasterPackage.exists_of_finite {K : Type u} [Field K]
    [Invertible (2 : K)] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (c : ι → K) [∀ i, Invertible (c i)] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra K S),
      Nonempty (SquareRootSectorSeparabilityMasterPackage K S c) := by
  obtain ⟨S, hS, hAlg, ⟨R⟩⟩ := MultiRootExt.exists_of_finite (fun i => c i ^ 2)
  exact ⟨S, hS, hAlg, ⟨ofMultiRootExt R⟩⟩

end MasterFilteredSectors

end MasterTheorems

end ExoticS4.Algebra.SquareRootSectorSeparabilityAssembly
