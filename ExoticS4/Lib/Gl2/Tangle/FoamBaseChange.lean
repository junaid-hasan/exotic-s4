/-
Scalar base change for the shaded foam category and its T = 0 fibre.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Gl2.Tangle.MatchingLee
public import ExoticS4.Lib.Homological.MultilinearBaseChange
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of shaded foams

Given a field extension `K → L` and a commutative `K`-algebra `R` with invertible `2` and pigments
`P : Pigments R`, we form `R' := L ⊗[K] R` and `P' := P.baseChange K L`. Using a `K`-basis of `L`,
we prove that the degree-`d` foam lattice and its `T`-multiple sublattice commute with scalar
extension `L ⊗[K] -`, yielding canonical `L`-linear equivalences on morphisms of `FoamCat₀`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2

open TensorProduct

/-- Invertibility of `2` in `L ⊗[K] R` inherited from `R`, with `⅟2 = 1 ⊗ₜ ⅟2`. -/
@[instance_reducible]
def invertibleTwoBaseChange (K L R : Type) [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Invertible (2 : R)] : Invertible (2 : L ⊗[K] R) where
  invOf := (1 : L) ⊗ₜ[K] (⅟2 : R)
  invOf_mul_self := by
    have h2 : (2 : L ⊗[K] R) = (1 : L) ⊗ₜ[K] (2 : R) := by
      rw [show (2 : L ⊗[K] R) = 1 + 1 by norm_num, show (2 : R) = 1 + 1 by norm_num,
        TensorProduct.tmul_add]
      rfl
    rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, invOf_mul_self]
    rfl
  mul_invOf_self := by
    have h2 : (2 : L ⊗[K] R) = (1 : L) ⊗ₜ[K] (2 : R) := by
      rw [show (2 : L ⊗[K] R) = 1 + 1 by norm_num, show (2 : R) = 1 + 1 by norm_num,
        TensorProduct.tmul_add]
      rfl
    rw [h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_invOf_self]
    rfl

/-- Scalar extension of pigments along `K → L`. -/
def Pigments.baseChange (K L : Type) [Field K] [Field L] [Algebra K L]
    {R : Type} [CommRing R] [Algebra K R] (P : Pigments R) : Pigments (L ⊗[K] R) :=
  P.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom

theorem Pigments.baseChange_r {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (P : Pigments R) (b : Bool) :
    ((P.baseChange K L).r b : L ⊗[K] R) = (1 : L) ⊗ₜ[K] (P.r b : R) := rfl

theorem Pigments.baseChange_r_inv {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (P : Pigments R) (b : Bool) :
    ((((P.baseChange K L).r b)⁻¹ : (L ⊗[K] R)ˣ) : L ⊗[K] R) =
      (1 : L) ⊗ₜ[K] (((P.r b)⁻¹ : Rˣ) : R) := rfl

end ExoticS4.Gl2

namespace ExoticS4.Gl2.Tangle.BaseChange

open CategoryTheory TensorProduct Polynomial Web
open scoped Web

/-- Invertibility of `2` in the base-changed coefficient ring `L ⊗[K] R`. -/
scoped instance instInvertibleTwoBaseChange {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Invertible (2 : R)] : Invertible (2 : L ⊗[K] R) :=
  invertibleTwoBaseChange K L R

theorem baseChange_dot {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Invertible (2 : R)] (P : Pigments R) {O : Type*}
    (p : O) (σ : O → Bool) :
    (P.baseChange K L).dot p σ = (1 : L) ⊗ₜ[K] P.dot p σ := by
  change ((1 : L) ⊗ₜ[K] (⅟2 : R)) * ((1 : L) ⊗ₜ[K] (P.r (σ p) : R)) ^ 2 =
    (1 : L) ⊗ₜ[K] (⅟2 * (P.r (σ p) : R) ^ 2)
  rw [sq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, mul_one, sq]

theorem baseChange_teeVal {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Invertible (2 : R)] (P : Pigments R) :
    (P.baseChange K L).teeVal = (1 : L) ⊗ₜ[K] P.teeVal := by
  have h2 : (⅟(2 : L ⊗[K] R)) = (1 : L) ⊗ₜ[K] (⅟2 : R) := rfl
  rw [Pigments.teeVal, Pigments.teeVal, h2, P.baseChange_r, sq, sq,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, mul_one, ← sq, ← sq]

section RingCoords

variable (K L R : Type) [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]

/-- The chosen `K`-basis of `L`. -/
abbrev basis : Module.Basis (Module.Basis.ofVectorSpaceIndex K L) K L :=
  Module.Basis.ofVectorSpace K L

/-- Index type of the chosen `K`-basis of `L`. -/
abbrev BasisIdx : Type := Module.Basis.ofVectorSpaceIndex K L

/-- Expand an element of `L ⊗[K] R` into finitely supported `R`-coordinates along `basis K L`. -/
def ringFinsupp : (L ⊗[K] R) →ₗ[K] (BasisIdx K L →₀ R) :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun r => ((basis K L).repr c).mapRange (fun a => a • r) (zero_smul K r)
          map_add' := fun r₁ r₂ => by
            ext i
            simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, smul_add]
          map_smul' := fun a r => by
            ext i
            change ((basis K L).repr c i) • (a • r) = a • (((basis K L).repr c i) • r)
            exact smul_comm _ _ _ }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext
        intro r
        ext i
        change ((basis K L).repr (c₁ + c₂) i) • r =
          ((basis K L).repr c₁ i) • r + ((basis K L).repr c₂ i) • r
        rw [map_add, Finsupp.add_apply, add_smul]
      map_smul' := fun a c => by
        apply LinearMap.ext
        intro r
        ext i
        change ((basis K L).repr (a • c) i) • r = a • (((basis K L).repr c i) • r)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }

variable {K L R}

@[simp] theorem ringFinsupp_tmul (c : L) (r : R) (i : BasisIdx K L) :
    ringFinsupp K L R (c ⊗ₜ[K] r) i = (basis K L).repr c i • r := by
  change (((basis K L).repr c).mapRange (fun a => a • r) (zero_smul K r)) i = _
  rw [Finsupp.mapRange_apply]

/-- Single basis coordinate projection `(L ⊗[K] R) →ₗ[K] R`. -/
def ringCoord (i : BasisIdx K L) : (L ⊗[K] R) →ₗ[K] R :=
  (Finsupp.lapply i).comp (ringFinsupp K L R)

@[simp] theorem ringCoord_tmul (i : BasisIdx K L) (c : L) (r : R) :
    ringCoord i (c ⊗ₜ[K] r) = (basis K L).repr c i • r :=
  ringFinsupp_tmul c r i

theorem ringCoord_includeRight_mul (i : BasisIdx K L) (r : R) (x : L ⊗[K] R) :
    ringCoord i (((1 : L) ⊗ₜ[K] r) * x) = r * ringCoord i x := by
  induction x using TensorProduct.inductionOn with
  | tmul c r' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ringCoord_tmul, ringCoord_tmul,
      Algebra.smul_def, Algebra.smul_def]
    ring
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

theorem ring_eq_sum_support (x : L ⊗[K] R) :
    x = ∑ i ∈ (ringFinsupp K L R x).support, (basis K L i) ⊗ₜ[K] ringCoord i x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul c r =>
    have hsupp : (ringFinsupp K L R (c ⊗ₜ[K] r)).support ⊆ ((basis K L).repr c).support := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      rw [ringFinsupp_tmul, h0, zero_smul]
    rw [Finset.sum_subset hsupp (fun i _ hi => by
      have h0 : ringCoord i (c ⊗ₜ[K] r) = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, TensorProduct.tmul_zero])]
    have hre : c = ∑ i ∈ ((basis K L).repr c).support, ((basis K L).repr c i) • basis K L i := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((basis K L).linearCombination_repr c).symm
    conv_lhs => rw [hre]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ringCoord_tmul, TensorProduct.smul_tmul]
  | add x y hx hy =>
    let u := (ringFinsupp K L R x).support ∪ (ringFinsupp K L R y).support
    have hxy : (ringFinsupp K L R (x + y)).support ⊆ u := by
      rw [map_add]
      exact Finsupp.support_add
    have hxu : (ringFinsupp K L R x).support ⊆ u := Finset.subset_union_left
    have hyu : (ringFinsupp K L R y).support ⊆ u := Finset.subset_union_right
    rw [Finset.sum_subset hxy (fun i _ hi => by
      have h0 : ringCoord i (x + y) = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, TensorProduct.tmul_zero])]
    simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_subset hxu (fun i _ hi => by
          have h0 : ringCoord i x = 0 := Finsupp.notMem_support_iff.mp hi
          rw [h0, TensorProduct.tmul_zero]),
        ← Finset.sum_subset hyu (fun i _ hi => by
          have h0 : ringCoord i y = 0 := Finsupp.notMem_support_iff.mp hi
          rw [h0, TensorProduct.tmul_zero]),
        ← hx, ← hy]

theorem ring_eq_sum_of_subset {s : Finset (BasisIdx K L)} {x : L ⊗[K] R}
    (hs : (ringFinsupp K L R x).support ⊆ s) :
    x = ∑ i ∈ s, (basis K L i) ⊗ₜ[K] ringCoord i x := by
  refine (ring_eq_sum_support x).trans ?_
  exact Finset.sum_subset hs fun i _ hi => by
    have h0 : ringCoord i x = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0, TensorProduct.tmul_zero]

/-- Transcendence over `K` is preserved under scalar extension `K → L`. -/
theorem transcendental_baseChange {t : R} (ht : Transcendental K t) :
    Transcendental L ((1 : L) ⊗ₜ[K] t : L ⊗[K] R) := by
  intro halg
  obtain ⟨p, hp0, hpeval⟩ := halg
  have hne : ∃ n, p.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (AddMonoidAlgebra.ext (Finsupp.ext fun n => by
      change p.coeff n = (0 : L[X]).coeff n
      rw [h n, Polynomial.coeff_zero]))
  obtain ⟨n₀, hn₀⟩ := hne
  have hbi : ∃ i : BasisIdx K L, (basis K L).repr (p.coeff n₀) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hn₀
    have hr : (basis K L).repr (p.coeff n₀) = 0 := Finsupp.ext h
    exact (basis K L).repr.injective (hr.trans (map_zero _).symm)
  obtain ⟨i, hi⟩ := hbi
  let q : K[X] := ∑ n ∈ p.support, Polynomial.monomial n ((basis K L).repr (p.coeff n) i)
  have hqcoeff : ∀ k : ℕ, q.coeff k =
      if k ∈ p.support then (basis K L).repr (p.coeff k) i else 0 := by
    intro k
    have hsum : q.coeff k =
        ∑ n ∈ p.support, (Polynomial.monomial n ((basis K L).repr (p.coeff n) i)).coeff k :=
      map_sum (Polynomial.lcoeff K k) _ p.support
    rw [hsum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k ∈ p.support
    · rw [ite_eq_left hk,
        Finset.sum_eq_single k (fun n _ hn => ite_eq_right hn) (fun h => absurd hk h),
        ite_eq_left rfl]
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun h : n = k => hk (h ▸ hn))
  have hq0 : q ≠ 0 := by
    intro hq
    have hc := congrArg (fun f : K[X] => f.coeff n₀) hq
    rw [Polynomial.coeff_zero, hqcoeff, ite_eq_left (Polynomial.mem_support_iff.mpr hn₀)] at hc
    exact hi hc
  have hpow : ∀ n : ℕ, ((1 : L) ⊗ₜ[K] t : L ⊗[K] R) ^ n = (1 : L) ⊗ₜ[K] (t ^ n) := fun n => by
    simpa only [Algebra.TensorProduct.includeRight_apply] using
      (map_pow (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)) t n).symm
  have haeval : aeval t q = 0 := by
    have h0 : ringCoord i (aeval ((1 : L) ⊗ₜ[K] t : L ⊗[K] R) p) = 0 := by
      rw [hpeval, map_zero]
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)] at h0
    rw [Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1) (by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) (Nat.lt_succ_of_le ?_)
      refine Finset.sup_le fun n hn => le_trans (Polynomial.natDegree_monomial_le _) ?_
      exact Polynomial.le_natDegree_of_mem_supp n hn)]
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hpow n, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ringCoord_tmul, hqcoeff]
    by_cases hmem : n ∈ p.support
    · rw [ite_eq_left hmem, Algebra.smul_def]
    · have hc0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hmem
      simp only [ite_eq_right hmem, hc0, map_zero, Finsupp.zero_apply, zero_smul]
  exact ht ⟨q, hq0, haeval⟩

end RingCoords

section MatrixBaseChange

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {K L R : Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R]
  {C C' C₁ C₂ E E' E'' E₁ E₂ E₁' E₂' : Type}

/-- Scalar extension of an `R`-valued matrix on colourings to `L ⊗[K] R`. -/
def includeRightMat (M : Matrix (E → Bool) (E' → Bool) R) :
    Matrix (E → Bool) (E' → Bool) (L ⊗[K] R) :=
  fun σ τ => (1 : L) ⊗ₜ[K] M σ τ

/-- Extract the `i`-th `K`-basis coordinate matrix from an `(L ⊗[K] R)`-valued matrix. -/
def matCoord (i : BasisIdx K L) (M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    Matrix (E → Bool) (E' → Bool) R :=
  fun σ τ => ringCoord i (M σ τ)

/-- Finite support of the basis coordinates of a finite matrix over `L ⊗[K] R`. -/
def matSupp [Fintype E] [Fintype E'] (M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    Finset (BasisIdx K L) := by
  classical
  exact Finset.univ.biUnion fun σ : E → Bool =>
    Finset.univ.biUnion fun τ : E' → Bool => (ringFinsupp K L R (M σ τ)).support

theorem matCoord_eq_zero_of_notMem_matSupp [Fintype E] [Fintype E']
    {M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)} {i : BasisIdx K L}
    (hi : i ∉ matSupp M) : matCoord i M = 0 := by
  classical
  ext σ τ
  change ringCoord i (M σ τ) = 0
  apply Finsupp.notMem_support_iff.mp
  intro hmem
  exact hi (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, hmem⟩⟩)

theorem mat_eq_sum_of_subset [Fintype E] [Fintype E']
    {M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)} {s : Finset (BasisIdx K L)}
    (hs : matSupp M ⊆ s) :
    M = ∑ i ∈ s, (basis K L i) • includeRightMat (matCoord i M) := by
  classical
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.smul_apply, includeRightMat, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  refine ring_eq_sum_of_subset fun i hi => hs ?_
  exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, hi⟩⟩

theorem matCoord_smul_includeRightMat (i : BasisIdx K L) (c : L)
    (M : Matrix (E → Bool) (E' → Bool) R) :
    matCoord i (c • includeRightMat (K := K) (L := L) M) = ((basis K L).repr c i) • M := by
  ext σ τ
  change ringCoord i (c • ((1 : L) ⊗ₜ[K] M σ τ)) = (basis K L).repr c i • M σ τ
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ringCoord_tmul]

theorem matCoord_includeRightMat (i : BasisIdx K L) (M : Matrix (E → Bool) (E' → Bool) R) :
    matCoord i (includeRightMat (K := K) (L := L) M) = ((basis K L).repr (1 : L) i) • M := by
  simpa only [one_smul] using matCoord_smul_includeRightMat (K := K) (L := L) i 1 M

theorem matCoord_zero (i : BasisIdx K L) :
    matCoord i (0 : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) = 0 := by
  ext σ τ
  exact map_zero _

theorem matCoord_add (i : BasisIdx K L) (M N : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    matCoord i (M + N) = matCoord i M + matCoord i N := by
  ext σ τ
  exact map_add _ _ _

theorem matCoord_sub (i : BasisIdx K L) (M N : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    matCoord i (M - N) = matCoord i M - matCoord i N := by
  ext σ τ
  exact map_sub _ _ _

theorem matCoord_sum {ι : Type*} (i : BasisIdx K L) (s : Finset ι)
    (f : ι → Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    matCoord i (∑ j ∈ s, f j) = ∑ j ∈ s, matCoord i (f j) := by
  ext σ τ
  simp only [matCoord, Matrix.sum_apply, map_sum]

theorem includeRightMat_zero :
    includeRightMat (K := K) (L := L) (0 : Matrix (E → Bool) (E' → Bool) R) = 0 := by
  ext σ τ
  exact TensorProduct.tmul_zero _ _

theorem includeRightMat_add (M N : Matrix (E → Bool) (E' → Bool) R) :
    includeRightMat (K := K) (L := L) (M + N) = includeRightMat M + includeRightMat N := by
  ext σ τ
  exact TensorProduct.tmul_add _ _ _

theorem includeRightMat_smul (a : K) (M : Matrix (E → Bool) (E' → Bool) R) :
    includeRightMat (K := K) (L := L) (a • M) =
      (algebraMap K L a) • includeRightMat (K := K) (L := L) M := by
  ext σ τ
  change (1 : L) ⊗ₜ[K] (a • M σ τ) = (algebraMap K L a) • ((1 : L) ⊗ₜ[K] M σ τ)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

theorem includeRightMat_mul [Fintype E'] [DecidableEq E'] (M : Matrix (E → Bool) (E' → Bool) R)
    (N : Matrix (E' → Bool) (E'' → Bool) R) :
    includeRightMat (K := K) (L := L) (M ⬝ N) = includeRightMat M ⬝ includeRightMat N := by
  ext σ υ
  simp only [includeRightMat, Matrix.mul_apply, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem includeRightMat_tmul (M : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    includeRightMat (K := K) (L := L) (Web.tmul M N) =
      Web.tmul (includeRightMat M) (includeRightMat N) := by
  ext σ τ
  change (1 : L) ⊗ₜ[K] (M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * N (σ ∘ Sum.inr) (τ ∘ Sum.inr)) =
    ((1 : L) ⊗ₜ[K] M (σ ∘ Sum.inl) (τ ∘ Sum.inl)) *
      ((1 : L) ⊗ₜ[K] N (σ ∘ Sum.inr) (τ ∘ Sum.inr))
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem includeRight_chi (p : Prop) :
    (1 : L) ⊗ₜ[K] (Web.chi p : R) = (Web.chi p : L ⊗[K] R) := by
  by_cases hp : p
  · rw [Web.chi_pos hp, Web.chi_pos hp]
    rfl
  · rw [Web.chi_neg hp, Web.chi_neg hp, TensorProduct.tmul_zero]

theorem includeRightMat_proj [Fintype E] (W : Web C E) :
    includeRightMat (K := K) (L := L) (W.proj : Matrix _ _ R) =
      (W.proj : Matrix _ _ (L ⊗[K] R)) := by
  ext σ τ
  simp only [includeRightMat, Web.proj, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · rw [ite_eq_left h, ite_eq_left h, includeRight_chi]
  · rw [ite_eq_right h, ite_eq_right h, TensorProduct.tmul_zero]

theorem includeRightMat_dotMat [Invertible (2 : R)] [Fintype E]
    (P : Pigments R) (W : Web C E) (p : E) :
    includeRightMat (K := K) (L := L) (W.dotMat P p) = W.dotMat (P.baseChange K L) p := by
  ext σ τ
  simp only [includeRightMat, Web.dotMat, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · rw [ite_eq_left h, ite_eq_left h, baseChange_dot P p σ, ← includeRight_chi (K := K) (L := L),
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, TensorProduct.tmul_zero]

theorem includeRightMat_saddleMat [Fintype E] (P : Pigments R)
    (W : Web C E) (a a' : E) :
    includeRightMat (K := K) (L := L) (W.saddleMat P a a') =
      W.saddleMat (P.baseChange K L) a a' := by
  ext σ τ
  simp only [includeRightMat, Web.saddleMat, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · rw [ite_eq_left h, ite_eq_left h, P.baseChange_r, ← includeRight_chi (K := K) (L := L),
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, TensorProduct.tmul_zero]

theorem includeRightMat_birthMat (P : Pigments R) (W : Web C E) :
    includeRightMat (K := K) (L := L) (W.birthMat P) = W.birthMat (P.baseChange K L) := by
  ext σ τ
  simp only [includeRightMat, Web.birthMat, P.baseChange_r_inv,
    ← includeRight_chi (K := K) (L := L), Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem includeRightMat_deathMat (P : Pigments R) (W : Web C E) :
    includeRightMat (K := K) (L := L) (W.deathMat P) = W.deathMat (P.baseChange K L) := by
  ext τ σ
  simp only [includeRightMat, Web.deathMat, P.baseChange_r_inv,
    ← includeRight_chi (K := K) (L := L), Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem includeRightMat_relabelMat (W : Web C E) (e : E ≃ E') :
    includeRightMat (K := K) (L := L) (W.relabelMat e : Matrix _ _ R) =
      (W.relabelMat e : Matrix _ _ (L ⊗[K] R)) := by
  ext σ τ
  exact includeRight_chi _

theorem matCoord_includeRightMat_mul [Fintype E'] [DecidableEq E'] (i : BasisIdx K L)
    (A : Matrix (E → Bool) (E' → Bool) R)
    (M : Matrix (E' → Bool) (E'' → Bool) (L ⊗[K] R)) :
    matCoord i (includeRightMat (K := K) (L := L) A ⬝ M) = A ⬝ matCoord i M := by
  ext σ υ
  simp only [matCoord, includeRightMat, Matrix.mul_apply, map_sum, ringCoord_includeRight_mul]

theorem matCoord_teeVal_smul [Invertible (2 : R)] (i : BasisIdx K L) (P : Pigments R)
    (M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)) :
    matCoord i ((P.baseChange K L).teeVal • M) = P.teeVal • matCoord i M := by
  ext σ τ
  change ringCoord i ((P.baseChange K L).teeVal * M σ τ) = P.teeVal * ringCoord i (M σ τ)
  rw [baseChange_teeVal P, ringCoord_includeRight_mul]

end MatrixBaseChange

section FoamLattices

variable {K L R : Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R] [Invertible (2 : R)] {P : Pigments R}
  {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Base change preserves membership in the generated foam lattice. -/
theorem isFoam_baseChange {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsFoam P K W W' d M) :
    IsFoam (P.baseChange K L) L W W' d (includeRightMat (K := K) (L := L) M) := by
  induction h with
  | zero W W' d =>
    rw [includeRightMat_zero]
    exact IsFoam.zero W W' d
  | add _ _ ih₁ ih₂ =>
    rw [includeRightMat_add]
    exact ih₁.add ih₂
  | smul a _ ih =>
    rw [includeRightMat_smul]
    exact ih.smul (algebraMap K L a)
  | id W =>
    rw [includeRightMat_proj]
    exact IsFoam.id W
  | comp _ _ ih₁ ih₂ =>
    rw [includeRightMat_mul]
    exact ih₁.comp ih₂
  | dot W p =>
    rw [includeRightMat_dotMat]
    exact IsFoam.dot W p
  | saddle W a a' hne =>
    rw [includeRightMat_saddleMat]
    exact IsFoam.saddle W a a' hne
  | birth W =>
    rw [includeRightMat_birthMat]
    exact IsFoam.birth W
  | death W =>
    rw [includeRightMat_deathMat]
    exact IsFoam.death W
  | relabel W e =>
    rw [includeRightMat_relabelMat]
    exact IsFoam.relabel W e
  | reindex f _ ih =>
    rw [includeRightMat_mul, includeRightMat_proj]
    exact ih.reindex f
  | reglue θ _ ih =>
    exact ih.reglue θ
  | tmul _ _ ih₁ ih₂ =>
    rw [includeRightMat_tmul]
    exact ih₁.tmul ih₂

/-- Every `K`-basis coordinate of a base-changed foam lies in the original `K`-foam lattice. -/
theorem isFoam_matCoord {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)}
    (h : IsFoam (P.baseChange K L) L W W' d M) :
    ∀ i : BasisIdx K L, IsFoam P K W W' d (matCoord i M) := by
  have hsum : ∀ {C₀ E₀ E₀' : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₀'] [DecidableEq E₀']
      {W₀ : Web C₀ E₀} {W₀' : Web C₀ E₀'} {d₀ : ℤ} {ι : Type} (s : Finset ι)
      (f : ι → Matrix (E₀ → Bool) (E₀' → Bool) R),
      (∀ j ∈ s, IsFoam P K W₀ W₀' d₀ (f j)) → IsFoam P K W₀ W₀' d₀ (∑ j ∈ s, f j) := by
    intro _ _ _ _ _ _ _ _ _ _ _ s f hf
    exact Submodule.sum_mem (foamSub P K _ _ _) hf
  induction h with
  | zero W W' d =>
    intro i
    rw [matCoord_zero]
    exact IsFoam.zero W W' d
  | add _ _ ih₁ ih₂ =>
    intro i
    rw [matCoord_add]
    exact (ih₁ i).add (ih₂ i)
  | @smul _ _ _ _ _ _ _ _ _ _ M c _ ih =>
    intro i
    have hM := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp M))
    rw [hM, Finset.smul_sum, matCoord_sum]
    refine hsum _ _ fun j _ => ?_
    rw [smul_smul, matCoord_smul_includeRightMat]
    exact (ih j).smul _
  | id W =>
    intro i
    rw [← includeRightMat_proj (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.id W).smul _
  | @comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N _ _ ih₁ ih₂ =>
    intro i
    have hM := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp M))
    have hN := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp N))
    rw [hM, hN, Matrix.sum_mul, matCoord_sum]
    refine hsum _ _ fun j _ => ?_
    rw [Matrix.mul_sum, matCoord_sum]
    refine hsum _ _ fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← includeRightMat_mul,
      matCoord_smul_includeRightMat]
    exact ((ih₁ j).comp (ih₂ k)).smul _
  | dot W p =>
    intro i
    rw [← includeRightMat_dotMat (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.dot W p).smul _
  | saddle W a a' hne =>
    intro i
    rw [← includeRightMat_saddleMat (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.saddle W a a' hne).smul _
  | birth W =>
    intro i
    rw [← includeRightMat_birthMat (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.birth W).smul _
  | death W =>
    intro i
    rw [← includeRightMat_deathMat (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.death W).smul _
  | relabel W e =>
    intro i
    rw [← includeRightMat_relabelMat (K := K) (L := L), matCoord_includeRightMat]
    exact (IsFoam.relabel W e).smul _
  | reindex f _ ih =>
    intro i
    rw [← includeRightMat_proj (K := K) (L := L), matCoord_includeRightMat_mul]
    exact (ih i).reindex f
  | reglue θ _ ih =>
    intro i
    exact (ih i).reglue θ
  | @tmul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N _ _ ih₁ ih₂ =>
    intro i
    have hM := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp M))
    have hN := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp N))
    have htmul_eq : Web.tmul M N =
        ∑ j ∈ matSupp M, ∑ k ∈ matSupp N,
          (basis K L j * basis K L k) •
            includeRightMat (Web.tmul (matCoord j M) (matCoord k N)) := by
      ext σ τ
      change M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * N (σ ∘ Sum.inr) (τ ∘ Sum.inr) = _
      conv_lhs => rw [hM, hN]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, includeRightMat_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (basis K L k)]
      rfl
    rw [htmul_eq, matCoord_sum]
    refine hsum _ _ fun j _ => ?_
    rw [matCoord_sum]
    refine hsum _ _ fun k _ => ?_
    rw [matCoord_smul_includeRightMat]
    exact ((ih₁ j).tmul (ih₂ k)).smul _

/-- Base change preserves membership in the `T`-multiple relation submodule. -/
theorem mem_teeFoamSub_baseChange {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : M ∈ teeFoamSub P K W W' d) :
    includeRightMat (K := K) (L := L) M ∈ teeFoamSub (P.baseChange K L) L W W' d := by
  obtain ⟨N, hN, rfl⟩ := mem_teeFoamSub.1 h
  refine mem_teeFoamSub.2 ⟨includeRightMat N, isFoam_baseChange hN, ?_⟩
  ext σ τ
  change (P.baseChange K L).teeVal * ((1 : L) ⊗ₜ[K] N σ τ) = (1 : L) ⊗ₜ[K] (P.teeVal * N σ τ)
  rw [baseChange_teeVal P, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Every `K`-basis coordinate of a base-changed `T`-multiple lies in the original `T`-multiple
submodule. -/
theorem mem_teeFoamSub_matCoord {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) (L ⊗[K] R)}
    (h : M ∈ teeFoamSub (P.baseChange K L) L W W' d)
    (i : BasisIdx K L) : matCoord i M ∈ teeFoamSub P K W W' d := by
  obtain ⟨N, hN, rfl⟩ := mem_teeFoamSub.1 h
  exact mem_teeFoamSub.2 ⟨matCoord i N, isFoam_matCoord hN i, (matCoord_teeVal_smul i P N).symm⟩

end FoamLattices

section CategoryBaseChange

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  {R : Type} [CommRing R] [Algebra K R] [Invertible (2 : R)]
  (P : Pigments R) (C : Type)

/-- Transport a foam object along `K → L` (keeping the exact web and quantum shift). -/
abbrev objBC (X : FoamCat P K C) : FoamCat (P.baseChange K L) L C :=
  ⟨X.E, X.web, X.shift⟩

/-- Inverse transport on objects (keeping the exact web and quantum shift). -/
abbrev objUnBC (X : FoamCat (P.baseChange K L) L C) : FoamCat P K C :=
  ⟨X.E, X.web, X.shift⟩

/-- Base-change functor on the unreduced foam category `FoamCat`. -/
def foamCatFunctor : FoamCat P K C ⥤ FoamCat (P.baseChange K L) L C where
  obj := objBC K L P C
  map f := ⟨includeRightMat f.val, isFoam_baseChange f.property⟩
  map_id X := Subtype.ext (includeRightMat_proj X.web)
  map_comp f g := Subtype.ext (includeRightMat_mul f.val g.val)

instance foamCatFunctor_additive : (foamCatFunctor K L P C).Additive where
  map_add {_ _ f g} := Subtype.ext (includeRightMat_add f.val g.val)

/-- Base-change functor on the reduced foam category `FoamCat₀`. -/
def foamCat₀Functor : FoamCat₀ P K C ⥤ FoamCat₀ (P.baseChange K L) L C :=
  CategoryTheory.Quotient.lift FoamCat.teeRel
    (foamCatFunctor K L P C ⋙ FoamCat₀.reduce (P.baseChange K L) L C) fun _ _ f g h => by
    apply CategoryTheory.Quotient.sound
    change includeRightMat f.val - includeRightMat g.val ∈ _
    have hsub : includeRightMat (K := K) (L := L) f.val - includeRightMat g.val =
        includeRightMat (f.val - g.val) := by
      ext σ τ
      exact (TensorProduct.tmul_sub _ _ _).symm
    rw [hsub]
    exact mem_teeFoamSub_baseChange h

instance foamCat₀Functor_additive : (foamCat₀Functor K L P C).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) g
    exact (foamCatFunctor K L P C ⋙ FoamCat₀.reduce (P.baseChange K L) L C).map_add

theorem foamCat₀Functor_map_smul {X Y : FoamCat₀ P K C} (a : K) (f : X ⟶ Y) :
    (foamCat₀Functor K L P C).map (a • f) =
      (algebraMap K L a) • (foamCat₀Functor K L P C).map f := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
  have hf : (foamCatFunctor K L P C).map (a • f) =
      (algebraMap K L a) • (foamCatFunctor K L P C).map f :=
    Subtype.ext (includeRightMat_smul a f.val)
  change (FoamCat₀.reduce (P.baseChange K L) L C).map ((foamCatFunctor K L P C).map (a • f)) = _
  rw [hf, Functor.map_smul]
  rfl

/-- Action of `foamCat₀Functor` typed directly between reduced objects. -/
abbrev foamCat₀Map {X Y : FoamCat P K C}
    (f : (FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y) :
    (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C X) ⟶
      (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C Y) :=
  (foamCat₀Functor K L P C).map f

/-- Forward `L`-linear map on reduced Hom spaces. -/
def foamCat₀HomFwd (X Y : FoamCat P K C) :
    (L ⊗[K] ((FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y)) →ₗ[L]
      ((FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C X) ⟶
        (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C Y)) :=
  liftToLMod (K := K) (L := L)
    (fun f => foamCat₀Map K L P C f)
    (fun _ _ => (foamCat₀Functor K L P C).map_add)
    (fun a f => foamCat₀Functor_map_smul K L P C a f)

/-- Backward map on `FoamCat` representatives into `L ⊗[K] Hom₀`. -/
def foamCat₀HomBwdAux (X Y : FoamCat P K C) (f : objBC K L P C X ⟶ objBC K L P C Y) :
    L ⊗[K] ((FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y) :=
  ∑ i ∈ matSupp f.val,
    (basis K L i) ⊗ₜ[K] (FoamCat₀.reduce P K C).map ⟨matCoord i f.val, isFoam_matCoord f.property i⟩

theorem foamCat₀HomBwdAux_eq_sum {X Y : FoamCat P K C}
    (f : objBC K L P C X ⟶ objBC K L P C Y)
    {s : Finset (BasisIdx K L)} (hs : matSupp f.val ⊆ s) :
    foamCat₀HomBwdAux K L P C X Y f =
      ∑ i ∈ s, (basis K L i) ⊗ₜ[K]
        (FoamCat₀.reduce P K C).map ⟨matCoord i f.val, isFoam_matCoord f.property i⟩ := by
  refine Finset.sum_subset hs fun i _ hi => ?_
  have h0 : (⟨matCoord i f.val, isFoam_matCoord f.property i⟩ : X ⟶ Y) = 0 :=
    Subtype.ext (matCoord_eq_zero_of_notMem_matSupp hi)
  rw [h0, Functor.map_zero, TensorProduct.tmul_zero]

theorem foamCat₀HomBwdAux_wd {X Y : FoamCat P K C}
    {f g : objBC K L P C X ⟶ objBC K L P C Y} (hfg : FoamCat.teeRel f g) :
    foamCat₀HomBwdAux K L P C X Y f = foamCat₀HomBwdAux K L P C X Y g := by
  classical
  let s := matSupp f.val ∪ matSupp g.val
  rw [foamCat₀HomBwdAux_eq_sum K L P C f (s := s) Finset.subset_union_left,
    foamCat₀HomBwdAux_eq_sum K L P C g (s := s) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun i _ => congrArg (basis K L i ⊗ₜ[K] ·) ?_
  apply CategoryTheory.Quotient.sound
  change matCoord i f.val - matCoord i g.val ∈ _
  rw [← matCoord_sub]
  exact mem_teeFoamSub_matCoord hfg i

theorem foamCat₀HomBwdAux_add {X Y : FoamCat P K C}
    (f g : objBC K L P C X ⟶ objBC K L P C Y) :
    foamCat₀HomBwdAux K L P C X Y (f + g) =
      foamCat₀HomBwdAux K L P C X Y f + foamCat₀HomBwdAux K L P C X Y g := by
  classical
  let s := matSupp (f + g).val ∪ (matSupp f.val ∪ matSupp g.val)
  rw [foamCat₀HomBwdAux_eq_sum K L P C (f + g) (s := s) Finset.subset_union_left,
    foamCat₀HomBwdAux_eq_sum K L P C f (s := s)
      (Finset.subset_union_left.trans Finset.subset_union_right),
    foamCat₀HomBwdAux_eq_sum K L P C g (s := s)
      (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.tmul_add, ← Functor.map_add]
  congr 2
  exact Subtype.ext (matCoord_add i f.val g.val)

theorem foamCat₀HomBwdAux_smul {X Y : FoamCat P K C} (c : L)
    (f : objBC K L P C X ⟶ objBC K L P C Y) :
    foamCat₀HomBwdAux K L P C X Y (c • f) = c • foamCat₀HomBwdAux K L P C X Y f := by
  classical
  have hf := mat_eq_sum_of_subset (Finset.Subset.refl (matSupp f.val))
  have hcf : (c • f).val = ∑ j ∈ matSupp f.val, (c * basis K L j) •
      includeRightMat (matCoord j f.val) := by
    change c • f.val = _
    conv_lhs => rw [hf]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  let s := matSupp (c • f).val ∪
    (matSupp f.val).biUnion fun j => ((basis K L).repr (c * basis K L j)).support
  rw [foamCat₀HomBwdAux_eq_sum K L P C (c • f) (s := s) Finset.subset_union_left]
  have hstep : ∀ i ∈ s,
      (⟨matCoord i (c • f).val, isFoam_matCoord (c • f).property i⟩ : X ⟶ Y) =
        ∑ j ∈ matSupp f.val, ((basis K L).repr (c * basis K L j) i) •
          (⟨matCoord j f.val, isFoam_matCoord f.property j⟩ : X ⟶ Y) := by
    intro i _
    apply Subtype.ext
    change matCoord i (c • f).val =
      (∑ j ∈ matSupp f.val, ((basis K L).repr (c * basis K L j) i) •
        (⟨matCoord j f.val, isFoam_matCoord f.property j⟩ : X ⟶ Y)).val
    rw [hcf, matCoord_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => matCoord_smul_includeRightMat i _ _
  calc
    ∑ i ∈ s, (basis K L i) ⊗ₜ[K] (FoamCat₀.reduce P K C).map
        ⟨matCoord i (c • f).val, isFoam_matCoord (c • f).property i⟩
        = ∑ i ∈ s, ∑ j ∈ matSupp f.val,
            (((basis K L).repr (c * basis K L j) i) • basis K L i) ⊗ₜ[K]
              (FoamCat₀.reduce P K C).map
                ⟨matCoord j f.val, isFoam_matCoord f.property j⟩ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hstep i hi, Functor.map_sum, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Functor.map_smul, TensorProduct.smul_tmul]
    _ = ∑ j ∈ matSupp f.val,
          (∑ i ∈ s, ((basis K L).repr (c * basis K L j) i) • basis K L i) ⊗ₜ[K]
            (FoamCat₀.reduce P K C).map ⟨matCoord j f.val, isFoam_matCoord f.property j⟩ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (TensorProduct.sum_tmul _ _ _).symm
    _ = ∑ j ∈ matSupp f.val, (c * basis K L j) ⊗ₜ[K]
          (FoamCat₀.reduce P K C).map ⟨matCoord j f.val, isFoam_matCoord f.property j⟩ := by
          refine Finset.sum_congr rfl fun j hj => congrArg (· ⊗ₜ[K] _) ?_
          have hsub : ((basis K L).repr (c * basis K L j)).support ⊆ s :=
            (Finset.subset_biUnion_of_mem
              (fun j => ((basis K L).repr (c * basis K L j)).support) hj).trans
              Finset.subset_union_right
          rw [← Finset.sum_subset hsub (fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
            (basis K L).linearCombination_repr (c * basis K L j)
    _ = c • foamCat₀HomBwdAux K L P C X Y f := by
          rw [foamCat₀HomBwdAux, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- Backward `L`-linear map on reduced Hom spaces. -/
def foamCat₀HomBwd (X Y : FoamCat P K C) :
    ((FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C X) ⟶
      (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C Y)) →ₗ[L]
      (L ⊗[K] ((FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y)) where
  toFun := Quot.lift (foamCat₀HomBwdAux K L P C X Y) fun _ _ h =>
    foamCat₀HomBwdAux_wd K L P C ((HomRel.compClosure_iff_self _ _ _).1 h)
  map_add' f g := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := objBC K L P C X) (Y := objBC K L P C Y) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := objBC K L P C X) (Y := objBC K L P C Y) g
    exact foamCat₀HomBwdAux_add K L P C f g
  map_smul' c f := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := objBC K L P C X) (Y := objBC K L P C Y) f
    exact foamCat₀HomBwdAux_smul K L P C c f

theorem foamCat₀HomBwd_reduce {X Y : FoamCat P K C} (f : objBC K L P C X ⟶ objBC K L P C Y) :
    foamCat₀HomBwd K L P C X Y ((FoamCat₀.reduce (P.baseChange K L) L C).map f) =
      foamCat₀HomBwdAux K L P C X Y f := rfl

theorem foamCat₀HomFwd_bwd (X Y : FoamCat P K C) :
    (foamCat₀HomFwd K L P C X Y).comp (foamCat₀HomBwd K L P C X Y) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro g
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := objBC K L P C X) (Y := objBC K L P C Y) g
  rw [LinearMap.comp_apply, LinearMap.id_apply, foamCat₀HomBwd_reduce, foamCat₀HomBwdAux, map_sum]
  have hsum : (∑ i ∈ matSupp g.val,
      foamCat₀HomFwd K L P C X Y ((basis K L i) ⊗ₜ[K]
        (FoamCat₀.reduce P K C).map ⟨matCoord i g.val, isFoam_matCoord g.property i⟩)) =
      (FoamCat₀.reduce (P.baseChange K L) L C).map
        (∑ i ∈ matSupp g.val, (basis K L i) •
          (foamCatFunctor K L P C).map ⟨matCoord i g.val, isFoam_matCoord g.property i⟩) := by
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Functor.map_smul]
    exact liftToLMod_tmul _ _ _ _ _
  rw [hsum]
  congr 1
  apply Subtype.ext
  change (∑ i ∈ matSupp g.val, (basis K L i) •
    (foamCatFunctor K L P C).map ⟨matCoord i g.val, isFoam_matCoord g.property i⟩).val = g.val
  rw [Submodule.coe_sum]
  exact (mat_eq_sum_of_subset (Finset.Subset.refl (matSupp g.val))).symm

theorem foamCat₀HomBwd_fwd_tmul (X Y : FoamCat P K C) (c : L)
    (f : (FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y) :
    foamCat₀HomBwd K L P C X Y (foamCat₀HomFwd K L P C X Y (c ⊗ₜ[K] f)) = c ⊗ₜ[K] f := by
  classical
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X) (Y := Y) f
  let f' : objBC K L P C X ⟶ objBC K L P C Y := (foamCatFunctor K L P C).map f
  have hfwd : foamCat₀HomFwd K L P C X Y (c ⊗ₜ[K] (FoamCat₀.reduce P K C).map f) =
      c • (FoamCat₀.reduce (P.baseChange K L) L C).map f' :=
    liftToLMod_tmul _ _ _ _ _
  rw [hfwd, map_smul, foamCat₀HomBwd_reduce]
  let s := matSupp f'.val ∪ ((basis K L).repr (1 : L)).support
  rw [foamCat₀HomBwdAux_eq_sum K L P C f' (s := s) Finset.subset_union_left]
  have h1 : ∀ i ∈ s,
      (⟨matCoord i f'.val, isFoam_matCoord f'.property i⟩ : X ⟶ Y) =
        ((basis K L).repr (1 : L) i) • f :=
    fun i _ => Subtype.ext (matCoord_includeRightMat i f.val)
  have hterm : (∑ i ∈ s, (basis K L i) ⊗ₜ[K] (FoamCat₀.reduce P K C).map
      ⟨matCoord i f'.val, isFoam_matCoord f'.property i⟩) =
      (∑ i ∈ s, ((basis K L).repr (1 : L) i) • basis K L i) ⊗ₜ[K]
        (FoamCat₀.reduce P K C).map f := by
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h1 i hi, Functor.map_smul, TensorProduct.smul_tmul]
  rw [hterm]
  have h1rep : (∑ i ∈ s, ((basis K L).repr (1 : L) i) • basis K L i) = (1 : L) := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (basis K L).linearCombination_repr (1 : L)
  rw [h1rep, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Canonical `L`-linear equivalence `L ⊗[K] Hom₀(X, Y) ≃ₗ[L] Hom₀(X', Y')`. -/
def foamCat₀HomEquiv (X Y : FoamCat P K C) :
    (L ⊗[K] ((FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y)) ≃ₗ[L]
      ((FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C X) ⟶
        (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C Y)) :=
  LinearEquiv.ofLinearMap (foamCat₀HomFwd K L P C X Y) (foamCat₀HomBwd K L P C X Y)
    (foamCat₀HomFwd_bwd K L P C X Y)
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul c f => exact foamCat₀HomBwd_fwd_tmul K L P C X Y c f
      | add z₁ z₂ h₁ h₂ => simp only [LinearMap.id_apply, map_add, h₁, h₂])

@[simp] theorem foamCat₀HomEquiv_tmul {X Y : FoamCat P K C} (c : L)
    (f : (FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj Y) :
    foamCat₀HomEquiv K L P C X Y (c ⊗ₜ[K] f) = c • foamCat₀Map K L P C f :=
  liftToLMod_tmul _ _ _ _ _

theorem foamCat₀Map_compQ {X Y Z : FoamCat P K C} (q r : ℤ)
    (f : (FoamCat₀.reduce P K C).obj X ⟶ (FoamCat₀.reduce P K C).obj (FoamCat.shiftObj Y q))
    (g : (FoamCat₀.reduce P K C).obj Y ⟶ (FoamCat₀.reduce P K C).obj (FoamCat.shiftObj Z r)) :
    (foamCat₀Map K L P C (FoamCat₀.compQ q r f g) :
        (FoamCat₀.reduce (P.baseChange K L) L C).obj (objBC K L P C X) ⟶
          (FoamCat₀.reduce (P.baseChange K L) L C).obj
            (FoamCat.shiftObj (objBC K L P C Z) (q + r))) =
      FoamCat₀.compQ (X := objBC K L P C X) (Y := objBC K L P C Y) (Z := objBC K L P C Z) q r
        (foamCat₀Map K L P C f) (foamCat₀Map K L P C g) := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X) (Y := FoamCat.shiftObj Y q) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y) (Y := FoamCat.shiftObj Z r) g
  exact congrArg (FoamCat₀.reduce (P.baseChange K L) L C).map
    (Subtype.ext (includeRightMat_mul f.val g.val))

end CategoryBaseChange

end ExoticS4.Gl2.Tangle.BaseChange
