module

public import ExoticS4.Lib.Homological.Hochschild.MatrixMorita.HomotopyIdentities

/-!
# Morita invariance for matrix-algebra Hochschild homology

Given an associative algebra over a commutative ring, these constructions concern
ordinary Hochschild homology. They supply algebraic results relevant to the
Hochschild chains in X 1754–1768; no comparison with the geometric complexes is asserted.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

/-! ### Section 4: Main Morita Invariance Theorems and Corollaries -/

section MoritaTheorems

variable (k : Type*) [CommRing k]

/-- **Dennis–Igusa Morita Invariance of Hochschild Homology**:
given a nonempty finite index type `ι` and associative `k`-algebra `A`, the generalized trace
`cotraceMap` and corner inclusion `cornerIncl` induce a `k`-linear equivalence
`HH k (Matrix ι ι A) n ≃ₗ[k] HH k A n`. -/
def hochschildHomologyMatrixEquiv (A : Type*) [Ring A] [Algebra k A]
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    HH k (Matrix ι ι A) n ≃ₗ[k] HH k A n :=
  let i₀ : ι := Classical.arbitrary ι
  LinearEquiv.ofLinearMap
    (inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n)
    (inducedHHMap (cornerIncl k A i₀) (cornerIncl_comp_boundary k A i₀) n)
    (by
      rw [inducedHHMap_comp]
      have hcomp : ∀ m, (cotraceMap k A ι m).comp (cornerIncl k A i₀ m) = LinearMap.id :=
        cotrace_comp_cornerIncl k A i₀
      have h1 : inducedHHMap (fun m => (cotraceMap k A ι m).comp (cornerIncl k A i₀ m))
          (fun m => by rw [← LinearMap.comp_assoc, cotrace_comp_boundary, LinearMap.comp_assoc,
            cornerIncl_comp_boundary, ← LinearMap.comp_assoc]) n =
          inducedHHMap (fun m => (LinearMap.id : HochschildChain k A m →ₗ[k] _))
            (fun _ => by simp) n := by
        apply LinearMap.ext; intro q
        refine Submodule.Quotient.induction_on _ q fun z => ?_
        exact HH.mk_eq_of_val_eq k A (LinearMap.congr_fun (hcomp n) z.val)
      rw [h1, inducedHHMap_id])
    (by
      rw [inducedHHMap_comp]
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (Matrix ι ι A) m →ₗ[k] _))
        (fun m => (cornerIncl k A i₀ m).comp (cotraceMap k A ι m))
        (fun _ => by simp)
        (fun m => by rw [← LinearMap.comp_assoc, cornerIncl_comp_boundary, LinearMap.comp_assoc,
          cotrace_comp_boundary, ← LinearMap.comp_assoc])
        (moritaHomotopy k A i₀)
        (morita_homotopy_identity_zero k A i₀)
        (morita_homotopy_identity k A i₀) n
      rw [inducedHHMap_id] at heq
      exact heq.symm)

/-- The map on `HH` induced by `cornerIncl i₀` is independent of the choice of corner `i₀ : ι`. -/
theorem inducedHHMap_cornerIncl_eq (A : Type*) [Ring A] [Algebra k A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ i₁ : ι) (n : ℕ) :
    inducedHHMap (cornerIncl k A i₀) (cornerIncl_comp_boundary k A i₀) n =
      inducedHHMap (cornerIncl k A i₁) (cornerIncl_comp_boundary k A i₁) n := by
  have : Nonempty ι := ⟨i₀⟩
  let e := hochschildHomologyMatrixEquiv k A ι n
  apply LinearMap.ext; intro q
  apply e.injective
  have happly : ∀ i : ι, e (inducedHHMap (cornerIncl k A i)
      (cornerIncl_comp_boundary k A i) n q) = q := fun i => by
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    change inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n
      (inducedHHMap (cornerIncl k A i) (cornerIncl_comp_boundary k A i) n (HH.mk k A z)) =
      HH.mk k A z
    simp only [inducedHHMap_mk]
    exact HH.mk_eq_of_val_eq k A (LinearMap.congr_fun (cotrace_comp_cornerIncl k A i n) z.val)
  rw [happly i₀, happly i₁]

/-- Chain-level naturality of `cotraceMap` with respect to algebra homomorphisms `f : A →ₐ[k] B`. -/
theorem cotraceMap_natural {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (f : A →ₐ[k] B) (n : ℕ) :
    (hochschildMap f n).comp (cotraceMap k A ι n) =
      (cotraceMap k B ι n).comp (hochschildMap (f.mapMatrix (m := ι)) n) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro M
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    cotraceMap_tprod, hochschildMap_tprod, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rfl

/-- Naturality of the Morita equivalence `hochschildHomologyMatrixEquiv` under `AlgHom k A B`. -/
theorem hochschildHomologyMatrixEquiv_natural
    {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : A →ₐ[k] B) (n : ℕ) :
    (HHMap f n).comp (hochschildHomologyMatrixEquiv k A ι n).toLinearMap =
      (hochschildHomologyMatrixEquiv k B ι n).toLinearMap.comp
        (HHMap (f.mapMatrix (m := ι)) n) := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change HHMap f n (inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n (HH.mk k _ z)) =
    inducedHHMap (cotraceMap k B ι) (cotrace_comp_boundary k B) n
      (HHMap (f.mapMatrix (m := ι)) n (HH.mk k _ z))
  simp only [HHMap, inducedHHMap_mk]
  exact HH.mk_eq_of_val_eq k B (LinearMap.congr_fun (cotraceMap_natural k ι f n) z.val)

/-- Degree-0 Hochschild homology of the matrix algebra `M_ι(k)` over the ground ring is `k`. -/
def hochschildHomologyMatrixBaseZero
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    HH k (Matrix ι ι k) 0 ≃ₗ[k] k :=
  (hochschildHomologyMatrixEquiv k k ι 0).trans (hochschildHomologyBaseZero k)

/-- Positive-degree Hochschild homology of the matrix algebra `M_ι(k)` vanishes. -/
theorem hochschildHomology_matrix_base_succ
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    Subsingleton (HH k (Matrix ι ι k) (n + 1)) :=
  (hochschildHomologyMatrixEquiv k k ι (n + 1)).toEquiv.subsingleton_congr.mpr
    (hochschildHomology_base_succ k n)

/-- Binary product Morita invariance:
`HH k (Matrix ι ι A × Matrix κ κ B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hochschildHomologyProdMatrix
    (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (n : ℕ) :
    HH k (Matrix ι ι A × Matrix κ κ B) n ≃ₗ[k] HH k A n × HH k B n :=
  (HHProdEquiv k (Matrix ι ι A) (Matrix κ κ B) n).trans
    ((hochschildHomologyMatrixEquiv k A ι n).prodCongr
      (hochschildHomologyMatrixEquiv k B κ n))

/-- Multi-block Morita invariance for finite products of matrix algebras:
`HH k (∀ j, Matrix (ι j) (ι j) (A j)) n ≃ₗ[k] ∀ j, HH k (A j) n`. -/
def hochschildHomologyPiMatrix
    {J : Type*} [Fintype J] [DecidableEq J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (A : J → Type*) [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (n : ℕ) :
    HH k (∀ j, Matrix (ι j) (ι j) (A j)) n ≃ₗ[k] (∀ j, HH k (A j) n) :=
  (HHPiEquiv k (fun j => Matrix (ι j) (ι j) (A j)) n).trans
    (LinearEquiv.piCongrRight fun j => hochschildHomologyMatrixEquiv k (A j) (ι j) n)

/-- Degree-0 Hochschild homology of a finite product of matrix algebras over `k`:
`HH k (∀ j, Matrix (ι j) (ι j) k) 0 ≃ₗ[k] (J → k)`. -/
def hochschildHomologyPiMatrixBaseZero
    {J : Type*} [Fintype J] [DecidableEq J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] :
    HH k (∀ j, Matrix (ι j) (ι j) k) 0 ≃ₗ[k] (J → k) :=
  (hochschildHomologyPiMatrix k ι (fun _ => k) 0).trans
    (LinearEquiv.piCongrRight fun _ => hochschildHomologyBaseZero k)

/-- Positive-degree Hochschild homology of a finite product of matrix algebras over `k` vanishes. -/
theorem hochschildHomology_pi_matrix_base_succ
    {J : Type*} [Finite J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (n : ℕ) :
    Subsingleton (HH k (∀ j, Matrix (ι j) (ι j) k) (n + 1)) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have : ∀ j : J, Subsingleton (HH k k (n + 1)) := fun _ => hochschildHomology_base_succ k n
  exact (hochschildHomologyPiMatrix k ι (fun _ => k) (n + 1)).toEquiv.subsingleton_congr.mpr
    inferInstance

end MoritaTheorems

end ExoticS4.Hochschild.MatrixMorita
