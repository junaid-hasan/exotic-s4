/-
Adjoint image of a Zariski-dense subgroup of `SL₂`: irreducibility and Burnside spanning.

Blueprint `blueprint/notes-A-sec4-5.md`, item C10 (Paper X, l. 2088–2090): "the image of a
single vertex group is Zariski dense and the three-dimensional adjoint representation is
absolutely irreducible … We can therefore choose all nine words in that group."

`AdjointAbsoluteIrreducibility.lean` proves absolute irreducibility of the adjoint representation
of `SL₂(K)` itself. This file closes the remaining half of the paper's phrasing: if `G ≤ SL₂(K)`
is *Zariski dense* (every polynomial in the four matrix entries vanishing on all of `G` vanishes
on all of `SL₂(K)`), then any `adMat(G)`-invariant subspace `W ≤ K³` is already `SL₂(K)`-invariant
— because the annihilator `W°` of `W` is carried to itself by the contragredient of `adMat g`,
whose matrix entries are polynomials in the four entries of `g`, so the entries of `W°` (hence of
`W`) are cut out by finitely many such polynomials on `G`, hence on `SL₂(K)`.

Concretely, in the `(E, H, F)` coordinates:

* `adMatPoly`: the adjoint matrix with each entry replaced by the corresponding polynomial in
  the four variables `X (i, j)` (`i, j : Fin 2`).
* `densityPoly x φ`: for `x : K³` and `φ : (K³) →ₗ[K] K`, the polynomial in the four
  entry-variables whose value at the entries of `g` is `φ (adMat g *ᵥ x)`.
* `invariant_adMat_of_dense`: if `G` is Zariski dense and `W` is `adMat(G)`-invariant, then `W`
  is `adMat(SL₂(K))`-invariant.
* `invariant_eq_bot_or_top_of_dense`: (`K` of characteristic ≠ 2) such a `W` is `⊥` or `⊤`.
* `span_adMat_range_eq_top_of_dense`, `adjointAdjoin_eq_top_of_dense`,
  `exists_nine_span_top_of_dense`: the Burnside conclusions for the image of a dense subgroup
  (`K` algebraically closed).

The density hypothesis is taken as the raw ∀-statement defining
`ExoticS4.Characters.MatchedExternalCharacterRigidityAssembly.SL2ZariskiDense G` (definitionally
the same statement); this file does not import the Characters tree, so callers pass it directly.

Characteristic 2 is excluded (as in `AdjointAbsoluteIrreducibility`).
Nothing is claimed about the specific nine words of Paper X, nor about their Gram determinant.
-/
module

public import ExoticS4.Lib.Algebra.AdjointBurnside
public import ExoticS4.Lib.Algebra.AdjointAbsoluteIrreducibility
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Zariski density implies adjoint irreducibility for `G ≤ SL₂(K)`
-/

@[expose] public section

open Matrix

namespace ExoticS4.AdjointDensity

open ExoticS4.AdjointSL2 ExoticS4.AdjointBurnside ExoticS4.AdjointAbsoluteIrreducibility

variable {K : Type*} [Field K]

/-- Entries of a point `s : Fin 2 × Fin 2 → K` repackaged as a `2 × 2` matrix. -/
abbrev ofEntries (s : Fin 2 × Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => s (i, j)

/-- The entry-point of a special-linear-group element, as a function `Fin 2 × Fin 2 → K`. -/
abbrev entryPoint (g : Matrix.SpecialLinearGroup (Fin 2) K) : Fin 2 × Fin 2 → K :=
  fun ij => g.val ij.1 ij.2

theorem ofEntries_entryPoint (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ofEntries (entryPoint g) = g.val := rfl

/-- The entries of `adMatVal` packaged as polynomials in the four entry variables
`X (i, j)`, `i j : Fin 2`. -/
noncomputable def adMatPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 × Fin 2) K) :=
  adMatVal (Matrix.mvPolynomialX (Fin 2) (Fin 2) K)

/-- Evaluating `adMatPoly` at the entries of a matrix recovers `adMatVal`. -/
theorem eval_adMatPoly (s : Fin 2 × Fin 2 → K) (i j : Fin 3) :
    MvPolynomial.eval s (adMatPoly (K := K) i j) = adMatVal (ofEntries s) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [adMatPoly, adMatVal, Matrix.mvPolynomialX_apply, Matrix.of_apply,
      MvPolynomial.eval_X]

/-- The polynomial in the entries of `g` whose value at the entries of `g` is
`φ (adMat g *ᵥ x)`. -/
noncomputable def densityPoly (x : Fin 3 → K) (φ : (Fin 3 → K) →ₗ[K] K) :
    MvPolynomial (Fin 2 × Fin 2) K :=
  ∑ i : Fin 3, ∑ k : Fin 3,
    MvPolynomial.C (φ (Pi.single i 1) * x k) * adMatPoly (K := K) i k

/-- Evaluation of `densityPoly` at the entries of a matrix gives `φ (adMatVal M *ᵥ x)`. -/
theorem eval_densityPoly (x : Fin 3 → K) (φ : (Fin 3 → K) →ₗ[K] K)
    (s : Fin 2 × Fin 2 → K) :
    MvPolynomial.eval s (densityPoly (K := K) x φ) =
      φ (adMatVal (ofEntries s) *ᵥ x) := by
  have hphi : ∀ v : Fin 3 → K, φ v = ∑ i : Fin 3, v i * φ (Pi.single i 1) := by
    intro v
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
      funext j
      simp [Pi.smul_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [densityPoly, map_sum]
  simp_rw [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_adMatPoly]
  rw [hphi]
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Density upgrades `G`-invariance to `SL₂(K)`-invariance.**

Let `G ≤ SL₂(K)` be Zariski dense (in the sense that every polynomial in the four matrix
entries vanishing on `G` vanishes on all of `SL₂(K)`). If `W ≤ K³` is invariant under
`adMat g` for every `g ∈ G`, then it is invariant under `adMat g` for every `g ∈ SL₂(K)`. -/
theorem invariant_adMat_of_dense {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (entryPoint g) P = 0) →
        ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
          MvPolynomial.eval (entryPoint A) P = 0)
    {W : Submodule K (Fin 3 → K)}
    (hG : ∀ g ∈ G, ∀ x ∈ W, adMat g *ᵥ x ∈ W) :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) K, ∀ x ∈ W, adMat g *ᵥ x ∈ W := by
  intro g x hx
  have key : ∀ φ : (Fin 3 → K) →ₗ[K] K, (∀ w ∈ W, φ w = 0) → φ (adMat g *ᵥ x) = 0 := by
    intro φ hφ
    have hvanish : ∀ h ∈ G,
        MvPolynomial.eval (entryPoint h) (densityPoly (K := K) x φ) = 0 := by
      intro h hh
      rw [eval_densityPoly, ofEntries_entryPoint]
      have hmem : adMatVal h.val *ᵥ x ∈ W := by
        have hG' := hG h hh x hx
        rwa [adMat_apply_eq] at hG'
      exact hφ _ hmem
    have h := hdense (densityPoly (K := K) x φ) hvanish g
    rw [eval_densityPoly, ofEntries_entryPoint, ← adMat_apply_eq] at h
    exact h
  -- Membership in `W` is detected by linear functionals: over a field, `y ∉ W` yields a
  -- functional vanishing on `W` but not at `y`.
  have hmem : ∀ y : Fin 3 → K, y ∈ W ↔
      ∀ φ : (Fin 3 → K) →ₗ[K] K, (∀ w ∈ W, φ w = 0) → φ y = 0 := by
    intro y
    constructor
    · intro hy φ hφ
      exact hφ y hy
    · intro hφ
      by_contra hy
      obtain ⟨f, hfy, hfle⟩ := Submodule.exists_le_ker_of_notMem (p := W) hy
      exact hfy (hφ f fun w hw => LinearMap.mem_ker.mp (hfle hw))
  exact (hmem _).mpr key

/-- Zariski-dense subgroups: the adjoint action has no proper nonzero invariant subspace
(in characteristic ≠ 2). -/
theorem invariant_eq_bot_or_top_of_dense (h2 : (2 : K) ≠ 0)
    {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (entryPoint g) P = 0) →
        ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
          MvPolynomial.eval (entryPoint A) P = 0)
    {W : Submodule K (Fin 3 → K)}
    (hG : ∀ g ∈ G, ∀ x ∈ W, adMat g *ᵥ x ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  adjointS_invariant_eq_bot_or_top h2 (invariant_adMat_of_dense hdense hG)

/-- Burnside for a dense subgroup: the adjoint images span `M₃(K)`. -/
theorem span_adMat_range_eq_top_of_dense [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (entryPoint g) P = 0) →
        ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
          MvPolynomial.eval (entryPoint A) P = 0) :
    Submodule.span K (Set.range fun g : G => adMat (G.subtype g)) = ⊤ :=
  span_adMat_range_eq_top (K := K) (G := G) (adMat.comp G.subtype) fun _W hG =>
    invariant_eq_bot_or_top_of_dense h2 hdense (fun g hg x hx => hG ⟨g, hg⟩ x hx)

/-- Burnside for a dense subgroup: the adjoint images generate `M₃(K)` as a `K`-algebra. -/
theorem adjointAdjoin_eq_top_of_dense [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (entryPoint g) P = 0) →
        ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
          MvPolynomial.eval (entryPoint A) P = 0) :
    AdjointBurnside.adjointAdjoin (K := K) (adMat.comp G.subtype) = ⊤ :=
  AdjointBurnside.adjointAdjoin_eq_top (adMat.comp G.subtype) fun _W hG =>
    invariant_eq_bot_or_top_of_dense h2 hdense (fun g hg x hx => hG ⟨g, hg⟩ x hx)

/-- Nine words suffice for a dense subgroup. -/
theorem exists_nine_span_top_of_dense [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K)}
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ G, MvPolynomial.eval (entryPoint g) P = 0) →
        ∀ A : Matrix.SpecialLinearGroup (Fin 2) K,
          MvPolynomial.eval (entryPoint A) P = 0) :
    ∃ v : Fin 9 → G,
      Submodule.span K (Set.range fun i => adMat (G.subtype (v i))) = ⊤ :=
  AdjointBurnside.exists_nine_span_top (adMat.comp G.subtype) fun _W hG =>
    invariant_eq_bot_or_top_of_dense h2 hdense (fun g hg x hx => hG ⟨g, hg⟩ x hx)

end ExoticS4.AdjointDensity
