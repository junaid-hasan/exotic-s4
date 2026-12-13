module

public import ExoticS4.Paper.Characters.Marking
public import ExoticS4.Paper.Characters.Trace
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Open conditions on a face meeting a marking cycle

X 1471–1473, 1567–1594. In a meridian eigenbasis the two free trace coordinates
are the trace of a word matrix and its trace after multiplication by the cycle
element. We vary the word at the generic residue pin.
-/

@[expose] public section

open Matrix MvPolynomial
open scoped Polynomial

namespace ExoticS4.Characters.Marking

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private def traceSquares {R : Type*} [CommRing R] (u v : R)
    (a : Fin 2 × Fin 2 → R) : Fin 2 → R :=
  ![(a (0, 0) + a (1, 1)) ^ 2, (u * a (0, 0) + v * a (1, 1)) ^ 2]

private theorem eval_traceSquares (z : K) (a : Fin 2 × Fin 2 → K) (j : Fin 2) :
    eval a (traceSquares (C z) (C z⁻¹) X j) = traceSquares z z⁻¹ a j := by
  fin_cases j <;> simp [traceSquares]

variable [IsAlgClosed K]

private theorem traceSquares_surjective {z : K} (hz : z ≠ 0) (hreg : z ^ 2 ≠ 1) :
    Function.Surjective (fun M : SpecialLinearGroup (Fin 2) K ↦
      traceSquares z z⁻¹ (fun ij ↦ M.val ij.1 ij.2)) := fun y ↦
  let ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) (by decide : 0 < 2)
  let ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (y 1) (by decide : 0 < 2)
  let ⟨M, h₀, h₁, _⟩ := exists_SL2_trace_pair hz hreg a b
  have e₀ : traceSquares z z⁻¹ (fun ij ↦ M.val ij.1 ij.2) 0 = y 0 := by
    simpa [traceSquares, trace_fin_two] using (congrArg (· ^ 2) h₀).trans ha
  have e₁ : traceSquares z z⁻¹ (fun ij ↦ M.val ij.1 ij.2) 1 = y 1 := by
    simpa [traceSquares, trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      using (congrArg (· ^ 2) h₁).trans hb
  ⟨M, funext (Fin.forall_fin_two.mpr ⟨e₀, e₁⟩)⟩

/-- On a face with labels `1, μ, w`, vary the zone word in response to the
prescribed principal open (X 1471–1473, 1579–1594). The coefficient variable
of `P` is the squared trace of the split cycle element. Its remaining variables
are the squared traces of `M` and `μ M`, where the third label can be chosen
as the inverse word. The density hypothesis is in the chosen eigenbasis of μ. -/
theorem exists_word_on_cycleFace_open {W : Type*} [Group W]
    (ρ : W →* SpecialLinearGroup (Fin 2) K) {z : K} (hz : z ≠ 0) (hreg : z ^ 2 ≠ 1)
    (μ : W) (hμ : (ρ μ).val = !![z, 0; 0, z⁻¹]) (htr : Transcendental k (SL2.tr (ρ μ) ^ 2))
    (hdense : ∀ Q : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ w, eval (fun ij ↦ (ρ w).val ij.1 ij.2) Q = 0) →
      ∀ M : SpecialLinearGroup (Fin 2) K, eval (fun ij ↦ M.val ij.1 ij.2) Q = 0)
    (P : MvPolynomial (Fin 2) (Polynomial k)) (hP : P ≠ 0) :
    ∃ w, eval₂ (Polynomial.aeval (SL2.tr (ρ μ) ^ 2)).toRingHom
      ![SL2.tr (ρ w) ^ 2, SL2.tr (ρ (μ * w⁻¹)) ^ 2] P ≠ 0 := Classical.byContradiction fun hnone ↦
  let c := (Polynomial.aeval (SL2.tr (ρ μ) ^ 2) (R := k)).toRingHom
  let Q := map c P
  let pull := eval₂ C (traceSquares (C z) (C z⁻¹) X) Q
  have hc (a : Fin 2 × Fin 2 → K) : (eval a).comp C = RingHom.id K :=
    RingHom.ext fun x ↦ eval_C x
  have hpull (a : Fin 2 × Fin 2 → K) :
      eval a pull = eval (traceSquares z z⁻¹ a) Q := by
    simp only [pull, eval_eval₂, eval_traceSquares, hc, eval₂_id]
  have hword (w : W) : eval (fun ij ↦ (ρ w).val ij.1 ij.2) pull = 0 :=
    have hn := not_ne_iff.mp (fun h ↦ hnone ⟨w⁻¹, h⟩)
    have hi : SL2.tr (ρ w⁻¹) = SL2.tr (ρ w) := by simp only [map_inv, SL2.tr_inv]
    have hn' := hi ▸ hn
    by
      simpa [hpull, Q, eval_map, c, map_mul, SL2.tr, SpecialLinearGroup.coe_mul, hμ,
        traceSquares, trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hn'
  have hzero (y : Fin 2 → K) : eval y Q = 0 :=
    let ⟨M, hM⟩ := traceSquares_surjective hz hreg y
    hM ▸ (hpull _).symm.trans (hdense pull hword M)
  have hQ : Q = 0 := MvPolynomial.funext fun y ↦ (hzero y).trans (map_zero _).symm
  hP (MvPolynomial.map_injective c (transcendental_iff_injective.mp htr)
    (hQ.trans (map_zero _).symm))

end ExoticS4.Characters.Marking
