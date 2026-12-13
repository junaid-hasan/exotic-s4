module

public import ExoticS4.Paper.Characters.PinAffinePlaces
public import ExoticS4.Paper.Characters.PinSliceModel
public import ExoticS4.Paper.Characters.PinSliceTests

/-!
# The lower estimate consumed by the pin-point tests

Translate a one-sided asymptotic estimate on the function field into the affine
inequality at X l.1537–1545, including the finitely many small field sizes.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

open TauCeti
open scoped TensorProduct

/-- A place count with error A + C floor(√q) for q ≥ N supplies the affine
pin input, uniformly over all finite extensions. The parameter g in the
interface can absorb a coarse Bombieri coefficient (X l.1537–1545). -/
theorem pinSliceHasseWeilLowerBound_of_place_estimate {k U F : Type}
    [Field k] [Finite k] [CommRing U] [IsDedekindDomain U] [Algebra k U] [Algebra.FiniteType k U]
    [Field F] [Algebra k F] [Algebra U F] [IsScalarTower k U F] [IsFractionRing U F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (A C N : ℕ)
    (hcount : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [IsDomain (E ⊗[k] U)],
      N ≤ Fintype.card E → ∃ S : Finset (Place E (FractionRing (E ⊗[k] U))),
        (∀ P ∈ S, P.degree = 1) ∧ Fintype.card E ≤ S.card + A + C * Nat.sqrt (Fintype.card E)) :
    ∃ R : ℕ, PinSliceHasseWeilLowerBound k U C R := by
  obtain ⟨B, hB⟩ := exists_uniform_affine_boundary.{0} (R := U) hF hex
  refine ⟨B + A + N + 1, ?_⟩
  intro E _ _ _
  have : IsDomain (U ⊗[k] E) := isDomain_pinSlice_baseChange hF hex
    (IsScalarTower.toAlgHom k U F) (IsFractionRing.injective U F)
  have : IsDomain (E ⊗[k] U) := (Algebra.TensorProduct.comm k E U).toMulEquiv.isDomain _
  by_cases hN : N ≤ Fintype.card E
  · obtain ⟨S, hS, hq⟩ := hcount E hN
    have hn : Fintype.card E ≤ Nat.card (U →ₐ[k] E) + B + A + C * Nat.sqrt (Fintype.card E) := by
      have := hB E S hS
      omega
    have hr : (Fintype.card E : ℝ) ≤ Nat.card (U →ₐ[k] E) + (B : ℝ) + A +
        C * (Nat.sqrt (Fintype.card E) : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (Real.nat_sqrt_le_real_sqrt (a := Fintype.card E))
      (Nat.cast_nonneg (α := ℝ) C), Real.sqrt_nonneg (Fintype.card E)]
  · have hr : (Fintype.card E : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Real.sqrt_nonneg (Fintype.card E))]

end ExoticS4.Characters.Marking
