module

public import ExoticS4.Paper.Characters.Recovery
public import ExoticS4.Paper.Characters.TraceDescent
public import ExoticS4.Paper.Manifold.SatelliteCompanion

/-!
# Companion activity at the generic point of a pinned family

The free pair on the companion consists of the braid axis and the exceptional
core. By (3.8), its four squared traces determine the signed commutator trace
when two is invertible. A pin with commutator trace different from two
therefore forces the generic companion to be active (X 1276–1283).
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite

local notation "SL₂" => SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

/-- The four rational squared traces have the prescribed generic values, are
regular at the pin, and specialize there to the four squared traces of the
marked pair. -/
def FreePairTraceSquaresAtPin (g h : SL₂ E) (g₀ h₀ : SL₂ L) (s : L)
    (r : Fin 4 → RatFunc L) : Prop :=
  ∀ i, algebraMap (RatFunc L) E (r i) = freePairTraceSquares g h i ∧
    (r i).denom.eval s ≠ 0 ∧ (r i).eval (RingHom.id L) s = freePairTraceSquares g₀ h₀ i

/-- If the signed commutator trace at the pin differs from two, then the
generic pair has commutator trace different from two. Only the four squared
traces have to specialize. -/
theorem FreePairTraceSquaresAtPin.trace_commutator_ne_two {g h : SL₂ E} {g₀ h₀ : SL₂ L}
    {s : L} {r : Fin 4 → RatFunc L} (H : FreePairTraceSquaresAtPin g h g₀ h₀ s r)
    (h2 : (2 : L) ≠ 0) (hpin : tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) ≠ 2) :
    tr (g * h * g⁻¹ * h⁻¹) ≠ 2 := by
  obtain ⟨w, hw, _, hws⟩ := exists_regular_external_circle_trace g h g₀ h₀ 1 h2 r {s}
    (Set.mem_singleton s) (fun i => (H i).1)
    (fun a ha i => (Set.mem_singleton_iff.mp ha) ▸ (H i).2.1) (fun i => (H i).2.2)
  intro hg
  have hw2 : w = RatFunc.C (2 : L) := by
    apply (algebraMap (RatFunc L) E).injective
    simp [hg] at hw
    simpa only [map_ofNat] using hw
  apply hpin
  rw [hw2, RatFunc.eval_C, RingHom.id_apply] at hws
  linear_combination -hws

/-- In a representation of the presented torus-knot group the specialized
pin test makes the generic pair irreducible and forces `b_T² = -I`. -/
theorem companion_active_of_pin [IsAlgClosed E] {p : ℕ} (ρ : TorusKnotGroup p →* SL₂ E)
    {g₀ h₀ : SL₂ L} {s : L} {r : Fin 4 → RatFunc L}
    (H : FreePairTraceSquaresAtPin (ρ (companionAxis p)) (ρ (companionB p)) g₀ h₀ s r)
    (h2 : (2 : L) ≠ 0) (hpin : tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) ≠ 2) :
    ¬ IsReduciblePair (ρ (companionAxis p)).val (ρ (companionB p)).val ∧
      ρ (companionB p) ^ 2 = -1 := by
  have hirr := not_isReduciblePair_of_trace_commutator (H.trace_commutator_ne_two h2 hpin)
  have rel : ρ (companionAxis p) ^ p = ρ (companionB p) ^ 2 := by
    rw [← map_pow, ← map_pow, companionB_sq_eq_axis_pow]
  have h2E : (2 : E) ≠ 0 :=
    by simpa only [map_ofNat, map_zero] using
      (((algebraMap (RatFunc L) E).comp RatFunc.C).injective.ne h2)
  refine ⟨hirr, Subtype.ext ?_⟩
  rw [← rel]
  exact companion_central h2E rel hirr

end ExoticS4.Characters
