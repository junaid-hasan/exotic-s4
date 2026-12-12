module

public import ExoticS4.Paper.Characters.ActiveLinkCharacter
public import ExoticS4.Paper.Characters.FilledKnotFamily
public import ExoticS4.Paper.Characters.FreePairTrace

/-!
# Constant external link characters on the active satellite

The sign-twisted restriction to the crossing-circle link satisfies the twist
slope. Its image is controlled by the three filled-knot Fricke coordinates.
Recovering those coordinates before applying rational rigidity keeps the
argument over the original parameter curve (X 1279–1291).
-/

@[expose] public section

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite LinkGroup

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]
  [IsAlgClosed L] [CharZero L] [CharZero E]

local notation "φ" => algebraMap (RatFunc L) E

/-- All rational squared word traces of a filled link representation are
constant in characteristic zero. The three squared input coordinates come
from the actual rational family. -/
theorem filled_link_family_constant {n : ℤ} (hn : 5 ≤ n.natAbs)
    (ρ : LinkGroup →* SL₂ E) (hfill : ρ mJ = ρ lJ ^ n)
    (hu : tr (ρ u) ≠ 0) (hirr : tr (ρ u * ρ v * (ρ u)⁻¹ * (ρ v)⁻¹) ≠ 2)
    (r : LinkGroup → RatFunc L) (hr : ∀ x, φ (r x) = tr (ρ x) ^ 2) :
    ∀ x, ∃ c : L, r x = RatFunc.C c := by
  obtain ⟨_, t₀, c₀, _, ht, hc⟩ := DoubleTwist.constant_trace_data_of_filled_link hn ρ hfill hu
    hirr (r u) (r (u * v⁻¹)) (r (u * v)) (hr u)
    (by simpa only [map_mul, map_inv] using hr (u * v⁻¹))
    (by simpa only [map_mul] using hr (u * v))
  have huv : tr (ρ v) = tr (ρ u) := by
    rw [← conj_mJ_u, map_mul, map_mul, map_inv, tr_conj]
  have hC : φ (RatFunc.C c₀) = tr (ρ u) ^ 2 := by
    rw [← hc]
    exact hr u
  have hT : tr (ρ u * ρ v) = φ (RatFunc.C (c₀ - t₀)) := by
    rw [map_sub, map_sub, hC, ← ht, tr_mul_inv, huv, pow_two]
    ring
  have htr : ∀ z ∈ ({ρ u, ρ v, ρ u * ρ v} : Set (SL₂ E)),
      tr ((MonoidHom.id (SL₂ E)) z) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h <;> subst z
    · exact ⟨c₀, hC⟩
    · exact ⟨c₀, by simpa only [RingHom.comp_apply, MonoidHom.id_apply, huv] using hC⟩
    · exact ⟨(c₀ - t₀) ^ 2, by simp only [RingHom.comp_apply, map_pow, ← hT, MonoidHom.id_apply]⟩
  intro x
  exact square_trace_constant_of_mem_closure_pair (MonoidHom.id (SL₂ E)) htr
    (image_mem_closure_of_twistSlope ρ hfill x) (hr x)

/-- On the active satellite, the characteristic-zero conclusion transfers
back to the original link restriction because the twist preserves all squared
word traces. -/
theorem active_satellite_link_family_constant (p : ℕ) (hp : 5 ≤ 2 * p)
    (σ : ActiveSatellite mJ lJ p →* SL₂ E)
    (hactive : ((σ (companion mJ lJ _ _ (PresentedGroup.of 0)) ^ 2 : SL₂ E) :
      Matrix (Fin 2) (Fin 2) E) = -1)
    (r : LinkGroup → RatFunc L) :
    let f := σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p))
    (∀ x, φ (r x) = tr (f x) ^ 2) → tr (f u) ≠ 0 →
      tr (f u * f v * (f u)⁻¹ * (f v)⁻¹) ≠ 2 →
        ∀ x, ∃ c : L, r x = RatFunc.C c := by
  let f := σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p))
  change (∀ x, φ (r x) = tr (f x) ^ 2) → tr (f u) ≠ 0 →
    tr (f u * f v * (f u)⁻¹ * (f v)⁻¹) ≠ 2 → _
  intro hr hu hirr
  let ρ := signTwist paritySign f
  have hn : 5 ≤ (-(2 * (p : ℤ))).natAbs := by
    simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
      show (2 : ℤ).natAbs = 2 by decide] using hp
  have hfill := signTwist_link_filling_relation mJ lJ p paritySign
    paritySign_mJ paritySign_lJ σ hactive
  have hU : ρ u = f u := signTwist_positive _ _ paritySign_mD
  have hV : ρ v = f v := signTwist_positive _ _ paritySign_v
  apply filled_link_family_constant hn ρ hfill (by rwa [hU]) (by rwa [hU, hV]) r
  intro x
  exact (hr x).trans (signTwist_trace_sq paritySign f x).symm

end ExoticS4.Characters
