module

public import ExoticS4.Paper.Characters.CompanionMatching
public import ExoticS4.Paper.Manifold.SatelliteGroup

/-!
# The sign change and peripheral gluing in X §3.1

The sign character takes values in the group `ℤˣ = {1,-1}`. It is negative on
the crossing-circle meridian and positive on its preferred longitude. Twisting
an active satellite representation by this character on the link side kills
the slope `μ_J λ_J^{2p}`. Conversely a representation of this slope quotient
with admissible regular boundary value extends, after undoing the sign, over
the torus-knot companion. We use `KnotBar.Satellite.GroupOf` with the peripheral
words of (3.1). Identifying the slope quotient with a particular geometric
`D(±2p)` depends on the filling convention and the marked link exterior.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite

variable {G K : Type*} [Group G] [Field K]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Multiply a determinant-one representation by the central sign defined by `χ`. -/
def signTwist (χ : G →* ℤˣ) (ρ : G →* SL₂) : G →* SL₂ where
  toFun x := if χ x = 1 then ρ x else -ρ x
  map_one' := by simp
  map_mul' x y := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (χ x) with hx | hx <;>
      rcases Int.units_eq_one_or (χ y) with hy | hy <;> simp [map_mul, hx, hy, h]

/-- All words on which the sign is positive retain their actual matrices.
In particular this applies to the first meridian and the preferred longitudes
when their parity values are supplied. -/
theorem signTwist_positive (χ : G →* ℤˣ) (ρ : G →* SL₂) {x : G} (hx : χ x = 1) :
    signTwist χ ρ x = ρ x := ite_eq_left hx

/-- The sign change negates the matrix of a negative word. -/
theorem signTwist_negative (χ : G →* ℤˣ) (ρ : G →* SL₂) {x : G} (hx : χ x = -1) :
    signTwist χ ρ x = -ρ x := by
  exact ite_eq_right (hx ▸ (by decide : (-1 : ℤˣ) ≠ 1))

/-- Undoing a sign character is the same operation as applying it. -/
theorem signTwist_twice (χ : G →* ℤˣ) (ρ : G →* SL₂) : signTwist χ (signTwist χ ρ) = ρ := by
  ext1 x
  rcases Int.units_eq_one_or (χ x) with hx | hx
  · rw [signTwist_positive _ _ hx, signTwist_positive _ _ hx]
  · rw [signTwist_negative _ _ hx, signTwist_negative _ _ hx, neg_neg]

/-- Squared traces of all link words survive the sign change. -/
theorem signTwist_trace_sq (χ : G →* ℤˣ) (ρ : G →* SL₂) (x : G) :
    tr (signTwist χ ρ x) ^ 2 = tr (ρ x) ^ 2 := by
  rcases Int.units_eq_one_or (χ x) with hx | hx
  · rw [signTwist_positive _ _ hx]
  · rw [signTwist_negative _ _ hx]
    change (-(ρ x).val).trace ^ 2 = (ρ x).val.trace ^ 2
    rw [Matrix.trace_neg, neg_sq]

/-- The algebraic twist filling for the peripheral convention `μ_J λ_J^{2p} = 1`. -/
abbrev TwistSlopeGroup (mJ lJ : G) (p : ℕ) :=
  G ⧸ Subgroup.normalClosure {mJ * lJ ^ (2 * p)}

/-- Projection of the link group to its twist-slope filling. -/
def twistSlopeProjection (mJ lJ : G) (p : ℕ) : G →* TwistSlopeGroup mJ lJ p :=
  QuotientGroup.mk' _

private theorem twistSlope_relation (mJ lJ : G) (p : ℕ) :
    twistSlopeProjection mJ lJ p mJ = (twistSlopeProjection mJ lJ p lJ ^ (2 * p))⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← map_pow, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

/-- The peripheral quotient of the marked link and the companion presentation. -/
abbrev ActiveSatellite (mJ lJ : G) (p : ℕ) :=
  GroupOf mJ lJ (companionMeridian p) (companionLongitude p)

/-- An active satellite representation gives a representation of the twist-slope
filling with precisely the sign-twisted restriction to the link. -/
theorem exists_twist_filling_of_active_satellite (mJ lJ : G) (p : ℕ) (χ : G →* ℤˣ)
    (hm : χ mJ = -1) (hl : χ lJ = 1) (σ : ActiveSatellite mJ lJ p →* SL₂)
    (hactive : ((σ (companion mJ lJ _ _ (PresentedGroup.of 0)) ^ 2 : SL₂) : M₂) = -1) :
    ∃ τ : TwistSlopeGroup mJ lJ p →* SL₂,
      τ.comp (twistSlopeProjection mJ lJ p) =
        signTwist χ (σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p))) := by
  let iL := link mJ lJ (companionMeridian p) (companionLongitude p)
  let iT := companion mJ lJ (companionMeridian p) (companionLongitude p)
  let ρ := σ.comp iL
  let β := σ.comp iT
  have hf : β (PresentedGroup.of 0) ^ 2 = -1 := Subtype.ext hactive
  have hμ : ρ mJ = β (companionLongitude p) := congrArg σ (meridian_eq mJ lJ _ _)
  have hLong : ρ lJ = β (companionMeridian p) := congrArg σ (longitude_eq mJ lJ _ _)
  have hr : ρ mJ = -(ρ lJ ^ (2 * p))⁻¹ := by
    rw [hμ, hLong, companionLongitude, map_mul, map_inv, map_pow, map_pow, hf, neg_one_mul]
  let f := signTwist χ ρ
  have hker : Subgroup.normalClosure {mJ * lJ ^ (2 * p)} ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change f (mJ * lJ ^ (2 * p)) = 1
    rw [map_mul, map_pow]
    change signTwist χ ρ mJ * (signTwist χ ρ lJ) ^ (2 * p) = 1
    rw [signTwist_negative _ _ hm, signTwist_positive _ _ hl, hr, neg_neg, inv_mul_cancel]
  exact ⟨QuotientGroup.lift _ f hker, by rfl⟩

/-- For an active satellite representation, its sign-twisted link restriction
satisfies the twist-slope relation with exponent `-2p`. -/
theorem signTwist_link_filling_relation (mJ lJ : G) (p : ℕ) (χ : G →* ℤˣ)
    (hm : χ mJ = -1) (hl : χ lJ = 1) (σ : ActiveSatellite mJ lJ p →* SL₂)
    (hactive : ((σ (companion mJ lJ _ _ (PresentedGroup.of 0)) ^ 2 : SL₂) : M₂) = -1) :
    let ρ := signTwist χ (σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p)))
    ρ mJ = ρ lJ ^ (-(2 * (p : ℤ))) := by
  dsimp only
  obtain ⟨τ, hτ⟩ := exists_twist_filling_of_active_satellite mJ lJ p χ hm hl σ hactive
  have hn : (↑(2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by push_cast <;> rfl
  rw [← hτ, _root_.zpow_neg, ← hn, zpow_natCast]
  simpa only [MonoidHom.comp_apply, map_inv, map_pow] using
    congrArg τ (twistSlope_relation mJ lJ p)

/-- Start with a representation of the twist-slope filling. At each admissible
regular meridian trace, undoing the sign on the link and matching the companion
produces an actual representation of the satellite peripheral quotient. -/
theorem exists_active_satellite_of_twist_filling (mJ lJ : G) {p : ℕ} (hodd : Odd p)
    (χ : G →* ℤˣ) (hm : χ mJ = -1) (hl : χ lJ = 1) (τ : TwistSlopeGroup mJ lJ p →* SL₂)
    {z : K} (hzp : z ^ p = -1) (hz : z ≠ -1)
    (hreg : tr (τ (twistSlopeProjection mJ lJ p lJ)) ^ 2 ≠ 4)
    (hexc : tr (τ (twistSlopeProjection mJ lJ p lJ)) ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ σ : ActiveSatellite mJ lJ p →* SL₂,
      σ.comp (link mJ lJ (companionMeridian p) (companionLongitude p)) =
        signTwist χ (τ.comp (twistSlopeProjection mJ lJ p)) ∧
      ∃ β : CompanionPresentation p →* SL₂,
        σ.comp (companion mJ lJ (companionMeridian p) (companionLongitude p)) = β ∧
        β (companionMeridian p) = τ (twistSlopeProjection mJ lJ p lJ) ∧
        tr (β (PresentedGroup.of 1)) = z + z⁻¹ ∧ ((β (PresentedGroup.of 0) ^ 2 : SL₂) : M₂) = -1 ∧
        ¬ IsReduciblePair (β (PresentedGroup.of 1)).val (β (PresentedGroup.of 0)).val := by
  let q := twistSlopeProjection mJ lJ p
  let W := τ (q lJ)
  let ρ := τ.comp q
  let f := signTwist χ ρ
  obtain ⟨β, hβμ, hβr, hβb, hβLong, hβirr⟩ :=
    exists_companion_representation_of_regular_meridian hodd hzp hz W hreg hexc
  have hr : ρ mJ = (W ^ (2 * p))⁻¹ := by
    simpa only [ρ, q, W, MonoidHom.comp_apply, map_inv, map_pow] using
      congrArg τ (twistSlope_relation mJ lJ p)
  have hmer : f mJ = β (companionLongitude p) := by
    change signTwist χ ρ mJ = β (companionLongitude p)
    rw [signTwist_negative _ _ hm, hr]
    exact Subtype.ext hβLong.symm
  have hlong : f lJ = β (companionMeridian p) :=
    (signTwist_positive _ _ hl).trans hβμ.symm
  refine ⟨lift mJ lJ _ _ f β hmer hlong, ?_, β, ?_, hβμ, hβr, hβb, hβirr⟩
  · apply MonoidHom.ext
    intro x
    exact lift_link mJ lJ (companionMeridian p) (companionLongitude p) f β hmer hlong x
  · apply MonoidHom.ext
    intro x
    exact lift_companion mJ lJ (companionMeridian p) (companionLongitude p) f β hmer hlong x

end ExoticS4.Characters
