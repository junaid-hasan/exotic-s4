module

public import ExoticS4.Paper.Characters.MatchedPoint
public import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-!
# The marked presentations of the concrete satellite bars

The concrete bar groups already carry the relevant peripheral words. These
comparisons supply the presentation data for realizations and rigidity on the
two satellite bars and the marked generators of the product bar (X 857–888,
956–961, 1292–1313).
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open KnotBar.Satellite

variable (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)

local notation "B" => satelliteBarGroups p₁ p₂ hp₁ hp₂

/-- Each concrete knot bar carries the marked comparison with the two
peripheral gluings, and the same marked free generators. -/
def satelliteKnotBarPresentation (i : Fin 2) : KnotBarPresentation B i := by
  refine Fin.cases ?zero (fun j => ?succ) i
  case' succ =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
  all_goals
    exact {
      mD := LinkGroup.mD
      lD := LinkGroup.lD
      mJ := LinkGroup.mJ
      lJ := LinkGroup.lJ
      mT := KnotBar.Satellite.companionMeridian _
      lT := KnotBar.Satellite.companionLongitude _
      peripheralD := LinkGroup.commute_lD_mD
      peripheralJ := LinkGroup.commute_mJ_lJ
      peripheralT := (commute_companionMeridian_longitude _).symm
      freeBasis := MulEquiv.refl _
      equiv := MulEquiv.refl _
      link_word := fun _ => rfl
      companion_word := fun _ => rfl
      free_word := fun _ => rfl
      first_self := rfl
      second_self := rfl
      crossing_meridian := rfl
      longitude := Or.inl rfl
      external_circle := rfl }

/-- The two marked self circles freely generate the concrete handlebody. -/
theorem satelliteBarGroups_handle_generators :
    Function.Surjective (FreeGroup.lift ![(B).selfA 2, (B).selfB 2]) := by
  have H : FreeGroup.lift ![FreeGroup.of (0 : Fin 2), FreeGroup.of 1] =
      MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp
  change Function.Surjective (FreeGroup.lift ![FreeGroup.of (0 : Fin 2), FreeGroup.of 1])
  rw [H]
  exact Function.surjective_id

/-- The external circle on the concrete handlebody is the marked commutator. -/
theorem satelliteBarGroups_handle_external :
    (B).ext 2 = (B).selfA 2 * (B).selfB 2 * ((B).selfA 2)⁻¹ * ((B).selfB 2)⁻¹ := rfl

end ExoticS4.Characters.MatchedPoint
