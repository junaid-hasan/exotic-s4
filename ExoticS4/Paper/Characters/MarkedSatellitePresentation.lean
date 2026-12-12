module

public import ExoticS4.Paper.Characters.ConcreteBarPresentations

/-!
# Marked satellite presentations of the knot bars

The two constituent identifications preserve the crossing-circle peripheral
words and the filled-knot meridian (X 956–961, 1009–1027). They supplement the
marked free pair and longitude already in `KnotBarPresentation`.
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open KnotBar.Satellite

variable {B : BarGroups} {i : Fin 2}

/-- The marked link and companion identifications used in X 1279–1291. -/
structure KnotBarPresentation.Satellite (P : KnotBarPresentation B i) (p : ℕ) where
  /-- The presented crossing-circle link, with the induced basing. -/
  linkEquiv : LinkGroup ≃* B.piece i.castSucc 1
  /-- The presented companion, with the induced basing. -/
  companionEquiv : TorusKnotGroup p ≃* B.piece i.castSucc 2
  meridian : linkEquiv LinkGroup.u = P.mD
  crossingMeridian : linkEquiv LinkGroup.mJ = P.mJ
  crossingLongitude : linkEquiv LinkGroup.lJ = P.lJ
  companionMeridian : companionEquiv (KnotBar.Satellite.companionMeridian p) = P.mT
  companionLongitude : companionEquiv (KnotBar.Satellite.companionLongitude p) = P.lT

namespace KnotBarPresentation.Satellite

variable {P : KnotBarPresentation B i} {p : ℕ} (S : P.Satellite p)

/-- Read the presented satellite inside the supplied marked bar group (X 956–961). -/
def toBar : SatelliteKnotGroup p →* B.H i.castSucc :=
  KnotBar.Satellite.lift LinkGroup.mJ LinkGroup.lJ
    (KnotBar.Satellite.companionMeridian p) (KnotBar.Satellite.companionLongitude p)
    ((B.incl i.castSucc 1).comp S.linkEquiv.toMonoidHom)
    ((B.incl i.castSucc 2).comp S.companionEquiv.toMonoidHom)
    (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        S.crossingMeridian, S.companionLongitude]
      rw [← P.link_word, ← P.companion_word, meridian_eq])
    (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        S.crossingLongitude, S.companionMeridian]
      rw [← P.link_word, ← P.companion_word, longitude_eq])

/-- A link word read in the marked bar agrees with its reading through the satellite quotient. -/
@[simp] theorem toBar_link (w : LinkGroup) :
    S.toBar (satelliteLinkHom p w) = B.incl i.castSucc 1 (S.linkEquiv w) :=
  lift_link _ _ _ _ _ _ _ _ w

/-- A companion word read in the bar agrees with its reading through the satellite quotient. -/
@[simp] theorem toBar_companion (w : TorusKnotGroup p) :
    S.toBar (satelliteCompanionHom p w) = B.incl i.castSucc 2 (S.companionEquiv w) :=
  lift_companion _ _ _ _ _ _ _ _ w

end KnotBarPresentation.Satellite

/-- The concrete knot-bar presentation reads both satellite constituents and their marked
peripheral words definitionally (X 956–961, 984–989). -/
def satelliteKnotBarSatellite (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) (i : Fin 2) :
    (satelliteKnotBarPresentation p₁ p₂ hp₁ hp₂ i).Satellite (![p₁, p₂] i) := by
  refine Fin.cases ?zero (fun j => ?succ) i
  case' succ =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
  all_goals
    exact {
      linkEquiv := MulEquiv.refl _
      companionEquiv := MulEquiv.refl _
      meridian := rfl
      crossingMeridian := rfl
      crossingLongitude := rfl
      companionMeridian := rfl
      companionLongitude := rfl }

end ExoticS4.Characters.MatchedPoint
