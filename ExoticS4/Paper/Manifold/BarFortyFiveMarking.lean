module

public import ExoticS4.Paper.Manifold.BarSelfTransport
public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
public import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# The external marking of bar 45

The external match of bar 45 has sign `−1` and twist zero (X l.615–617, 604).
The B-side collar uses the inverses of both geometric generators. The C-side collar
keeps the geometric generators. This turns the product-bar identification into the
required reversal of the fiber and preservation of the external section.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

/-- The unmodified geometric seam-4 collar, before reversing the bar parameters. -/
noncomputable def seamFourMap : C(Domain, OSpace) :=
  ⟨seamFourCollar, isOpenEmbedding_seamFourCollar.continuous⟩

/-- Reversal fixes the chosen real basepoints of the three pants legs. -/
@[simp] theorem barFortyFiveReverse_legParamBase (r : Fin 3) :
    barFortyFiveReverse (legParamBase r) = legParamBase r := by
  apply Prod.ext inv_one
  apply Prod.ext
  · apply Subtype.ext
    change star (PantsShear.legBase r) = PantsShear.legBase r
    fin_cases r <;> norm_num [PantsShear.legBase, PantsShear.legData]
  · rfl

/-- The B-end reparametrization inverts the positive circle at every fixed leg basepoint. -/
theorem barFortyFiveReverse_circleFiberAt (r : Fin 3) (t : I) :
    barFortyFiveReverse (circleFiberAt (legParamBase r) t) =
      (circleFiberAt (legParamBase r)).symm t := by
  apply Prod.ext
  · change (Circle.expLoop t * 1)⁻¹ = Circle.expLoop.symm t * 1
    rw [StandardMarking.expLoop_reverse]
    simp
  · change (barFortyFiveReverse (legParamBase r)).2 = (legParamBase r).2
    rw [barFortyFiveReverse_legParamBase]

/-- The B-end reparametrization inverts the external section pointwise. -/
theorem barFortyFiveReverse_externalLeg (t : I) :
    barFortyFiveReverse (legSectionLoop 2 t) = (legSectionLoop 2).symm t := by
  apply Prod.ext
  · exact inv_one
  · apply Prod.ext
    · apply Subtype.ext
      change star (PantsShear.legLoop 2 t) = PantsShear.legLoop 2 (unitInterval.symm t)
      change star (0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm t : ℂ)) =
        0 + (↑(2 : ℝ) : ℂ) * (Circle.expLoop.symm (unitInterval.symm t) : ℂ)
      rw [StandardMarking.expLoop_reverse, Circle.coe_inv_eq_conj]
      simp
    · rfl

/-- A based path into the actual attachment marking of bar 45. -/
noncomputable def barFortyFiveSeamFour (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    C(Domain, BarFortyFiveSpace H a b) :=
  (coreMap barFortyFiveSeamPair H a b).comp seamFourMap

/-- The two B-end parametrizations have the same basepoint on every leg. -/
theorem barFortyFiveSeamFour_legParamBase (H : KnotBarPiece) (a b : Fin 2 → ℤ) (r : Fin 3) :
    barFortyFiveSeamFour H a b (legParamBase r) =
      seamMap barFortyFiveSeamPair H a b 0 (legParamBase r) := by
  change coreMap barFortyFiveSeamPair H a b (seamFourCollar (legParamBase r)) =
    coreMap barFortyFiveSeamPair H a b (barFortyFiveFirstCollar (legParamBase r))
  rw [barFortyFiveFirstCollar_apply, barFortyFiveReverse_legParamBase]

/-- The bar-chart fiber class at the B end is the inverse of the seam-coordinate fiber. -/
theorem barFortyFive_fiber_eq_inv (H : KnotBarPiece) (a b : Fin 2 → ℤ) (r : Fin 3) :
    PathGroup.mapOfEq (barFortyFiveSeamFour H a b) (barFortyFiveSeamFour_legParamBase H a b r)
        (pathClass (circleFiberAt (legParamBase r))) =
      (seamFiberClass barFortyFiveSeamPair H a b 0 (legParamBase r))⁻¹ := by
  rw [PathGroup.mapOfEq_pathClass, seamFiberClass, ← pathClass_symm]
  apply congrArg pathClass
  apply Path.ext
  funext t
  change coreMap barFortyFiveSeamPair H a b (seamFourCollar (circleFiberAt (legParamBase r) t)) =
    coreMap barFortyFiveSeamPair H a b
      (barFortyFiveFirstCollar ((circleFiberAt (legParamBase r)).symm t))
  rw [barFortyFiveFirstCollar_apply, ← barFortyFiveReverse_circleFiberAt,
    barFortyFiveReverse_involutive]

/-- The bar-chart external section on the B end is the inverse of the positive seam section. -/
theorem barFortyFive_leg_eq_inv (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    PathGroup.mapOfEq (barFortyFiveSeamFour H a b) (barFortyFiveSeamFour_legParamBase H a b 2)
        (pathClass (legSectionLoop 2)) =
      (seamLegClass barFortyFiveSeamPair H a b 0 2)⁻¹ := by
  rw [PathGroup.mapOfEq_pathClass, seamLegClass, ← pathClass_symm]
  apply congrArg pathClass
  apply Path.ext
  funext t
  change coreMap barFortyFiveSeamPair H a b (seamFourCollar (legSectionLoop 2 t)) =
    coreMap barFortyFiveSeamPair H a b (barFortyFiveFirstCollar ((legSectionLoop 2).symm t))
  rw [barFortyFiveFirstCollar_apply, ← barFortyFiveReverse_externalLeg,
    barFortyFiveReverse_involutive]

/-- The actual external strip reverses the regular fiber and preserves the external
section in the seam coordinates, as required by X l.604, 615–617. The exponent condition
expresses the zero twist after summing the two ends' section changes. -/
theorem barFortyFive_externalTransport (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    (hexp : a 0 + b 0 + a 1 + b 1 = 0) :
    ∃ γ : Path (seamMap barFortyFiveSeamPair H a b 0 (legParamBase 2))
        (seamMap barFortyFiveSeamPair H a b 1 (legParamBase 2)),
      PathGroup.conjPath γ (seamFiberClass barFortyFiveSeamPair H a b 1 (legParamBase 2)) =
        (PathGroup.mapOfEq (barFortyFiveSeamFour H a b)
          (barFortyFiveSeamFour_legParamBase H a b 2)
          (pathClass (circleFiberAt (legParamBase 2))))⁻¹ ∧
      PathGroup.conjPath γ (seamLegClass barFortyFiveSeamPair H a b 1 2) =
        PathGroup.mapOfEq (barFortyFiveSeamFour H a b) (barFortyFiveSeamFour_legParamBase H a b 2)
          (pathClass (legSectionLoop 2)) := by
  obtain ⟨γ, hf, hl⟩ := externalTransport_legSection_eq barFortyFiveSeamPair H a b
  exact ⟨γ, by simpa only [barFortyFive_fiber_eq_inv, inv_inv] using hf,
    by simpa only [barFortyFive_leg_eq_inv, hexp, neg_zero, zpow_zero, one_mul, inv_inv]
      using (congrArg Inv.inv hl).symm⟩

end ExoticS4.KnotBar
