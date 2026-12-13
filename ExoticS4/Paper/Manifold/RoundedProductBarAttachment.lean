module

public import ExoticS4.Paper.Manifold.HandleBarsVanKampen
public import ExoticS4.Paper.Manifold.CollarClosedRays
public import ExoticS4.Paper.Manifold.ProductBarCollaredEnd
public import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-!
# The rounded product bar in the marked attachment

The two self cuffs of the rounded punctured-torus product generate its fundamental
group freely. Eliminating the cyclic generator in (2.6) realizes this geometric end
as a `KnotBarPiece` for the bar-45 attachment (X l.718–732). Its external cuff
retains the boundary commutator of the punctured torus (X l.624–632).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace ExoticS4.KnotBar.ProductBar

open BarAttachment
open scoped commutatorElement

/-- The rounded product bar with its two marked self cuffs in presentation (2.6). -/
noncomputable def roundedProductBarPiece : KnotBarPiece where
  space := roundedCollaredGenusTwoEnd
  knotGroup := Multiplicative ℤ
  meridian := Multiplicative.ofAdd 1
  meridian_normal := by
    rw [eq_top_iff]
    intro z _
    rw [← Satellite.cyclic_generator_zpow z]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) _
  groupEquiv := roundedEndGroupEquiv.trans Satellite.unknotBarGroupEquiv.symm
  selfA_eq := Satellite.unknotBarGroupEquiv.symm_apply_eq.mpr
    (roundedEnd_cuffWords.1.trans Satellite.unknotBarGroupEquiv_selfA.symm)
  selfB_eq := Satellite.unknotBarGroupEquiv.symm_apply_eq.mpr
    (roundedEnd_cuffWords.2.1.trans Satellite.unknotBarGroupEquiv_selfB.symm)

/-- In the same marked presentation, the external cuff is the commutator of the self cuffs. -/
theorem roundedProductBarPiece_external :
    roundedProductBarPiece.groupEquiv (roundedProductBarPiece.space.cuffClass 2) =
      ⁅roundedProductBarPiece.groupEquiv (roundedProductBarPiece.space.cuffClass 0),
        roundedProductBarPiece.groupEquiv (roundedProductBarPiece.space.cuffClass 1)⁆ := by
  let e := Satellite.unknotBarGroupEquiv.symm
  let cuff (r : Fin 3) := roundedEndGroupEquiv (roundedCollaredGenusTwoEnd.cuffClass r)
  change e (cuff 2) = ⁅e (cuff 0), e (cuff 1)⁆
  dsimp only [cuff]
  rw [roundedEnd_cuffWords.1, roundedEnd_cuffWords.2.1, roundedEnd_cuffWords.2.2]
  simp only [commutatorElement_def, map_mul, map_inv]

/-- The marked pushout for attaching the rounded product bar at seams four and five. -/
theorem roundedBarFortyFive_isMarkedPushout (a b : Fin 2 → ℤ) :
    IsMarkedPushout barFortyFiveSeamPair roundedProductBarPiece a b :=
  barFortyFiveSpace_isMarkedPushout roundedProductBarPiece a b

/-- The second marked pushout when bar 12 is already attached and bar 45 is the rounded product. -/
theorem twoHandleBars_roundedFortyFive_isMarkedPushout (H₁₂ : KnotBarPiece)
    (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    IsMarkedPushout (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂)
      roundedProductBarPiece a₄₅ b₄₅ :=
  twoHandleBarsSpace_isMarkedPushout H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅

/-- With the rounded product at bar 45, noncompactness of the marked bar 12
suffices for the two successive handle attachments to be Hausdorff (X l.618–623, 652–656). -/
theorem twoHandleBars_roundedFortyFive_t2Space (H₁₂ : KnotBarPiece)
    (hn : ¬ IsCompact (Set.univ : Set H₁₂.space.carrier)) (a₁₂ b₁₂ a₄₅ b₄₅ : Fin 2 → ℤ) :
    T2Space (TwoHandleBarsSpace H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅) :=
  twoHandleBarsSpace_t2Space H₁₂ roundedProductBarPiece
    (H₁₂.space.isClosedRays_iff_noncompact.mpr hn)
    (fun R _ ↦ roundedEnd_isClosed_ray R) a₁₂ b₁₂ a₄₅ b₄₅

end ExoticS4.KnotBar.ProductBar
