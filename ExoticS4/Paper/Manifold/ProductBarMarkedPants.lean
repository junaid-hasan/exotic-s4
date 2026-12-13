module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-
The normalized charts with their actual cuff marking.
-/
public import ExoticS4.Paper.Manifold.ProductBarPantsExternal

/-!
# The six marked legs of the rounded product-bar pants

The annular parametrization of the external cuff is rescaled by the common
positive level chosen by the disk argument. The chart maps are smooth in both
directions and their inverse sends each standard leg point to the required
cuff parallel (X l.624–632, l.649–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set
open scoped Manifold ContDiff unitInterval

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

open StandardMarking

private abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ)

private def externalHeightRescale (s : ℝ) (hs : 0 < s) :
    (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) where
  toFun p := (p.1, -(s * p.2))
  invFun p := (p.1, -(p.2 / s))
  left_inv p := by simp [neg_div, mul_div_cancel_left₀ _ hs.ne']
  right_inv p := by simp [mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd).neg
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.div_const _).neg

/-- Keep both self collars and rescale the external normal by the common positive level. -/
def roundedCuffCollarAt (s : ℝ) (hs : 0 < s) (r : Fin 3) :
    PartialDiffeomorph cuffModel (𝓡 2) (Circle × ℝ) RoundedBoundary ∞ :=
  if r = 2 then (externalHeightRescale s hs).toPartialDiffeomorph.trans externalCuffCollar
  else roundedCuffCollar r

private theorem roundedCuffCollarAt_external_apply (s : ℝ) (hs : 0 < s) (u : Circle) (t : ℝ) :
    roundedCuffCollarAt s hs 2 (u, t) = externalCuffCollar (u, -(s * t)) := by
  simp [roundedCuffCollarAt,
    Diffeomorph.toPartialDiffeomorph, externalHeightRescale]

/-- Rescaling preserves the full source of each cuff collar. -/
theorem roundedCuffCollarAt_source (s : ℝ) (hs : 0 < s) (r : Fin 3) :
    (roundedCuffCollarAt s hs r).source = univ := by
  fin_cases r <;>
    simp [roundedCuffCollarAt, roundedCuffCollar, Diffeomorph.toPartialDiffeomorph]

/-- Rescaling preserves the three actual annuli in the rounded boundary. -/
theorem roundedCuffCollarAt_target (s : ℝ) (hs : 0 < s) (r : Fin 3) :
    (roundedCuffCollarAt s hs r).target =
      if r = 0 then (selfStrip true : Set RoundedBoundary)
      else if r = 1 then (selfStrip false : Set RoundedBoundary) else externalStrip := by
  fin_cases r <;>
    simp [roundedCuffCollarAt, roundedCuffCollar, Diffeomorph.toPartialDiffeomorph]

/-- The central circle in every rescaled annulus is the original marked cuff. -/
theorem roundedCuffCollarAt_zero (s : ℝ) (hs : 0 < s) (r : Fin 3) (u : Circle) :
    roundedCuffCollarAt s hs r (u, 0) =
      if r = 0 then selfCuff true u else if r = 1 then selfCuff false u else externalCuff u := by
  fin_cases r
  · simp [roundedCuffCollarAt, roundedCuffCollar]
  · simp [roundedCuffCollarAt, roundedCuffCollar]
  · change roundedCuffCollarAt s hs 2 (u, 0) = externalCuff u
    rw [roundedCuffCollarAt_external_apply, mul_zero, neg_zero, externalCuffCollar_zero]

private def planeAdjustment (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  (((PartialDiffeomorph.subtypeVal _ ∞ planarPants inferInstance).symm.trans
    e.toPartialDiffeomorph).trans (PartialDiffeomorph.subtypeVal _ ∞ planarPants inferInstance))

private theorem planeAdjustment_source (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    (planeAdjustment e).source = PantsShear.pants := by
  simp [planeAdjustment, Diffeomorph.toPartialDiffeomorph]
  rfl

private theorem planeAdjustment_target (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    (planeAdjustment e).target = PantsShear.pants := by
  simp [planeAdjustment, Diffeomorph.toPartialDiffeomorph]
  rfl

private def adjustedPantsChart (horizontal : Bool)
    (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞ :=
  (roundedPantsChart horizontal).trans (planeAdjustment e)

private theorem adjustedPantsChart_source (horizontal : Bool)
    (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    (adjustedPantsChart horizontal e).source = (roundedPantsChart horizontal).source := by
  rw [adjustedPantsChart, PartialDiffeomorph.trans_source, Set.inter_eq_left]
  intro p hp
  rw [Set.mem_preimage, planeAdjustment_source, ← roundedPantsChart_target horizontal]
  exact (roundedPantsChart horizontal).map_source hp

private theorem adjustedPantsChart_target (horizontal : Bool)
    (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) :
    (adjustedPantsChart horizontal e).target = PantsShear.pants := by
  rw [adjustedPantsChart, PartialDiffeomorph.trans_target, ← planeAdjustment_target e, Set.inter_eq_left]
  intro z hz
  rw [Set.mem_preimage, roundedPantsChart_target, ← planeAdjustment_source e]
  exact (planeAdjustment e).map_target hz

private theorem adjustedPantsChart_apply (horizontal : Bool)
    (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants) (x : roundedPants horizontal) :
    adjustedPantsChart horizontal e x.val.val = (e (roundedPantsDiffeomorph horizontal x)).val := by
  rw [adjustedPantsChart, PartialDiffeomorph.coe_trans, Function.comp_apply, roundedPantsChart_apply]
  simp [planeAdjustment, Diffeomorph.toPartialDiffeomorph,
    PartialDiffeomorph.subtypeVal_symm_apply _ _ (roundedPantsDiffeomorph horizontal x).property]

private theorem adjustedPantsChart_leg (horizontal : Bool)
    (e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants)
    (r : Fin 3) (x : roundedPants horizontal) (t : unitInterval)
    (he : endCoord r (e (roundedPantsDiffeomorph horizontal x)) =
      (1 / 4 : ℝ) • (Circle.expLoop t : ℂ)) :
    (adjustedPantsChart horizontal e).symm (PantsShear.legLoop r t) = x.val.val := by
  have hp : x.val.val ∈ (adjustedPantsChart horizontal e).source := by
    rw [adjustedPantsChart_source, roundedPantsChart_mem_source]
    exact ⟨x.val.property, (mem_roundedPants horizontal x.val).mp x.property⟩
  have he' : adjustedPantsChart horizontal e x.val.val = PantsShear.legLoop r t := by
    rw [adjustedPantsChart_apply, ← fromEnd_endCoord r
      (e (roundedPantsDiffeomorph horizontal x)).property, he,
      ← fromEnd_endCoord r (PantsShear.legLoop_mem r t), endCoord_legLoop, Complex.real_smul]
    push_cast
    rfl
  rw [← he']
  exact (adjustedPantsChart horizontal e).left_inv hp

/-- Both complementary charts of the rounded product bar are smooth and identify all six
positive standard pants legs with the prescribed cuff levels and angular directions
(X l.624–632, l.649–656). -/
theorem exists_markedRoundedPantsCharts :
    ∃ (s : ℝ) (hs : 0 < s)
      (chart : Fin 2 → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞),
      (∀ i, (chart i).source = (roundedPantsChart (decide (i = 0))).source) ∧
      (∀ i, (chart i).target = PantsShear.pants) ∧
      ∀ i r (t : unitInterval), (chart i).symm (PantsShear.legLoop r t) =
        roundedCuffCollarAt s hs (pantsLegCuff i r)
          ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
            pantsLegHeight i r) := by
  obtain ⟨s, hs, h⟩ := exists_normalizedRoundedPants
  choose e hSelf hExt using h
  let chart (i : Fin 2) := adjustedPantsChart (decide (i = 0)) (e (decide (i = 0)))
  have selfLeg (b : Bool) (r : Fin 2) (t : unitInterval) :=
    adjustedPantsChart_leg b (e b) r.castSucc
      (roundedPantsSelfLeg b r (Circle.expLoop t)) t (hSelf b r (Circle.expLoop t))
  have extLeg (b : Bool) (t : unitInterval) :=
    adjustedPantsChart_leg b (e b) 2 (actualExternalPoint b (Circle.expLoop t) hs) t
      (hExt b (Circle.expLoop t))
  refine ⟨s, hs, chart, fun i ↦ adjustedPantsChart_source _ _, fun i ↦
    adjustedPantsChart_target _ _, fun i r t ↦ ?_⟩
  fin_cases i <;> fin_cases r
  · exact selfLeg true 0 t
  · change _ = selfCuffCollar true (Circle.expLoop.symm t, 1)
    rw [expLoop_reverse]
    exact selfLeg true 1 t
  · change _ = roundedCuffCollarAt s hs 2 (Circle.expLoop t, -1)
    rw [roundedCuffCollarAt_external_apply, mul_neg_one, neg_neg]
    exact extLeg true t
  · exact selfLeg false 0 t
  · change _ = selfCuffCollar false (Circle.expLoop.symm t, 1)
    rw [expLoop_reverse]
    exact selfLeg false 1 t
  · change _ = roundedCuffCollarAt s hs 2 (Circle.expLoop.symm t, 1)
    rw [roundedCuffCollarAt_external_apply, mul_one, expLoop_reverse]
    exact extLeg false t

end

end ExoticS4.KnotBar.ProductBar
