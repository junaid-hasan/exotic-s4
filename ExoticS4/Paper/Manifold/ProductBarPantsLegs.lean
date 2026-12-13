module

import all Mathlib.Geometry.Manifold.Diffeomorph

import all ExoticS4.Paper.Manifold.ProductBarExternal

import all ExoticS4.Paper.Manifold.ProductBarSelf
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-
The prescribed cuff levels on the two rounded product pants.
-/
public import ExoticS4.Paper.Manifold.ProductBarPants
public import ExoticS4.Paper.Manifold.ProductBarPantsDisks

/-!
# Prescribed levels of the rounded product cuffs

The positive sheet carries the horizontal self cuff. Reverse the normal
parameter of the external annulus so that its negative level is on this
sheet. All six cuff parallels then lie on the prescribed pants
(X l.624–632, l.649–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set
open scoped Manifold ContDiff unitInterval

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ)

private def reverseCuffHeight : (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg

/-- Use the positive sheet first, so the negative normal coordinate of the external
collar is assigned to the positive sheet (X l.649–656). -/
def roundedCuffCollar (r : Fin 3) :
    PartialDiffeomorph cuffModel (𝓡 2) (Circle × ℝ) RoundedBoundary ∞ :=
  if r = 0 then selfCuffCollar true
  else if r = 1 then selfCuffCollar false
  else reverseCuffHeight.toPartialDiffeomorph.trans externalCuffCollar

private theorem mem_selfCuffCollar_pants (horizontal : Bool) (u : Circle) {s : ℝ}
    (hs : s ≠ 0) : selfCuffCollar horizontal (u, s) ∈ (roundedPantsChart horizontal).source := by
  apply (roundedPantsChart_mem_source _ _).mpr
  have hstrip : selfCuffCollar horizontal (u, s) ∈ selfStrip horizontal := by
    change _ ∈ (selfStrip horizontal : Set RoundedBoundary)
    rw [← selfCuffCollar_target]
    exact (selfCuffCollar horizontal).map_source (by simp)
  refine ⟨hstrip.1, ?_⟩
  rintro ⟨v, hv⟩
  have he : selfCuffCollar horizontal (v, 0) = selfCuffCollar horizontal (u, s) :=
    (selfCuffCollar_zero horizontal v).trans hv
  have hp := (selfCuffCollar horizontal).toOpenPartialHomeomorph.injOn (by simp) (by simp) he
  exact hs (congrArg Prod.snd hp).symm

/-- Each signed external collar point lies on the pants of that sheet. -/
theorem mem_externalCuffCollar_pants (horizontal : Bool) (u : Circle) (s : ℝ)
    (hs : 0 < sheetSign horizontal * (Real.arctan s / (Real.pi / 2))) :
    externalCuffCollar (u, s) ∈ (roundedPantsChart horizontal).source := by
  apply (roundedPantsChart_mem_source _ _).mpr
  refine ⟨by change 0 < sheetSign horizontal * (externalCuffCollar (u, s)).val.val.2
             rwa [externalCuffCollar_height], ?_⟩
  rintro ⟨v, hv⟩
  have hself : selfCuff horizontal v ∈ selfStrip horizontal := by
    change _ ∈ (selfStrip horizontal : Set RoundedBoundary)
    rw [← selfCuffCollar_zero, ← selfCuffCollar_target]
    exact (selfCuffCollar horizontal).map_source (by simp)
  exact Set.disjoint_left.mp (selfStrip_disjoint_externalStrip horizontal) hself
    (hv ▸ (show externalCuffCollar (u, s) ∈ externalStrip by
      change _ ∈ (externalStrip : Set RoundedBoundary)
      rw [← externalCuffCollar_target]
      exact externalCuffCollar.map_source (by simp)))

private theorem external_pos_height : 0 < Real.arctan 1 / (Real.pi / 2) :=
  div_pos (Real.arctan_pos.mpr zero_lt_one) (by positivity)

private theorem external_neg_height : 0 < (-1 : ℝ) * (Real.arctan (-1) / (Real.pi / 2)) :=
  (by simpa only [Real.arctan_neg, neg_div, mul_neg, neg_one_mul, neg_neg]
    using external_pos_height)

/-- At the prescribed nonzero levels, the six cuff parallels belong to the specified
actual pants of the rounded boundary (X l.649–656). -/
theorem roundedPantsLeg_mem_source (i : Fin 2) (r : Fin 3) (u : Circle) :
    roundedCuffCollar (pantsLegCuff i r) (u, pantsLegHeight i r) ∈
      (roundedPantsChart (decide (i = 0))).source := by
  fin_cases i <;> fin_cases r
  · exact mem_selfCuffCollar_pants true u (by norm_num : (-1 : ℝ) ≠ 0)
  · exact mem_selfCuffCollar_pants true u (by norm_num : (1 : ℝ) ≠ 0)
  · simpa [roundedCuffCollar, pantsLegCuff, pantsLegHeight, reverseCuffHeight,
      Diffeomorph.toPartialDiffeomorph] using
      mem_externalCuffCollar_pants true u 1 (by simpa [sheetSign] using external_pos_height)
  · exact mem_selfCuffCollar_pants false u (by norm_num : (-1 : ℝ) ≠ 0)
  · exact mem_selfCuffCollar_pants false u (by norm_num : (1 : ℝ) ≠ 0)
  · exact mem_externalCuffCollar_pants false u (-1) external_neg_height

private def selfCollarPantsPoint (horizontal : Bool) (u : Circle) (s : ℝ) (hs : s ≠ 0) :
    roundedPants horizontal :=
  let p := selfCuffCollar horizontal (u, s)
  let hp := (roundedPantsChart_mem_source horizontal p).mp
    (mem_selfCuffCollar_pants horizontal u hs)
  ⟨⟨p, hp.1⟩, (mem_roundedPants horizontal _).mpr hp.2⟩

private def selfCollarAngle (s : ℝ) : ℝ :=
  (Real.pi / 3) * (externalHeightDiffeomorph s).val

private theorem selfCollarAngle_one : selfCollarAngle 1 = Real.pi / 6 := by
  rw [selfCollarAngle, externalHeightDiffeomorph_val, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

private theorem selfCollarAngle_neg_one : selfCollarAngle (-1) = -(Real.pi / 6) := by
  rw [selfCollarAngle, externalHeightDiffeomorph_val, Real.arctan_neg, neg_div, mul_neg]
  exact congrArg Neg.neg selfCollarAngle_one

private def selfCollarAxial (s : ℝ) : ℝ :=
  -Real.sin (selfCollarAngle s) / (1 - Real.cos (selfCollarAngle s))

/-- The exact planar parameter of a self-cuff parallel in the unadjusted chart. -/
theorem roundedPantsChart_self_apply (horizontal : Bool) (u : Circle) (s : ℝ) (hs : s ≠ 0) :
    roundedPantsChart horizontal (selfCuffCollar horizontal (u, s)) =
      (1 - Real.exp (selfCollarAxial s) • (-(u : ℂ)⁻¹))⁻¹ := by
  let x := selfCollarPantsPoint horizontal u s hs
  change roundedPantsChart horizontal x.val.val = _
  rw [roundedPantsChart_apply]
  let q := roundedPantsCylinder horizontal x
  have h := roundedPantsCylinder_self horizontal x u s rfl
  have hu : q.val.1 = u := congrArg (fun p : Circle × Circle ↦ p.1) h
  have hv : q.val.2.val = Circle.exp (selfCollarAngle s) :=
    congrArg (fun p : Circle × Circle ↦ p.2) h
  change (puncturedCylinderDiffeomorph q).val = _
  rw [puncturedCylinderDiffeomorph_val, orientedSlitAxis_apply, hu, hv]
  simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.mul_re,
    Complex.mul_im, selfCollarAxial]

/-- The common small radius of the two self legs in the exponential polar coordinates. -/
def selfLegRadius : ℝ := Real.exp (selfCollarAxial 1)

theorem selfLegRadius_pos : 0 < selfLegRadius := Real.exp_pos _

private theorem selfCollarAxial_neg_one : selfCollarAxial (-1) = -selfCollarAxial 1 := by
  simp [selfCollarAxial, selfCollarAngle_one, selfCollarAngle_neg_one, neg_div]

/-- The actual marked self parallels fit in disjoint end disks after the fractional linear
change of coordinates (X l.626–632, l.649–656). -/
theorem selfLegRadius_lt : selfLegRadius < 1 / 8 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs₁ : (5 / 3 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hs₂ : Real.sqrt 3 < 2 := by
    nlinarith [Real.sqrt_nonneg 3]
  have ha : selfCollarAxial 1 < -3 := by
    unfold selfCollarAxial
    rw [selfCollarAngle_one, Real.sin_pi_div_six, Real.cos_pi_div_six,
      div_lt_iff₀ (by linarith : 0 < 1 - Real.sqrt 3 / 2)]
    linarith
  have he : (8 : ℝ) ≤ Real.exp 3 := calc
    8 = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    _ = Real.exp 3 := by simp [← Real.exp_natCast_mul]
  exact (Real.exp_lt_exp.mpr ha).trans_le (by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he)

private theorem selfLegRadius_mul_ne (u : Circle) : 1 + (selfLegRadius : ℂ) * u ≠ 0 := by
  intro he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right he)
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos selfLegRadius_pos] at hn
  linarith [selfLegRadius_lt]

/-- The negatively leveled first self leg has the indicated Möbius coordinate. -/
theorem roundedPantsChart_self_first_leg (horizontal : Bool) (u : Circle) :
    roundedPantsChart horizontal (selfCuffCollar horizontal (u, -1)) =
      (selfLegRadius : ℂ) * u / (1 + (selfLegRadius : ℂ) * u) := by
  rw [roundedPantsChart_self_apply _ _ _ (by norm_num), selfCollarAxial_neg_one,
    Real.exp_neg]
  change (1 - (selfLegRadius⁻¹ : ℝ) • (-(u : ℂ)⁻¹))⁻¹ = _
  rw [Complex.real_smul, Complex.ofReal_inv]
  field_simp [(Complex.ofReal_ne_zero.mpr selfLegRadius_pos.ne'), Circle.coe_ne_zero u,
    selfLegRadius_mul_ne u]
  simpa only [sub_neg_eq_add, add_comm] using div_self (selfLegRadius_mul_ne u)

/-- The second self leg uses the reverse angular parameter and the positive normal level. -/
theorem roundedPantsChart_self_second_leg (horizontal : Bool) (u : Circle) :
    roundedPantsChart horizontal (selfCuffCollar horizontal (u⁻¹, 1)) - 1 =
      -((selfLegRadius : ℂ) * u) / (1 + (selfLegRadius : ℂ) * u) := by
  rw [roundedPantsChart_self_apply _ _ _ (by norm_num), Circle.coe_inv, inv_inv]
  change (1 - selfLegRadius • (-(u : ℂ)))⁻¹ - 1 = _
  rw [Complex.real_smul, mul_neg, sub_neg_eq_add]
  field_simp [selfLegRadius_mul_ne u]
  ring


/-- The two parametrized self-leg parallels, at the signed levels and angular
directions prescribed by the genus-two marking (X l.626–632, l.649–656). -/
def roundedPantsSelfLeg (horizontal : Bool) (r : Fin 2) (u : Circle) :
    roundedPants horizontal :=
  if r = 0 then selfCollarPantsPoint horizontal u (-1) (by norm_num)
  else selfCollarPantsPoint horizontal u⁻¹ 1 (by norm_num)

open StandardMarking in
private theorem rawFirstSelfLeg (horizontal : Bool) (u : Circle) :
    endCoord 0 (roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal 0 u)) =
      (selfLegRadius : ℂ) * u / (1 + (selfLegRadius : ℂ) * u) := by
  change (roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal 0 u)).val = _
  rw [← roundedPantsChart_apply]
  exact roundedPantsChart_self_first_leg horizontal u

open StandardMarking in
private theorem rawSecondSelfLeg (horizontal : Bool) (u : Circle) :
    endCoord 1 (roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal 1 u)) =
      -((selfLegRadius : ℂ) * u) / (1 + (selfLegRadius : ℂ) * u) := by
  change (roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal 1 u)).val - 1 = _
  rw [← roundedPantsChart_apply]
  exact roundedPantsChart_self_second_leg horizontal u

open StandardMarking in
private theorem quarterCircle_endDisk (u : Circle) : (1 / 4 : ℝ) • (u : ℂ) ∈ endDisk := by
  change 0 < ‖(1 / 4 : ℝ) • (u : ℂ)‖ ∧ ‖(1 / 4 : ℝ) • (u : ℂ)‖ < 1 / 3
  norm_num [norm_smul]

open StandardMarking in
set_option maxHeartbeats 500000 in
/-- Both self legs can be normalized at once, with the external end left fixed.
The two exact parallels use opposite angular directions in their actual cuff (X l.626–632,
l.649–656). -/
theorem exists_selfNormalizedPants (horizontal : Bool) :
    ∃ e : planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ planarPants,
      (∀ (r : Fin 2) (u : Circle),
        endCoord r.castSucc
            (e (roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal r u))) =
          (1 / 4 : ℝ) • (u : ℂ)) ∧
      ∀ z : planarPants, endCoord 2 z ∈ endDisk → e z = z := by
  obtain ⟨e₀, hm₀, hf₀⟩ :=
    exists_fractionalLegAdjustment 0 selfLegRadius_pos selfLegRadius_lt (sign := 1) (by norm_num)
  obtain ⟨e₁, hm₁, hf₁⟩ :=
    exists_fractionalLegAdjustment 1 selfLegRadius_pos selfLegRadius_lt (sign := -1) (by norm_num)
  let z (r : Fin 2) (u : Circle) :=
    roundedPantsDiffeomorph horizontal (roundedPantsSelfLeg horizontal r u)
  have h₀ (u : Circle) : endCoord 0 (e₀ (z 0 u)) = (1 / 4 : ℝ) • (u : ℂ) :=
    hm₀ u _ (by simpa using rawFirstSelfLeg horizontal u)
  have h₁ (u : Circle) : endCoord 1 (e₁ (z 1 u)) = (1 / 4 : ℝ) • (u : ℂ) :=
    hm₁ u _ (by simpa only [neg_one_smul, neg_div] using rawSecondSelfLeg horizontal u)
  have hz₁ (u : Circle) : endCoord 1 (z 1 u) ∈ endDisk := by
    refine ⟨norm_pos_iff.mpr (endCoord_ne_zero _ (z 1 u).property), ?_⟩
    rw [rawSecondSelfLeg]
    have hs : |(-1 : ℝ)| = 1 := by norm_num
    have hbound := fractionalLegDisk_norm_lt selfLegRadius_pos selfLegRadius_lt hs (u : ℂ)
    rw [fractionalLegDisk_circle selfLegRadius_pos selfLegRadius_lt hs u, neg_one_smul] at hbound
    simpa only [neg_div] using hbound
  refine ⟨e₀.trans e₁, fun r u ↦ ?_, fun p hp ↦ ?_⟩
  · fin_cases r
    · change endCoord 0 (e₁ (e₀ (z 0 u))) = _
      rw [hf₁ _ (fun hn ↦ endCoords_disjoint (e₀ (z 0 u)).property
        (show (0 : Fin 3) ≠ 1 by decide) ⟨by rw [h₀ u]; exact quarterCircle_endDisk u, hn⟩)]
      exact h₀ u
    · change endCoord 1 (e₁ (e₀ (z 1 u))) = _
      rw [hf₀ _ (fun hn ↦ endCoords_disjoint (z 1 u).property
        (show (0 : Fin 3) ≠ 1 by decide) ⟨hn, hz₁ u⟩)]
      exact h₁ u
  · change e₁ (e₀ p) = p
    rw [hf₀ p (fun hn ↦ endCoords_disjoint p.property (show (0 : Fin 3) ≠ 2 by decide) ⟨hn, hp⟩)]
    exact hf₁ p (fun hn ↦ endCoords_disjoint p.property (show (1 : Fin 3) ≠ 2 by decide) ⟨hn, hp⟩)


end

end ExoticS4.KnotBar.ProductBar
