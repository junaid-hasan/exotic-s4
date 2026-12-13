module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-
The two complementary pants of the actual rounded product bar.
-/
public import ExoticS4.Paper.Manifold.ProductBarSelf
public import ExoticS4.Paper.Manifold.ProductBarPantsPlane

/-!
# Smooth pants on the rounded boundary

The external cuff separates the two signed sheets. Cutting each sheet at its
self cuff leaves a slit torus with a circular hole. The radial smoothing and
the planar coordinates on the punctured cylinder give both pants charts and
identify their sources in the actual rounded boundary (X l.624–632, l.649–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private instance : IsManifold (𝓡 2) ∞ RoundedBoundary :=
  TauCeti.isManifold_boundary roundedCore

private abbrev torusModel := (𝓡 1).prod (𝓡 1)

private def slitTorus (horizontal : Bool) : Opens (Circle × Circle) :=
  slitCircle.comap ⟨fun q ↦ (selfAxes horizontal q).2, by fun_prop⟩

private def slitCut (horizontal : Bool) : Opens cutTorus :=
  (slitTorus horizontal).comap ⟨Subtype.val, continuous_subtypeVal⟩

private def slitPunctured (horizontal : Bool) : Opens puncturedTorus :=
  (slitTorus horizontal).comap ⟨Subtype.val, continuous_subtypeVal⟩

private theorem radius_gt_one_of_on_cut (horizontal : Bool) (q : Circle × Circle)
    (hq : (selfAxes horizontal q).2 = 1) : 1 < torusRadiusSq q := by
  have h (u : Circle) : -1 ≤ (u : ℂ).re :=
    (abs_le.mp (by simpa using Complex.abs_re_le_norm (u : ℂ))).1
  cases horizontal
  · change q.1 = 1 at hq
    have := h q.2
    simp [torusRadiusSq, hq]
    linarith
  · change q.2 = 1 at hq
    have := h q.1
    simp [torusRadiusSq, hq]
    linarith

private theorem slit_cut_iff (horizontal : Bool) (q : puncturedTorus) :
    q ∈ slitPunctured horizontal ↔ cutTorusDiffeomorph q ∈ slitCut horizontal := by
  change ((selfAxes horizontal q.val).2 ≠ 1) ↔
    (selfAxes horizontal (cutTorusDiffeomorph q).val).2 ≠ 1
  apply not_congr
  constructor
  · intro h
    rwa [cutTorusDiffeomorph_val_of_gt (radius_gt_one_of_on_cut horizontal _ h)]
  · intro h
    let p := cutTorusDiffeomorph q
    have hp := radius_gt_one_of_on_cut horizontal p.val h
    let r : puncturedTorus := ⟨p.val, (torusRadiusSq_pos_iff p.val).mp (zero_lt_one.trans hp)⟩
    have he : cutTorusDiffeomorph r = p :=
      Subtype.ext (cutTorusDiffeomorph_val_of_gt hp)
    exact (cutTorusDiffeomorph.injective he) ▸ h

private theorem axes_center (horizontal : Bool) :
    selfAxes horizontal (-1, -1) = (-1, -1) := by
  cases horizontal <;> rfl

private def slitPuncturedCylinder (horizontal : Bool) :
    slitPunctured horizontal ≃ₘ⟮torusModel, torusModel⟯ puncturedCylinder where
  toFun q :=
    let ordered := selfAxes horizontal q.val.val
    ⟨(ordered.1, ⟨ordered.2, q.property⟩), fun h ↦ q.val.property
      ((selfAxes horizontal).injective (by
        change ordered = selfAxes horizontal (-1, -1)
        rw [axes_center]
        change (ordered.1, (⟨ordered.2, q.property⟩ : slitCircle)) = (-1, slitCenter) at h
        exact Prod.ext (congrArg (fun p : Circle × slitCircle ↦ p.1) h)
          (congrArg (fun p : Circle × slitCircle ↦ p.2.val) h)))⟩
  invFun p :=
    let q := (selfAxes horizontal).symm (p.val.1, p.val.2.val)
    ⟨⟨q, fun h ↦ p.property (by
        have he := congrArg (selfAxes horizontal) h
        rw [Diffeomorph.apply_symm_apply, axes_center] at he
        exact Prod.ext (congrArg (fun p : Circle × Circle ↦ p.1) he)
          (Subtype.ext (congrArg (fun p : Circle × Circle ↦ p.2) he)))⟩,
      by change (selfAxes horizontal q).2 ≠ 1
         rw [Diffeomorph.apply_symm_apply]
         exact p.val.2.property⟩
  left_inv q := by
    exact Subtype.ext (Subtype.ext ((selfAxes horizontal).symm_apply_apply q.val.val))
  right_inv p := by
    have he := (selfAxes horizontal).apply_symm_apply (p.val.1, p.val.2.val)
    exact Subtype.ext (Prod.ext (congrArg (fun q : Circle × Circle ↦ q.1) he)
      (Subtype.ext (congrArg (fun q : Circle × Circle ↦ q.2) he)))
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff puncturedCylinder _).mp
    (let h := (selfAxes horizontal).contMDiff.comp
        (contMDiff_subtypeVal.comp contMDiff_subtypeVal)
     (contMDiff_fst.comp h).prodMk
        ((TauCeti.ContMDiff.subtypeVal_comp_iff slitCircle _).mp (contMDiff_snd.comp h)))
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (slitPunctured horizontal) _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff puncturedTorus _).mp
      ((selfAxes horizontal).symm.contMDiff.comp
        ((contMDiff_fst.comp contMDiff_subtypeVal).prodMk
          (contMDiff_subtypeVal.comp (contMDiff_snd.comp contMDiff_subtypeVal)))))

private def selfSheet (horizontal : Bool) :
    signedSheet (sheetSign horizontal) ≃ₘ⟮𝓡 2, torusModel⟯ cutTorus :=
  signedSheetDiffeomorph _ (sheetSign_sq horizontal)

/-- The open pants in the specified signed sheet of the actual rounded boundary. -/
def roundedPants (horizontal : Bool) : Opens (signedSheet (sheetSign horizontal)) :=
  (slitCut horizontal).comap ⟨selfSheet horizontal, (selfSheet horizontal).continuous⟩

/-- A point in the signed sheet is in its pants exactly when it misses the self cuff. -/
theorem mem_roundedPants (horizontal : Bool) (x : signedSheet (sheetSign horizontal)) :
    x ∈ roundedPants horizontal ↔ x.val ∉ range (selfCuff horizontal) := by
  rw [mem_range_selfCuff, and_iff_right x.property]
  change (selfAxes horizontal (selfSheet horizontal x).val).2 ≠ 1 ↔ _
  simp only [selfSheet, signedSheetDiffeomorph_apply_val]

/-- The complement of the self cuff in its signed sheet is the punctured cylinder. -/
def roundedPantsCylinder (horizontal : Bool) :
    roundedPants horizontal ≃ₘ⟮𝓡 2, torusModel⟯ puncturedCylinder :=
  ((selfSheet horizontal).subtype (fun _ ↦ Iff.rfl)).trans
    ((cutTorusDiffeomorph.subtype (slit_cut_iff horizontal)).symm.trans
      (slitPuncturedCylinder horizontal))

/-- The complement of the self cuff in its signed sheet has smooth planar coordinates. -/
def roundedPantsDiffeomorph (horizontal : Bool) :
    roundedPants horizontal ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ StandardMarking.planarPants :=
  (roundedPantsCylinder horizontal).trans puncturedCylinderDiffeomorph

/-- The cylinder coordinates are the torus coordinates read after the smooth radial opening. -/
theorem roundedPantsCylinder_coords (horizontal : Bool) (x : roundedPants horizontal) :
    let q := (roundedPantsCylinder horizontal x).val
    (q.1, q.2.val) =
      selfAxes horizontal (cutTorusDiffeomorph.symm (selfSheet horizontal x.val)).val := by
  rfl

/-- The cylinder coordinates on the self collar agree with the torus projection. -/
theorem roundedPantsCylinder_self (horizontal : Bool) (x : roundedPants horizontal)
    (u : Circle) (s : ℝ) (hx : x.val.val = selfCuffCollar horizontal (u, s)) :
    let q := (roundedPantsCylinder horizontal x).val
    (q.1, q.2.val) = (u, Circle.exp ((Real.pi / 3) * (externalHeightDiffeomorph s).val)) := by
  dsimp only
  rw [roundedPantsCylinder_coords, cutTorusDiffeomorph_symm_val_of_gt]
  · simp only [selfSheet, signedSheetDiffeomorph_apply_val, hx, selfCuffCollar_torus,
      Diffeomorph.apply_symm_apply]
  · simp only [selfSheet, signedSheetDiffeomorph_apply_val, hx]
    exact (by norm_num : (1 : ℝ) < 3 / 2).trans (selfCuffCollar_radius_gt horizontal u s)

private theorem roundedPantsNonempty (horizontal : Bool) : Nonempty (roundedPants horizontal) :=
  (roundedPantsDiffeomorph horizontal).toEquiv.nonempty

private theorem selfSheetNonempty (horizontal : Bool) :
    Nonempty (signedSheet (sheetSign horizontal)) :=
  (roundedPantsNonempty horizontal).map Subtype.val

/-- The open pants chart on the rounded boundary, through the actual signed sheet. -/
def roundedPantsChart (horizontal : Bool) :
    PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) RoundedBoundary ℂ ∞ :=
  (((PartialDiffeomorph.subtypeVal _ ∞ _ (selfSheetNonempty horizontal)).symm.trans
    (PartialDiffeomorph.subtypeVal _ ∞ _ (roundedPantsNonempty horizontal)).symm).trans
    (roundedPantsDiffeomorph horizontal).toPartialDiffeomorph).trans
      (PartialDiffeomorph.subtypeVal _ ∞ StandardMarking.planarPants inferInstance)

/-- The ambient pants chart evaluates to the planar coordinate on the signed sheet. -/
theorem roundedPantsChart_apply (horizontal : Bool) (x : roundedPants horizontal) :
    roundedPantsChart horizontal x.val.val = (roundedPantsDiffeomorph horizontal x).val := by
  simp [roundedPantsChart, PartialDiffeomorph.subtypeVal_symm_apply _ _ x.val.property,
    PartialDiffeomorph.subtypeVal_symm_apply _ _ x.property, Diffeomorph.toPartialDiffeomorph]

theorem roundedPantsChart_target (horizontal : Bool) :
    (roundedPantsChart horizontal).target = PantsShear.pants := by
  simp [roundedPantsChart, Diffeomorph.toPartialDiffeomorph]
  rfl

theorem roundedPantsChart_mem_source (horizontal : Bool) (p : RoundedBoundary) :
    p ∈ (roundedPantsChart horizontal).source ↔
    p ∈ signedSheet (sheetSign horizontal) ∧ p ∉ range (selfCuff horizontal) := by
  rw [mem_range_selfCuff]
  simp [roundedPantsChart, Diffeomorph.toPartialDiffeomorph]
  intro hp
  rw [PartialDiffeomorph.subtypeVal_symm_apply _ _ hp]
  simp only [hp, true_implies]
  rw [mem_roundedPants, mem_range_selfCuff, and_iff_right hp]

/-- These are the two pants complementary to the three actual cuffs (X l.649–656). -/
theorem roundedPantsChart_complement :
    (roundedPantsChart true).source ∪ (roundedPantsChart false).source =
      (range (selfCuff true) ∪ range (selfCuff false) ∪ range externalCuff)ᶜ := by
  have disjoint := signedSheets_disjoint
  ext p
  change (_ ∨ _) ↔ ¬ ((_ ∨ _) ∨ _)
  rw [roundedPantsChart_mem_source, roundedPantsChart_mem_source]
  rw [not_or, not_or]
  have h := Set.ext_iff.mp externalCuff_complement p
  change p ∉ range externalCuff ↔ p ∈ signedSheet 1 ∨ p ∈ signedSheet (-1) at h
  rw [h]
  simp only [mem_range_selfCuff, sheetSign, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨fun hp ↦ hp.elim
    (fun hp ↦ ⟨⟨hp.2, fun hn ↦ Set.disjoint_left.mp disjoint hp.1 hn.1⟩, Or.inl hp.1⟩)
    (fun hn ↦ ⟨⟨fun hp ↦ Set.disjoint_left.mp disjoint hp.1 hn.1, hn.2⟩, Or.inr hn.1⟩),
    fun ⟨⟨hp, hn⟩, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨h, hp⟩) (fun h ↦ Or.inr ⟨h, hn⟩)⟩

end

end ExoticS4.KnotBar.ProductBar
