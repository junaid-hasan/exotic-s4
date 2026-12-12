import ExoticS4.Paper.Manifold.SatelliteIntrinsicStandardBoundary
import ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces
import ExoticS4.Paper.Manifold.GenusTwoSmooth

/-!
# Regularity of the affine polar interpolation on the open end pants

The topological half-pants annulus interpolates linearly in the radius.
A ray at which the chord and rim meet has unequal angular derivatives
inside the native open end (X l.652–656, 864–883).
-/

open TauCeti Set Topology Filter TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

open DrilledTube CutPants EndPantsAnnuli StandardMarking CornerRounding

/-- At fixed annular parameter one quarter, the radial dependence on the real part of the
meridian phase for the zero strand (X l.652–656, 864–883). -/
def affineEndRadius (x : ℝ) : ℝ :=
  1 / 4 + (1 / 4) * (1 / max (1 / 2) (2 * x) - 1 / 4)

/-- At `x = 1/4`, the affine interpolation has left derivative `0` and right derivative `-2`,
even at the interior radial parameter `1/4` (X l.652–656, 864–883). -/
theorem affineEndRadius_oneSided :
    HasDerivWithinAt affineEndRadius 0 (Iic (1 / 4)) (1 / 4) ∧
      HasDerivWithinAt affineEndRadius (-2) (Ici (1 / 4)) (1 / 4) := by
  constructor
  · have h : HasDerivWithinAt (fun _ : ℝ ↦ (11 / 16 : ℝ)) 0 (Iic (1 / 4)) (1 / 4) :=
      (hasDerivAt_const (1 / 4 : ℝ) (11 / 16 : ℝ)).hasDerivWithinAt
    apply h.congr_of_mem _ (by norm_num)
    intro x hx
    dsimp [affineEndRadius]
    rw [max_eq_left (by linarith [show x ≤ 1 / 4 from hx])]
    norm_num
  · have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (1 / 4) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (1 / 4 : ℝ)).const_mul 2
    have h := ((hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).div hd (by norm_num)).sub_const
      (1 / 4 : ℝ)
    have h' := (h.const_mul (1 / 4 : ℝ)).const_add (1 / 4 : ℝ)
    have h'' : HasDerivWithinAt
        (fun x : ℝ ↦ 1 / 4 + (1 / 4) * (1 / (2 * x) - 1 / 4)) (-2) (Ici (1 / 4)) (1 / 4) := by
      convert h'.hasDerivWithinAt using 1; norm_num
    apply h''.congr_of_mem _ (by norm_num)
    intro x hx
    dsimp [affineEndRadius]
    rw [max_eq_right (by linarith [show 1 / 4 ≤ x from hx])]

/-- The angular switch of the affine half-pants radius is not differentiable
(X l.652–656, 864–883). -/
theorem affineEndRadius_not_differentiable :
    ¬ DifferentiableAt ℝ affineEndRadius (1 / 4) := by
  intro hd
  have hleft := (uniqueDiffWithinAt_Iic (1 / 4 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt affineEndRadius_oneSided.1
  have hright := (uniqueDiffWithinAt_Ici (1 / 4 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt affineEndRadius_oneSided.2
  linarith

private def quarter : I := ⟨1 / 4, by norm_num⟩

/-- This is the norm of the actual half-annulus point on the zero-strand side, at the same
fixed annular parameter (X l.652–656, 864–883). -/
theorem norm_halfAnnulus_quarter (w : Circle) :
    ‖(halfAnnulus false (w, quarter)).val.val‖ = affineEndRadius (w : ℂ).re := by
  have hpos (x : ℝ) : 0 ≤ affineEndRadius x := by
    have h : (0 : ℝ) ≤ 1 / max (1 / 2) (2 * x) :=
      div_nonneg zero_le_one ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _))
    unfold affineEndRadius
    linarith
  change ‖0 + ((affineEndRadius (w : ℂ).re : ℝ) : ℂ) * (w : ℂ)‖ = _
  rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _), Circle.norm_coe, mul_one]

private theorem affineEndRadius_le (x : ℝ) : affineEndRadius x ≤ 11 / 16 := by
  have h : (0 : ℝ) < max (1 / 2) (2 * x) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (le_max_left _ _)
  have he : 1 / max (1 / 2) (2 * x) ≤ 2 :=
    (div_le_iff₀ h).mpr (by linarith [le_max_left (1 / 2 : ℝ) (2 * x)])
  unfold affineEndRadius
  linarith

/-- The switch occurs within the native open end face and within the fixed region of the
rounding, for every phase of this test curve (X l.652–656, 864–883). -/
theorem halfAnnulus_quarter_mem_endFace (w : Circle) :
    (halfAnnulus false (w, quarter)).val.val ∈ endFace ∧
      ‖(halfAnnulus false (w, quarter)).val.val‖ ≤ 15 / 8 := by
  let z := (halfAnnulus false (w, quarter)).val
  have hz : ‖z.val‖ ≤ 11 / 16 := (norm_halfAnnulus_quarter w).trans_le (affineEndRadius_le _)
  have hinner : 1 / 4 < ‖z.val‖ := by
    apply lt_of_le_of_ne z.property.1
    intro he
    have h := (halfAnnulus_on_inner false w quarter).mp
      (by simpa [z, EndPantsAnnuli.center] using he.symm)
    have hx := congrArg Subtype.val h
    norm_num [quarter] at hx
  have h₁ : 1 / 4 < ‖z.val - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z.val
    rw [norm_one, norm_sub_rev] at h
    linarith
  exact ⟨⟨hinner, h₁, by linarith⟩, by linarith⟩

private def directions : Opens ℝ := ⟨Ioo 0 (1 / 2), isOpen_Ioo⟩

private def phaseValue (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩

private def phase (x : directions) : Circle := by
  refine ⟨phaseValue x.val, mem_sphere_zero_iff_norm.mpr ?_⟩
  have hx : 0 ≤ 1 - x.val ^ 2 := by
    have hu := mul_nonneg (sub_nonneg.mpr (show x.val ≤ 1 by linarith [x.property.2]))
      (by linarith [x.property.1] : 0 ≤ 1 + x.val)
    linarith
  have hs : ‖phaseValue x.val‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
    change x.val ^ 2 + (Real.sqrt (1 - x.val ^ 2)) ^ 2 = 1
    rw [Real.sq_sqrt hx]
    ring
  nlinarith [norm_nonneg (phaseValue x.val)]

private def sampleLevel : Height := ⟨-5 / 4, by norm_num⟩

private def stripSample (w : Circle) : stripSide false :=
  ⟨(w, sampleLevel), by
    rintro ⟨_, h⟩
    norm_num [sampleLevel] at h⟩

private theorem sampleLevel_coordinates :
    (openRimParam sampleLevel).val = (quarter, 0) := by
  have h := openRimParam_lowerEnd sampleLevel (by norm_num [sampleLevel])
    (by norm_num [sampleLevel])
  exact Prod.ext (Subtype.ext (by rw [h.1]; norm_num [sampleLevel, quarter])) h.2

private def nativeSample (w : Circle) : endFace :=
  ⟨(halfAnnulus false (w, quarter)).val.val, (halfAnnulus_quarter_mem_endFace w).1⟩

private def planarSample (p : ℕ) (hp : Odd p) (n : ℤ) (w : Circle) : planarPants :=
  planarEquiv p hp n false (stripHomeomorph p hp n false (stripSample w))

private theorem planarSample_eq (p : ℕ) (hp : Odd p) (n : ℤ) (w : Circle) :
    (planarSample p hp n w).val = (1 - (3 / 13 : ℂ) * (w : ℂ))⁻¹ := by
  have h := planarEquiv_reciprocal p hp n false (stripSample w)
  have he : (endRadius sampleLevel : ℂ) = (3 / 13 : ℂ) := by
    norm_num [endRadius, sampleLevel]
  change ((planarSample p hp n w).val)⁻¹ =
    1 - sectorCollapse ((endRadius sampleLevel : ℂ) * (w : ℂ)) at h
  rw [he, sectorCollapse_fixed_ends _ (Or.inl ?_)] at h
  · rw [← h, inv_inv]
  · rw [norm_mul, Circle.norm_coe, mul_one]
    norm_num [← Complex.ofReal_div]

private abbrev SmoothPlaneEquiv := ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ

private def standardSample (p : ℕ) (hp : Odd p) (n : ℤ)
    (e : SmoothPlaneEquiv) (h₀ : e 0 = 0) (h₁ : e 1 = 1) (w : Circle) : planarPants :=
  ⟨e (planarSample p hp n w).val,
    fun h ↦ (planarSample p hp n w).property.1 (e.injective (h.trans h₀.symm)),
    fun h ↦ (planarSample p hp n w).property.2 (e.injective (h.trans h₁.symm))⟩

private theorem physical_stripSample (p : ℕ) (hp : Odd p) (n : ℤ) (w : Circle) :
    let q := (stripHomeomorph p hp n false (stripSample w)).val
    q.val = physicalBar p hp (endFaceMap p hp false (nativeSample w)).val := by
  dsimp only
  let z := (halfAnnulus false (w, quarter)).val
  let P := SeparatingSlit.placementHomeomorph p hp n
  let q' : retainedFaces := ⟨(z, 0), Or.inl rfl⟩
  let q : pantsProductBoundary := ⟨q'.val, Or.inl q'.property⟩
  have he : P.symm (stripHomeomorph p hp n false (stripSample w)).val = q := by
    apply Subtype.ext
    have h := strip_coordinates p hp n false (stripSample w)
    change _ = ((halfAnnulus false (w, (openRimParam sampleLevel).val.1)).val,
      (openRimParam sampleLevel).val.2) at h
    rw [sampleLevel_coordinates] at h
    exact h
  rw [show (stripHomeomorph p hp n false (stripSample w)).val = P q from
    P.symm_apply_eq.mp he]
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n q)) = _
  rw [show q = ⟨q'.val, Or.inl q'.property⟩ from rfl, boundaryTwist_retained,
    boundarySurface_retained]
  rfl

set_option maxRecDepth 1024 in
private theorem normalizedChart_sample (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : SmoothPlaneEquiv) (h₀ : e 0 = 0) (h₁ : e 1 = 1) (w : Circle) :
    (normalizedChart p hp n s false e).symm (standardSample p hp n e h₀ h₁ w).val =
      (stripHomeomorph p hp n false (stripSample w)).val := by
  let P := SeparatingSlit.placementHomeomorph p hp n
  let y := stripHomeomorph p hp n false (stripSample w)
  let q := P.symm y.val
  have hq : ‖q.val.1.val‖ ≤ 15 / 8 := by
    have h := strip_coordinates p hp n false (stripSample w)
    change q.val = ((halfAnnulus false (w, (openRimParam sampleLevel).val.1)).val,
      (openRimParam sampleLevel).val.2) at h
    rw [sampleLevel_coordinates] at h
    exact (congrArg (fun z : Pants × I ↦ ‖z.1.val‖) h).trans_le
      (halfAnnulus_quarter_mem_endFace w).2
  have hfix : physicalAmbient p hp n s y.val = y.val := by
    have h := physicalAmbient_fixed_inner p hp n s q hq
    change physicalAmbient p hp n s (P (P.symm y.val)) = P (P.symm y.val) at h
    rw [P.apply_symm_apply] at h
    exact h
  change physicalAmbient p hp n s ((planarChart p hp n false).symm
    (e.symm (e (planarSample p hp n w).val))) = _
  rw [e.symm_apply_apply, planarChart_symm_apply]
  change physicalAmbient p hp n s
    (((planarEquiv p hp n false).symm (planarEquiv p hp n false y)).val) = _
  rw [Homeomorph.symm_apply_apply]
  exact hfix

private def switch : directions := ⟨1 / 4, by constructor <;> norm_num⟩

private theorem contDiffAt_phaseValue :
    ContDiffAt ℝ ∞ phaseValue (1 / 4) := by
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (1 / 4) :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by norm_num)
  rw [show phaseValue = fun (x : ℝ) ↦ (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I from
    funext fun x ↦ Complex.mk_eq_add_mul_I x _]
  exact Complex.ofRealCLM.contDiff.contDiffAt.add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hs).mul contDiffAt_const)

private theorem standardSample_smoothAt (p : ℕ) (hp : Odd p) (n : ℤ)
    (e : SmoothPlaneEquiv) (h₀ : e 0 = 0) (h₁ : e 1 = 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (fun x : directions ↦ pantsInclusion 0 (standardSample p hp n e h₀ h₁ (phase x)))
      switch := by
  let f (x : ℝ) : ℂ := 1 - (3 / 13 : ℂ) * phaseValue x
  have hf : ContDiffAt ℝ ∞ f (1 / 4) :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_phaseValue)
  have hn : f (1 / 4) ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    norm_num [f, phaseValue, Complex.mul_re] at H
  have hz : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (fun x : directions ↦ (standardSample p hp n e h₀ h₁ (phase x)).val) switch := by
    have H : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝ ↦ e (f x)⁻¹) (1 / 4) :=
      e.contMDiff.contMDiffAt.comp _ (hf.inv hn).contMDiffAt
    refine (H.comp switch contMDiff_subtypeVal.contMDiffAt).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun x ↦ congrArg e (planarSample_eq p hp n (phase x))
  let C := markedPantsChart (0 : Fin 2)
  have htarget : (standardSample p hp n e h₀ h₁ (phase switch)).val ∈ C.target := by
    rw [markedPantsChart_target]
    exact (standardSample p hp n e h₀ h₁ (phase switch)).property
  have hchart := (markedPantsChart_symm_smooth 0).contMDiffAt (C.open_target.mem_nhds htarget)
  exact (hchart.comp switch hz).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (markedPantsChart_symm_apply 0 _).symm)

/-- The native compact bar atlas used in the induced boundary chart (X l.861–867). -/
local instance (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

local instance (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given odd `p`, winding `n`, rounding time `s`, a smooth planar diffeomorphism `e` fixing
`0` and `1`, and a homeomorphism `H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp)` agreeing
with `normalizedChart p hp n s false e` on the zero-strand planar pants, there is a point of
those planar pants mapped into the native open lower end at which `H` is not smooth
(X l.652–656, 864–883). -/
theorem exists_intrinsicEndPants_not_smooth (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (e : SmoothPlaneEquiv) (h₀ : e 0 = 0) (h₁ : e 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ z : planarPants, physicalBar p hp (H (pantsInclusion 0 z)).val =
      ((normalizedChart p hp n s false e).symm z.val).val) :
    ∃ z : planarPants,
      H (pantsInclusion 0 z) ∈ range (endFaceMap p hp false) ∧
        ¬ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ H (pantsInclusion 0 z) := by
  let z (x : directions) := standardSample p hp n e h₀ h₁ (phase x)
  have hpoint (x : directions) :
      H (pantsInclusion 0 (z x)) = endFaceMap p hp false (nativeSample (phase x)) := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hH, normalizedChart_sample]
    exact physical_stripSample p hp n (phase x)
  refine ⟨z switch, ⟨nativeSample (phase switch), (hpoint switch).symm⟩, ?_⟩
  intro hh
  let D := endFaceDiffeomorph p hp false
  let g (x : directions) := D (nativeSample (phase x))
  have hg : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ (fun x : directions ↦ (g x).val) switch := by
    refine (hh.comp switch (standardSample_smoothAt p hp n e h₀ h₁)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun x ↦ (hpoint x).symm
  have hg' := (ContMDiffAt.subtypeVal_comp_iff (endFaceMap_local p hp false).image g switch).mp hg
  have hs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (fun x : directions ↦ (nativeSample (phase x)).val) switch := by
    have hd := D.symm.contMDiff.contMDiffAt.comp switch hg'
    have Hs := contMDiff_subtypeVal.contMDiffAt.comp switch hd
    exact Hs.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      congrArg Subtype.val (D.symm_apply_apply (nativeSample (phase x))).symm)
  have hn : (nativeSample (phase switch)).val ≠ 0 := by
    have hx := (nativeSample (phase switch)).property.1
    exact norm_ne_zero_iff.mp (by linarith : ‖(nativeSample (phase switch)).val‖ ≠ 0)
  have hrSmooth : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : directions ↦ affineEndRadius x.val) switch := by
    have hnorm := (contDiffAt_norm ℝ hn).contMDiffAt.comp switch hs
    refine hnorm.congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun x ↦ (norm_halfAnnulus_quarter (phase x)).symm
  have hR : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ affineEndRadius (1 / 4) :=
    ((isLocalDiffeomorph_subtype_val switch).contMDiffAt_comp_iff le_rfl).mp hrSmooth
  exact affineEndRadius_not_differentiable
    ((contMDiffAt_iff_contDiffAt.mp hR).differentiableAt (by simp))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
