module

public import ExoticS4.Paper.Manifold.BarEuler
public import ExoticS4.Paper.Manifold.BundleEuler
public import ExoticS4.Paper.Manifold.CableEndExchange

/-!
# Rational Euler characteristic of the cable bar

In the actual unit-radius section, first restore the ordinary orbit with value `2`.
The restored section retracts radially onto the exceptional core. A disc about `2`
has a product neighborhood since it avoids the branch value `0`. Its punctured and
unpunctured preimages have a circle factor. Removing the ordinary orbit therefore
leaves Euler characteristic zero (X l.619–623, 902–904).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped ContinuousMap unitInterval

namespace ExoticS4.KnotBar.CableBar

private abbrev Full := {p : ℂ × Circle // sectionOrbit p ∈ Metric.ball (1 : ℂ) (3 / 2)}

private def fullOrbit (p : Full) : ℂ := sectionOrbit p.val

private theorem continuous_fullOrbit : Continuous fullOrbit :=
  continuous_sectionOrbit.comp continuous_subtypeVal

private def radial (t : I) (p : Full) : Full :=
  ⟨((t : ℝ) • p.val.1, p.val.2), by
    have hc : StarConvex ℝ (0 : ℂ) (Metric.ball 1 (3 / 2)) :=
      (convex_ball 1 (3 / 2)).starConvex (by norm_num [Metric.mem_ball, Complex.dist_eq])
    have h : (t : ℝ) ^ 2 • fullOrbit p ∈ Metric.ball (1 : ℂ) (3 / 2) :=
      hc.smul_mem p.property (sq_nonneg _) (by nlinarith [t.property.1, t.property.2])
    simpa only [fullOrbit, sectionOrbit, Complex.real_smul, mul_pow, Complex.ofReal_pow,
      mul_assoc] using h⟩

private theorem axis_mem (u : Circle) :
    sectionOrbit (0, u) ∈ Metric.ball (1 : ℂ) (3 / 2) := by
  norm_num [sectionOrbit, Metric.mem_ball, Complex.dist_eq]

private def restoredCore : Full ≃ₕ Circle where
  toFun := ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtypeVal⟩
  invFun := ⟨fun u ↦ ⟨(0, u), axis_mem u⟩,
    (continuous_const.prodMk continuous_id).subtype_mk axis_mem⟩
  left_inv := ⟨{
    toFun := fun p ↦ radial p.1 p.2
    continuous_toFun := by
      have ht : Continuous (fun p : I × Full ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hz : Continuous (fun p : I × Full ↦ p.2.val.1) :=
        continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
      exact ((ht.smul hz).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := by
      intro p
      apply Subtype.ext
      change ((0 : ℝ) • p.val.1, p.val.2) = (0, p.val.2)
      rw [zero_smul]
    map_one_left := by intro p; apply Subtype.ext; simp [radial] }⟩
  right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id Circle)

private abbrev Disc := Metric.ball (2 : ℂ) (1 / 4)
private abbrev Keep : Set Full := {p | fullOrbit p ≠ 2}
private abbrev Tube : Set Full := fullOrbit ⁻¹' Disc

private theorem disc_ne_zero (c : Disc) : (c : ℂ) ≠ 0 := by
  intro h
  have hp := c.property
  rw [h] at hp
  norm_num [Metric.mem_ball, Complex.dist_eq] at hp

private theorem disc_subset : Disc ⊆ Metric.ball (1 : ℂ) (3 / 2) := by
  intro z hz
  have h := dist_triangle z (2 : ℂ) 1
  have h₂ : dist (2 : ℂ) 1 = 1 := by norm_num [Complex.dist_eq]
  rw [h₂] at h
  calc
    dist z 1 ≤ dist z 2 + 1 := h
    _ < (1 / 4 : ℝ) + 1 := by
      linarith only [show dist z 2 < (1 / 4 : ℝ) from Metric.mem_ball.mp hz]
    _ < (3 / 2 : ℝ) := by norm_num

private theorem tube_first_ne (p : Tube) : p.val.val.1 ≠ 0 := by
  intro h
  apply disc_ne_zero ⟨fullOrbit p.val, p.property⟩
  simp [fullOrbit, sectionOrbit, h]

private def tubeFirst (p : Circle × Disc) : ℂ :=
  ((Real.sqrt ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * (p.1 : ℂ)

private theorem tubeFirst_ne (p : Circle × Disc) : tubeFirst p ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (disc_ne_zero p.2))).ne') p.1.coe_ne_zero

private theorem tubeFirst_norm_sq (p : Circle × Disc) : ‖tubeFirst p‖ ^ 2 = ‖(p.2 : ℂ)‖ := by
  rw [tubeFirst, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

private def tubeCircle (p : Circle × Disc) : Circle :=
  ⟨(p.2 : ℂ) / tubeFirst p ^ 2, by
    change (p.2 : ℂ) / tubeFirst p ^ 2 ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_div, norm_pow, tubeFirst_norm_sq,
      div_self (norm_ne_zero_iff.mpr (disc_ne_zero p.2))]⟩

private theorem tubeOrbit (p : Circle × Disc) :
    sectionOrbit (tubeFirst p, tubeCircle p) = p.2 := by
  change tubeFirst p ^ 2 * ((p.2 : ℂ) / tubeFirst p ^ 2) = p.2
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 (tubeFirst_ne p))]

private theorem tubePhase_mul (p : Tube) :
    tubeFirst (PantsShear.circlePhase p.val.val.1 (tube_first_ne p),
      ⟨fullOrbit p.val, p.property⟩) = p.val.val.1 := by
  change ((Real.sqrt ‖sectionOrbit p.val.val‖ : ℝ) : ℂ) *
    (p.val.val.1 / (‖p.val.val.1‖ : ℂ)) = p.val.val.1
  rw [sectionOrbit, norm_mul, norm_pow, Circle.norm_coe, mul_one,
    Real.sqrt_sq (norm_nonneg _)]
  rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (tube_first_ne p)))]

private def tubeProduct : Circle × Disc ≃ₜ Tube where
  toFun p := ⟨⟨(tubeFirst p, tubeCircle p), by rw [tubeOrbit]; exact disc_subset p.2.property⟩,
    by change sectionOrbit (tubeFirst p, tubeCircle p) ∈ Disc
       rw [tubeOrbit]
       exact p.2.property⟩
  invFun p := (PantsShear.circlePhase p.val.val.1 (tube_first_ne p),
    ⟨fullOrbit p.val, p.property⟩)
  left_inv p := by
    refine Prod.ext (Circle.ext ?_) (Subtype.ext (tubeOrbit p))
    have hs : ‖tubeFirst p‖ = Real.sqrt ‖(p.2 : ℂ)‖ := by
      rw [tubeFirst, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change tubeFirst p / (‖tubeFirst p‖ : ℂ) = (p.1 : ℂ)
    rw [hs, tubeFirst, mul_comm, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (norm_pos_iff.mpr (disc_ne_zero p.2))).ne')]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (tubePhase_mul p) (Circle.ext ?_)
    change fullOrbit p.val / tubeFirst (PantsShear.circlePhase p.val.val.1
      (tube_first_ne p), ⟨fullOrbit p.val, p.property⟩) ^ 2 = (p.val.val.2 : ℂ)
    rw [tubePhase_mul]
    change p.val.val.1 ^ 2 * (p.val.val.2 : ℂ) / p.val.val.1 ^ 2 = _
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (tube_first_ne p))
  continuous_toFun := by
    have hz : Continuous tubeFirst := by unfold tubeFirst; fun_prop
    have hc : Continuous (fun p : Circle × Disc ↦ (p.2 : ℂ)) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((hz.prodMk ((hc.div (hz.pow 2)
      (fun p ↦ pow_ne_zero 2 (tubeFirst_ne p))).subtype_mk _)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun p : Tube ↦ p.val.val.1) :=
      continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact ((PantsShear.contDiffOn_phase.continuousOn.comp_continuous h
      tube_first_ne).subtype_mk _).prodMk
      ((continuous_fullOrbit.comp continuous_subtypeVal).subtype_mk _)

private theorem keep_mem_section (p : Keep) : p.val.val ∈ Section :=
  ⟨by simpa only [Metric.mem_ball, Complex.dist_eq] using p.val.property, p.property⟩

private theorem section_mem_full (p : Section) :
    sectionOrbit p.val ∈ Metric.ball (1 : ℂ) (3 / 2) := by
  simpa only [Metric.mem_ball, Complex.dist_eq] using p.property.1

private def keepHomeomorph : Keep ≃ₜ Section where
  toFun p := ⟨p.val.val, keep_mem_section p⟩
  invFun p := ⟨⟨p.val, section_mem_full p⟩, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk keep_mem_section
  continuous_invFun := (continuous_subtypeVal.subtype_mk section_mem_full).subtype_mk
    fun p ↦ p.property.2

private abbrev DiscPunctured := Disc \ {(2 : ℂ)}

private def puncturedTubeProduct : Circle × DiscPunctured ≃ₜ ↥(Keep ∩ Tube) := by
  let h : {c : Disc // (c : ℂ) ≠ 2} ≃ₜ DiscPunctured :=
    { toFun c := ⟨c.val.val, c.val.property, c.property⟩
      invFun c := ⟨⟨c.val, c.property.1⟩, c.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk
        fun c ↦ ⟨c.val.property, c.property⟩
      continuous_invFun := (continuous_subtypeVal.subtype_mk fun c ↦ c.property.1).subtype_mk
        fun c ↦ c.property.2 }
  let E : {p : Circle × Disc // (p.2 : ℂ) ≠ 2} ≃ₜ Circle × DiscPunctured :=
    (Homeomorph.setCongr (show {p : Circle × Disc | (p.2 : ℂ) ≠ 2} =
      (univ : Set Circle) ×ˢ {c : Disc | (c : ℂ) ≠ 2} by ext p; simp)).trans
      ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ Circle).prodCongr h))
  let F : {p : Tube // fullOrbit p.val ≠ 2} ≃ₜ ↥(Keep ∩ Tube) :=
    { toFun p := ⟨p.val.val, p.property, p.val.property⟩
      invFun p := ⟨⟨p.val, p.property.2⟩, p.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk
        fun p ↦ ⟨p.property, p.val.property⟩
      continuous_invFun := (continuous_subtypeVal.subtype_mk fun p ↦ p.property.2).subtype_mk
        fun p ↦ p.property.1 }
  exact E.symm.trans ((tubeProduct.subtype (fun p ↦ by
    change (p.2 : ℂ) ≠ 2 ↔ sectionOrbit (tubeFirst p, tubeCircle p) ≠ 2
    rw [tubeOrbit])).trans F)

private theorem euler_circle : HasEulerCharacteristic ℚ Circle 0 :=
  HasEulerCharacteristic.homeomorph (Homeomorph.prodUnique Circle Unit)
    (euler_circleProd HasEulerCharacteristic.contractible)

private def puncturedDiscTranslate :
    DiscPunctured ≃ₜ {z : ℂ // 0 < ‖z‖ ∧ ‖z‖ < 1 / 4} :=
  (Homeomorph.addRight (-2 : ℂ)).subtype fun z ↦ by
    change (dist z 2 < 1 / 4 ∧ z ≠ 2) ↔ (0 < ‖z + -2‖ ∧ ‖z + -2‖ < 1 / 4)
    rw [Complex.dist_eq, ← sub_eq_add_neg, norm_pos_iff, sub_ne_zero, and_comm]

/-- The actual weighted section of cable bar 67 has rational singular Euler
characteristic zero (X l.619–623, 902–904). -/
theorem euler_section : HasEulerCharacteristic ℚ Section 0 := by
  have hU : IsOpen Keep := isOpen_ne_fun continuous_fullOrbit continuous_const
  have hV : IsOpen Tube := Metric.isOpen_ball.preimage continuous_fullOrbit
  have hc : univ ⊆ interior Keep ∪ interior Tube := by
    rw [hU.interior_eq, hV.interior_eq]
    intro p _
    by_cases h : fullOrbit p = 2
    · exact Or.inr (by simpa only [Tube, mem_preimage, h] using
        Metric.mem_ball_self (x := (2 : ℂ)) (by norm_num : (0 : ℝ) < 1 / 4))
    · exact Or.inl h
  have hFull := HasEulerCharacteristic.homotopyEquiv restoredCore.symm euler_circle
  let : ContractibleSpace Disc := (convex_ball 2 (1 / 4)).contractibleSpace
    ⟨2, Metric.mem_ball_self (by norm_num)⟩
  have hTube := HasEulerCharacteristic.homeomorph tubeProduct
    (euler_circleProd HasEulerCharacteristic.contractible)
  have hInter := HasEulerCharacteristic.homeomorph
    (((Homeomorph.refl Circle).prodCongr puncturedDiscTranslate.symm).trans
      puncturedTubeProduct)
    (euler_prodAnnulus euler_circle (by norm_num) (by norm_num))
  exact HasEulerCharacteristic.homeomorph keepHomeomorph
    (by simpa using HasEulerCharacteristic.left_of_cover hc hTube hInter hFull)

private def cableOverlapHomeomorph (L : EndCollars) :
    ((Section × Band) ⊕ (Section × Band)) ≃ₜ
      ↥(OpenGlue.leftImage (attachment L) ∩ OpenGlue.rightImage (attachment L)) :=
  (endPairHomeomorph L).trans
    (((OpenGlue.isOpenEmbedding_inl (e := attachment L)).isEmbedding.homeomorphImage
      (attachment L).source).trans
      (Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm))

/-- The actual interval product of the filled section has rational Euler
characteristic zero (X l.619–623, 902–904). -/
theorem euler_cylinder : HasEulerCharacteristic ℚ Cylinder 0 := by
  let : ContractibleSpace Height :=
    (convex_Ioo (-2) 2).contractibleSpace (nonempty_Ioo.mpr (by norm_num))
  exact HasEulerCharacteristic.homeomorph (Homeomorph.prodComm Height Section)
    (euler_contractibleFactor euler_section)

/-- Both connected components contribute zero to the overlap of the cable bar
and the core (X l.619–623, 902–904). -/
theorem euler_endParameters :
    HasEulerCharacteristic ℚ ((Section × Band) ⊕ (Section × Band)) 0 := by
  let : ContractibleSpace Band :=
    (convex_Ioo (1 / 2) 2).contractibleSpace (nonempty_Ioo.mpr (by norm_num))
  have h := HasEulerCharacteristic.homeomorph (Homeomorph.prodComm Band Section)
    (euler_contractibleFactor euler_section)
  simpa using euler_sum h h

/-- The cable attachment with any supplied disjoint open end collars has
rational singular Euler characteristic two (X l.619–623, 902–904). -/
theorem euler_space (L : EndCollars) : HasEulerCharacteristic ℚ (Space L) 2 := by
  simpa using euler_openGlue (attachment L) (cableOverlapHomeomorph L)
    euler_oSpace euler_cylinder euler_endParameters

/-- The actual topological attachment with the matched B and C cable ends has
rational singular Euler characteristic two (X l.619–623, 902–904). -/
theorem euler_matchedSpace : HasEulerCharacteristic ℚ MatchedSpace 2 :=
  euler_space matchedEndCollars

end ExoticS4.KnotBar.CableBar
