module

/-
Singular first homology of the marked core for Table 1.
-/
public import ExoticS4.Paper.Manifold.BundleGeneration
public import ExoticS4.Paper.Manifold.FixedHoleTransport
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import ExoticS4.Paper.Manifold.SeamData
public import ExoticS4.Paper.Manifold.SeamSevenSections
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

/-!
# Marked homology classes in the filled core

Integral degree-one Hurewicz sends the marked actual paths to classes in the
singular homology of `OSpace`. The braid and corner relations then identify the
exchanged hole classes and eliminate the C-base class. The three remaining
classes generate by the marked generation theorem (X l.564–595, 732–745).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open TauCeti TauCeti.HurewiczOne
open scoped BigOperators unitInterval

namespace ExoticS4.KnotBar

/-- The geometric group in the heading of Table 1 (X l.580–581). -/
abbrev OSpaceH1 := ((singularChains ℤ).obj (TopCat.of OSpace)).homology 1

private def ospaceHurewiczEquiv :
    Additive (Group.Abelianization (FundamentalGroup OSpace oBase)) ≃+ OSpaceH1 :=
  hurewiczHomologyAddEquiv (X := TopCat.of OSpace) oBase (RingEquiv.refl ℤ)

private def ospaceFundamentalHurewicz : FundamentalGroup OSpace oBase →* Multiplicative OSpaceH1 :=
  ospaceHurewiczEquiv.toAddMonoidHom.toMultiplicativeRight.comp Group.Abelianization.of

/-- The degree-one Hurewicz map reads paths in their actual direction, with
the codomain written multiplicatively for the path-order group (X l.564–595). -/
def ospaceHurewicz : PathGroup OSpace oBase →* Multiplicative OSpaceH1 where
  toFun γ := ospaceFundamentalHurewicz γ.unop
  map_one' := ospaceFundamentalHurewicz.map_one
  map_mul' a b := (ospaceFundamentalHurewicz.map_mul b.unop a.unop).trans (mul_comm _ _)

theorem ospaceHurewicz_surjective : Function.Surjective ospaceHurewicz := by
  intro h
  obtain ⟨a, ha⟩ := ospaceHurewiczEquiv.surjective h.toAdd
  obtain ⟨g, hg⟩ := Group.Abelianization.surjective_of _ a.toMul
  refine ⟨MulOpposite.op g, ?_⟩
  change Multiplicative.ofAdd
    (ospaceHurewiczEquiv (Additive.ofMul (Group.Abelianization.of g))) = h
  rw [hg]
  exact congrArg Multiplicative.ofAdd ha

/-- The integral singular homology class of a based loop in the filled core. -/
def oLoopClass (γ : Path oBase oBase) : OSpaceH1 :=
  (ospaceHurewicz (pathClass γ)).toAdd

theorem oLoopClass_eq_singular (γ : Path oBase oBase) :
    oLoopClass γ = H₁AddEquivHomology ℤ (TopCat.of OSpace)
      (TauCeti.HurewiczOne.loopClass ℤ γ) :=
  hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of OSpace) (RingEquiv.refl ℤ) γ

@[simp]
theorem oLoopClass_trans (γ δ : Path oBase oBase) :
    oLoopClass (γ.trans δ) = oLoopClass γ + oLoopClass δ := by
  simp [oLoopClass]

@[simp]
theorem oLoopClass_symm (γ : Path oBase oBase) : oLoopClass γ.symm = -oLoopClass γ := by
  simp [oLoopClass]

/-- The exchanged meridians have the same geometric homology class
(X l.571–574). -/
theorem oLoopClass_q : oLoopClass oLoopQ = oLoopClass oLoopP := by
  have h := congrArg Multiplicative.toAdd
    (bundleRel_map ospaceHurewicz ospace_bundleRel).braid_q
  change -oLoopClass oLoopB + oLoopClass oLoopQ + oLoopClass oLoopB = oLoopClass oLoopP at h
  abel_nf at h
  exact h

/-- Row 5 of Table 1, in the actual integral singular homology (X l.571–589). -/
theorem oLoopClass_x5 : oLoopClass oLoopX5 = (-3 : ℤ) • oLoopClass oLoopP - oLoopClass oLoopY := by
  have h := congrArg Multiplicative.toAdd
    (bundleRel_map ospaceHurewicz ospace_bundleRel).corner
  change oLoopClass oLoopX5 + (oLoopClass oLoopQ + oLoopClass oLoopY) =
    - ((2 : ℕ) • oLoopClass oLoopQ) at h
  rw [oLoopClass_q] at h
  have he := congrArg (fun v : OSpaceH1 => v - oLoopClass oLoopP - oLoopClass oLoopY) h
  abel_nf at he ⊢
  exact he

/-- Row 7 of Table 1, with the corner filling's marked C-axis orientation
(X l.571–591). -/
theorem oLoopClass_x7 : oLoopClass oLoopX7 = (-2 : ℤ) • oLoopClass oLoopP := by
  have h := congrArg (fun g => (ospaceHurewicz g).toAdd) ospace_corner
  rw [map_inv, map_pow] at h
  change oLoopClass oLoopX7 = - ((2 : ℕ) • oLoopClass oLoopQ) at h
  rw [oLoopClass_q] at h
  calc
    oLoopClass oLoopX7 = - ((2 : ℕ) • oLoopClass oLoopP) := h
    _ = (-2 : ℤ) • oLoopClass oLoopP := by abel

/-- The positive outer meridian, with the established common basing. -/
def oLoopZ : Path oBase oBase := bundleEnclosingCircle.symm.map bundleInclusion.continuous

/-- Row 2 of Table 1, with the positive reciprocal coordinate at the outer
hole (X l.571–586). -/
theorem oLoopClass_z : oLoopClass oLoopZ = (-2 : ℤ) • oLoopClass oLoopP - oLoopClass oLoopY := by
  let φ := PathGroup.map bundleInclusion bundleBase
  have h := congrArg φ pathClass_outerMeridian
  rw [map_inv, map_mul, map_mul] at h
  simp only [φ, PathGroup.map_pathClass] at h
  have hh := congrArg (fun g => (ospaceHurewicz g).toAdd) h
  rw [map_inv, map_mul, map_mul] at hh
  change oLoopClass oLoopZ = -(oLoopClass oLoopP + oLoopClass oLoopQ + oLoopClass oLoopY) at hh
  rw [oLoopClass_q] at hh
  abel_nf at hh ⊢
  exact hh

/-- The outer stationary representative of the candidate regular A-end
circle, with the bundle's common basing (X l.525–535). -/
def oLoopAEndCandidate : Path oBase oBase :=
  (basedLoop fixedHoleZTail fixedHoleZTrack).map bundleInclusion.continuous

/-- The homology class of the stationary A-end candidate agrees with the
entry of row 3 of Table 1. The comparison to the ambient A-end regular
orbit is a separate geometric marking (X l.575–587). -/
theorem oLoopClass_aEndCandidate :
    oLoopClass oLoopAEndCandidate =
      (4 : ℤ) • oLoopClass oLoopP + oLoopClass oLoopY - (2 : ℤ) • oLoopClass oLoopB := by
  let φ := PathGroup.map bundleInclusion bundleBase
  have h := congrArg φ fixedHoleZTrack_class
  rw [map_mul, map_pow, map_inv, map_mul] at h
  simp only [φ, PathGroup.map_pathClass] at h
  have h' := congrArg ospaceHurewicz h
  simp only [map_mul, map_pow, map_inv] at h'
  have hh := congrArg Multiplicative.toAdd h'
  change oLoopClass oLoopAEndCandidate = oLoopClass oLoopZ +
    (2 : ℕ) • -(oLoopClass oLoopB + oLoopClass oLoopX5) at hh
  rw [oLoopClass_z, oLoopClass_x5] at hh
  abel_nf at hh ⊢
  exact hh

/-- The common-based product reading of the `1|3` midpoint section
(X l.525–535, 592). -/
def oLoopX8Candidate : Path oBase oBase :=
  oLoopY.trans (oLoopB.trans oLoopX7).symm

/-- The common-based product reading of the `2|3` midpoint section
(X l.525–535, 593). -/
def oLoopX9Candidate : Path oBase oBase :=
  oLoopZ.trans (oLoopB.trans oLoopX5).symm

theorem oLoopClass_x8Candidate :
    oLoopClass oLoopX8Candidate =
      (2 : ℤ) • oLoopClass oLoopP + oLoopClass oLoopY - oLoopClass oLoopB := by
  simp only [oLoopX8Candidate, oLoopClass_trans, oLoopClass_symm, oLoopClass_x7]
  abel

theorem oLoopClass_x9Candidate :
    oLoopClass oLoopX9Candidate = oLoopClass oLoopP - oLoopClass oLoopB := by
  simp only [oLoopX9Candidate, oLoopClass_trans, oLoopClass_symm, oLoopClass_z, oLoopClass_x5]
  abel


theorem cornerSectionElevenDisc_mem (t : I) :
    (Circle.expLoop t : ℂ) * (cornerDiscPoint : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
  simpa only [Metric.mem_ball, dist_zero_right, norm_mul, Circle.norm_coe, one_mul] using
    cornerDiscPoint.property

/-- The positive disk-coordinate turn of section 11 at the corner mark. -/
def cornerSectionElevenDisc : Path cornerDiscPoint cornerDiscPoint where
  toFun t := ⟨(Circle.expLoop t : ℂ) * (cornerDiscPoint : ℂ), cornerSectionElevenDisc_mem t⟩
  continuous_toFun := ((continuous_subtypeVal.comp Circle.expLoop.continuous).mul
    (continuous_const (y := (cornerDiscPoint : ℂ)))).subtype_mk cornerSectionElevenDisc_mem
  source' := Subtype.ext (by
    change (Circle.expLoop 0 : ℂ) * (cornerDiscPoint : ℂ) = (cornerDiscPoint : ℂ)
    rw [Path.source, Circle.coe_one, one_mul])
  target' := Subtype.ext (by
    change (Circle.expLoop 1 : ℂ) * (cornerDiscPoint : ℂ) = (cornerDiscPoint : ℂ)
    rw [Path.target, Circle.coe_one, one_mul])

/-- The point of the actual filling chart at which section 11 is marked. -/
def cornerSectionElevenPoint : fillBlock :=
  ⟨(cornerDiscPoint, cornerAnnulusPoint),
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using cornerDiscPoint.property,
      cornerAnnulusPoint.property⟩⟩

private theorem cornerAnnulusCircle_symm_apply (t : I) :
    (cornerAnnulusCircle.symm t : ℂ) =
      ((Circle.expLoop t : Circle) : ℂ)⁻¹ * (cornerAnnulusPoint : ℂ) := by
  rw [Circle.expLoop_apply, Circle.coe_exp, Path.symm_apply]
  change -Complex.I * Complex.exp (((2 * Real.pi * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I) =
    (Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I))⁻¹ * -Complex.I
  have h : (((2 * Real.pi * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I - (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, mul_comm]

/-- The actual section 11 track in the filling chart. It rotates the disk
coordinate positively and the retained annular coordinate negatively
(X l.540–543). -/
def cornerLocalSectionEleven :=
  fillProductLoop cornerSectionElevenDisc cornerAnnulusCircle.symm

theorem cornerLocalSectionEleven_slope (t : I) :
    cornerLocalSectionEleven t =
      OpenGlue.inr fillGlue (cornerSlopeLoop 1 (-1) cornerSectionElevenPoint t) := by
  apply congrArg (OpenGlue.inr fillGlue)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change (Circle.expLoop t : ℂ) * (cornerDiscPoint : ℂ) =
      (Circle.expLoop t : ℂ) ^ (1 : ℤ) * (cornerDiscPoint : ℂ)
    rw [zpow_one]
  · change (cornerAnnulusCircle.symm t : ℂ) =
      (Circle.expLoop t : ℂ) ^ (-1 : ℤ) * (cornerAnnulusPoint : ℂ)
    rw [zpow_neg_one, cornerAnnulusCircle_symm_apply]

/-- Section 11 with the same actual filling tail as the positive `q` meridian. -/
def oLoopX11 : Path oBase oBase :=
  basedLoop cornerApproachInO cornerLocalSectionEleven

/-- The disk coordinate contracts before basing, so section 11 has class
`−x`, as in the last line of Table 1 (X l.542–543, 595). -/
theorem oLoopClass_x11 : oLoopClass oLoopX11 = -oLoopClass oLoopP := by
  have h : oLoopX11.Homotopic cornerBasedLocalQ.symm :=
    (basedLoop_homotopic cornerApproachInO
      (fillProductLoop_homotopic cornerSectionElevenDisc cornerAnnulusCircle.symm)).trans
      (basedLoop_symm cornerApproachInO cornerLocalQ)
  rw [show oLoopClass oLoopX11 = oLoopClass cornerBasedLocalQ.symm from
    congrArg (fun g => (ospaceHurewicz g).toAdd) (pathClass_eq h), oLoopClass_symm]
  have hq : oLoopClass oLoopQ = oLoopClass cornerBasedLocalQ :=
    congrArg (fun g => (ospaceHurewicz g).toAdd) bundleQ_cornerLocalQ_class
  rw [← hq, oLoopClass_q]

/-- The homomorphism sending integer coordinates to the three marked classes
`x,y,b` in first homology (X l.569–581). -/
def tableOneCoreClass : ℤ × ℤ × ℤ →+ OSpaceH1 where
  toFun n := n.1 • oLoopClass oLoopP + n.2.1 • oLoopClass oLoopY + n.2.2 • oLoopClass oLoopB
  map_zero' := by simp
  map_add' m n := by
    change (m.1 + n.1) • _ + (m.2.1 + n.2.1) • _ + (m.2.2 + n.2.2) • _ = _
    simp only [add_zsmul]
    abel

/-- The existing Table 1 lattice column mapped to geometric homology
by the actual marked generators (X l.580–595). -/
def tableOneImage (i : Fin 12) : OSpaceH1 :=
  tableOneCoreClass (slopeImage i 0, slopeImage i 1, slopeImage i 2)

/-- Compare the explicitly read core loops and fixed-hole candidates with the
corresponding entries of Table 1 (X l.580–595). -/
theorem tableOneCoreImages :
    tableOneImage 0 = oLoopClass oLoopP ∧
    tableOneImage 1 = oLoopClass oLoopY ∧
    tableOneImage 2 = oLoopClass oLoopZ ∧
    tableOneImage 3 = oLoopClass oLoopAEndCandidate ∧
    tableOneImage 4 = oLoopClass oLoopB ∧
    tableOneImage 5 = oLoopClass oLoopX5 ∧
    tableOneImage 7 = oLoopClass oLoopX7 ∧
    tableOneImage 8 = oLoopClass oLoopX8Candidate ∧
    tableOneImage 9 = oLoopClass oLoopX9Candidate ∧
    tableOneImage 11 = oLoopClass oLoopX11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [tableOneImage, tableOneCoreClass, slopeImage, oLoopClass_z,
      oLoopClass_aEndCandidate, oLoopClass_x5, oLoopClass_x7,
      oLoopClass_x8Candidate, oLoopClass_x9Candidate, oLoopClass_x11] <;> abel

/-- Evaluating the Table 1 lattice column in singular homology preserves
all eight Euler relations (X l.564–595). -/
theorem tableOneImage_euler (i : Fin 8) :
    (∑ r : Fin 3, tableOneImage (seamLeg i r)) =
      seamEulerNumber i • tableOneImage (i.castAdd 4) := by
  let eval : (Fin 3 → ℤ) →+ OSpaceH1 :=
    { toFun v := tableOneCoreClass (v 0, v 1, v 2)
      map_zero' := tableOneCoreClass.map_zero
      map_add' v w := tableOneCoreClass.map_add (v 0, v 1, v 2) (w 0, w 1, w 2) }
  have h := congrArg eval (tableOne i)
  rw [map_sum, map_zsmul] at h
  exact h

/-- The actual core homology is generated by `x,y,b`. The independence of
these three classes needs the exact geometric presentation, or three dual
winding maps (X l.571–581). -/
theorem tableOneCoreClass_surjective : Function.Surjective tableOneCoreClass := by
  let f := tableOneCoreClass.toMultiplicative
  have hm := ospace_imageP_map_eq_range ospaceHurewicz
  rw [MonoidHom.range_eq_top.mpr ospaceHurewicz_surjective] at hm
  have hq : ospaceHurewicz (pathClass oLoopQ) = ospaceHurewicz (pathClass oLoopP) :=
    congrArg Multiplicative.ofAdd oLoopClass_q
  have hle : Pi1.imageP (ospaceHurewicz (pathClass oLoopP)) (ospaceHurewicz (pathClass oLoopQ))
      (ospaceHurewicz (pathClass oLoopY)) (ospaceHurewicz (pathClass oLoopB)) ≤ f.range := by
    apply (Subgroup.closure_le f.range).2
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨Multiplicative.ofAdd (1, 0, 0), by
        change tableOneCoreClass (1, 0, 0) = oLoopClass oLoopP
        simp [tableOneCoreClass]⟩
    · rw [hq]
      exact ⟨Multiplicative.ofAdd (1, 0, 0), by
        change tableOneCoreClass (1, 0, 0) = oLoopClass oLoopP
        simp [tableOneCoreClass]⟩
    · exact ⟨Multiplicative.ofAdd (0, 1, 0), by
        change tableOneCoreClass (0, 1, 0) = oLoopClass oLoopY
        simp [tableOneCoreClass]⟩
    · exact ⟨Multiplicative.ofAdd (0, 0, 1), by
        change tableOneCoreClass (0, 0, 1) = oLoopClass oLoopB
        simp [tableOneCoreClass]⟩
  intro z
  rw [hm] at hle
  obtain ⟨n, hn⟩ := hle (Subgroup.mem_top (Multiplicative.ofAdd z))
  exact ⟨n.toAdd, congrArg Multiplicative.toAdd hn⟩

end ExoticS4.KnotBar
