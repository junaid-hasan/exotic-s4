module

public import TauCeti.Analysis.SpecialFunctions.Complex.Arg

public import ExoticS4.Paper.Manifold.TableOneHomology

/-!
# Winding about the B-end of the filled core

The base coordinate extends across the corner filling and stays away from the
B puncture. Its winding recovers the coefficient of the marked class `b`
in Table 1 (X l.469–470, 513–518, 569–581).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.HurewiczOne
open scoped unitInterval

namespace ExoticS4.KnotBar

private theorem fillBase_ne_zero (q : fillBlock) : 1 + (q : ℂ × ℂ).1 ≠ 0 := by
  intro h
  have hα : (q : ℂ × ℂ).1 = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(q : ℂ × ℂ).1‖ < 1 / 4 := q.property.1
  rw [hα, norm_neg, norm_one] at hnorm
  norm_num at hnorm

private theorem fillBase_agrees (x : BundleSpace) (hx : x ∈ fillGlue.source) :
    1 + (fillGlue x : ℂ × ℂ).1 = BundleSpace.proj x := by
  rw [fillGlue, OpenGlue.partialHomeomorph_source] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have h : fillGlue (OpenGlue.inl bundleGlue p) = fillA p :=
      OpenGlue.partialHomeomorph_inl fillA fillB fill_hagree fill_hinj hp
    rw [h, fillA_apply hp]
    simp [BundleSpace.proj, fillMap]
  · have h : fillGlue (OpenGlue.inr bundleGlue p) = fillB p :=
      OpenGlue.partialHomeomorph_inr fillA fillB fill_hagree fill_hinj hp
    rw [h, fillB_apply hp]
    simp [BundleSpace.proj, fillMap]

/-- The base coordinate of the bundle, extended by `w = 1 + α` in the filling
(X l.469–470, 513–518). -/
def filledBase : C(OSpace, ℂ) :=
  ⟨OpenGlue.lift BundleSpace.proj (fun q : fillBlock ↦ 1 + (q : ℂ × ℂ).1) fillBase_agrees,
    OpenGlue.continuous_lift fillBase_agrees BundleSpace.continuous_proj
      (continuous_const.add (continuous_fst.comp continuous_subtypeVal))⟩

@[simp] theorem filledBase_bundle (x : BundleSpace) :
    filledBase (bundleInclusion x) = BundleSpace.proj x := rfl

theorem filledBase_ne_zero (x : OSpace) : filledBase x ≠ 0 := by
  have hx : x ∈ range (OpenGlue.inl fillGlue) ∪ range (OpenGlue.inr fillGlue) :=
    (OpenGlue.range_inl_union_range_inr (e := fillGlue)).symm ▸ mem_univ x
  rcases hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact (show BundleSpace.proj p ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} by
      rw [← BundleSpace.range_proj]
      exact mem_range_self p).1
  · exact fillBase_ne_zero q

/-- The phase of the extended base coordinate measures winding about B. -/
def filledBasePhase : C(OSpace, Circle) :=
  ⟨fun x ↦ PantsShear.circlePhase (filledBase x) (filledBase_ne_zero x),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous filledBase.continuous
      filledBase_ne_zero).subtype_mk _⟩

/-- The additive map on singular first homology induced by a circle-valued
map, with the counterclockwise loop assigned degree one. -/
def oSpaceWinding (f : C(OSpace, Circle)) : OSpaceH1 →+ ℤ :=
  let h := hurewiczHomologyAddEquiv (X := TopCat.of OSpace) oBase (RingEquiv.refl ℤ)
  let d := (Circle.fundamentalGroupMulEquiv (f oBase)).toMonoidHom.comp
    (FundamentalGroup.map f oBase)
  (Group.Abelianization.lift d).toAdditive.comp h.symm.toAddMonoidHom

theorem oSpaceWinding_oLoopClass (f : C(OSpace, Circle)) (γ : Path oBase oBase) :
    oSpaceWinding f (oLoopClass γ) = Circle.degree (γ.map f.continuous) := by
  let h := hurewiczHomologyAddEquiv (X := TopCat.of OSpace) oBase (RingEquiv.refl ℤ)
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hh : h (Additive.ofMul (Group.Abelianization.of g)) = oLoopClass γ := rfl
  rw [← hh]
  change ((Group.Abelianization.lift _).toAdditive (h.symm (h _))) = _
  rw [AddEquiv.symm_apply_apply]
  change ((Group.Abelianization.lift _
    (Group.Abelianization.of g) : Multiplicative ℤ)).toAdd = _
  rw [Group.Abelianization.lift_apply_of]
  change ((Circle.fundamentalGroupMulEquiv (f oBase))
    (FundamentalGroup.map f oBase g)).toAdd = _
  rw [show g = FundamentalGroup.fromPath (.mk γ) from rfl, FundamentalGroup.map_fromPath,
    Circle.fundamentalGroupMulEquiv_fromPath]
  rfl



private theorem bundleBase_ptA {f w : ℂ} (h : (f, w) ∈ blockA) :
    BundleSpace.proj (ptA (f, w)) = w := by
  rw [ptA_of_mem h]
  rfl

private theorem bundleBase_ptB {f w : ℂ} (h : (f, w) ∈ blockB) :
    BundleSpace.proj (ptB (f, w)) = w := by
  rw [ptB_of_mem h]
  rfl

private theorem exp_arg_circlePhase {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (Complex.arg z) = PantsShear.circlePhase z hz := by
  apply Circle.ext
  exact Complex.exp_arg_mul_I hz

/-- Normalize a path that avoids zero to a path in the circle. -/
def phasePath {a b : ℂ} (γ : Path a b) (hn : ∀ t, γ t ≠ 0) :
    Path (PantsShear.circlePhase a (γ.source ▸ hn 0))
      (PantsShear.circlePhase b (γ.target ▸ hn 1)) where
  toFun t := PantsShear.circlePhase (γ t) (hn t)
  continuous_toFun := (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
    γ.continuous hn).subtype_mk _
  source' := Circle.ext (by simp [PantsShear.circlePhase])
  target' := Circle.ext (by simp [PantsShear.circlePhase])

/-- The principal argument computes the phase change on the usual slit plane. -/
theorem phasePath_angleChange {a b : ℂ} (γ : Path a b)
    (h : ∀ t, γ t ∈ Complex.slitPlane) :
    Circle.angleChange (phasePath γ (fun t ↦ Complex.slitPlane_ne_zero (h t))) =
      Complex.arg b - Complex.arg a := by
  calc
    _ = Complex.arg (γ 1) - Complex.arg (γ 0) :=
      Circle.angleChange_eq_sub (phasePath γ _)
        (Complex.continuousOn_arg.comp_continuous γ.continuous h)
        (fun t ↦ exp_arg_circlePhase (Complex.slitPlane_ne_zero (h t)))
    _ = _ := by rw [Path.target, Path.source]

/-- The argument of the negative coordinate computes phase change on the opposite slit. -/
theorem phasePath_angleChange_neg {a b : ℂ} (γ : Path a b)
    (h : ∀ t, -γ t ∈ Complex.slitPlane) (hn : ∀ t, γ t ≠ 0) :
    Circle.angleChange (phasePath γ hn) = Complex.arg (-b) - Complex.arg (-a) := by
  have hc : Continuous (fun t ↦ (Complex.arg (-γ t)) + Real.pi) :=
    (Complex.continuousOn_arg.comp_continuous γ.continuous.neg h).add continuous_const
  have hexp (t : I) : Circle.exp (Complex.arg (-γ t) + Real.pi) = phasePath γ hn t := by
    apply Circle.ext
    change ((Circle.exp (Complex.arg (-γ t) + Real.pi) : Circle) : ℂ) =
      PantsShear.phase (γ t)
    simp [Circle.exp_add, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.exp_arg_mul_I,
      hn t, PantsShear.phase, neg_div]
  rw [Circle.angleChange_eq_sub _ hc hexp, Path.target, Path.source]
  ring

private theorem bEdgeOne_neg_slit (t : I) : -Path.segment wUL wLL t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.neg_re, segment_re]
  norm_num [wUL, wLL]

private theorem bEdgeTwo_slit (t : I) : Path.segment wLL wMid t ∈ Complex.slitPlane := by
  rcases segB₂_mem t with h | h
  · exact Complex.mem_slitPlane_iff.mpr (.inr h)
  · exact Complex.mem_slitPlane_iff.mpr (.inl h.1)

private theorem bEdgeThree_slit (t : I) : Path.segment wMid wUL t ∈ Complex.slitPlane := by
  rcases segB₃_mem t with h | h
  · exact Complex.mem_slitPlane_iff.mpr (.inr h)
  · exact Complex.mem_slitPlane_iff.mpr (.inl h.1)

private theorem bEdgeOne_ne (t : I) : Path.segment wUL wLL t ≠ 0 :=
  neg_ne_zero.mp (Complex.slitPlane_ne_zero (bEdgeOne_neg_slit t))

private def bTrianglePhase :=
  ((phasePath (Path.segment wUL wLL) bEdgeOne_ne).trans
    (phasePath (Path.segment wLL wMid) (fun t ↦ Complex.slitPlane_ne_zero (bEdgeTwo_slit t)))).trans
    (phasePath (Path.segment wMid wUL) (fun t ↦ Complex.slitPlane_ne_zero (bEdgeThree_slit t)))

private theorem bTrianglePhase_degree : Circle.degree bTrianglePhase = 1 := by
  have h := Circle.angleChange_eq_degree_mul bTrianglePhase
  unfold bTrianglePhase at h
  rw [Circle.angleChange_trans, Circle.angleChange_trans,
    phasePath_angleChange_neg _ bEdgeOne_neg_slit, phasePath_angleChange _ bEdgeTwo_slit,
    phasePath_angleChange _ bEdgeThree_slit,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (show wLL.im < 0 by norm_num [wLL]),
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos (show 0 < wUL.im by norm_num [wUL])] at h
  change _ = (Circle.degree bTrianglePhase : ℝ) * (2 * Real.pi) at h
  have heq : (1 : ℝ) * (2 * Real.pi) = (Circle.degree bTrianglePhase : ℝ) * (2 * Real.pi) :=
    (by linear_combination h)
  exact_mod_cast (mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) heq).symm

/-- Pointwise comparisons in two different spaces persist under path concatenation. -/
theorem trans_pointwise {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a b c : M} {a' b' c' : N} (f : M → P) (g : N → P)
    {α : Path a b} {β : Path b c} {α' : Path a' b'} {β' : Path b' c'}
    (hα : ∀ t, f (α t) = g (α' t)) (hβ : ∀ t, f (β t) = g (β' t)) (t : I) :
    f ((α.trans β) t) = g ((α'.trans β') t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hα _
  · exact hβ _

/-- The bundle projection of the marked B loop is its three base segments. -/
theorem loopB_proj (t : I) : BundleSpace.proj (loopB t) =
    (((Path.segment wUL wLL).trans (Path.segment wLL wMid)).trans
      (Path.segment wMid wUL)) t := by
  unfold loopB loopBAt
  refine trans_pointwise BundleSpace.proj id (fun s ↦ ?_) (fun s ↦ ?_) t
  · refine trans_pointwise BundleSpace.proj id (fun u ↦ ?_) (fun u ↦ ?_) s
    · exact bundleBase_ptB (f := fiberBase) ⟨fiberBase_notMem, segB₁_mem u⟩
    · exact bundleBase_ptA (f := fiberBase) ⟨fiberBase_notMem, segB₂_mem u⟩
  · exact bundleBase_ptA (f := fiberBase) ⟨fiberBase_notMem, segB₃_mem s⟩

/-- The marked B loop has positive degree one about the B puncture. -/
theorem degree_oLoopB_phase :
    Circle.degree (oLoopB.map filledBasePhase.continuous) = 1 := by
  refine (Circle.degree_congr _ bTrianglePhase ?_).trans bTrianglePhase_degree
  intro t
  apply Circle.ext
  change PantsShear.phase (filledBase (bundleInclusion (loopB t))) = _
  rw [filledBase_bundle, loopB_proj]
  unfold bTrianglePhase
  exact trans_pointwise PantsShear.phase (fun p : Circle ↦ (p : ℂ))
    (fun s ↦ trans_pointwise PantsShear.phase (fun p : Circle ↦ (p : ℂ))
      (fun _ ↦ rfl) (fun _ ↦ rfl) s) (fun _ ↦ rfl) t

private theorem degree_fiber_phase (γ : Path fiberBase fiberBase) (hγ : ∀ t, γ t ∉ punctures) :
    Circle.degree (((fiberLoop γ hγ).map bundleInclusion.continuous).map
      filledBasePhase.continuous) = 0 := by
  rw [← Circle.degree_refl (filledBasePhase oBase)]
  apply Circle.degree_congr
  intro t
  apply Circle.ext
  change PantsShear.phase (filledBase (bundleInclusion (ptA (γ t, wUL)))) =
    PantsShear.phase (filledBase (bundleInclusion (ptA (fiberBase, wUL))))
  rw [filledBase_bundle, filledBase_bundle, bundleBase_ptA (w := wUL) ⟨hγ t, wUL_mem⟩,
    bundleBase_ptA (f := fiberBase) (w := wUL) ⟨fiberBase_notMem, wUL_mem⟩]

/-- Winding about the B puncture in the extended base coordinate (X l.569–581). -/
def oSpaceBWind : OSpaceH1 →+ ℤ := oSpaceWinding filledBasePhase

theorem oSpaceBWind_marks :
    oSpaceBWind (oLoopClass oLoopP) = 0 ∧ oSpaceBWind (oLoopClass oLoopY) = 0 ∧
      oSpaceBWind (oLoopClass oLoopB) = 1 := by
  simp only [oSpaceBWind, oSpaceWinding_oLoopClass]
  exact ⟨degree_fiber_phase _ (artinMeridian_notMem (.inl rfl)),
    degree_fiber_phase _ (artinMeridian_notMem (.inr (.inr rfl))), degree_oLoopB_phase⟩

/-- Every relation among the marked geometric classes has zero coefficient of
`b`. In fact base winding recovers that coefficient on the whole lattice
(X l.569–581). -/
@[simp] theorem oSpaceBWind_tableOneCoreClass (n : ℤ × ℤ × ℤ) :
    oSpaceBWind (tableOneCoreClass n) = n.2.2 := by
  change oSpaceBWind (n.1 • oLoopClass oLoopP + n.2.1 • oLoopClass oLoopY +
    n.2.2 • oLoopClass oLoopB) = n.2.2
  simp [oSpaceBWind_marks.1, oSpaceBWind_marks.2.1, oSpaceBWind_marks.2.2]

/-- The kernel of base winding is generated by the two actual fiber meridians
(X l.569–581). -/
theorem oSpaceBWind_eq_zero_iff (h : OSpaceH1) :
    oSpaceBWind h = 0 ↔ ∃ m n : ℤ, h = m • oLoopClass oLoopP + n • oLoopClass oLoopY := by
  constructor
  · obtain ⟨⟨m, n, k⟩, rfl⟩ := tableOneCoreClass_surjective h
    intro hk
    rw [oSpaceBWind_tableOneCoreClass] at hk
    have hk' : k = 0 := hk
    exact ⟨m, n, by simp [tableOneCoreClass, hk']⟩
  · rintro ⟨m, n, rfl⟩
    simp [oSpaceBWind_marks.1, oSpaceBWind_marks.2.1]

end ExoticS4.KnotBar
