module

import all ExoticS4.Paper.Manifold.NodeSlots

public import ExoticS4.Paper.Manifold.SeamBasing
public import ExoticS4.Paper.Manifold.GlobalBarTransport
public import ExoticS4.Paper.Manifold.NodeSlots
public import ExoticS4.Paper.Manifold.CableSeamSixProduct

/-!
# The regular fiber of the stationary B seam

The small positive circle in the stationary B chart represents the marked
base loop `b=x₄` (X l.505–511, 588, 732–738). Once the cable transport gives
`[b,p²]=1`, the image of the actual reversed B collar in bar 45 is abelian
(X l.746–760, 793–802).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private theorem in_baseB_of_left {w : ℂ} (h : w ∈ leftBaseB) : w ∈ baseB :=
  ⟨ne_of_lt h.1, h.2.imp id Or.inl⟩

private noncomputable def bUpperTail : Path wUL (meridianTop 0) :=
  Path.segment wUL (meridianTop 0)

private noncomputable def bLowerTail : Path wLL (meridianBottom 0) :=
  Path.segment wLL (meridianBottom 0)

private theorem bUpperTail_overlap (t : I) :
    (bUpperTail t).re < 1 / 2 ∧ 0 < (bUpperTail t).im := by
  change (Path.segment wUL (meridianTop 0) t).re < 1 / 2 ∧
    0 < (Path.segment wUL (meridianTop 0) t).im
  rw [segment_re, segment_im]
  norm_num [wUL, meridianTop]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem bLowerTail_overlap (t : I) :
    (bLowerTail t).re < 1 / 2 ∧ (bLowerTail t).im < 0 := by
  change (Path.segment wLL (meridianBottom 0) t).re < 1 / 2 ∧
    (Path.segment wLL (meridianBottom 0) t).im < 0
  rw [segment_re, segment_im]
  norm_num [wLL, meridianBottom]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem bSemicircleLeft_mem (t : I) : meridianLeft 0 t ∈ leftBaseB := by
  have hr := meridianLeft_re_le 0 t
  refine ⟨by linarith, ?_⟩
  by_cases h : (meridianLeft 0 t).im = 0
  · right
    have h' := re_eq_sub_of_left_radius (meridianLeft_radius 0 t) (meridianLeft_re_le 0 t) h
    norm_num [h']
  · exact .inl h

private theorem bSemicircleRight_mem (t : I) : meridianRight 0 t ∈ baseA := by
  by_cases h : (meridianRight 0 t).im = 0
  · right
    have h' := re_eq_add_of_right_radius (meridianRight_radius 0 t) (meridianRight_re_ge 0 t) h
    norm_num [h']
  · exact .inl h

private theorem bUpperTail_memA (t : I) : bUpperTail t ∈ baseA :=
  .inl (bUpperTail_overlap t).2.ne'

private theorem bLowerTail_memA (t : I) : bLowerTail t ∈ baseA :=
  .inl (bLowerTail_overlap t).2.ne

private theorem bUpperTail_memB (t : I) : bUpperTail t ∈ leftBaseB :=
  ⟨(bUpperTail_overlap t).1, .inl (bUpperTail_overlap t).2.ne'⟩

private theorem bLowerTail_memB (t : I) : bLowerTail t ∈ leftBaseB :=
  ⟨(bLowerTail_overlap t).1, .inl (bLowerTail_overlap t).2.ne⟩

private theorem bSegment_memB (t : I) : Path.segment wUL wLL t ∈ leftBaseB := by
  have hr : (Path.segment wUL wLL t).re = -1 / 4 := by
    rw [segment_re]
    norm_num [wUL, wLL]
  exact ⟨by rw [hr]; norm_num, .inr (by rw [hr]; norm_num)⟩

private theorem basB_fixed_homotopic {a b : ℂ} (u v : Path a b)
    (hu : ∀ t, u t ∈ leftBaseB) (hv : ∀ t, v t ∈ leftBaseB)
    (ha : a.re ≠ 1 / 2 ∧ a.im ≠ 0) (hb : b.re ≠ 1 / 2 ∧ b.im ≠ 0) :
    (basB fiberBase_notMem u (fun t ↦ in_baseB_of_left (hu t)) ha hb
      (pw_fiberBase (-1) a) (pw_fiberBase (-1) b)).Homotopic
    (basB fiberBase_notMem v (fun t ↦ in_baseB_of_left (hv t)) ha hb
      (pw_fiberBase (-1) a) (pw_fiberBase (-1) b)) :=
  (pathOn_homotopic_of_starConvex starConvex_leftBaseB
    (continuousOn_ptB.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw ↦ ⟨fiberBase_notMem, in_baseB_of_left hw⟩)) u v hu hv).pathCast
        (ptA_eq_ptB_of_fixed fiberBase_notMem ha (pw_fiberBase (-1) a))
        (ptA_eq_ptB_of_fixed fiberBase_notMem hb (pw_fiberBase (-1) b))

private noncomputable def bLeft : Path (ptA (fiberBase, meridianTop 0))
    (ptA (fiberBase, meridianBottom 0)) :=
  basB fiberBase_notMem (meridianLeft 0)
    (fun t ↦ in_baseB_of_left (bSemicircleLeft_mem t))
    (by norm_num [meridianTop]) (by norm_num [meridianBottom])
    (pw_fiberBase (-1) _) (pw_fiberBase (-1) _)

private noncomputable def bRight : Path (ptA (fiberBase, meridianBottom 0))
    (ptA (fiberBase, meridianTop 0)) :=
  basA fiberBase_notMem (meridianRight 0) bSemicircleRight_mem

private noncomputable def bTail : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, meridianTop 0)) :=
  basA fiberBase_notMem bUpperTail bUpperTail_memA

private noncomputable def bLower : Path (ptA (fiberBase, wLL))
    (ptA (fiberBase, meridianBottom 0)) :=
  basA fiberBase_notMem bLowerTail bLowerTail_memA

private theorem bTail_as_B :
    bTail = basB fiberBase_notMem bUpperTail
      (fun t ↦ in_baseB_of_left (bUpperTail_memB t))
      (by norm_num [wUL]) (by norm_num [meridianTop])
      (pw_fiberBase (-1) _) (pw_fiberBase (-1) _) :=
  basA_eq_basB fiberBase_notMem _ _ _ _ _ _ _
    (fun t ↦ ⟨(bUpperTail_overlap t).1.ne, (bUpperTail_overlap t).2.ne'⟩)
    (fun t ↦ pw_fiberBase (-1) (bUpperTail t))

private theorem bLower_as_B :
    bLower = basB fiberBase_notMem bLowerTail
      (fun t ↦ in_baseB_of_left (bLowerTail_memB t))
      (by norm_num [wLL]) (by norm_num [meridianBottom])
      (pw_fiberBase (-1) _) (pw_fiberBase (-1) _) :=
  basA_eq_basB fiberBase_notMem _ _ _ _ _ _ _
    (fun t ↦ ⟨(bLowerTail_overlap t).1.ne, (bLowerTail_overlap t).2.ne⟩)
    (fun t ↦ pw_fiberBase (-1) (bLowerTail t))

private noncomputable def bTriangleLeft : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wLL)) :=
  basB fiberBase_notMem (Path.segment wUL wLL)
    (fun t ↦ in_baseB_of_left (bSegment_memB t))
    (by norm_num [wUL]) (by norm_num [wLL])
    (pw_fiberBase (-1) _) (pw_fiberBase (-1) _)

private noncomputable def bTriangleRight : Path (ptA (fiberBase, wLL)) (ptA (fiberBase, wUL)) :=
  (basA fiberBase_notMem (Path.segment wLL wMid) segB₂_mem).trans
    (basA fiberBase_notMem (Path.segment wMid wUL) segB₃_mem)

private theorem bSquare_left :
    (bTail.trans bLeft).Homotopic (bTriangleLeft.trans bLower) := by
  rw [bTail_as_B, bLower_as_B, bLeft, bTriangleLeft, ← basB_trans, ← basB_trans]
  exact basB_fixed_homotopic _ _ (path_trans_mem _ _ bUpperTail_memB bSemicircleLeft_mem)
    (path_trans_mem _ _ bSegment_memB bLowerTail_memB) _ _

private theorem bSquare_right :
    (bLower.trans bRight).Homotopic (bTriangleRight.trans bTail) := by
  rw [bLower, bRight, bTriangleRight, bTail, ← basA_trans, ← basA_trans, ← basA_trans]
  exact basA_homotopic fiberBase_notMem _ _ _ _

private theorem bLoop_triangle : loopB.Homotopic (bTriangleLeft.trans bTriangleRight) :=
  Path.Homotopic.trans_assoc _ _ _

private theorem bCircle_basing :
    (bTail.trans (bLeft.trans bRight)).Homotopic (loopB.trans bTail) := by
  refine (Path.Homotopic.trans_assoc bTail bLeft bRight).symm.trans ?_
  refine (bSquare_left.hcomp (.refl bRight)).trans ?_
  refine (Path.Homotopic.trans_assoc bTriangleLeft bLower bRight).trans ?_
  refine ((Path.Homotopic.refl bTriangleLeft).hcomp bSquare_right).trans ?_
  refine (Path.Homotopic.trans_assoc bTriangleLeft bTriangleRight bTail).symm.trans ?_
  exact bLoop_triangle.symm.hcomp (.refl bTail)


open BarPantsCollar

private noncomputable abbrev BRadius := Ioo (0 : ℝ) (1 / 4)

private theorem fiberBase_seamFour : 2 < ‖fiberBase‖ :=
  (show (2 : ℝ) < |fiberBase.im| by norm_num [fiberBase]).trans_le (Complex.abs_im_le_norm _)

private noncomputable def bCircleCoord (p : Circle × BRadius) : ℂ × ℂ :=
  (fiberBase, (p.2.val : ℂ) * (p.1 : ℂ))

private theorem bCircleCoord_region (p : Circle × BRadius) : bCircleCoord p ∈ seamFourRegion :=
  ⟨fiberBase_seamFour,
    show 0 < ‖(bCircleCoord p).2 - 0‖ ∧ ‖(bCircleCoord p).2 - 0‖ < 1 / 4 from
      by
        simpa only [bCircleCoord, sub_zero, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property.1] using
          (show 0 < p.2.val ∧ p.2.val < 1 / 4 from p.2.property)⟩

private noncomputable def bCircleMap : C(Circle × BRadius, OSpace) :=
  ⟨fun p ↦ seamFourChart.symm (bCircleCoord p),
    seamFourChart.continuousOn_symm.comp_continuous (by unfold bCircleCoord; fun_prop)
      (fun p ↦ (seamFourChart_target.symm ▸
        ⟨⟨fiberBase_notMem, (bCircleCoord_region p).1⟩, (bCircleCoord_region p).2⟩))⟩

private noncomputable def topDirection : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

private noncomputable def bReference : Circle × BRadius := (topDirection, ⟨1 / 8, by norm_num⟩)

private theorem bReference_eq :
    bCircleMap bReference = bundleInclusion (ptA (fiberBase, meridianTop 0)) :=
  (congrArg seamFourChart.symm
    (show bCircleCoord bReference = (fiberBase, meridianTop 0) from
      Prod.ext rfl (by norm_num [bCircleCoord, bReference, topDirection, meridianTop, mul_comm,
        div_eq_mul_inv]))).trans
    (stationaryRegionOSpaceChart_symm_ptA
      ⟨fiberBase_notMem, .inl (by norm_num [meridianTop])⟩
      ⟨fiberBase_seamFour, by norm_num [baseEndAnnulus, meridianTop, Complex.norm_div]⟩)

private theorem bReference_left (t : I) :
    seamFourChart.symm (fiberBase, meridianLeft 0 t) =
      bundleInclusion (ptB (fiberBase, meridianLeft 0 t)) :=
  stationaryRegionOSpaceChart_symm_ptB
    ⟨fiberBase_notMem, in_baseB_of_left (bSemicircleLeft_mem t)⟩
    ⟨fiberBase_seamFour,
      show 0 < ‖meridianLeft 0 t - 0‖ ∧ ‖meridianLeft 0 t - 0‖ < 1 / 4 from
        by rw [← Complex.ofReal_zero, meridianLeft_radius]; norm_num⟩

private theorem bReference_right (t : I) :
    seamFourChart.symm (fiberBase, meridianRight 0 t) =
      bundleInclusion (ptA (fiberBase, meridianRight 0 t)) :=
  stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, bSemicircleRight_mem t⟩
    ⟨fiberBase_seamFour,
      show 0 < ‖meridianRight 0 t - 0‖ ∧ ‖meridianRight 0 t - 0‖ < 1 / 4 from
        by rw [← Complex.ofReal_zero, meridianRight_radius]; norm_num⟩

private theorem bReference_baseCircle (t : I) :
    (bCircleCoord (circleFiberAt bReference t)).2 =
      ((meridianLeft 0).trans (meridianRight 0)) t := by
  rw [← meridianCircle_eq_trans]
  change ((1 / 8 : ℝ) : ℂ) * (↑(Circle.expLoop t * topDirection) : ℂ) = _
  rw [Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp]
  change ((1 / 8 : ℝ) : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) * Complex.I) =
    (↑(0 : ℝ) : ℂ) + Complex.I / 8 * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)
  push_cast
  ring

private theorem bReference_loop :
    (circleFiberAt bReference).map bCircleMap.continuous =
      ((bLeft.trans bRight).map bundleInclusion.continuous).cast bReference_eq bReference_eq :=
  Path.ext (funext fun t ↦ by
    change seamFourChart.symm (fiberBase, (bCircleCoord (circleFiberAt bReference t)).2) =
      bundleInclusion ((bLeft.trans bRight) t)
    rw [bReference_baseCircle]
    simp only [Path.trans_apply]
    split
    · exact bReference_left _
    · exact bReference_right _)

private noncomputable def bReferenceTail : Path oBase (bCircleMap bReference) :=
  (bTail.map bundleInclusion.continuous).cast rfl bReference_eq

private theorem bReference_basing :
    PathGroup.conjPath bReferenceTail (PathGroup.map bCircleMap bReference
      (pathClass (circleFiberAt bReference))) = pathClass oLoopB := by
  rw [PathGroup.map_pathClass, bReference_loop]
  apply conjPath_eq_of_homotopic
  let α : Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 0))) :=
    bTail.map bundleInclusion.continuous
  let β := (bLeft.trans bRight).map bundleInclusion.continuous
  have h : ((oLoopB.trans α).cast rfl bReference_eq).Homotopic
      ((α.trans β).cast rfl bReference_eq) := by
    have h₀ := bCircle_basing.symm.map bundleInclusion
    have hLeft : (loopB.trans bTail).map bundleInclusion.continuous = oLoopB.trans α :=
      Path.map_trans loopB bTail bundleInclusion.continuous
    have hRight : (bTail.trans (bLeft.trans bRight)).map bundleInclusion.continuous =
        α.trans β :=
      Path.map_trans bTail (bLeft.trans bRight) bundleInclusion.continuous
    have h₁ : (oLoopB.trans α).Homotopic (α.trans β) :=
      hRight ▸ hLeft ▸ h₀
    exact h₁.pathCast rfl bReference_eq
  rw [Path.cast_trans oLoopB α rfl rfl bReference_eq,
    Path.cast_trans α β rfl bReference_eq bReference_eq, Path.cast_rfl_rfl] at h
  exact h

private noncomputable def bCollarPoint : Domain :=
  (topDirection,
    (⟨outerFiberInv fiberBase, outerFiberInv_mem fiberBase_notMem fiberBase_seamFour⟩, 0))

private noncomputable def bCollarRadius : BRadius :=
  ⟨baseSeamRadius bCollarPoint.2.1 0, baseSeamRadius_pos bCollarPoint.2.1.property 0,
    (baseSeamRadius_lt_bound bCollarPoint.2.1.property 0).trans
      (by nlinarith [pantsTaper_lt_one (bCollarPoint.2.1 : ℂ)])⟩

private theorem bCircleMap_eq_seamFourCollar (v : Circle) :
    bCircleMap (v, bCollarRadius) = seamFourMap (v, bCollarPoint.2) :=
  congrArg seamFourChart.symm (calc
    bCircleCoord (v, bCollarRadius) = seamFourCoord (v, bCollarPoint.2) :=
      Prod.ext (outerFiberMap_inv fiberBase_seamFour).symm rfl
    _ = seamFourParam (v, bCollarPoint.2) := (seamFourParam_apply _).symm)

private theorem bCollarPoint_eq :
    bCircleMap (topDirection, bCollarRadius) = seamFourMap bCollarPoint :=
  bCircleMap_eq_seamFourCollar topDirection

private noncomputable def bRadialPath : Path bReference (topDirection, bCollarRadius) :=
  letI : PathConnectedSpace BRadius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).isPathConnected
        ⟨bReference.2.val, bReference.2.property⟩)
  (Path.refl topDirection).prod (PathConnectedSpace.joined bReference.2 bCollarRadius).somePath

private noncomputable def bCollarTail : Path (bCircleMap bReference) (seamFourMap bCollarPoint) :=
  (bRadialPath.map bCircleMap.continuous).cast rfl bCollarPoint_eq.symm

private theorem bCollar_transport :
    PathGroup.conjPath bCollarTail (PathGroup.map seamFourMap bCollarPoint
      (pathClass (circleFiberAt bCollarPoint))) =
        PathGroup.map bCircleMap bReference (pathClass (circleFiberAt bReference)) := by
  have h := congrArg (PathGroup.map bCircleMap bReference) (conjPath_circleFiberAt bRadialPath)
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at h
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, ← h]
  apply congrArg pathClass
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.symm_apply, bCollarTail, Path.cast_coe,
    Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (bCircleMap_eq_seamFourCollar _).symm

/-- There is an approach to every actual unreversed B collar point whose positive
regular fiber is the marked loop `b=x₄` in O (X l.505–511, 588, 732–738). -/
theorem seamFour_regularFiber_basing (p : Domain) :
    ∃ η : Path oBase (seamFourMap p),
      PathGroup.conjPath η (PathGroup.map seamFourMap p (pathClass (circleFiberAt p))) =
        pathClass oLoopB := by
  let γ := (PathConnectedSpace.joined bCollarPoint p).somePath
  refine ⟨bReferenceTail.trans (bCollarTail.trans (γ.map seamFourMap.continuous)), ?_⟩
  simp only [PathGroup.conjPath_trans]
  rw [← PathGroup.map_conjPath, conjPath_circleFiberAt, bCollar_transport]
  exact bReference_basing


/-- Once the cable gives `[b,p²]=1`, the elements of the core image that
commute with `b` commute pairwise (X l.793–802). If any such element lies
in the odd coset of `L`, then `p` commutes with `b`, so `q=p`.
This gives the B-seam commutation directly from its regular fiber. -/
theorem commute_in_core_of_commute_b {G : Type*} [Group G] {p q y b x₅ u v : G}
    (h : Pi1.BundleRel p q y b x₅) (hbp : Commute b (p ^ 2))
    (hu : u ∈ Pi1.imageP p q y b) (hv : v ∈ Pi1.imageP p q y b)
    (hub : Commute u b) (hvb : Commute v b) : Commute u v := by
  have hsq := h.sq_eq hbp
  by_cases hpb : Commute p b
  · have hqp : q = p := h.conj_b_p.symm.trans hpb.symm.mul_inv_cancel
    have hyp : y * p * y⁻¹ = p := by
      simpa only [hqp, mul_inv_cancel, mul_one, one_mul] using h.conj_y_p' hsq
    have hpy : Commute p y := (show Commute y p from mul_inv_eq_iff_eq_mul.mp hyp).symm
    simp only [Pi1.imageP, hqp, Set.insert_idem] at hu hv
    refine Pi1.commute_of_mem_closure ?_ hu hv
    intro s hs t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    all_goals first
      | exact Commute.refl _
      | exact hpb
      | exact hpb.symm
      | exact hpy
      | exact hpy.symm
      | exact h.comm_b_y
      | exact h.comm_b_y.symm
  · have hbl : b ∈ Pi1.subL p q y b := Subgroup.subset_closure (by simp)
    have hL {a : G} (ha : a ∈ Pi1.imageP p q y b) (hab : Commute a b) : a ∈ Pi1.subL p q y b := by
      refine (h.mem_subL_or hsq ha).resolve_right fun hap ↦ hpb ?_
      have hc := hab.inv_left.mul_left (h.comm_subL hsq hbp hap hbl)
      rw [← mul_assoc, inv_mul_cancel, one_mul] at hc
      simpa only [inv_inv] using hc.inv_left
    exact h.comm_subL hsq hbp (hL hu hub) (hL hv hvb)

/-- The geometric B seam has abelian image whenever cable transport has given
`[b,p²]=1` in the target. The based class of the B fiber is computed on the
actual collar (X l.746–760, 793–802). -/
theorem seamFour_abelianImage_of_cable {G : Type*} [Group G]
    (φ : PathGroup OSpace oBase →* G)
    (hbp : Commute (φ (pathClass oLoopB)) (φ (pathClass oLoopP) ^ 2)) (p : Domain) :
    ∃ η : Path oBase (seamFourMap p),
      ∀ u v : PathGroup Domain p,
      Commute (φ (PathGroup.conjPath η (PathGroup.map seamFourMap p u)))
        (φ (PathGroup.conjPath η (PathGroup.map seamFourMap p v))) := by
  obtain ⟨η, hη⟩ := seamFour_regularFiber_basing p
  let F := φ.comp ((PathGroup.conjPath η).toMonoidHom.comp (PathGroup.map seamFourMap p))
  have hf : F (pathClass (circleFiberAt p)) = φ (pathClass oLoopB) := congrArg φ hη
  have hc (u : PathGroup Domain p) : Commute (F u) (φ (pathClass oLoopB)) :=
    hf ▸ (circleFiberAt_commute p u).symm.map F
  have hm (u : PathGroup Domain p) :
      F u ∈ Pi1.imageP (φ (pathClass oLoopP)) (φ (pathClass oLoopQ))
        (φ (pathClass oLoopY)) (φ (pathClass oLoopB)) := by
    rw [ospace_imageP_map_eq_range]
    exact ⟨_, rfl⟩
  exact ⟨η, fun u v ↦ commute_in_core_of_commute_b (bundleRel_map φ ospace_bundleRel)
    hbp (hm u) (hm v) (hc u) (hc v)⟩


open BarAttachment

private theorem commute_change_basing {X G : Type*} [TopologicalSpace X] [Group G]
    {x y : X} (φ : PathGroup X x →* G) (α β : Path x y) {u v : PathGroup X y}
    (h : Commute (φ (PathGroup.conjPath α u)) (φ (PathGroup.conjPath α v))) :
    Commute (φ (PathGroup.conjPath β u)) (φ (PathGroup.conjPath β v)) := by
  let k := β.trans α.symm
  have hEq (g : PathGroup X y) :
      φ (PathGroup.conjPath β g) =
        φ (pathClass k) * φ (PathGroup.conjPath α g) * (φ (pathClass k))⁻¹ := by
    have h₀ : PathGroup.conjPath β g = PathGroup.conjPath k (PathGroup.conjPath α g) := by
      rw [show k = β.trans α.symm from rfl, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
        MulEquiv.symm_apply_apply]
    rw [h₀, PathGroup.conjPath_loop_apply, map_mul, map_mul, map_inv]
  rw [hEq u, hEq v]
  exact Pi1.commute_conj h _

private noncomputable def bReverseMap : C(Domain, Domain) :=
  ⟨barFortyFiveReverse, barFortyFiveReverseDiffeomorph.toHomeomorph.continuous⟩

private theorem bReverseMap_externalBase :
    bReverseMap (legParamBase 2) = legParamBase 2 := barFortyFiveReverse_legParamBase 2

/-- After cable transport yields `[b,p²]=1`, the reversed B collar of the
actual bar 45 attachment has abelian image with any basing (X l.746–760, 793–802). -/
theorem barFortyFive_B_image_abelian {G : Type*} [Group G]
    (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    let p := legParamBase 2
    let B := seamMap S H a b 0
    ∀ (φ : PathGroup (BarFortyFiveSpace H a b) (f oBase) →* G),
      let i := φ.comp (PathGroup.map f oBase)
      Commute (i (pathClass oLoopB)) (i (pathClass oLoopP) ^ 2) →
      ∀ (β : Path (f oBase) (B p)) (u v : PathGroup Domain p),
        Commute (φ (PathGroup.conjPath β (PathGroup.map B p u)))
          (φ (PathGroup.conjPath β (PathGroup.map B p v))) := by
  intro S f p B φ i hbp β u v
  obtain ⟨η, hComm⟩ := seamFour_abelianImage_of_cable i hbp p
  have hBase : f (seamFourMap p) = B p := barFortyFiveSeamFour_legParamBase H a b 2
  let α := (η.map f.continuous).cast rfl hBase.symm
  let R := PathGroup.mapOfEq bReverseMap bReverseMap_externalBase
  have hMap (g : PathGroup Domain p) :
      φ (PathGroup.conjPath α (PathGroup.map B p g)) =
        i (PathGroup.conjPath η (PathGroup.map seamFourMap p (R g))) := by
    obtain ⟨γ, rfl⟩ := pathClass_surjective p g
    change φ (PathGroup.conjPath α (PathGroup.map B p (pathClass γ))) =
      φ (PathGroup.map f oBase
        (PathGroup.conjPath η (PathGroup.map seamFourMap p (R (pathClass γ)))))
    simp only [R, PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass,
      PathGroup.conjPath_pathClass]
    apply congrArg (fun γ' : Path (f oBase) (f oBase) ↦ φ (pathClass γ'))
    apply Path.ext
    funext t
    simp only [α, Path.trans_apply, Path.symm_apply, Path.cast_coe,
      Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl
  exact commute_change_basing φ α β (by rw [hMap u, hMap v]; exact hComm (R u) (R v))

private noncomputable def nodeDirectionLoop : Path topDirection topDirection :=
  (circleFiberAt bReference).map continuous_fst

private noncomputable def radialNodeCoordinate (a b : ℝ) (p : I × Circle) : ℂ × ℂ :=
  (((AffineMap.lineMap a b (p.1 : ℝ) : ℝ) : ℂ) * Complex.I, ((1 / 8 : ℝ) : ℂ) * (p.2 : ℂ))

private theorem continuous_radialNodeCoordinate (a b : ℝ) :
    Continuous (radialNodeCoordinate a b) := by
  unfold radialNodeCoordinate
  simp only [AffineMap.lineMap_apply_ring]
  fun_prop

private theorem radialNodeCoordinate_base (a b : ℝ) (p : I × Circle) :
    (radialNodeCoordinate a b p).2 ∈ baseEndAnnulus 0 := by
  change 0 < ‖((1 / 8 : ℝ) : ℂ) * (p.2 : ℂ) - 0‖ ∧
    ‖((1 / 8 : ℝ) : ℂ) * (p.2 : ℂ) - 0‖ < 1 / 4
  norm_num [norm_mul]

private theorem radialNodeCoordinate_lineMap_mem (a b : ℝ) (s : I) :
    AffineMap.lineMap a b (s : ℝ) ∈ Icc (min a b) (max a b) :=
  (convex_Icc (min a b) (max a b)).lineMap_mem
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ s.property

private theorem radialNodeCoordinate_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : I × Circle) :
    ‖(radialNodeCoordinate a b p).1‖ = AffineMap.lineMap a b (p.1 : ℝ) := by
  have h := (radialNodeCoordinate_lineMap_mem a b p.1).left
  change ‖((AffineMap.lineMap a b (p.1 : ℝ) : ℝ) : ℂ) * Complex.I‖ = _
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ((le_min ha hb).trans h)]

private noncomputable def outerNodeTrack : C(I × Circle, OSpace) :=
  ⟨fun p ↦ seamFourChart.symm (radialNodeCoordinate 3 (17 / 8) p),
    seamFourChart.continuousOn_symm.comp_continuous (continuous_radialNodeCoordinate _ _)
      (fun p ↦ by
        rw [seamFourChart_target]
        have hr := (radialNodeCoordinate_lineMap_mem 3 (17 / 8) p.1).left
        have hpos : 2 < ‖(radialNodeCoordinate 3 (17 / 8) p).1‖ := by
          rw [radialNodeCoordinate_norm (by norm_num) (by norm_num)]
          exact (show (2 : ℝ) < min 3 (17 / 8) by norm_num).trans_le hr
        refine ⟨⟨?_, hpos⟩, radialNodeCoordinate_base _ _ _⟩
        intro h
        simp only [punctures, mem_insert_iff, mem_singleton_iff] at h
        have him : 0 < (radialNodeCoordinate 3 (17 / 8) p).1.im := by
          change 0 < (((AffineMap.lineMap (3 : ℝ) (17 / 8) (p.1 : ℝ) : ℝ) : ℂ) * Complex.I).im
          simpa using (show (0 : ℝ) < min 3 (17 / 8) by norm_num).trans_le hr
        rcases h with h | h | h <;> simp [h] at him)⟩

private noncomputable def innerNodeTrack : C(I × Circle, OSpace) :=
  ⟨fun p ↦ slotFourSixChart.symm (radialNodeCoordinate (17 / 8) (11 / 8) p),
    slotFourSixChart.continuousOn_symm.comp_continuous (continuous_radialNodeCoordinate _ _)
      (fun p ↦ by
        rw [slotFourSixChart_target]
        refine ⟨?_, radialNodeCoordinate_base _ _ _⟩
        change 5 / 4 < ‖(radialNodeCoordinate (17 / 8) (11 / 8) p).1 - 0‖ ∧
          ‖(radialNodeCoordinate (17 / 8) (11 / 8) p).1 - 0‖ < 9 / 4
        rw [sub_zero, radialNodeCoordinate_norm (by norm_num) (by norm_num)]
        have hr := radialNodeCoordinate_lineMap_mem (17 / 8) (11 / 8) p.1
        constructor <;> linarith [show min (17 / 8 : ℝ) (11 / 8) = 11 / 8 by norm_num,
          show max (17 / 8 : ℝ) (11 / 8) = 17 / 8 by norm_num, hr.left, hr.right])⟩

private theorem outerNodeTrack_start (u : Circle) :
    outerNodeTrack (0, u) = bCircleMap (u, bReference.2) := by
  apply congrArg seamFourChart.symm
  refine Prod.ext ?_ rfl
  change (((AffineMap.lineMap (3 : ℝ) (17 / 8) (0 : ℝ) : ℝ) : ℂ) * Complex.I) = fiberBase
  rw [AffineMap.lineMap_apply_zero]
  apply Complex.ext <;> norm_num [fiberBase]

private theorem nodeTracks_agree (u : Circle) :
    outerNodeTrack (1, u) = innerNodeTrack (0, u) := by
  have he : radialNodeCoordinate (17 / 8) (11 / 8) (0, u) =
      radialNodeCoordinate 3 (17 / 8) (1, u) := by
    change (((AffineMap.lineMap (17 / 8 : ℝ) (11 / 8) (0 : ℝ) : ℝ) : ℂ) *
        Complex.I, ((1 / 8 : ℝ) : ℂ) * (u : ℂ)) =
      (((AffineMap.lineMap (3 : ℝ) (17 / 8) (1 : ℝ) : ℝ) : ℂ) *
        Complex.I, ((1 / 8 : ℝ) : ℂ) * (u : ℂ))
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  change seamFourChart.symm (radialNodeCoordinate 3 (17 / 8) (1, u)) =
    slotFourSixChart.symm (radialNodeCoordinate (17 / 8) (11 / 8) (0, u))
  rw [← he]
  symm
  apply slotFourSixChart_symm_outer
  · change 5 / 4 < ‖(radialNodeCoordinate (17 / 8) (11 / 8) (0, u)).1 - 0‖ ∧ _
    rw [sub_zero, radialNodeCoordinate_norm (by norm_num) (by norm_num)]
    norm_num
  · refine ⟨?_, radialNodeCoordinate_base _ _ _⟩
    rw [radialNodeCoordinate_norm (by norm_num) (by norm_num)]
    change 2 < AffineMap.lineMap (17 / 8 : ℝ) (11 / 8) (0 : ℝ)
    norm_num

private noncomputable def nodeTrackOrbit (F : C(I × Circle, OSpace)) (s : I) :
    Path (F (s, topDirection)) (F (s, topDirection)) :=
  ((Path.refl s).prod nodeDirectionLoop).map F.continuous

private noncomputable def nodeTrackMotion (F : C(I × Circle, OSpace)) :
    Path (F (0, topDirection)) (F (1, topDirection)) where
  toFun s := F (s, topDirection)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

private theorem nodeTrackMotion_conjPath (F : C(I × Circle, OSpace)) :
    PathGroup.conjPath (nodeTrackMotion F) (pathClass (nodeTrackOrbit F 1)) =
      pathClass (nodeTrackOrbit F 0) := by
  apply conjPath_eq_of_homotopic
  let H : C(I × I, OSpace) :=
    ⟨fun p ↦ F (p.2, nodeDirectionLoop p.1),
      F.continuous.comp (continuous_snd.prodMk (nodeDirectionLoop.continuous.comp continuous_fst))⟩
  exact homotopic_of_square H _ _ _ _ (fun _ ↦ rfl)
    (fun s ↦ congrArg (fun u ↦ F (s, u)) nodeDirectionLoop.target.symm)
    (fun s ↦ congrArg (fun u ↦ F (s, u)) nodeDirectionLoop.source.symm)
    (fun _ ↦ rfl)

/-- The based point inside the half-turn collar on the B node track (X l.789–790). -/
noncomputable abbrev bNodeBase : OSpace :=
  innerNodeTrack (1, topDirection)

/-- The positive base circle at the common B node, after moving inside the
half-turn collar (X l.789–790). -/
noncomputable def bNodeCircle :
    Path bNodeBase bNodeBase :=
  nodeTrackOrbit innerNodeTrack 1

/-- In the B node chart the loop holds the framed point fixed and goes once
around the positive B base circle (X l.789–790). -/
theorem bNodeCircle_apply (t : I) :
    bNodeCircle t = slotFourSixChart.symm ((11 / 8 : ℂ) * Complex.I, meridianCircle 0 t) := by
  change slotFourSixChart.symm (radialNodeCoordinate (17 / 8) (11 / 8)
    (1, nodeDirectionLoop t)) = _
  apply congrArg slotFourSixChart.symm
  apply Prod.ext
  · change ((AffineMap.lineMap (17 / 8 : ℝ) (11 / 8) (1 : ℝ) : ℝ) : ℂ) * Complex.I = _
    rw [AffineMap.lineMap_apply_one]
    norm_num
  · rw [meridianCircle_eq_trans]
    exact bReference_baseCircle t

private noncomputable def bNodeCollarApproach :
    Path (bCircleMap bReference) (innerNodeTrack (1, topDirection)) :=
  (((nodeTrackMotion outerNodeTrack).cast (outerNodeTrack_start topDirection).symm rfl).trans
    ((nodeTrackMotion innerNodeTrack).cast (nodeTracks_agree topDirection) rfl))

private theorem nodeConj_cast_start {x x' y : OSpace} (he : x' = x)
    (γ : Path x y) (α : Path y y) (β : Path x x)
    (h : PathGroup.conjPath γ (pathClass α) = pathClass β) :
    PathGroup.conjPath (γ.cast he rfl) (pathClass α) = pathClass (β.cast he he) := by
  subst x'
  exact h

/-- Approach the B node through the stationary B side, then along the radial
track in the node chart (X l.789–790). -/
noncomputable def bNodeApproach : Path oBase bNodeBase :=
  bReferenceTail.trans bNodeCollarApproach

/-- The B node path represents the marked loop b in the corner-filled core
with the canonical B-node approach (X l.733–739, 789–790). -/
theorem bNodeCircle_basing :
    PathGroup.conjPath bNodeApproach (pathClass bNodeCircle) = pathClass oLoopB := by
  rw [bNodeApproach, PathGroup.conjPath_trans]
  have h₀ := nodeTrackMotion_conjPath outerNodeTrack
  have h₁ := nodeTrackMotion_conjPath innerNodeTrack
  have hbridge : (nodeTrackOrbit innerNodeTrack 0).cast (nodeTracks_agree topDirection)
      (nodeTracks_agree topDirection) = nodeTrackOrbit outerNodeTrack 1 :=
    Path.ext (funext fun t ↦ (nodeTracks_agree (nodeDirectionLoop t)).symm)
  have hstart : (nodeTrackOrbit outerNodeTrack 0).cast (outerNodeTrack_start topDirection).symm
      (outerNodeTrack_start topDirection).symm =
        (circleFiberAt bReference).map bCircleMap.continuous :=
    Path.ext (funext fun t ↦ outerNodeTrack_start (nodeDirectionLoop t))
  have hIn := nodeConj_cast_start (nodeTracks_agree topDirection) _ _ _ h₁
  rw [hbridge] at hIn
  have hOut := nodeConj_cast_start (outerNodeTrack_start topDirection).symm _ _ _ h₀
  rw [hstart] at hOut
  let α : Path (bCircleMap bReference) (outerNodeTrack (1, topDirection)) :=
    (nodeTrackMotion outerNodeTrack).cast (outerNodeTrack_start topDirection).symm rfl
  let β : Path (outerNodeTrack (1, topDirection)) bNodeBase :=
    (nodeTrackMotion innerNodeTrack).cast (nodeTracks_agree topDirection) rfl
  have hcomp : PathGroup.conjPath bNodeCollarApproach (pathClass bNodeCircle) =
      pathClass ((circleFiberAt bReference).map bCircleMap.continuous) := by
    exact (PathGroup.conjPath_trans α β (pathClass bNodeCircle)).trans
      ((congrArg (PathGroup.conjPath α) hIn).trans hOut)
  have hRef := bReference_basing
  rw [PathGroup.map_pathClass] at hRef
  exact (congrArg (PathGroup.conjPath bReferenceTail) hcomp).trans hRef

open CableBar

private noncomputable def bCableNodePoint (u : Circle) : LeftSection × LeftBand :=
  (⟨(((11 / 8 : ℂ) * Complex.I) / (u : ℂ), u), by
    have h :
        sectionOrbit ((((11 / 8 : ℂ) * Complex.I) / (u : ℂ)), u) =
          ((11 / 8 : ℂ) * Complex.I) ^ 2 / (u : ℂ) := by
      unfold sectionOrbit
      field_simp [u.coe_ne_zero]
    change ‖sectionOrbit ((((11 / 8 : ℂ) * Complex.I) / (u : ℂ)), u)‖ < (3 / 2 : ℝ) ^ 2 ∧
      sectionOrbit ((((11 / 8 : ℂ) * Complex.I) / (u : ℂ)), u) ≠ 1
    have hn : ‖sectionOrbit ((((11 / 8 : ℂ) * Complex.I) / (u : ℂ)), u)‖ = (11 / 8 : ℝ) ^ 2 := by
      rw [h, norm_div, Circle.norm_coe, div_one, norm_pow, norm_mul, Complex.norm_I, mul_one]
      norm_num [norm_div, Complex.norm_ofNat]
    constructor
    · rw [hn]
      norm_num
    · intro he
      rw [he, norm_one] at hn
      norm_num at hn⟩, ⟨1 / 8, by norm_num⟩)

private theorem continuous_bCableNodePoint : Continuous bCableNodePoint := by
  apply Continuous.prodMk
  · exact ((continuous_const.div₀ continuous_subtypeVal Circle.coe_ne_zero).prodMk
      continuous_id).subtype_mk _
  · exact continuous_const

/-- The B-node marking in the normalized B cable section (X l.789–790). -/
noncomputable abbrev bCableNodeBase : LeftSection × LeftBand :=
  bCableNodePoint topDirection

/-- The positive B-node base circle in the actual normalized cable collar. -/
noncomputable def bCableNodeLoop : Path bCableNodeBase bCableNodeBase :=
  nodeDirectionLoop.map continuous_bCableNodePoint

/-- The transverse coordinate of the B-node loop winds once negatively
(X l.788–791). -/
theorem bCableNodeLoop_transverse (t : I) :
    (bCableNodeLoop t).1.val.1 = (11 / 8 : ℂ) * (Circle.expLoop t : ℂ)⁻¹ := by
  change (11 / 8 : ℂ) * Complex.I / (↑(Circle.expLoop t * topDirection) : ℂ) = _
  rw [Circle.coe_mul]
  change (11 / 8 : ℂ) * Complex.I / ((Circle.expLoop t : ℂ) * Complex.I) = _
  field_simp [Complex.I_ne_zero, (Circle.expLoop t).coe_ne_zero]

/-- The corresponding orbit angle also winds once negatively, since the
positive base phase on the B node contributes one turn (X l.537–539, 789–791). -/
theorem bCableNodeLoop_orbit (t : I) :
    sectionOrbit (bCableNodeLoop t).1.val =
      (11 / 8 : ℂ) ^ 2 * (Circle.expLoop t : ℂ)⁻¹ * Complex.I := by
  unfold sectionOrbit
  rw [bCableNodeLoop_transverse]
  change ((11 / 8 : ℂ) * (Circle.expLoop t : ℂ)⁻¹) ^ 2 *
    (↑(Circle.expLoop t * topDirection) : ℂ) = _
  rw [Circle.coe_mul]
  change ((11 / 8 : ℂ) * (Circle.expLoop t : ℂ)⁻¹) ^ 2 *
    ((Circle.expLoop t : ℂ) * Complex.I) = _
  ring_nf
  field_simp [(Circle.expLoop t).coe_ne_zero]

set_option maxHeartbeats 800000 in
-- The pointwise comparison unfolds both normalized bundle charts and the mapped loop.
/-- The rotating and stationary charts give the same B-node loop, pointwise
(X l.789–790). -/
theorem leftProductCollar_bCableNodeLoop (t : I) :
    leftProductCollar (bCableNodeLoop t) = bNodeCircle t := by
  rw [bNodeCircle_apply]
  have hw := radialNodeCoordinate_base (17 / 8) (11 / 8) (1, nodeDirectionLoop t)
  have hb := bReference_baseCircle t
  rw [← meridianCircle_eq_trans] at hb
  change ((1 / 8 : ℝ) : ℂ) * (nodeDirectionLoop t : ℂ) = meridianCircle 0 t at hb
  have hm : meridianCircle 0 t ∈ baseEndAnnulus 0 := by
    rw [← hb]
    exact hw
  have hr : ‖(11 / 8 : ℂ) * Complex.I‖ = 11 / 8 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num [norm_div, Complex.norm_ofNat]
  have hnorm : ‖meridianCircle 0 t‖ = 1 / 8 := by
    rw [← hb, norm_mul, Circle.norm_coe, mul_one]
    norm_num [Complex.norm_real]
  have ha : (11 / 8 : ℂ) * Complex.I ∈ nodeAnnulus 0 := by
    change 5 / 4 < ‖(11 / 8 : ℂ) * Complex.I - 0‖ ∧ ‖(11 / 8 : ℂ) * Complex.I - 0‖ < 9 / 4
    rw [sub_zero, hr]
    norm_num
  rw [slotFourSixChart_symm_inner ha (hr.symm ▸ (by norm_num : (11 / 8 : ℝ) < 3 / 2)) hm,
    hnorm, ← hb]
  change seamSixChart.symm
      ((Real.sqrt (1 / 8 : ℝ) : ℂ) * (((11 / 8 : ℂ) * Complex.I) /
          (nodeDirectionLoop t : ℂ)) * (nodeDirectionLoop t : ℂ),
        ((1 / 8 : ℝ) : ℂ) * (nodeDirectionLoop t : ℂ)) = _
  rw [mul_assoc, div_mul_cancel₀ _ (nodeDirectionLoop t).coe_ne_zero]

private theorem nodeConj_cast_finish {x y y' : OSpace} (he : y' = y)
    (γ : Path x y) (α : Path y y) :
    PathGroup.conjPath (γ.cast rfl he) (pathClass (α.cast he he)) =
      PathGroup.conjPath γ (pathClass α) := by
  subst y'
  rfl

private theorem leftProductCollar_bCableNodeBase :
    leftProductCollar bCableNodeBase = bNodeBase :=
  (congrArg leftProductCollar bCableNodeLoop.source).symm.trans
    ((leftProductCollar_bCableNodeLoop 0).trans bNodeCircle.source)

/-- The same approach to the B-node point in the actual cable chart. -/
noncomputable def bCableNodeApproach : Path oBase (leftProductCollar bCableNodeBase) :=
  bNodeApproach.cast rfl leftProductCollar_bCableNodeBase

/-- The marked class b is represented in the actual B cable attaching collar
with the canonical approach (X l.788–790). -/
theorem bCableNodeLoop_basing :
    PathGroup.conjPath bCableNodeApproach
      (PathGroup.map ⟨leftProductCollar, isOpenEmbedding_leftProductCollar.continuous⟩
        bCableNodeBase (pathClass bCableNodeLoop)) = pathClass oLoopB := by
  let f : C(LeftSection × LeftBand, OSpace) :=
    ⟨leftProductCollar, isOpenEmbedding_leftProductCollar.continuous⟩
  let he : f bCableNodeBase = bNodeBase := leftProductCollar_bCableNodeBase
  have hpath : bCableNodeLoop.map f.continuous = bNodeCircle.cast he he :=
    Path.ext (funext leftProductCollar_bCableNodeLoop)
  change PathGroup.conjPath (bNodeApproach.cast rfl he) (PathGroup.map f _ _) = _
  rw [PathGroup.map_pathClass, hpath, nodeConj_cast_finish]
  exact bNodeCircle_basing

private noncomputable abbrev bTop := meridianTop 0

private theorem bTop_mem : bTop ∈ baseA := .inl (by norm_num [meridianTop])

private theorem bTop_annulus : bTop ∈ baseEndAnnulus 0 := by
  norm_num [baseEndAnnulus, meridianTop, Complex.norm_div]

private noncomputable def bFiberAtNode (z : ℂ) : ℂ :=
  (nodeFrame 0 (fun w ↦ -(Complex.arg w / 2)) (z, bTop)).1

private theorem bFiberAtNode_norm (z : ℂ) : ‖bFiberAtNode z‖ = ‖z‖ := by
  simpa only [bFiberAtNode, sub_zero] using
    nodeFrame_radius 0 (fun w ↦ -(Complex.arg w / 2)) (z, bTop)

private theorem bFiberAtNode_upper {r : ℝ} (hr : 0 < r) :
    0 < (bFiberAtNode ((r : ℂ) * Complex.I)).im := by
  have hArg : Complex.arg bTop = Real.pi / 2 := by
    rw [show bTop = ((1 / 8 : ℝ) : ℂ) * Complex.I by
      norm_num [meridianTop, div_eq_mul_inv, mul_comm]]
    rw [Complex.arg_ofReal_mul (by norm_num), Complex.arg_I]
  let a := Real.pi / 4 * twistProfile (Complex.normSq ((r : ℂ) * Complex.I))
  have h₀ : 0 ≤ a :=
    mul_nonneg (by positivity) (profile_nonneg (3 / 2) 2 _)
  have h₁ : a ≤ Real.pi / 4 :=
    mul_le_of_le_one_right (by positivity) (profile_le_one (3 / 2) 2 _)
  have hc : 0 < Real.cos (-a) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  unfold bFiberAtNode nodeFrame twist
  dsimp only
  rw [hArg]
  simp only [sub_zero, zero_add, neg_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, mul_one]
  have he : -(Real.pi / 2 / 2 * twistProfile (Complex.normSq ((r : ℂ) * Complex.I))) =
      -a := by dsimp [a]; ring
  rw [he, add_zero]
  exact mul_pos hr hc

private noncomputable abbrev bInnerFiber := bFiberAtNode ((11 / 8 : ℂ) * Complex.I)

private theorem bFiberAtNode_outer : bFiberAtNode ((17 / 8 : ℂ) * Complex.I) =
    (17 / 8 : ℂ) * Complex.I :=
  congrArg Prod.fst (nodeFrame_outer _ (p := ((17 / 8 : ℂ) * Complex.I, bTop)) (by
    norm_num [norm_mul, norm_div]))

private noncomputable def bInnerFiberTrack : Path ((17 / 8 : ℂ) * Complex.I) bInnerFiber where
  toFun s := bFiberAtNode (((AffineMap.lineMap (17 / 8 : ℝ) (11 / 8) s.val : ℝ) : ℂ) *
    Complex.I)
  continuous_toFun := by
    change Continuous fun s : I ↦ twist 0 (-(Complex.arg bTop / 2)) twistProfile
      (((AffineMap.lineMap (17 / 8 : ℝ) (11 / 8) s.val : ℝ) : ℂ) * Complex.I)
    apply (contDiff_twist 0 _ (contDiff_profile _ _)).continuous.comp
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  source' := by
    rw [show (0 : I).val = 0 from rfl, AffineMap.lineMap_apply_zero]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using bFiberAtNode_outer
  target' := by
    rw [show (1 : I).val = 1 from rfl, AffineMap.lineMap_apply_one]
    simp only [bInnerFiber, Complex.ofReal_div, Complex.ofReal_ofNat]

private theorem bInnerFiberTrack_upper (s : I) : 0 < (bInnerFiberTrack s).im := by
  apply bFiberAtNode_upper
  have h := radialNodeCoordinate_lineMap_mem (17 / 8) (11 / 8) s
  linarith [h.1, show min (17 / 8 : ℝ) (11 / 8) = 11 / 8 by norm_num]

private noncomputable def bOuterFiberTrack : Path fiberBase ((17 / 8 : ℂ) * Complex.I) :=
  (Path.segment ((3 : ℝ) : ℂ) (17 / 8)).map (continuous_mul_const Complex.I) |>.cast
    (by apply Complex.ext <;> norm_num [fiberBase]) rfl

private theorem bOuterFiberTrack_apply (s : I) :
    bOuterFiberTrack s = (radialNodeCoordinate 3 (17 / 8) (s, topDirection)).1 := by
  change Path.segment ((3 : ℝ) : ℂ) (17 / 8) s * Complex.I =
    ((AffineMap.lineMap (3 : ℝ) (17 / 8) s.val : ℝ) : ℂ) * Complex.I
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul]
  push_cast
  norm_num

private theorem bOuterFiberTrack_upper (s : I) : 0 < (bOuterFiberTrack s).im := by
  rw [bOuterFiberTrack_apply]
  change 0 < (((AffineMap.lineMap (3 : ℝ) (17 / 8) s.val : ℝ) : ℂ) * Complex.I).im
  have h := radialNodeCoordinate_lineMap_mem 3 (17 / 8) s
  simp
  linarith [h.1, show min (3 : ℝ) (17 / 8) = 17 / 8 by norm_num]

private theorem outerNodeTrack_ptA (s : I) :
    outerNodeTrack (s, topDirection) = bundleInclusion (ptA (bOuterFiberTrack s, bTop)) := by
  have hw : (radialNodeCoordinate 3 (17 / 8) (s, topDirection)).2 = bTop := by
    change ((1 / 8 : ℝ) : ℂ) * Complex.I = _
    norm_num [meridianTop, div_eq_mul_inv, mul_comm]
  change seamFourChart.symm (radialNodeCoordinate 3 (17 / 8) (s, topDirection)) = _
  rw [show radialNodeCoordinate 3 (17 / 8) (s, topDirection) = (bOuterFiberTrack s, bTop)
    from Prod.ext (bOuterFiberTrack_apply s).symm hw]
  apply stationaryRegionOSpaceChart_symm_ptA
    ⟨notMem_punctures_of_im_pos (bOuterFiberTrack_upper s), bTop_mem⟩
  refine ⟨?_, bTop_annulus⟩
  rw [bOuterFiberTrack_apply, radialNodeCoordinate_norm (by norm_num) (by norm_num)]
  have h := radialNodeCoordinate_lineMap_mem 3 (17 / 8) s
  linarith [h.1, show min (3 : ℝ) (17 / 8) = 17 / 8 by norm_num]

private theorem innerNodeTrack_ptA (s : I) :
    innerNodeTrack (s, topDirection) = bundleInclusion (ptA (bInnerFiberTrack s, bTop)) := by
  let q := radialNodeCoordinate (17 / 8) (11 / 8) (s, topDirection)
  have hw : q.2 = bTop := by
    change ((1 / 8 : ℝ) : ℂ) * Complex.I = _
    norm_num [meridianTop, div_eq_mul_inv, mul_comm]
  have hf : q.1 ∈ nodeAnnulus 0 := by
    change 5 / 4 < ‖q.1 - 0‖ ∧ ‖q.1 - 0‖ < 9 / 4
    rw [sub_zero, radialNodeCoordinate_norm (by norm_num) (by norm_num)]
    have h := radialNodeCoordinate_lineMap_mem (17 / 8) (11 / 8) s
    constructor <;> linarith [h.1, h.2,
      show min (17 / 8 : ℝ) (11 / 8) = 11 / 8 by norm_num,
      show max (17 / 8 : ℝ) (11 / 8) = 17 / 8 by norm_num]
  change slotFourSixChart.symm q = _
  rw [slotFourSixChart_symm_ptA hf (hw.symm ▸ ⟨bTop_mem, bTop_annulus⟩)]
  exact congrArg (fun a ↦ bundleInclusion (ptA a))
    (congrArg (fun w ↦ nodeFrame 0 (fun v ↦ -(Complex.arg v / 2)) (q.1, w)) hw)

private theorem bNodeBase_ptA : bNodeBase = bundleInclusion (ptA (bInnerFiber, bTop)) :=
  (innerNodeTrack_ptA 1).trans
    (congrArg (fun z ↦ bundleInclusion (ptA (z, bTop))) bInnerFiberTrack.target)

private noncomputable def bNodeFiberTrack : Path fiberBase bInnerFiber :=
  bOuterFiberTrack.trans bInnerFiberTrack

private theorem bNodeFiberTrack_upper (s : I) : 0 < (bNodeFiberTrack s).im :=
  path_trans_mem (S := {z : ℂ | 0 < z.im}) _ _ bOuterFiberTrack_upper bInnerFiberTrack_upper s

private theorem bNodeCollarApproach_fibA :
    bNodeCollarApproach =
      ((fibA bNodeFiberTrack (fun s ↦ notMem_punctures_of_im_pos (bNodeFiberTrack_upper s))
        bTop_mem).map bundleInclusion.continuous).cast bReference_eq bNodeBase_ptA := by
  ext s
  change ((nodeTrackMotion outerNodeTrack).cast _ _ |>.trans
    ((nodeTrackMotion innerNodeTrack).cast _ _)) s = bundleInclusion (ptA (bNodeFiberTrack s, bTop))
  rw [bNodeFiberTrack, Path.trans_apply, Path.trans_apply]
  split
  · exact outerNodeTrack_ptA _
  · exact innerNodeTrack_ptA _


private noncomputable def bPunctureTail : Path bInnerFiber (meridianTop (-1)) :=
  Path.segment _ _

private theorem bInnerFiber_upper : 0 < bInnerFiber.im := by
  simpa only [bInnerFiber, Complex.ofReal_div, Complex.ofReal_ofNat] using
    bFiberAtNode_upper (by norm_num : (0 : ℝ) < 11 / 8)

private theorem bPunctureTail_upper (s : I) : 0 < (bPunctureTail s).im := by
  rw [bPunctureTail, segment_im]
  have h := bInnerFiber_upper
  rw [show (meridianTop (-1)).im = 1 / 8 by norm_num [meridianTop]]
  rw [show bInnerFiber.im + s.val * (1 / 8 - bInnerFiber.im) =
    (1 - s.val) * bInnerFiber.im + s.val * (1 / 8) by ring]
  by_cases ht : s.val = 1
  · simp [ht]
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne s.property.2 ht)) h)
      (mul_nonneg s.property.1 (by norm_num))

private noncomputable def bLocalP := basedLoop bPunctureTail (meridianCircle (-1))

private abbrev BInnerFiber := {z : ℂ // z ∉ punctures ∧ ‖z‖ < 3 / 2}

private theorem bInnerFiber_mem : bInnerFiber ∉ punctures ∧ ‖bInnerFiber‖ < 3 / 2 := by
  refine ⟨notMem_punctures_of_im_pos bInnerFiber_upper, ?_⟩
  rw [bFiberAtNode_norm]
  norm_num [norm_mul, norm_div]

private theorem bPunctureCircle_bound (s : I) : ‖meridianCircle (-1) s‖ < 3 / 2 := by
  have h := meridianCircle_norm_le (-1) 0 s
  norm_num at h
  linarith

private theorem bPunctureTail_bound (s : I) : ‖bPunctureTail s‖ < 3 / 2 := by
  have h := bPunctureCircle_bound 0
  rw [(meridianCircle (-1)).source] at h
  exact mem_ball_zero_iff.mp ((convex_ball (0 : ℂ) (3 / 2)).lineMap_mem
    (mem_ball_zero_iff.mpr bInnerFiber_mem.2) (mem_ball_zero_iff.mpr h) s.property)

private theorem bLocalP_mem (s : I) : bLocalP s ∉ punctures ∧ ‖bLocalP s‖ < 3 / 2 :=
  basedLoop_mem (S := {z | z ∉ punctures ∧ ‖z‖ < 3 / 2}) _ _
    (fun t ↦ ⟨notMem_punctures_of_im_pos (bPunctureTail_upper t), bPunctureTail_bound t⟩)
    (fun t ↦ ⟨meridianCircle_notMem (.inl rfl) t, bPunctureCircle_bound t⟩) s

private noncomputable def bFiberSlice (f : BInnerFiber) : LeftSection × LeftBand :=
  let x : blockA := ⟨(f.val, bTop), f.property.1, bTop_mem⟩
  let hx := (seamSixBlockAChart_source x).mpr ⟨f.property.2, bTop_annulus⟩
  seamSixProduct ⟨seamSixBlockAChart x,
    ((seamSixBlockAChart_target _).mp (seamSixBlockAChart.map_source hx)).1⟩

private theorem continuous_bFiberSlice : Continuous bFiberSlice := by
  apply seamSixProduct.continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun f : BInnerFiber ↦ (f.val * Complex.sqrt bTop, bTop))
  fun_prop

private theorem bFiberSlice_radius (f : BInnerFiber) : (bFiberSlice f).2 = bCableNodeBase.2 := by
  apply Subtype.ext
  change ‖bTop‖ = 1 / 8
  norm_num [meridianTop, Complex.norm_div]

private theorem bFiberSlice_inO (f : BInnerFiber) :
    leftProductCollar (bFiberSlice f) = bundleInclusion (ptA (f.val, bTop)) := by
  let x : blockA := ⟨(f.val, bTop), f.property.1, bTop_mem⟩
  let hx := (seamSixBlockAChart_source x).mpr ⟨f.property.2, bTop_annulus⟩
  let z : seamSixSet := ⟨seamSixBlockAChart x,
    ((seamSixBlockAChart_target _).mp (seamSixBlockAChart.map_source hx)).1⟩
  change bundleInclusion (seamSixBundleChart.symm (seamSixProduct.symm (seamSixProduct z)).val)
    = _
  rw [seamSixProduct.symm_apply_apply]
  apply congrArg bundleInclusion
  have h := OpenGlue.partialHomeomorph_symm_left seamSixBlockAChart seamSixBlockBChart
    seamSix_agree seamSix_inj (seamSixBlockAChart.map_source hx)
  exact h.trans ((congrArg (OpenGlue.inl bundleGlue) (seamSixBlockAChart.left_inv hx)).trans
    (ptA_of_mem x.property).symm)

private theorem bFiberSlice_mark : bFiberSlice ⟨bInnerFiber, bInnerFiber_mem⟩ = bCableNodeBase :=
  isOpenEmbedding_leftProductCollar.injective
    ((bFiberSlice_inO _).trans (bNodeBase_ptA.symm.trans leftProductCollar_bCableNodeBase.symm))

/-- The positive local meridian p in the B cable slice at the same marking as b
(X l.786–790). -/
noncomputable def bCablePMeridian : Path bCableNodeBase bCableNodeBase :=
  let γ : Path (⟨bInnerFiber, bInnerFiber_mem⟩ : BInnerFiber) ⟨bInnerFiber, bInnerFiber_mem⟩ :=
    ⟨⟨fun t ↦ ⟨bLocalP t, bLocalP_mem t⟩, bLocalP.continuous.subtype_mk _⟩,
      Subtype.ext bLocalP.source, Subtype.ext bLocalP.target⟩
  (γ.map continuous_bFiberSlice).cast bFiberSlice_mark.symm bFiberSlice_mark.symm

/-- The B meridian stays at the normal radius of the B-node marking. -/
theorem bCablePMeridian_radius (s : I) : (bCablePMeridian s).2 = bCableNodeBase.2 :=
  bFiberSlice_radius ⟨bLocalP s, bLocalP_mem s⟩

private theorem bLocalP_from_base :
    ((fibA bNodeFiberTrack (fun s ↦ notMem_punctures_of_im_pos (bNodeFiberTrack_upper s))
        bTop_mem).trans
      ((fibA bLocalP (fun s ↦ (bLocalP_mem s).1) bTop_mem).trans
        (fibA bNodeFiberTrack (fun s ↦ notMem_punctures_of_im_pos (bNodeFiberTrack_upper s))
          bTop_mem).symm)).Homotopic
      (fibA artinP (artinMeridian_notMem (.inl rfl)) bTop_mem) := by
  let α := fibA bNodeFiberTrack (fun s ↦ notMem_punctures_of_im_pos (bNodeFiberTrack_upper s))
    bTop_mem
  let β := fibA bPunctureTail (fun s ↦ notMem_punctures_of_im_pos (bPunctureTail_upper s))
    bTop_mem
  let γ := fibA (meridianCircle (-1)) (meridianCircle_notMem (.inl rfl)) bTop_mem
  have hαβ : (α.trans β).Homotopic
      (fibA (meridianTail (-1)) (meridianTail_notMem (-1)) bTop_mem) := by
    dsimp only [α, β]
    rw [← fibA_trans]
    exact fibA_homotopic_in
      ((convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0).starConvex
        (x := fiberBase) (by change 0 < fiberBase.im; norm_num [fiberBase]))
      (fun _ h ↦ notMem_punctures_of_im_pos h) _ _ _ _
      (path_trans_mem _ _ bNodeFiberTrack_upper bPunctureTail_upper) (meridianTail_im_pos (-1))
      bTop_mem
  change (α.trans ((fibA bLocalP (fun s ↦ (bLocalP_mem s).1) bTop_mem).trans α.symm)).Homotopic _
  unfold bLocalP artinP artinMeridian
  rw [fibA_basedLoop bPunctureTail (meridianCircle (-1))
      (fun s ↦ notMem_punctures_of_im_pos (bPunctureTail_upper s))
      (meridianCircle_notMem (.inl rfl)) bTop_mem,
    fibA_basedLoop (meridianTail (-1)) (meridianCircle (-1)) (meridianTail_notMem (-1))
      (meridianCircle_notMem (.inl rfl)) bTop_mem]
  have h := (hαβ.hcomp (Path.Homotopic.refl γ)).hcomp hαβ.symm₂
  refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
  refine ((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (.refl _)).trans ?_
  refine (Path.Homotopic.trans_assoc _ _ _).trans ?_
  rw [← Path.trans_symm]
  exact ((Path.Homotopic.trans_assoc α β γ).symm.hcomp (.refl _)).trans h

/-- With the original B-node approach, the local meridian p gives the marked
Artin class p in the filled core (X l.732–739, 786–792). -/
theorem bCablePMeridian_basing :
    PathGroup.conjPath bCableNodeApproach
      (PathGroup.map ⟨leftProductCollar, isOpenEmbedding_leftProductCollar.continuous⟩
        bCableNodeBase (pathClass bCablePMeridian)) = pathClass oLoopP := by
  let f : C(LeftSection × LeftBand, OSpace) :=
    ⟨leftProductCollar, isOpenEmbedding_leftProductCollar.continuous⟩
  let e : f bCableNodeBase = bundleInclusion (ptA (bInnerFiber, bTop)) :=
    leftProductCollar_bCableNodeBase.trans bNodeBase_ptA
  let α := fibA bNodeFiberTrack (fun s ↦ notMem_punctures_of_im_pos (bNodeFiberTrack_upper s))
    bTop_mem
  let γ := fibA bLocalP (fun s ↦ (bLocalP_mem s).1) bTop_mem
  have hb : bCableNodeApproach = ((bTail.trans α).map bundleInclusion.continuous).cast rfl e := by
    rw [bCableNodeApproach, bNodeApproach, bReferenceTail, bNodeCollarApproach_fibA]
    rw [Path.map_trans, Path.cast_trans _ _ _ bReference_eq]
    rfl
  have hγ : bCablePMeridian.map f.continuous = (γ.map bundleInclusion.continuous).cast e e :=
    Path.ext (funext fun s ↦ bFiberSlice_inO _)
  rw [PathGroup.map_pathClass, hb, hγ]
  refine (nodeConj_cast_finish e _ _).trans ?_
  rw [Path.map_trans]
  refine (PathGroup.conjPath_trans (bTail.map bundleInclusion.continuous)
    (α.map bundleInclusion.continuous) _).trans ?_
  have h₁ : PathGroup.conjPath (α.map bundleInclusion.continuous)
      (pathClass (γ.map bundleInclusion.continuous)) =
      pathClass ((fibA artinP (artinMeridian_notMem (.inl rfl)) bTop_mem).map
        bundleInclusion.continuous) := by
    rw [PathGroup.conjPath_pathClass, Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    exact pathClass_eq (((Path.Homotopic.trans_assoc _ _ _).trans bLocalP_from_base).map
      bundleInclusion)
  rw [h₁]
  have h₂ := (square_A artinP (artinMeridian_notMem (.inl rfl)) fiberBase_notMem
    fiberBase_notMem bUpperTail bUpperTail_memA).map bundleInclusion
  rw [Path.map_trans, Path.map_trans] at h₂
  exact conjPath_eq_of_homotopic h₂

end ExoticS4.KnotBar
