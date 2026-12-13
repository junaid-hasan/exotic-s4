module

public import ExoticS4.Paper.Manifold.AEndFiberDegree
public import ExoticS4.Paper.Manifold.BundleBaseLoops
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Reading A-end exterior loops in the marked core

The stationary product separates the winding of the fiber from the two
marked base windings (X l.492–504, 525–535, 573–593).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private def exteriorPolarInv (p : Circle × Ioi (4 : ℝ)) : StationaryExteriorFiber :=
  ⟨1 + (p.2.val : ℂ) * (p.1 : ℂ), by
    have hr : 0 < p.2.val := (show 4 < p.2.val from p.2.property).trans' (by norm_num)
    simpa only [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] using (show 4 < p.2.val from p.2.property)⟩

/-- Polar coordinates on the stationary exterior, centered at the middle tag. -/
def stationaryExteriorPolar : StationaryExteriorFiber ≃ₜ Circle × Ioi (4 : ℝ) where
  toFun p := (stationaryExteriorPhase p, ⟨‖p.val - 1‖, p.property⟩)
  invFun := exteriorPolarInv
  left_inv p := by
    apply Subtype.ext
    change 1 + (‖p.val - 1‖ : ℂ) * PantsShear.phase (p.val - 1) = p.val
    have hn : (‖p.val - 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [p.property])
    rw [PantsShear.phase, mul_div_left_comm, div_self hn, mul_one, add_sub_cancel]
  right_inv p := by
    have hr : 0 < p.2.val := (show 4 < p.2.val from p.2.property).trans' (by norm_num)
    apply Prod.ext
    · apply Circle.ext
      change PantsShear.phase (1 + (p.2.val : ℂ) * (p.1 : ℂ) - 1) = _
      rw [add_sub_cancel_left, PantsShear.phase_pos_mul hr]
    · apply Subtype.ext
      simp only [exteriorPolarInv, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
  continuous_toFun := stationaryExteriorPhase.continuous.prodMk
    ((continuous_subtypeVal.sub continuous_const).norm.subtype_mk _)
  continuous_invFun := (continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_subtypeVal.snd').mul continuous_subtypeVal.fst')).subtype_mk _

instance : PathConnectedSpace StationaryExteriorFiber := by
  let : PathConnectedSpace (Ioi (4 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioi (4 : ℝ)).isPathConnected nonempty_Ioi)
  exact stationaryExteriorPolar.symm.surjective.pathConnectedSpace stationaryExteriorPolar.symm.continuous

private theorem exteriorFiber_homotopic_of_degree {f : StationaryExteriorFiber} {γ δ : Path f f}
    (h : Circle.degree (γ.map stationaryExteriorPhase.continuous) =
      Circle.degree (δ.map stationaryExteriorPhase.continuous)) : γ.Homotopic δ := by
  let φ : C(StationaryExteriorFiber, Circle × Ioi (4 : ℝ)) := stationaryExteriorPolar.toContinuousMap
  let f' := φ f
  let γ' := γ.map φ.continuous
  let δ' := δ.map φ.continuous
  have hh : γ'.Homotopic δ' := by
    suffices he : FundamentalGroup.fromPath (.mk γ') = FundamentalGroup.fromPath (.mk δ') from
      Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
    apply (FundamentalGroup.prodMulEquiv f'.1 f'.2).injective
    apply Prod.ext
    · simp only [FundamentalGroup.prodMulEquiv_apply, TauCeti.FundamentalGroup.map_fromPath]
      apply (Circle.fundamentalGroupMulEquiv _).injective
      rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
      exact congrArg Multiplicative.ofAdd h
    · have hsc : IsSimplyConnected (Ioi (4 : ℝ)) := (convex_Ioi (4 : ℝ)).isSimplyConnected nonempty_Ioi
      let : SimplyConnectedSpace (Ioi (4 : ℝ)) := hsc
      exact Subsingleton.elim _ _
  let ψ : C(Circle × Ioi (4 : ℝ), StationaryExteriorFiber) := stationaryExteriorPolar.symm.toContinuousMap
  have he : ψ f' = f := stationaryExteriorPolar.left_inv f
  have hγ : ((γ'.map ψ.continuous).cast he.symm he.symm) = γ := by
    apply Path.ext
    funext t
    exact stationaryExteriorPolar.left_inv (γ t)
  have hδ : ((δ'.map ψ.continuous).cast he.symm he.symm) = δ := by
    apply Path.ext
    funext t
    exact stationaryExteriorPolar.left_inv (δ t)
  rw [← hγ, ← hδ]
  obtain ⟨H⟩ := hh.map ψ
  exact ⟨H.pathCast he.symm he.symm⟩

/-- The stationary exterior fiber times the marked punctured base. -/
abbrev ExteriorProduct := StationaryExteriorFiber × BundleBasePants

private def exteriorInCore : C(ExteriorProduct, OSpace) := bundleInclusion.comp stationaryExteriorMap

private theorem oLoopClass_based_homotopic {a : OSpace} (β : Path oBase a) {γ δ : Path a a}
    (h : γ.Homotopic δ) : oLoopClass (basedLoop β γ) = oLoopClass (basedLoop β δ) :=
  congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq (basedLoop_homotopic β h))

private theorem oLoopClass_based_trans {a : OSpace} (β : Path oBase a) (γ δ : Path a a) :
    oLoopClass (basedLoop β (γ.trans δ)) =
      oLoopClass (basedLoop β γ) + oLoopClass (basedLoop β δ) := by
  rw [← oLoopClass_trans]
  exact congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq (basedLoop_trans β γ δ).symm)

private theorem path_prod_split {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (γ : Path a a) (δ : Path b b) :
    (γ.prod δ).Homotopic (((γ.prod (Path.refl b)).trans ((Path.refl a).prod δ))) := by
  rw [Path.trans_prod_eq_prod_trans, ← Path.Homotopic.Quotient.eq,
    ← Path.Homotopic.prod_lift, ← Path.Homotopic.prod_lift]
  simp [Path.Homotopic.Quotient.mk_trans]

/-- Degree-one Hurewicz after transporting the loop along its given basing tail. -/
def basedHurewicz {a : OSpace} (β : Path oBase a) :
    FundamentalGroup OSpace a →* Multiplicative OSpaceH1 :=
  let φ : FundamentalGroup OSpace oBase →* Multiplicative OSpaceH1 :=
    { toFun := fun g ↦ ospaceHurewicz (MulOpposite.op g)
      map_one' := map_one ospaceHurewicz
      map_mul' := fun g h ↦ (map_mul ospaceHurewicz (MulOpposite.op h) (MulOpposite.op g)).trans
        (mul_comm _ _) }
  φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm.toMonoidHom

/-- The based Hurewicz homomorphism reads an actual path with its basing. -/
theorem basedHurewicz_apply {a : OSpace} (β : Path oBase a) (γ : Path a a) :
    (basedHurewicz β (FundamentalGroup.fromPath (.mk γ))).toAdd = oLoopClass (basedLoop β γ) := by
  change (ospaceHurewicz (MulOpposite.op
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm
      (FundamentalGroup.fromPath (.mk γ))))).toAdd = _
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  unfold oLoopClass pathClass basedLoop
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

/-- Two loops in a product over the marked base pants give the same class in the
core if their fiber loops are homotopic and both base windings agree
(X l.525–535, 564–593). -/
theorem stationaryProduct_same_class {Y : Type} [TopologicalSpace Y]
    (J : C(Y × BundleBasePants, OSpace)) (f : Y)
    (β : Path oBase (J (f, projectedBasepoint)))
    (γ δ : Path (f, projectedBasepoint) (f, projectedBasepoint))
    (hf : (γ.map continuous_fst).Homotopic (δ.map continuous_fst))
    (hB : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)))
    (hC : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd))) :
    oLoopClass (basedLoop β (γ.map J.continuous)) =
      oLoopClass (basedLoop β (δ.map J.continuous)) := by
  let γf := γ.map continuous_fst
  let δf := δ.map continuous_fst
  let γb := γ.map continuous_snd
  let δb := δ.map continuous_snd
  have hγ : γ = γf.prod γb := by ext t <;> rfl
  have hδ : δ = δf.prod δb := by ext t <;> rfl
  have hff : (γf.prod (Path.refl projectedBasepoint)).Homotopic
      (δf.prod (Path.refl projectedBasepoint)) := by
    obtain ⟨H⟩ := hf
    exact ⟨Path.Homotopic.prodHomotopy H (Path.Homotopy.refl _)⟩
  let j : C(BundleBasePants, OSpace) := J.comp
    ⟨fun b ↦ (f,b), continuous_const.prodMk continuous_id⟩
  let φ := (basedHurewicz β).comp (FundamentalGroup.map j projectedBasepoint)
  have hb : φ (FundamentalGroup.fromPath (.mk γb)) = φ (FundamentalGroup.fromPath (.mk δb)) := by
    rw [baseLoop_abelian_reading φ γb, baseLoop_abelian_reading φ δb]
    rw [show Circle.degree (γb.map (basePuncturePhase 0 (.inl rfl)).continuous) =
      Circle.degree (δb.map (basePuncturePhase 0 (.inl rfl)).continuous) from hB,
      show Circle.degree (γb.map (basePuncturePhase 1 (.inr rfl)).continuous) =
      Circle.degree (δb.map (basePuncturePhase 1 (.inr rfl)).continuous) from hC]
  have hb' := congrArg Multiplicative.toAdd hb
  change (basedHurewicz β (FundamentalGroup.map j projectedBasepoint
    (FundamentalGroup.fromPath (.mk γb)))).toAdd =
    (basedHurewicz β (FundamentalGroup.map j projectedBasepoint
    (FundamentalGroup.fromPath (.mk δb)))).toAdd at hb'
  rw [TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath,
    basedHurewicz_apply, basedHurewicz_apply] at hb'
  rw [hγ, hδ, oLoopClass_based_homotopic β ((path_prod_split γf γb).map J),
    oLoopClass_based_homotopic β ((path_prod_split δf δb).map J),
    Path.map_trans, Path.map_trans, oLoopClass_based_trans, oLoopClass_based_trans,
    oLoopClass_based_homotopic β (hff.map J)]
  exact congrArg (fun x ↦ oLoopClass (basedLoop β ((δf.prod (Path.refl projectedBasepoint)).map
    J.continuous)) + x) hb'

/-- At the marked basepoint, agreement of three exterior winding numbers gives
agreement of the two core homology classes (X l.525–535, 564–593). -/
theorem exteriorProduct_same_class (f : StationaryExteriorFiber)
    (β : Path oBase (exteriorInCore (f, projectedBasepoint)))
    (γ δ : Path (f, projectedBasepoint) (f, projectedBasepoint))
    (hF : Circle.degree (γ.map (stationaryExteriorPhase.continuous.comp continuous_fst)) =
      Circle.degree (δ.map (stationaryExteriorPhase.continuous.comp continuous_fst)))
    (hB : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)))
    (hC : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd))) :
    oLoopClass (basedLoop β (γ.map exteriorInCore.continuous)) =
      oLoopClass (basedLoop β (δ.map exteriorInCore.continuous)) :=
  stationaryProduct_same_class exteriorInCore f β γ δ (exteriorFiber_homotopic_of_degree hF) hB hC

private theorem enclosingCircle_exterior (t : I) : 4 < ‖enclosingCircle t - 1‖ := by
  have h := norm_add_le (enclosingCircle t - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_enclosingCircle, norm_one] at h
  linarith

private def exteriorOuterPoint : StationaryExteriorFiber :=
  ⟨outerMeridianTop, (enclosingCircle.source : enclosingCircle 0 = _) ▸ enclosingCircle_exterior 0⟩

private def exteriorOuterCircle : Path exteriorOuterPoint exteriorOuterPoint where
  toFun t := ⟨enclosingCircle t, enclosingCircle_exterior t⟩
  continuous_toFun := enclosingCircle.continuous.subtype_mk _
  source' := Subtype.ext enclosingCircle.source
  target' := Subtype.ext enclosingCircle.target

/-- The outer circle is the enlarged positive circle about zero. -/
theorem enclosingCircle_as_meridian (t : I) : enclosingCircle t = 48 * meridianCircle 0 t := by
  calc
    enclosingCircle t =
        (((meridianLeft 0).trans (meridianRight 0)).map (continuous_const.mul continuous_id)) t :=
      congrArg (fun γ : Path outerMeridianTop outerMeridianTop ↦ γ t)
        (Path.map_trans (meridianLeft 0) (meridianRight 0) (continuous_const.mul continuous_id)).symm
    _ = 48 * meridianCircle 0 t :=
      congrArg (fun γ : Path (meridianTop 0) (meridianTop 0) ↦ 48 * γ t)
        (meridianCircle_eq_trans 0).symm

private theorem exteriorOuterCircle_degree :
    Circle.degree (exteriorOuterCircle.map stationaryExteriorPhase.continuous) = 1 := by
  let i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let η := (Path.refl i).mul Circle.expLoop
  have hη (t : I) : (η t : ℂ) = enclosingCircle t / ‖enclosingCircle t‖ := by
    rw [norm_enclosingCircle, enclosingCircle_as_meridian]
    change Complex.I * (Circle.expLoop t : ℂ) = _
    rw [Circle.expLoop_apply, Circle.coe_exp]
    change Complex.I * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) =
      48 * (↑(0 : ℝ) + Complex.I / 8 * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)) / 6
    push_cast
    ring
  have he := Circle.degree_eq_of_norm_sub_lt
    (exteriorOuterCircle.map stationaryExteriorPhase.continuous) η
    (z := fun t ↦ enclosingCircle t - 1) (w := fun t ↦ enclosingCircle t) (fun _ ↦ rfl) hη
    (fun t ↦ by rw [sub_sub_cancel_left, norm_neg, norm_one, norm_enclosingCircle]; norm_num)
  rw [he]
  simp [η, Circle.degree_expLoop]

/-- The marked basepoint is the upper left corner of the two base marks. -/
theorem projectedBasepoint_val : projectedBasepoint.val = wUL := by
  change (ptA (fiberBase, wUL)).proj = wUL
  rw [ptA_of_mem ⟨fiberBase_notMem, wUL_mem⟩]
  rfl

private abbrev exteriorZMark : ExteriorProduct := (exteriorOuterPoint, projectedBasepoint)

private def exteriorZMeridian : Path exteriorZMark exteriorZMark :=
  exteriorOuterCircle.symm.prod (Path.refl projectedBasepoint)

private def exteriorZLegB : Path exteriorZMark exteriorZMark :=
  (Path.refl exteriorOuterPoint).prod projectedLoopB

private def exteriorZLegC : Path exteriorZMark exteriorZMark :=
  (Path.refl exteriorOuterPoint).prod projectedLoopC

private def exteriorZCandidate : Path exteriorZMark exteriorZMark :=
  fixedHoleTwiceAround exteriorZMeridian exteriorZLegB exteriorZLegC

/-- A continuous map preserves a loop with its basing tail. -/
theorem path_map_basedLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x p : X} (τ : Path x p) (γ : Path p p) (f : C(X,Y)) :
    (basedLoop τ γ).map f.continuous = basedLoop (τ.map f.continuous) (γ.map f.continuous) := by
  simp only [basedLoop, Path.map_trans, Path.map_symm]

/-- Changing the basing path leaves the projected circle degree unchanged. -/
theorem degree_basedLoop_map {X : Type} [TopologicalSpace X] {x p : X} (τ : Path x p)
    (γ : Path p p) (f : C(X, Circle)) :
    Circle.degree ((basedLoop τ γ).map f.continuous) = Circle.degree (γ.map f.continuous) := by
  rw [path_map_basedLoop τ γ f]
  apply (Circle.degree_eq_of_homotopic (Path.Homotopic.trans_assoc _ _ _)).trans
  simpa [basedLoop, Path.symm_symm] using
    Circle.degree_symm_trans_trans (γ.map f.continuous) (τ.map f.continuous).symm

private def exteriorFiberPhase : C(ExteriorProduct, Circle) :=
  stationaryExteriorPhase.comp ContinuousMap.fst

private def exteriorBasePhase (c : ℂ) (hc : c = 0 ∨ c = 1) : C(ExteriorProduct, Circle) :=
  (basePuncturePhase c hc).comp ContinuousMap.snd

private theorem degree_fixedHole_product (γ δ ε : Path exteriorZMark exteriorZMark)
    (f : C(ExteriorProduct, Circle)) :
    Circle.degree ((fixedHoleTwiceAround γ δ ε).map f.continuous) =
      Circle.degree (γ.map f.continuous) -
        2 * (Circle.degree (δ.map f.continuous) + Circle.degree (ε.map f.continuous)) := by
  simp only [fixedHoleTwiceAround, Path.map_trans, ← Path.map_symm, Circle.degree_trans, Circle.degree_symm]
  ring

private theorem exteriorZCandidate_degree_fiber :
    Circle.degree (exteriorZCandidate.map exteriorFiberPhase.continuous) = -1 := by
  unfold exteriorZCandidate
  rw [degree_fixedHole_product]
  change Circle.degree ((exteriorOuterCircle.map stationaryExteriorPhase.continuous).symm) -
    2 * (Circle.degree (Path.refl (stationaryExteriorPhase exteriorOuterPoint)) +
      Circle.degree (Path.refl (stationaryExteriorPhase exteriorOuterPoint))) = -1
  simp only [Circle.degree_symm, exteriorOuterCircle_degree, Circle.degree_refl]
  norm_num

private theorem exteriorZCandidate_degree_B :
    Circle.degree (exteriorZCandidate.map (exteriorBasePhase 0 (.inl rfl)).continuous) = -2 := by
  unfold exteriorZCandidate
  rw [degree_fixedHole_product]
  change Circle.degree (Path.refl (basePuncturePhase 0 (.inl rfl) projectedBasepoint)) -
    2 * (Circle.degree (projectedLoopB.map (basePuncturePhase 0 (.inl rfl)).continuous) +
      Circle.degree (projectedLoopC.map (basePuncturePhase 0 (.inl rfl)).continuous)) = -2
  simp [projectedLoopB_degree_B, projectedLoopC_degree_B]

private theorem exteriorZCandidate_degree_C :
    Circle.degree (exteriorZCandidate.map (exteriorBasePhase 1 (.inr rfl)).continuous) = -2 := by
  unfold exteriorZCandidate
  rw [degree_fixedHole_product]
  change Circle.degree (Path.refl (basePuncturePhase 1 (.inr rfl) projectedBasepoint)) -
    2 * (Circle.degree (projectedLoopB.map (basePuncturePhase 1 (.inr rfl)).continuous) +
      Circle.degree (projectedLoopC.map (basePuncturePhase 1 (.inr rfl)).continuous)) = -2
  simp [projectedLoopB_degree_C, projectedLoopC_degree_C]

private theorem exteriorZMark_bundle :
    stationaryExteriorMap exteriorZMark = ptA (outerMeridianTop, wUL) := by
  have h := stationaryExteriorMap_A (exteriorOuterPoint, projectedBasepoint)
    (projectedBasepoint_val.symm ▸ wUL_mem)
  exact h.trans (congrArg (fun w ↦ ptA (outerMeridianTop, w)) projectedBasepoint_val)

private theorem exteriorZMeridian_apply (t : I) :
    stationaryExteriorMap (exteriorZMeridian t) =
      (fibA enclosingCircle enclosingCircle_notMem wUL_mem).symm t := by
  have h := stationaryExteriorMap_A (exteriorOuterCircle.symm t, projectedBasepoint)
    (projectedBasepoint_val.symm ▸ wUL_mem)
  exact h.trans (congrArg (fun w ↦ ptA (enclosingCircle.symm t, w)) projectedBasepoint_val)

private theorem exteriorAt_A {w : ℂ} (h : w ∈ baseA) (f : StationaryExteriorFiber) :
    stationaryExteriorMap (f, bundleBaseProjection (ptA (fiberBase, w))) = ptA (f.val, w) := by
  have he : (bundleBaseProjection (ptA (fiberBase, w))).val = w := by
    change (ptA (fiberBase, w)).proj = w
    rw [ptA_of_mem ⟨fiberBase_notMem, h⟩]
    rfl
  rw [stationaryExteriorMap_A _ (show (bundleBaseProjection (ptA (fiberBase, w))).val ∈ baseA from
    he.symm ▸ h), he]

private theorem exteriorAt_B {w : ℂ} (h : w ∈ baseB) (f : StationaryExteriorFiber) :
    stationaryExteriorMap (f, bundleBaseProjection (ptB (fiberBase, w))) = ptB (f.val, w) := by
  have he : (bundleBaseProjection (ptB (fiberBase, w))).val = w := by
    change (ptB (fiberBase, w)).proj = w
    rw [ptB_of_mem ⟨fiberBase_notMem, h⟩]
    rfl
  rw [stationaryExteriorMap_B _ (show (bundleBaseProjection (ptB (fiberBase, w))).val ∈ baseB from
    he.symm ▸ h), he]

private theorem exteriorZLegB_apply (t : I) :
    stationaryExteriorMap (exteriorZLegB t) =
      loopBAt outerMeridianTop_notMem outerMeridianTop_halfTwist t := by
  change stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection (loopB t)) = _
  unfold loopB loopBAt
  refine trans_pointwise (fun p ↦ stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection p)) id
    (fun s ↦ ?_) (fun s ↦ exteriorAt_A (segB₃_mem s) _) t
  exact trans_pointwise (fun p ↦ stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection p)) id
    (fun u ↦ exteriorAt_B (segB₁_mem u) _) (fun u ↦ exteriorAt_A (segB₂_mem u) _) s

private theorem exteriorZLegC_apply (t : I) :
    stationaryExteriorMap (exteriorZLegC t) =
      loopCAt outerMeridianTop_notMem outerMeridianTop_fullTwist t := by
  change stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection (loopC t)) = _
  unfold loopC loopCAt
  refine trans_pointwise (fun p ↦ stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection p)) id
    (fun s ↦ ?_) (fun s ↦ exteriorAt_A (segC₃_mem s) _) t
  exact trans_pointwise (fun p ↦ stationaryExteriorMap (exteriorOuterPoint, bundleBaseProjection p)) id
    (fun u ↦ exteriorAt_A (segC₁_mem u) _) (fun u ↦ exteriorAt_B (segC₂_mem u) _) s

private theorem exteriorZCandidate_apply (t : I) :
    stationaryExteriorMap (exteriorZCandidate t) = fixedHoleZTrack t := by
  unfold exteriorZCandidate fixedHoleZTrack fixedHoleTwiceAround
  refine trans_pointwise stationaryExteriorMap id exteriorZMeridian_apply (fun s ↦ ?_) t
  have h (u : I) := trans_pointwise stationaryExteriorMap id exteriorZLegB_apply exteriorZLegC_apply
    (unitInterval.symm u)
  exact trans_pointwise stationaryExteriorMap id h h s

/-- Changing basepoint along two successive paths agrees with their concatenation. -/
theorem basedLoop_nested_exterior {X : Type} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z) (γ : Path z z) :
    (basedLoop α (basedLoop β γ)).Homotopic (basedLoop (α.trans β) γ) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The integral homology class of a geometric loop is independent of its basing tail. -/
theorem oLoopClass_based_independent {a : OSpace} (α β : Path oBase a) (γ : Path a a) :
    oLoopClass (basedLoop α γ) = oLoopClass (basedLoop β γ) := by
  let basing := α.trans β.symm
  have he : (basedLoop basing (basedLoop β γ)).Homotopic (basedLoop α γ) := by
    apply (basedLoop_nested_exterior basing β γ).trans
    rw [← Path.Homotopic.Quotient.eq]
    simp [basing, basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, quotient_symm_trans_cancel]
  calc
    oLoopClass (basedLoop α γ) = oLoopClass (basedLoop basing (basedLoop β γ)) :=
      congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq he.symm)
    _ = oLoopClass (basedLoop β γ) := by simp [basedLoop]

private theorem exteriorOrbitBase_degree {R : ℝ} (p : AEndFarModel R)
    (F : C(AEndFarModel R, ExteriorProduct)) (hbase : ∀ q, (F q).2.val = q.val.val.2)
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    Circle.degree ((((aEndFarOrbit p).map F.continuous).map (exteriorBasePhase c hc).continuous)) = -2 := by
  have hcn : ‖c‖ ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  refine (Circle.degree_congr _ _ (fun t ↦ ?_)).trans (aEndOrbitBase_degree p.val c hcn)
  apply Circle.ext
  change PantsShear.phase ((F (aEndFarOrbit p t)).2.val - c) =
    PantsShear.phase (aEndOrbitBase p.val t - c)
  rw [hbase]
  have h := aEndModelInBundle_proj (aEndRegularOrbit p.val t)
  exact congrArg (fun z : ℂ ↦ PantsShear.phase (z - c)) h.symm

private theorem exteriorZCandidate_class (β : Path oBase (exteriorInCore exteriorZMark))
    (hβ : ∀ t, β t = bundleInclusion (fixedHoleZTail t)) :
    oLoopClass (basedLoop β (exteriorZCandidate.map exteriorInCore.continuous)) =
      oLoopClass oLoopAEndCandidate := by
  apply congrArg oLoopClass
  apply Path.ext
  funext t
  let j := bundleInclusion
  have h (u : I) : exteriorInCore (exteriorZCandidate u) = j (fixedHoleZTrack u) :=
    congrArg j (exteriorZCandidate_apply u)
  refine trans_pointwise id j
    (α := β.trans (exteriorZCandidate.map exteriorInCore.continuous)) (β := β.symm)
    (α' := fixedHoleZTail.trans fixedHoleZTrack) (β' := fixedHoleZTail.symm)
    (fun s ↦ ?_) (fun s ↦ hβ (unitInterval.symm s)) t
  exact trans_pointwise id j (α := β) (β := exteriorZCandidate.map exteriorInCore.continuous)
    (α' := fixedHoleZTail) (β' := fixedHoleZTrack) hβ h s

private theorem exists_aEndOrbit_candidate_class :
    ∃ (p : aEndModelRegion) (β : Path oBase (aEndModelInCore p)),
      oLoopClass (basedLoop β ((aEndRegularOrbit p).map aEndModelInCore.continuous)) =
        oLoopClass oLoopAEndCandidate := by
  obtain ⟨R, hR, p, F, hw, hbase, hcore, hfiber⟩ := aEndOrbit_farFiber_degree
  change C(AEndFarModel R, ExteriorProduct) at F
  let : PathConnectedSpace BundleBasePants := by
    change PathConnectedSpace ↥PantsShear.pants
    exact BarAttachment.pantsPathConnected
  let τ : Path exteriorZMark (F p) :=
    PathConnectedSpace.somePath (X := ExteriorProduct) exteriorZMark (F p)
  let γ := (aEndFarOrbit p).map F.continuous
  let γ' := basedLoop τ γ
  have hb := exteriorOrbitBase_degree p F hbase 0 (.inl rfl)
  have hc := exteriorOrbitBase_degree p F hbase 1 (.inr rfl)
  have hF : Circle.degree (γ'.map exteriorFiberPhase.continuous) =
      Circle.degree (exteriorZCandidate.map exteriorFiberPhase.continuous) := by
    dsimp only [γ']
    rw [degree_basedLoop_map, exteriorZCandidate_degree_fiber]
    have he : (γ.map exteriorFiberPhase.continuous) =
        (aEndFarOrbit p).map (stationaryExteriorPhase.continuous.comp
          (continuous_fst.comp F.continuous)) := by apply Path.ext; rfl
    rw [he]
    exact hfiber
  have hB : Circle.degree (γ'.map (exteriorBasePhase 0 (.inl rfl)).continuous) =
      Circle.degree (exteriorZCandidate.map (exteriorBasePhase 0 (.inl rfl)).continuous) := by
    dsimp only [γ']
    rw [degree_basedLoop_map, exteriorZCandidate_degree_B]
    exact hb
  have hC : Circle.degree (γ'.map (exteriorBasePhase 1 (.inr rfl)).continuous) =
      Circle.degree (exteriorZCandidate.map (exteriorBasePhase 1 (.inr rfl)).continuous) := by
    dsimp only [γ']
    rw [degree_basedLoop_map, exteriorZCandidate_degree_C]
    exact hc
  have htail : exteriorInCore exteriorZMark = bundleInclusion (ptA (outerMeridianTop,wUL)) :=
    congrArg bundleInclusion exteriorZMark_bundle
  let β₀ : Path oBase (exteriorInCore (exteriorOuterPoint, projectedBasepoint)) :=
    (fixedHoleZTail.map bundleInclusion.continuous).cast rfl htail
  have hclass := (exteriorProduct_same_class exteriorOuterPoint β₀ γ' exteriorZCandidate hF hB hC).trans
    (exteriorZCandidate_class β₀ (fun _ ↦ rfl))
  have he (q : AEndFarModel R) : exteriorInCore (F q) = aEndModelInCore q.val := by
    rw [aEndModelInCore_eq]
    exact congrArg bundleInclusion (hcore q)
  let β := (β₀.trans (τ.map exteriorInCore.continuous)).cast rfl (he p).symm
  refine ⟨p.val, β, ?_⟩
  dsimp only [γ'] at hclass
  rw [path_map_basedLoop τ γ exteriorInCore] at hclass
  have hnested := basedLoop_nested_exterior β₀ (τ.map exteriorInCore.continuous)
    (γ.map exteriorInCore.continuous)
  have hh : oLoopClass _ = oLoopClass _ :=
    congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq hnested)
  rw [hh] at hclass
  have hγ (t : I) : (γ.map exteriorInCore.continuous) t =
      ((aEndRegularOrbit p.val).map aEndModelInCore.continuous) t := he (aEndFarOrbit p t)
  have he' : basedLoop (β₀.trans (τ.map exteriorInCore.continuous)) (γ.map exteriorInCore.continuous) =
      basedLoop β ((aEndRegularOrbit p.val).map aEndModelInCore.continuous) := by
    apply Path.ext
    funext t
    let α := β₀.trans (τ.map exteriorInCore.continuous)
    let h := γ.map exteriorInCore.continuous
    let h' := (aEndRegularOrbit p.val).map aEndModelInCore.continuous
    refine trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := α.trans h) (β := α.symm) (α' := β.trans h') (β' := β.symm) (fun s ↦ ?_)
      (fun _ ↦ rfl) t
    exact trans_pointwise (id : OSpace → OSpace) (id : OSpace → OSpace)
      (α := α) (β := h) (α' := β) (β' := h') (fun _ ↦ rfl) hγ s
  rw [he'] at hclass
  exact hclass

/-- Every positive regular A-end orbit represents the actual Table 1 class
in integral singular homology, with any basing path into the core
(X l.492–504, 525–535, 587). -/
theorem aEndRegularOrbit_tableOne (p : aEndModelRegion) (β : Path oBase (aEndModelInCore p)) :
    oLoopClass (basedLoop β ((aEndRegularOrbit p).map aEndModelInCore.continuous)) =
      tableOneImage 3 := by
  obtain ⟨q, α, hq⟩ := exists_aEndOrbit_candidate_class
  let : PathConnectedSpace aEndModelRegion := aEndModelRegion_pathConnected
  let connector : Path q p := PathConnectedSpace.somePath q p
  rw [oLoopClass_based_independent β (α.trans (connector.map aEndModelInCore.continuous)),
    aEndRegularOrbit_coreClass_transport connector α, hq]
  exact tableOneCoreImages.2.2.2.1.symm

/-- Exterior loops with the same three windings have the same based class in the
core, even when their initial points and basing paths differ. -/
theorem exteriorProduct_same_class_of_degrees {p q : StationaryExteriorFiber × BundleBasePants}
    (γ : Path p p) (δ : Path q q)
    (α : Path oBase (bundleInclusion (stationaryExteriorMap p)))
    (β : Path oBase (bundleInclusion (stationaryExteriorMap q)))
    (hF : Circle.degree (γ.map (stationaryExteriorPhase.continuous.comp continuous_fst)) =
      Circle.degree (δ.map (stationaryExteriorPhase.continuous.comp continuous_fst)))
    (hB : Circle.degree (γ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 0 (.inl rfl)).continuous.comp continuous_snd)))
    (hC : Circle.degree (γ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd)) =
      Circle.degree (δ.map ((basePuncturePhase 1 (.inr rfl)).continuous.comp continuous_snd))) :
    oLoopClass (basedLoop α (γ.map (bundleInclusion.comp stationaryExteriorMap).continuous)) =
      oLoopClass (basedLoop β (δ.map (bundleInclusion.comp stationaryExteriorMap).continuous)) := by
  let : PathConnectedSpace BundleBasePants := BarAttachment.pantsPathConnected
  let c : Path oBase (exteriorInCore exteriorZMark) :=
    (fixedHoleZTail.map bundleInclusion.continuous).cast rfl (congrArg bundleInclusion exteriorZMark_bundle)
  let connect (e : ExteriorProduct) := PathConnectedSpace.somePath (X := ExteriorProduct) exteriorZMark e
  have move {e : ExteriorProduct} (η : Path e e) (b : Path oBase (exteriorInCore e)) :
      oLoopClass (basedLoop c ((basedLoop (connect e) η).map exteriorInCore.continuous)) =
        oLoopClass (basedLoop b (η.map exteriorInCore.continuous)) := by
    rw [path_map_basedLoop]
    exact (congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq
      (basedLoop_nested_exterior c ((connect e).map exteriorInCore.continuous) _))).trans
      (oLoopClass_based_independent _ b _)
  refine (move γ α).symm.trans (Eq.trans ?_ (move δ β))
  apply exteriorProduct_same_class
  · exact (degree_basedLoop_map (connect p) γ exteriorFiberPhase).trans (hF.trans (degree_basedLoop_map (connect q) δ exteriorFiberPhase).symm)
  · exact (degree_basedLoop_map (connect p) γ (exteriorBasePhase 0 (.inl rfl))).trans
      (hB.trans (degree_basedLoop_map (connect q) δ (exteriorBasePhase 0 (.inl rfl))).symm)
  · exact (degree_basedLoop_map (connect p) γ (exteriorBasePhase 1 (.inr rfl))).trans
      (hC.trans (degree_basedLoop_map (connect q) δ (exteriorBasePhase 1 (.inr rfl))).symm)

end ExoticS4.KnotBar
