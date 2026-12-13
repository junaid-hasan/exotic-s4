module

/-
Marked generation of the corner-filled bundle, paper X l.744–745.
-/
public import ExoticS4.Paper.Manifold.OSpaceVanKampen
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic

/-!
# Generation after the corner filling

At the corner overlap, a loop in the filling can contract its disc coordinate while keeping
its annular coordinate. The resulting loop lies in the overlap. Van Kampen therefore makes the
map from the bundle fundamental group surjective (X l.744–745).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology

namespace ExoticS4.KnotBar

private noncomputable def fillProduct :
    C(fillBlock, Metric.ball (0 : ℂ) (1 / 4) × FillAnnulus) where
  toFun p := (⟨p.val.1, by simpa [Metric.mem_ball, dist_zero_right] using p.property.1⟩,
    ⟨p.val.2, p.property.2⟩)
  continuous_toFun := by fun_prop

private theorem fillCoordinates_mem_left (β : FillAnnulus) :
    fillCoordinates (cornerDiscPoint, β) ∈ OpenGlue.leftImage fillGlue := by
  let v : fillBlock := ⟨((cornerDiscPoint : ℂ), (β : ℂ)),
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using cornerDiscPoint.property, β.property⟩⟩
  change OpenGlue.inr fillGlue v ∈ (Set.range (OpenGlue.inl fillGlue))
  rw [← Set.mem_preimage, OpenGlue.inr_preimage_range_inl, fillGlue_target_eq]
  norm_num [v, cornerDiscPoint]

private noncomputable def fillReference : fillBlock :=
  ⟨((cornerDiscPoint : ℂ), (cornerAnnulusPoint : ℂ)),
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using cornerDiscPoint.property,
      cornerAnnulusPoint.property⟩⟩

private noncomputable abbrev fillPoint : OpenGlue fillGlue := cornerOverlapPoint

private theorem fillPath_homotopic_in_left (γ : Path fillReference fillReference) :
    ∃ δ : Path fillPoint fillPoint,
      (γ.map OpenGlue.continuous_inr).Homotopic δ ∧
        ∀ t, δ t ∈ OpenGlue.leftImage fillGlue := by
  refine ⟨fillProductLoop (Path.refl cornerDiscPoint)
    (γ.map (continuous_snd.comp fillProduct.continuous)), ?_, fun t ↦ fillCoordinates_mem_left _⟩
  exact fillProductLoop_homotopic (γ.map (continuous_fst.comp fillProduct.continuous))
    (γ.map (continuous_snd.comp fillProduct.continuous))

private noncomputable abbrev leftMap := FundamentalGroup.map (ContinuousMap.subtypeVal
  (OpenGlue.leftImage fillGlue)) ⟨fillPoint, cornerOverlapPoint_mem.1⟩

private noncomputable abbrev rightMap := FundamentalGroup.map (ContinuousMap.subtypeVal
  (OpenGlue.rightImage fillGlue)) ⟨fillPoint, cornerOverlapPoint_mem.2⟩

private theorem rightMap_range_le_leftMap_range : rightMap.range ≤ leftMap.range := by
  rintro _ ⟨g, rfl⟩
  let e := (OpenGlue.isOpenEmbedding_inr (e := fillGlue)).isEmbedding.toHomeomorph
  let γ : Path (e fillReference) (e fillReference) := Quotient.out (FundamentalGroup.toPath g)
  let γ' : Path fillReference fillReference := (γ.map e.symm.continuous).cast
    (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
  obtain ⟨δ, hδ, hmem⟩ := fillPath_homotopic_in_left γ'
  refine ⟨FundamentalGroup.fromPath (.mk (δ.codRestrict hmem)), ?_⟩
  have hγ : γ'.map OpenGlue.continuous_inr = γ.map continuous_subtypeVal := by
    apply Path.ext
    exact funext fun t ↦ congrArg Subtype.val (e.apply_symm_apply (γ t))
  rw [hγ] at hδ
  have hclass : (Path.Homotopic.Quotient.mk δ) = .mk (γ.map continuous_subtypeVal) :=
    Path.Homotopic.Quotient.eq.2 hδ.symm
  rw [TauCeti.FundamentalGroup.map_fromPath]
  have hrestrict := Path.map_codRestrict (x := ⟨fillPoint, cornerOverlapPoint_mem.1⟩)
    (y := ⟨fillPoint, cornerOverlapPoint_mem.1⟩) δ hmem
  erw [hrestrict, hclass]
  exact (TauCeti.FundamentalGroup.map_fromPath _ _ γ).symm.trans
    (congrArg rightMap (FundamentalGroup.fromPath_mk_out g))

private theorem leftMap_surjective : Function.Surjective leftMap :=
  MonoidHom.range_eq_top.mp <| (sup_eq_left.mpr rightMap_range_le_leftMap_range).symm.trans <|
    TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top
      (OpenGlue.interior_images_cover fillGlue)
      (isPathConnected_range OpenGlue.continuous_inl)
      (isPathConnected_range OpenGlue.continuous_inr) isPathConnected_fillOverlap
      cornerOverlapPoint_mem.1 cornerOverlapPoint_mem.2

/-- The corner filling adds no generator to the bundle group (X l.744–745). The induced map is
surjective at every bundle basepoint, including `bundleBase`. -/
theorem bundleInclusion_fundamentalGroup_surjective (x : BundleSpace) :
    Function.Surjective (FundamentalGroup.map bundleInclusion x) := by
  obtain ⟨x₀, hx₀⟩ := cornerOverlapPoint_mem.1
  refine FundamentalGroup.map_surjective_of_path bundleInclusion
    (PathConnectedSpace.joined x₀ x).somePath ?_
  have unadjust : ∀ {y : OSpace} (hy : bundleInclusion x₀ = y),
      Function.Surjective (FundamentalGroup.mapOfEq bundleInclusion hy) →
        Function.Surjective (FundamentalGroup.map bundleInclusion x₀)
    | _, rfl => fun h ↦ FundamentalGroup.mapOfEq_rfl bundleInclusion ▸ h
  apply unadjust (show bundleInclusion x₀ = cornerOverlapPoint from hx₀)
  intro g
  obtain ⟨k, hk⟩ := leftMap_surjective g
  let e := (OpenGlue.isOpenEmbedding_inl (e := fillGlue)).isEmbedding.toHomeomorph
  let h : e x₀ = ⟨fillPoint, cornerOverlapPoint_mem.1⟩ := Subtype.ext hx₀
  obtain ⟨z, hz⟩ := (FundamentalGroup.homeomorphMulEquivOfEq e h).surjective k
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply] at hz
  refine ⟨z, ?_⟩
  have hcomp := FundamentalGroup.mapOfEq_comp
    (ContinuousMap.subtypeVal (OpenGlue.leftImage fillGlue)) e.toContinuousMap h rfl z
  rw [FundamentalGroup.mapOfEq_rfl] at hcomp
  exact hcomp.symm.trans ((congrArg leftMap hz).trans hk)

end ExoticS4.KnotBar
