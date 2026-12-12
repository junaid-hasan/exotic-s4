import ExoticS4.Paper.Manifold.SatelliteSmoothTube
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Orientation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orientation

/-!
# Oriented smooth tubes for the satellite knots

The larger open disc chart has nonsingular differential at the core. Reflecting
the normal disc if necessary makes the meridian positive for the chosen sphere
orientation, while preserving the ambient support and the parametrized core.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric Complex
open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace ExoticS4.KnotBar.Satellite.NormalFraming

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private abbrev E := EuclideanSpace ℝ (Fin 4)

private def scaleDisc (r : ℝ) (hr : 0 < r) : ℂ ≃ₘ[ℝ] ℂ where
  toFun z := r • z
  invFun z := r⁻¹ • z
  left_inv z := by simp [hr.ne']
  right_inv z := by simp [hr.ne']
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun z : ℂ ↦ r • z) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun z : ℂ ↦ r⁻¹ • z) by fun_prop).contMDiff

private def coreCoordinates (r : ℝ) (v : ℂ × ℝ) : Circle × ℂ := (Circle.exp v.2, r • v.1)

private theorem coreCoordinates_local (r : ℝ) (hr : 0 < r) (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (coreCoordinates r) (0,t) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ((Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ℂ ℝ ∞).isLocalDiffeomorph ((0,t) : ℂ × ℝ)).comp
    (hg := (isLocalDiffeomorphAt_circleExp (n := ∞) t).prodMap ((scaleDisc r hr).isLocalDiffeomorph 0))

/-- Given a smooth parametrization of a solid torus, it has a smooth local diffeomorphism germ in a
complex normal coordinate and a positive real core coordinate at any real lift of the longitude
(X, lines 947–961). -/
theorem exists_core_germ_at {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ) (t : ℝ) :
    ∃ G : ℂ × ℝ → CompanionSphere,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G (0,t) ∧
      SolidTorus.coreReading (fun q ↦ (Φ q : E)) =ᶠ[𝓝 (0,t)] fun v ↦ (G v : E) := by
  obtain ⟨δ,hδ,V,e,he⟩ := h
  let k := coreCoordinates (δ/2)
  have hk := coreCoordinates_local (δ/2) (by positivity) t
  have h0 : k (0,t) ∈ discDomain δ := by change ‖(δ/2) • (0 : ℂ)‖ < δ; simpa using hδ
  let q : discDomain δ := ⟨k (0,t),h0⟩
  have hι := isLocalDiffeomorph_subtype_val (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (n := ∞) q
  let g := hι.localInverse
  let j : discDomain δ → CompanionSphere := fun x ↦ (e x).val
  have hj : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ j := fun x ↦
    (e.isLocalDiffeomorph x).comp (hg := isLocalDiffeomorph_subtype_val (e x))
  refine ⟨j ∘ g ∘ k,(hk.comp (hg := hι.localInverse_isLocalDiffeomorphAt)).comp (hg := hj _),?_⟩
  have hr := hι.localInverse_eventuallyEq_right.comp_tendsto
    (show ContinuousAt k (0,t) from hk.contMDiffAt.continuousAt)
  have hb : {v : ℂ × ℝ | ‖v.1‖ < 1} ∈ 𝓝 ((0,t) : ℂ × ℝ) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds (by simp)
  filter_upwards [hr,hb] with v hv hw
  rw [SolidTorus.coreReading_of_norm_le _ (le_of_lt hw),he]
  exact congrArg (fun x ↦ (j x : E)) (Subtype.ext hv.symm)

/-- Given a smooth parametrization of a solid torus, it has a smooth local diffeomorphism germ in a
complex normal coordinate and a positive real core coordinate at longitude one
(X, lines 947–961). -/
theorem exists_core_germ {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ) :
    ∃ G : ℂ × ℝ → CompanionSphere,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G 0 ∧
      SolidTorus.coreReading (fun q ↦ (Φ q : E)) =ᶠ[𝓝 0] fun v ↦ (G v : E) :=
  exists_core_germ_at h 0

private theorem core_sign {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ)
    (o : Orientation ℝ E (Fin 4)) : IsOrientationPreservingAtCore Φ o ∨
      IsOrientationPreservingAtCore (Φ ∘ SolidTorus.conjDisc) o := by
  obtain ⟨G,hG,hr⟩ := exists_core_germ h
  let g : ℂ × ℝ → E := fun v ↦ (G v : E)
  let L := fderiv ℝ g 0
  have hd := hG.contMDiffAt.mdifferentiableAt (by simp)
  have hc := (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiable (by simp) (G 0)
  have hL : HasFDerivAt g L 0 := (mdifferentiableAt_iff_differentiableAt.mp (hc.comp 0 hd)).hasFDerivAt
  have hbase : (Φ (0,1) : E) = g 0 := (SolidTorus.coreReading_zero _).symm.trans hr.eq_of_nhds
  have hinj : Injective L := by
    have hi : Injective (mvfderiv 𝓘(ℝ, ℂ × ℝ) (((↑) : CompanionSphere → E) ∘ G) 0) := by
      rw [mvfderiv_comp _ hc hd]
      exact (injective_mvfderiv_subtypeVal_sphere (G 0)).comp (hG.isInvertible_mfderiv (by simp)).injective
    rw [mvfderiv_eq_fderiv] at hi
    exact hi
  have hframe : LinearIndependent ℝ ![L (1,0), L (I,0), L (0,1)] := by
    convert Complex.linearIndependent_one_zero_I_zero_zero_one.map' (L : ℂ × ℝ →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.2 hinj) using 1
    ext i
    fin_cases i <;> simp
  have horth (v) : ⟪(Φ (0,1) : E), L v⟫ = 0 := by
    rw [hbase]
    exact IsLocalExtr.inner_fderiv_eq_zero (ψ := g) (w := 0)
      (isLocalExtr_const.congr (.of_forall fun x ↦ (norm_eq_of_mem_sphere (G x)).symm)) _
  have hn : o.volumeForm ![(Φ (0,1) : E),L (1,0),L (I,0),L (0,1)] ≠ 0 :=
    Orientation.volumeForm_apply_ne_zero_iff.2 (hframe.finCons_of_inner_eq_zero
      (ne_zero_of_mem_unit_sphere _) fun i ↦ by fin_cases i <;> exact horth _)
  have hread := hL.congr_of_eventuallyEq hr
  rcases hn.lt_or_gt with hneg | hpos
  · exact Or.inr (isOrientationPreservingAtCore_comp_conjDisc_iff.2
      (isOrientationPreservingAtCore_neg_iff.2 ⟨L,hread,hneg⟩))
  · exact Or.inl ⟨L,hread,hpos⟩

private def reflectDisc (δ : ℝ) (q : discDomain δ) : discDomain δ :=
  ⟨(q.val.1,conj q.val.2),by change ‖conj q.val.2‖ < δ; rw [norm_conj]; exact q.property⟩

private theorem reflectDisc_smooth (δ : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (reflectDisc δ) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff (discDomain δ) _).1
  exact ((contMDiff_fst.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)).comp contMDiff_subtypeVal)

private def reflectDiscDiffeomorph (δ : ℝ) :
    (discDomain δ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ),(𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (discDomain δ) where
  toFun := reflectDisc δ
  invFun := reflectDisc δ
  left_inv _ := Subtype.ext (Prod.ext rfl (conj_conj _))
  right_inv _ := Subtype.ext (Prod.ext rfl (conj_conj _))
  contMDiff_toFun := reflectDisc_smooth δ
  contMDiff_invFun := reflectDisc_smooth δ

/-- Reflecting the closed normal disc extends across the larger smooth tube chart. -/
theorem SmoothParametrization.comp_conjDisc {Φ : SolidTorus → CompanionSphere} (h : SmoothParametrization Φ) :
    SmoothParametrization (Φ ∘ SolidTorus.conjDisc) := by
  obtain ⟨δ,hδ,V,e,he⟩ := h
  refine ⟨δ,hδ,V,(reflectDiscDiffeomorph δ).trans e,fun q ↦ (he _).trans ?_⟩
  apply congrArg (fun x ↦ (e x).val)
  apply Subtype.ext
  exact Prod.ext rfl (map_smul Complex.conjCLE (δ/2) (q.1 : ℂ)).symm

/-- Inside any prescribed ambient neighborhood, a parametrized sphere knot has a smooth
compact solid torus whose meridian is positive for the given sphere orientation. -/
theorem exists_oriented_smoothSolidTorus (K : SmoothCircleEmbedding (𝓡 3) CompanionSphere)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4))
    (U : Set CompanionSphere) (hU : U ∈ 𝓝ˢ (range K)) :
    ∃ Φ : SolidTorus → CompanionSphere, IsSolidTorusNeighborhood K Φ ∧
      (IsOrientationPreservingAtCore Φ o ∧ SmoothParametrization Φ) ∧ range Φ ⊆ U := by
  obtain ⟨Φ,hΦ,hs,hsub⟩ := exists_smoothSolidTorus K U hU
  rcases core_sign hs o with hp | hn
  · exact ⟨Φ,hΦ,⟨hp,hs⟩,hsub⟩
  · exact ⟨Φ ∘ SolidTorus.conjDisc,hΦ.comp_conjDisc,⟨hn,hs.comp_conjDisc⟩,
      (range_comp_subset_range _ _).trans hsub⟩

/-- The oriented four-plat neighborhood selection admits disjoint smooth representatives
with the two prescribed parametrized cores. -/
theorem exists_fourPlat_orientedSmoothTubes :
    ∃ Φ : Fin 2 → SolidTorus → CompanionSphere,
      IsSolidTorusLinkNeighborhood (fun i ↦ FourPlat.link i) Φ ∧
      ∀ i, IsOrientationPreservingAtCore (Φ i) FourPlat.ambientOrientation ∧ SmoothParametrization (Φ i) :=
  exists_isSolidTorusLinkNeighborhood_and_of_forall_nhdsSet FourPlat.link.pairwiseDisjoint_range
    fun i U hU ↦ exists_oriented_smoothSolidTorus (FourPlat.link i) FourPlat.ambientOrientation U hU

/-- The oriented peripheral neighborhood of a companion admits smooth representatives
inside its given regular normal tube. -/
theorem exists_companion_orientedSmoothTube (p : ℕ) (hp : Odd p) :
    ∃ Φ : SolidTorus → CompanionSphere, IsSolidTorusNeighborhood (companionKnot p hp) Φ ∧
      (IsOrientationPreservingAtCore Φ NormalCompanionTube.ambientOrientation ∧ SmoothParametrization Φ) ∧
      range Φ ⊆ {x | (companionTube (companionKnot p hp)).equation x < 0} :=
  exists_oriented_smoothSolidTorus (companionKnot p hp) NormalCompanionTube.ambientOrientation _
    ((isOpen_lt (companionTube (companionKnot p hp)).equation.contMDiff.continuous continuous_const).mem_nhdsSet.mpr
      (range_subset_iff.mpr (companionTube (companionKnot p hp)).equation_knot_neg))

end ExoticS4.KnotBar.Satellite.NormalFraming
