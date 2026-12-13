import ExoticS4.Paper.Manifold.FourPlatSurvivingParallel
import ExoticS4.Paper.Manifold.FourPlatExteriorRetract
import ExoticS4.Paper.Manifold.FourPlatCrossingSlope
import ExoticS4.Paper.Manifold.SatelliteDrilledTube
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The preferred parallel of the surviving four-plat component

For a sufficiently small positive displacement, the shifted parallel lies in the
actual half-radius tube. Its projection has core degree one. Its contraction after
forgetting the crossing circle determines the preferred slope in the original
compact boundary coordinates
(X §3.1, lines 947–961 and 1013–1014).
-/

open TauCeti Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open MarkedSatellite.DrilledTube (knotTube knotTube_isNeighborhood longitudeWinding)
open TauCeti.IsSolidTorusLinkNeighborhood

private abbrev SphereThree := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def parallelSphere : C(ℝ × Circle, SphereThree) :=
  (⟨chart, chart_embedding.isEmbedding.continuous⟩ : C(ℂ × ℝ, SphereThree)).comp
    survivingParallelChart

private theorem parallelSphere_zero (z : Circle) : parallelSphere (0, z) = link 0 z := by
  change chart (survivingParallelChart (0, z)) = chart (strand z)
  rw [survivingParallelChart_zero]

private abbrev ParallelInTube (ε : ℝ) :=
  ∀ s ∈ Icc 0 ε, ∀ z : Circle,
    parallelSphere (s, z) ∈ knotTube '' {v | ‖(v.1 : ℂ)‖ < 1}

private theorem exists_survivingParallel_inTube {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ε < R ∧ (∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) ∧
      ParallelInTube ε := by
  let U : Set SphereThree := knotTube '' {v | ‖(v.1 : ℂ)‖ < 1}
  have hU : IsOpen U := knotTube_isNeighborhood.isOpen_image
  have h₀ : ({0} : Set ℝ) ×ˢ (univ : Set Circle) ⊆ parallelSphere ⁻¹' U := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    have e : s = 0 := hs
    subst s
    change parallelSphere (0, z) ∈ U
    rw [parallelSphere_zero]
    exact knotTube_isNeighborhood.range_subset_image (mem_range_self z)
  obtain ⟨A, B, hA, _, hAz, hBz, hAB⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hU.preimage parallelSphere.continuous) h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA 0 (hAz (mem_singleton 0))
  obtain ⟨D, hD, hDmem⟩ := exists_survivingParallelChart_mem
  let ε := min R (min δ D) / 2
  have hmin : 0 < min R (min δ D) := lt_min hR (lt_min hδ hD)
  have hε : 0 < ε := half_pos hmin
  have hs : ε < min R (min δ D) := half_lt_self hmin
  have he : ε < min δ D := hs.trans_le (min_le_right _ _)
  refine ⟨ε, hε, hs.trans_le (min_le_left _ _), hDmem ε ⟨hε, he.trans_le (min_le_right _ _)⟩, ?_⟩
  intro s hs z
  have hS : s ∈ Metric.ball (0 : ℝ) δ := by
    simpa [mem_ball, Real.dist_eq, abs_of_nonneg hs.1] using
      hs.2.trans_lt (he.trans_le (min_le_left _ _))
  exact hAB ⟨hball hS, hBz (mem_univ z)⟩

private theorem scaled_mem (ε : ℝ) (hε : 0 ≤ ε) (t : I) : t.val * ε ∈ Icc 0 ε :=
  ⟨mul_nonneg t.property.1 hε, mul_le_of_le_one_left hε t.property.2⟩

private def parallelTubeParameters (ε : ℝ) (hε : 0 ≤ ε) (ht : ParallelInTube ε) :
    C(I × Circle, SolidTorus) :=
  let e := knotTube_isNeighborhood.isEmbedding.toHomeomorph
  e.symm.toContinuousMap.comp
    ⟨fun p ↦ ⟨parallelSphere (p.1.val * ε, p.2),
      image_subset_range _ _ (ht _ (scaled_mem ε hε p.1) p.2)⟩,
      (parallelSphere.continuous.comp (by fun_prop)).subtype_mk _⟩

private theorem knotTube_parallelTubeParameters (ε : ℝ) (hε : 0 ≤ ε) (ht : ParallelInTube ε)
    (t : I) (z : Circle) :
    knotTube (parallelTubeParameters ε hε ht (t, z)) = parallelSphere (t.val * ε, z) :=
  congrArg Subtype.val (knotTube_isNeighborhood.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨parallelSphere (t.val * ε, z), image_subset_range _ _ (ht _ (scaled_mem ε hε t) z)⟩)

private theorem parallelTubeParameters_zero (ε : ℝ) (hε : 0 ≤ ε) (ht : ParallelInTube ε)
    (z : Circle) : parallelTubeParameters ε hε ht (0, z) = (0, z) := by
  apply knotTube_isNeighborhood.isEmbedding.injective
  rw [knotTube_parallelTubeParameters, knotTube_isNeighborhood.apply_zero]
  change parallelSphere (0 * ε, z) = link 0 z
  rw [zero_mul, parallelSphere_zero]

/-- The surviving component complement in the original sphere (X §3.1, lines 947–961). -/
abbrev SurvivingComplement : Set SphereThree := (range fun z : Circle ↦ link 0 z)ᶜ

/-- Forgetting the crossing circle includes the full link complement in the
complement of the surviving component (X §3.1, lines 947–961). -/
def forgetCrossingComponent : C(LinkComplement, SurvivingComplement) :=
  ContinuousMap.inclusion fun _ h h0 ↦ h (mem_iUnion_of_mem 0 h0)

private def shiftedPlane (ε : ℝ) (hε : ε ≠ 0) : C(ℝ × ℝ, SurvivingComplement) :=
  ⟨fun p ↦ ⟨chart (straightenCoordinates ((p.1 : ℂ) + (ε : ℂ) * Complex.I, p.2)), by
      rintro ⟨z, hz⟩
      have he : chart (strand z) = _ := hz
      have he' := chart_embedding.isEmbedding.injective he
      rw [← straightenCoordinates_circle z] at he'
      have hi := congrArg (fun q : ℂ × ℝ ↦ q.1.im) (straightenCoordinates.injective he')
      exact hε (by simpa using hi.symm)⟩,
    ((chart_embedding.isEmbedding.continuous.comp straightenCoordinates.continuous).comp
      (by fun_prop)).subtype_mk _⟩

/-- Given a nonzero displacement whose parallel avoids both link components,
forgetting the crossing circle makes the loop contract in the plane at complex
imaginary coordinate ε, disjoint from the round strand
(X §3.1, lines 947–961). -/
theorem survivingParallel_forgetCrossing_null (ε : ℝ) (hε : ε ≠ 0)
    (h : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path.Homotopic
      (Circle.expLoop.map ((forgetCrossingComponent.comp (survivingParallel ε h)).continuous))
      (Path.refl _) := by
  let R : C(Circle, ℝ × ℝ) :=
    ⟨fun z ↦ (z.val.re, z.val.im), by fun_prop⟩
  let γ := Circle.expLoop.map R.continuous
  let T := shiftedPlane ε hε
  have hγ := (SimplyConnectedSpace.paths_homotopic γ (Path.refl _)).map T
  have hL : γ.map T.continuous =
      Circle.expLoop.map ((forgetCrossingComponent.comp (survivingParallel ε h)).continuous) :=
    Path.ext rfl
  rw [hL, Path.map_refl] at hγ
  exact hγ

private abbrev survivingBoundaryIncluded : C(Circle × Circle, LinkComplement) :=
  exteriorInComplement.comp (boundaryMap 0)

private theorem survivingBoundaryIncluded_val (z : Circle × Circle) :
    (survivingBoundaryIncluded z).val = knotTube (SolidTorus.boundaryInclusion z) := rfl

private theorem exists_survivingParallel_to_tube_lt {R : ℝ} (hR : 0 < R) :
    ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε < R)
      (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
      (g : C(Circle, Circle × Circle))
      (H : (survivingParallel ε hm).Homotopy (survivingBoundaryIncluded.comp g)),
      (ContinuousMap.snd.comp g).Homotopic (ContinuousMap.id Circle) ∧
      ((Circle.expLoop.map (survivingParallel ε hm).continuous).trans (H.evalAt 1)).Homotopic
        ((H.evalAt 1).trans
          (Circle.expLoop.map (survivingBoundaryIncluded.comp g).continuous)) := by
  obtain ⟨ε, hε, hsmall, hm, ht⟩ := exists_survivingParallel_inTube hR
  let P := parallelTubeParameters ε hε.le ht
  let q : C(Circle, SolidTorus) :=
    P.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id Circle))
  have hq (z : Circle) : knotTube (q z) = (survivingParallel ε hm z).val := by
    change knotTube (parallelTubeParameters ε hε.le ht (1, z)) = parallelSphere (ε, z)
    rw [knotTube_parallelTubeParameters]
    change parallelSphere (1 * ε, z) = _
    rw [one_mul]
  have hn (z : Circle) : (q z).1.val ≠ 0 := by
    intro hz
    have hc := (knotTube_isNeighborhood.apply_mem_range_iff (q z)).mpr hz
    rw [hq] at hc
    exact (survivingParallel ε hm z).property (mem_iUnion_of_mem 0 hc)
  obtain ⟨g, F, hg, h₀, h₁⟩ := tubes_isNeighborhood.comp_halve.tubeFamily_homotopic_boundary 0 q hn
  let H : (survivingParallel ε hm).Homotopy (survivingBoundaryIncluded.comp g) :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := fun z ↦ Subtype.ext ((h₀ z).trans (hq z))
      map_one_left := fun z ↦
        Subtype.ext ((h₁ z).trans (survivingBoundaryIncluded_val (g z)).symm) }
  refine ⟨ε, hε, hsmall, hm, g, H, ?_, Path.Homotopic.map_trans_evalAt H Circle.expLoop⟩
  have hAxis : (ContinuousMap.id Circle).Homotopic (ContinuousMap.snd.comp g) := by
    refine ⟨{
      toFun := fun p ↦ (P p).2
      continuous_toFun := continuous_snd.comp P.continuous
      map_zero_left := fun z ↦ congrArg Prod.snd (parallelTubeParameters_zero ε hε.le ht z)
      map_one_left := fun z ↦ (hg z).symm }⟩
  exact hAxis.symm

/-- A positive small parallel expands radially to the actual surviving boundary torus.
The connector is the radial homotopy evaluated at the positive starting point, and the
boundary projection onto the core circle is homotopic to the identity
(X §3.1, lines 947–961). -/
theorem exists_survivingParallel_to_tube :
    ∃ (ε : ℝ) (_ : 0 < ε)
      (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
      (g : C(Circle, Circle × Circle))
      (H : (survivingParallel ε hm).Homotopy (survivingBoundaryIncluded.comp g)),
      (ContinuousMap.snd.comp g).Homotopic (ContinuousMap.id Circle) ∧
      ((Circle.expLoop.map (survivingParallel ε hm).continuous).trans (H.evalAt 1)).Homotopic
        ((H.evalAt 1).trans
          (Circle.expLoop.map (survivingBoundaryIncluded.comp g).continuous)) := by
  obtain ⟨ε, hε, _, hm, g, H, hAxis, hH⟩ :=
    exists_survivingParallel_to_tube_lt (show 0 < (1 : ℝ) by norm_num)
  exact ⟨ε, hε, hm, g, H, hAxis, hH⟩

private abbrev sphereHOne :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

private abbrev sphereHTwo :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

/-- Given a positive upper bound, a smaller positive shift represents the preferred
longitude of the surviving strand at compact boundary coordinates `(1,1)`, with a connector in
the original spherical link complement (X §3.1, lines 947–961 and 1013–1014). -/
theorem exists_survivingParallel_preferredLongitude_lt {R : ℝ} (hR : 0 < R) :
    ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε < R)
      (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
      (p : Path (survivingParallel ε hm 1) (exteriorInComplement (boundaryMap 0 (1, 1)))),
      ((Circle.expLoop.map (survivingParallel ε hm).continuous).trans p).Homotopic
        (p.trans ((torusCurve longitudeWinding 1).map survivingBoundaryIncluded.continuous)) := by
  obtain ⟨ε, hε, hsmall, hm, g, H, hAxis, hH⟩ := exists_survivingParallel_to_tube_lt hR
  let γ := Circle.expLoop.map g.continuous
  have hγ : Circle.degree (γ.map continuous_snd) = 1 :=
    (Circle.degree_congr _ (Circle.expLoop.map (ContinuousMap.snd.comp g).continuous)
      (fun _ ↦ rfl)).trans (degree_comp_expLoop_homotopic_id hAxis)
  let q : Path (g 1) (1, 1) := PathConnectedSpace.somePath (g 1) (1, 1)
  have hq := crossing_torusCurve_transport γ q
  rw [hγ] at hq
  let n := Circle.degree (γ.map continuous_fst)
  let p := (H.evalAt 1).trans (q.map survivingBoundaryIncluded.continuous)
  have hq' := hq.map survivingBoundaryIncluded
  rw [Path.map_trans, Path.map_trans] at hq'
  have hc : ((Circle.expLoop.map (survivingParallel ε hm).continuous).trans p).Homotopic
      (p.trans ((torusCurve n 1).map survivingBoundaryIncluded.continuous)) :=
    join_basedComparisons (H.evalAt 1) (q.map survivingBoundaryIncluded.continuous) hH hq'
  let α := (Circle.expLoop.map (survivingParallel ε hm).continuous).map
    forgetCrossingComponent.continuous
  let β := ((torusCurve n 1).map survivingBoundaryIncluded.continuous).map
    forgetCrossingComponent.continuous
  let r := p.map forgetCrossingComponent.continuous
  have hforget : (α.trans r).Homotopic (r.trans β) := by
    simpa only [α, β, r, Path.map_trans] using hc.map forgetCrossingComponent
  have hα : α.Homotopic (Path.refl _) := by
    have he : α = Circle.expLoop.map
        ((forgetCrossingComponent.comp (survivingParallel ε hm)).continuous) :=
      Path.ext rfl
    rw [he]
    exact survivingParallel_forgetCrossing_null ε hε.ne' hm
  have hnull := null_of_transported_null r hforget hα
  have hzero := boundaryHomologyMap_eq_zero_of_torusCurve knotTube_isNeighborhood n β hnull
    (fun t ↦ knotTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply (torusCurve n 1 t))
  have hn := (knotTube_isNeighborhood.boundaryHomologyMap_eq_zero_iff sphereHOne sphereHTwo _).mp
    hzero
  rw [FramedBoundaryTorus.coord_torusCurveClass] at hn
  have he : n = longitudeWinding := by
    change n + knotTube_isNeighborhood.framingNumber sphereHOne sphereHTwo * 1 = 0 at hn
    change n = -knotTube_isNeighborhood.framingNumber sphereHOne sphereHTwo
    omega
  rw [he] at hc
  exact ⟨ε, hε, hsmall, hm, p, hc⟩

/-- The positively oriented shifted parallel of the surviving strand represents the
preferred longitude at compact boundary coordinates `(1,1)`, with a connector in
the original spherical link complement (X §3.1, lines 947–961 and 1013–1014). -/
theorem exists_survivingParallel_preferredLongitude :
    ∃ (ε : ℝ) (_ : 0 < ε)
      (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
      (p : Path (survivingParallel ε hm 1) (exteriorInComplement (boundaryMap 0 (1, 1)))),
      ((Circle.expLoop.map (survivingParallel ε hm).continuous).trans p).Homotopic
        (p.trans ((torusCurve longitudeWinding 1).map survivingBoundaryIncluded.continuous)) := by
  obtain ⟨ε, hε, _, hm, p, hl⟩ :=
    exists_survivingParallel_preferredLongitude_lt (show 0 < (1 : ℝ) by norm_num)
  exact ⟨ε, hε, hm, p, hl⟩

end ExoticS4.KnotBar.Satellite.FourPlat
