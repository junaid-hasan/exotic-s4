import ExoticS4.Paper.Manifold.FourPlatExteriorMarking
import ExoticS4.Paper.Manifold.FourPlatLowerCaps

/-!
# A common compact-exterior marking for the crossing torus

Shrinking the plotted torus into the actual crossing tube and expanding in the
tube coordinates gives one basepoint path for both disk loops (X l.947–958).
-/

open TauCeti Metric Set Topology unitInterval Filter

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def plottedTube : C(ℝ × (Circle × Circle), AmbientSphere) :=
  ⟨fun p ↦ chart (crossingNormalCoord p.1 p.2),
    chart_embedding.contMDiff.continuous.comp crossingNormalCoord_continuous⟩

private def plottedAxis : C(Circle × Circle, Circle) :=
  rotateCrossingParameter.comp ContinuousMap.snd

private theorem plottedTube_zero (q : Circle × Circle) :
    plottedTube (0, q) = link 1 (plottedAxis q) := by
  change chart (crossingNormalCoord 0 q) = chart (crossing (plottedAxis q))
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp [Circle.coe_exp]
  simp [crossingNormalCoord, crossing, plottedAxis, rotateCrossingParameter, hi]

private abbrev EntersTube (r : ℝ) :=
  ∀ s ∈ Icc 0 r, ∀ q : Circle × Circle,
    plottedTube (s, q) ∈ crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}

private theorem plottedTube_near :
    ∃ r ∈ Ioc (0 : ℝ) 1, EntersTube r := by
  let U : Set AmbientSphere := crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}
  have hU : IsOpen U := crossingTube_isNeighborhood.isOpen_image
  have h₀ : ({0} : Set ℝ) ×ˢ (univ : Set (Circle × Circle)) ⊆ plottedTube ⁻¹' U := by
    rintro ⟨s, q⟩ ⟨hs, -⟩
    have he : s = 0 := hs
    subst s
    change plottedTube (0, q) ∈ U
    rw [plottedTube_zero]
    exact crossingTube_isNeighborhood.range_subset_image (mem_range_self _)
  obtain ⟨A, B, hA, _, h1, hTorus, hab⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hU.preimage plottedTube.continuous) h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA 0 (h1 (mem_singleton 0))
  let r := min δ 1 / 2
  have hr : 0 < r := half_pos (lt_min hδ zero_lt_one)
  have hrd : r < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have hr1 : r < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  refine ⟨r, ⟨hr, hr1.le⟩, fun s hs q ↦ hab ⟨hball ?_, hTorus (mem_univ q)⟩⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_lt hrd

private def plottedTubeCoord (r : ℝ) (h : EntersTube r) :
    C(Icc 0 r × (Circle × Circle), SolidTorus) :=
  let e := crossingTube_isNeighborhood.isEmbedding.toHomeomorph
  e.symm.toContinuousMap.comp ⟨fun p ↦ ⟨plottedTube (p.1.val, p.2),
    image_subset_range _ _ (h p.1.val p.1.property p.2)⟩,
    (plottedTube.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩

private theorem crossingTube_plottedTubeCoord (r : ℝ) (h : EntersTube r)
    (p : Icc 0 r × (Circle × Circle)) :
    crossingTube (plottedTubeCoord r h p) = plottedTube (p.1.val, p.2) :=
  congrArg Subtype.val (crossingTube_isNeighborhood.isEmbedding.toHomeomorph
    |>.apply_symm_apply ⟨plottedTube (p.1.val, p.2),
      image_subset_range _ _ (h p.1.val p.1.property p.2)⟩)

private def plottedTorusAt (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    C(Circle × Circle, LinkComplement) :=
  ⟨fun q ↦ ⟨plottedTube (r, q), crossingNormalCoord_mem ⟨r, hr.1.le, hr.2⟩ hr.1 q⟩,
    (plottedTube.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private def plottedShrink (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    crossingPeripheralTorus.Homotopy (plottedTorusAt r hr) := by
  let f (t : I) := 1 - (t : ℝ) * (1 - r)
  have hf (t : I) : f t ∈ Ioc (0 : ℝ) 1 := by
    have h₀ := mul_nonneg t.property.1 (sub_nonneg.mpr hr.2)
    have h₁ := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr hr.2)
    exact ⟨by dsimp [f]; linarith [hr.1], by dsimp [f]; linarith⟩
  let F : C(I × (Circle × Circle), LinkComplement) :=
    ⟨fun p ↦ ⟨plottedTube (f p.1, p.2),
      crossingNormalCoord_mem ⟨f p.1, (hf p.1).1.le, (hf p.1).2⟩ (hf p.1).1 p.2⟩,
      (plottedTube.continuous.comp ((show Continuous f by dsimp [f]; fun_prop).comp
        continuous_fst |>.prodMk continuous_snd)).subtype_mk _⟩
  refine ⟨F, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    change plottedTube (f 0, q) = plottedTube (1, q)
    rw [show f 0 = 1 by simp [f]]
  · intro q
    apply Subtype.ext
    change plottedTube (f 1, q) = plottedTube (r, q)
    rw [show f 1 = r by simp [f]]

private def plottedTorusCoord (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (h : EntersTube r) :
    C(Circle × Circle, SolidTorus) :=
  (plottedTubeCoord r h).comp ⟨fun q ↦ (⟨r, hr.1.le, le_rfl⟩, q),
    continuous_const.prodMk continuous_id⟩

private theorem plottedTorusCoord_ne_zero (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1)
    (h : EntersTube r) (q : Circle × Circle) : (plottedTorusCoord r hr h q).1.val ≠ 0 := by
  intro hn
  have he : plottedTorusCoord r hr h q = (0, (plottedTorusCoord r hr h q).2) := by
    exact Prod.ext (Subtype.ext hn) rfl
  have ht := crossingTube_plottedTubeCoord r h (⟨r, hr.1.le, le_rfl⟩, q)
  change crossingTube (plottedTorusCoord r hr h q) = (plottedTorusAt r hr q).val at ht
  rw [he, crossingTube_isNeighborhood.apply_zero] at ht
  exact (plottedTorusAt r hr q).property <|
    mem_iUnion.mpr ⟨1, _, ht⟩

private theorem plottedTorusCoord_axis (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (h : EntersTube r) :
    (ContinuousMap.snd.comp (plottedTorusCoord r hr h)).Homotopic plottedAxis := by
  let f (t : I) : Icc 0 r := ⟨(1 - (t : ℝ)) * r,
    mul_nonneg (sub_nonneg.mpr t.property.2) hr.1.le,
    by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) hr.1.le)⟩
  let F : C(I × (Circle × Circle), Circle) :=
    (ContinuousMap.snd.comp (plottedTubeCoord r h)).comp ⟨fun p ↦ (f p.1, p.2),
      ((show Continuous f from Continuous.subtype_mk (by fun_prop) _).comp
        continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨F, ?_, ?_⟩⟩
  · intro q
    change (plottedTubeCoord r h (f 0, q)).2 = (plottedTubeCoord r h (⟨r, hr.1.le, le_rfl⟩, q)).2
    rw [show f 0 = ⟨r, hr.1.le, le_rfl⟩ by apply Subtype.ext; simp [f]]
  · intro q
    change (plottedTubeCoord r h (f 1, q)).2 = plottedAxis q
    have he : plottedTubeCoord r h (f 1, q) = (0, plottedAxis q) := by
      apply crossingTube_isNeighborhood.isEmbedding.injective
      rw [crossingTube_plottedTubeCoord, crossingTube_isNeighborhood.apply_zero]
      exact (congrArg (fun s : ℝ ↦ plottedTube (s, q)) (by simp [f])).trans (plottedTube_zero q)
    exact congrArg Prod.snd he

private abbrev boundaryIncluded : C(Circle × Circle, LinkComplement) :=
  exteriorInComplement.comp (boundaryMap 1)

/-- The plotted torus reaches the actual compact boundary by a single homotopy.
The axial component of its endpoint is homotopic to the original axial coordinate
with the rotation to the upper mark (X, lines 947–958). -/
private theorem crossingPeripheralTorus_to_boundary :
    ∃ g : C(Circle × Circle, Circle × Circle),
      crossingPeripheralTorus.Homotopic (boundaryIncluded.comp g) ∧
        (ContinuousMap.snd.comp g).Homotopic plottedAxis := by
  obtain ⟨r, hr, h⟩ := plottedTube_near
  let q := plottedTorusCoord r hr h
  let g := crossingTubeBoundaryCoordinates q (plottedTorusCoord_ne_zero r hr h)
  have hs : crossingPeripheralTorus.Homotopic (plottedTorusAt r hr) :=
    ⟨plottedShrink r hr⟩
  refine ⟨g, hs.trans ?_, plottedTorusCoord_axis r hr h⟩
  exact crossingTube_expand_to_boundary (plottedTorusAt r hr) q
    (fun z ↦ crossingTube_plottedTubeCoord r h (⟨r, hr.1.le, le_rfl⟩, z)) _

private abbrev plottedMeridian : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  Circle.expLoop.prod (Path.refl 1)

private abbrev plottedLongitude : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  (Path.refl 1).prod Circle.expLoop

private theorem degree_map_of_homotopic {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Path x x) {f g : C(X, Circle)} (h : f.Homotopic g) :
    Circle.degree (γ.map f.continuous) = Circle.degree (γ.map g.continuous) := by
  let H := h.some
  apply Circle.degree_eq_of_homotopy _ _
    ⟨fun p ↦ H (p.1, γ p.2), H.continuous.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  · exact fun t ↦ H.map_zero_left _
  · exact fun t ↦ H.map_one_left _
  · intro t
    exact congrArg (fun u ↦ H (t, u)) (γ.source.trans γ.target.symm)

private theorem boundaryAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis)
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    Circle.degree ((γ.map g.continuous).map continuous_snd) =
      Circle.degree (γ.map continuous_snd) := by
  change Circle.degree ((γ.map g.continuous).map continuous_snd) =
    Circle.degree (γ.map (ContinuousMap.snd : C(Circle × Circle, Circle)).continuous)
  calc
    _ = Circle.degree (γ.map (ContinuousMap.snd.comp g).continuous) :=
      Circle.degree_congr _ _ (fun _ ↦ rfl)
    _ = _ := degree_map_of_homotopic γ
      (h.trans (rotateCrossingParameter_homotopic.comp (.refl ContinuousMap.snd)))

private theorem boundaryMeridianAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis) :
    Circle.degree ((plottedMeridian.map g.continuous).map continuous_snd) = 0 := by
  rw [boundaryAxialDegree h]
  exact (Circle.degree_congr _ (Path.refl (1 : Circle)) (fun _ ↦ rfl)).trans
    (Circle.degree_refl _)

private theorem boundaryLongitudeAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis) :
    Circle.degree ((plottedLongitude.map g.continuous).map continuous_snd) = 1 := by
  rw [boundaryAxialDegree h]
  exact (Circle.degree_congr _ Circle.expLoop (fun _ ↦ rfl)).trans Circle.degree_expLoop

private def commonBoundaryPath {g : C(Circle × Circle, Circle × Circle)}
    (F : crossingPeripheralTorus.Homotopy (boundaryIncluded.comp g))
    (p : Path (g (1, 1)) (1, 1)) :
    Path crossingParallelBase (boundaryIncluded (1, 1)) :=
  ((F.evalAt (1, 1)).cast crossingPeripheralTorus_base.symm rfl).trans
    (p.map boundaryIncluded.continuous)

private theorem commonBoundaryPath_transports {g : C(Circle × Circle, Circle × Circle)}
    (F : crossingPeripheralTorus.Homotopy (boundaryIncluded.comp g))
    (p : Path (g (1, 1)) (1, 1))
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    ((((γ.map crossingPeripheralTorus.continuous).cast
      crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm)).trans
      (commonBoundaryPath F p)).Homotopic
        ((commonBoundaryPath F p).trans ((torusCurve
          (Circle.degree ((γ.map g.continuous).map continuous_fst))
          (Circle.degree ((γ.map g.continuous).map continuous_snd))).map
            boundaryIncluded.continuous)) := by
  have hF := (Path.Homotopic.map_trans_evalAt F γ).pathCast
    crossingPeripheralTorus_base.symm rfl
  rw [Path.cast_trans _ _ _ crossingPeripheralTorus_base.symm,
    Path.cast_trans _ _ _ rfl, Path.cast_rfl_rfl] at hF
  have hp := (crossing_torusCurve_transport (γ.map g.continuous) p).map boundaryIncluded
  rw [Path.map_trans, Path.map_trans, Path.map_map] at hp
  exact join_basedComparisons _ _ hF hp

/-- A single basepoint path carries the plotted disk meridian to a slope of
zero axial degree and the disk parallel to the preferred longitude on the
actual compact crossing boundary (X, lines 947–958). -/
theorem crossingDiskLoops_common_boundary :
    ∃ n : ℤ, ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      (crossingDiskMeridian.trans q).Homotopic
        (q.trans ((torusCurve n 0).map boundaryIncluded.continuous)) ∧
      (crossingDiskParallel.trans q).Homotopic (q.trans crossingPreferredLoop) := by
  obtain ⟨g, hg, ha⟩ := crossingPeripheralTorus_to_boundary
  let F := hg.some
  let p := PathConnectedSpace.somePath (g (1, 1)) ((1 : Circle), (1 : Circle))
  let q := commonBoundaryPath F p
  refine ⟨Circle.degree ((plottedMeridian.map g.continuous).map continuous_fst), q, ?_, ?_⟩
  · simpa only [crossingDiskMeridian, boundaryMeridianAxialDegree ha, q] using
      commonBoundaryPath_transports F p plottedMeridian
  · apply crossingDiskParallel_rawSlope_preferred
    simpa only [torusLongitude_loop, boundaryLongitudeAxialDegree ha] using
      commonBoundaryPath_transports F p plottedLongitude

/-- The positive raw meridian class of the compact tube in Mathlib's
fundamental group convention (X, lines 947–958). -/
def exteriorCrossingRawMeridian : FundamentalGroup Exterior (boundaryMap 1 (1, 1)) :=
  FundamentalGroup.fromPath (.mk ((torusCurve 1 0).map (boundaryMap 1).continuous))

private theorem exteriorCrossingRawMeridian_zpow (n : ℤ) :
    exteriorCrossingRawMeridian ^ n =
      FundamentalGroup.fromPath (.mk ((torusCurve n 0).map (boundaryMap 1).continuous)) := by
  have hh : (FundamentalGroup.fromPath (.mk (torusCurve 1 0))) ^ n =
      (FundamentalGroup.fromPath (.mk (torusCurve n 0))) := by
    apply (torusFundamentalGroupMulEquiv (1, 1)).injective
    rw [map_zpow, torusFundamentalGroupMulEquiv_fromPath, torusFundamentalGroupMulEquiv_fromPath]
    simp only [torusCurve_degree]
    apply Prod.ext
    · change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n) = n
      simp
    · change Multiplicative.ofAdd (0 : ℤ) ^ n = Multiplicative.ofAdd 0
      exact one_zpow _
  have hh' := congrArg (FundamentalGroup.map (boundaryMap 1) (1, 1)) hh
  simpa only [exteriorCrossingRawMeridian, map_zpow, TauCeti.FundamentalGroup.map_fromPath]
    using hh'

private theorem capExteriorRead_of_boundaryComparison {n : ℤ}
    {q : Path crossingParallelBase (boundaryIncluded (1, 1))}
    (hm : (crossingDiskMeridian.trans q).Homotopic
      (q.trans ((torusCurve n 0).map boundaryIncluded.continuous)))
    (hl : (crossingDiskParallel.trans q).Homotopic (q.trans crossingPreferredLoop)) :
    capExteriorRead (twistToCrossingParallel.trans q) exteriorCrossingRawMeridian ^ n =
      capCrossingMeridian⁻¹ ∧
    capExteriorRead (twistToCrossingParallel.trans q)
      (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
        (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
          (pathClass upperMeridian₁)⁻¹ * upperTwistWord)⁻¹ := by
  constructor
  · rw [← map_zpow, exteriorCrossingRawMeridian_zpow, capExteriorRead_path, Path.map_map,
      PathGroup.conjPath_trans, conjPath_eq_of_homotopic hm, capCrossingMeridian]
  · rw [capExteriorRead_path, exteriorCrossingLongitude_map, PathGroup.conjPath_trans,
      conjPath_eq_of_homotopic hl, crossingParallel_word]

/-- At the same exterior marking, the known longitude word and the actual
normal-degree power of the raw meridian map under `capExteriorRead` to the inverses
of the corresponding cap paths (X, lines 947–958 and 1034–1039). -/
theorem capExteriorRead_common_boundary :
    ∃ n : ℤ, ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      capExteriorRead (twistToCrossingParallel.trans q) exteriorCrossingRawMeridian ^ n =
        capCrossingMeridian⁻¹ ∧
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
          (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
            (pathClass upperMeridian₁)⁻¹ * upperTwistWord)⁻¹ := by
  obtain ⟨n, q, hm, hl⟩ := crossingDiskLoops_common_boundary
  exact ⟨n, q, capExteriorRead_of_boundaryComparison hm hl⟩

private def compactification : OnePoint (ℂ × ℝ) ≃ₜ AmbientSphere :=
  OnePoint.equivOfIsEmbeddingOfRangeEq north chart chart_embedding.isEmbedding range_chart

private theorem compactification_coe (p : ℂ × ℝ) :
    compactification (p : OnePoint (ℂ × ℝ)) = chart p :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ p

private def phaseCutoff (p : ℂ × ℝ) : ℝ :=
  min 1 (max 0 (3 - (‖p.1 + 1‖ + |p.2|)))

private def plottedPhaseValue : C(ℂ × ℝ, ℂ) :=
  ⟨fun p ↦ -1 + (phaseCutoff p : ℂ) * ((2 - (‖p.1 + 1‖ : ℝ) : ℝ) + (p.2 : ℂ) * Complex.I),
    by unfold phaseCutoff; fun_prop⟩

private theorem phaseCutoff_eq_one (p : ℂ × ℝ) (hp : ‖p.1 + 1‖ + |p.2| ≤ 2) :
    phaseCutoff p = 1 :=
  min_eq_left ((by linarith : 1 ≤ 3 - (‖p.1 + 1‖ + |p.2|)).trans (le_max_right _ _))

private theorem plottedPhaseValue_zero (p : ℂ × ℝ) (hp : plottedPhaseValue p = 0) :
    p ∈ range crossing := by
  have hn : phaseCutoff p ≠ 0 := by
    intro he
    simp [plottedPhaseValue, he] at hp
  have hpos : 0 ≤ phaseCutoff p := le_min (by norm_num) (le_max_left _ _)
  have hi := congrArg Complex.im hp
  have him : phaseCutoff p * p.2 = 0 := by
    simpa [plottedPhaseValue, Complex.mul_im] using hi
  have hz : p.2 = 0 := (mul_eq_zero.mp him).resolve_left hn
  have hr := congrArg Complex.re hp
  have hre : -1 + phaseCutoff p * (2 - ‖p.1 + 1‖) = 0 := by
    simpa [plottedPhaseValue, Complex.mul_re] using hr
  have hb : ‖p.1 + 1‖ ≤ 2 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr h.le)]
  rw [phaseCutoff_eq_one p (by simpa [hz] using hb)] at hre
  have he : ‖p.1 + 1‖ = 1 := by linarith
  refine ⟨⟨p.1 + 1, mem_sphere_zero_iff_norm.mpr he⟩, ?_⟩
  apply Prod.ext
  · exact add_sub_cancel_right _ _
  · exact hz.symm

private theorem plottedPhaseValue_cocompact :
    Tendsto plottedPhaseValue (coclosedCompact (ℂ × ℝ)) (𝓝 (-1)) := by
  apply tendsto_const_nhds.congr'
  have hc : IsCompact (closedBall (0 : ℂ × ℝ) 4) := isCompact_closedBall _ _
  filter_upwards [hc.compl_mem_coclosedCompact_of_isClosed isClosed_closedBall] with p hp
  have h₀ : 4 < ‖p‖ := lt_of_not_ge (by
    simpa only [mem_compl_iff, mem_closedBall, dist_zero_right] using hp)
  have h₁ : ‖p.1‖ ≤ ‖p.1 + 1‖ + 1 := by
    simpa [norm_one] using (norm_sub_le (p.1 + 1) (1 : ℂ))
  have h₂ : ‖p‖ ≤ ‖p.1 + 1‖ + |p.2| + 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg p.2]) (by linarith [norm_nonneg (p.1 + 1)])
  have he : phaseCutoff p = 0 := by
    unfold phaseCutoff
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  simp [plottedPhaseValue, he]

private def sphericalPhaseValue : C(AmbientSphere, ℂ) :=
  (OnePoint.continuousMapMk plottedPhaseValue (-1) plottedPhaseValue_cocompact).comp
    compactification.symm.toContinuousMap

private theorem sphericalPhaseValue_compactification (p : OnePoint (ℂ × ℝ)) :
    sphericalPhaseValue (compactification p) =
      OnePoint.continuousMapMk plottedPhaseValue (-1) plottedPhaseValue_cocompact p := by
  unfold sphericalPhaseValue
  rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, compactification.symm_apply_apply]

private theorem sphericalPhaseValue_chart (p : ℂ × ℝ) :
    sphericalPhaseValue (chart p) = plottedPhaseValue p := by
  rw [← compactification_coe, sphericalPhaseValue_compactification]
  rfl

private theorem sphericalPhaseValue_ne_zero (z : LinkComplement) :
    sphericalPhaseValue z.val ≠ 0 := by
  intro hz
  have he : z.val = compactification (compactification.symm z.val) :=
    (compactification.apply_symm_apply _).symm
  revert hz
  generalize hq : compactification.symm z.val = q at he
  cases q with
  | infty =>
    rw [he, sphericalPhaseValue_compactification]
    change (-1 : ℂ) ≠ 0
    norm_num
  | coe p =>
    rw [he, compactification_coe, sphericalPhaseValue_chart]
    intro hp
    obtain ⟨u, hu⟩ := plottedPhaseValue_zero p hp
    exact z.property (mem_iUnion_of_mem 1 ⟨u, (congrArg chart hu).trans
      ((compactification_coe p).symm.trans he.symm)⟩)

/-- The plotted normal phase on the complement of the four-plat link, with
constant value near the stereographic pole (X, lines 947–955). -/
def crossingPlottedPhase : C(LinkComplement, Circle) :=
  ⟨fun z ↦ PantsShear.circlePhase (sphericalPhaseValue z.val) (sphericalPhaseValue_ne_zero z),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (sphericalPhaseValue.continuous.comp continuous_subtypeVal) sphericalPhaseValue_ne_zero
      ).subtype_mk _⟩

private theorem plottedPhaseValue_on_torus (q : Circle × Circle) :
    plottedPhaseValue (crossingNormalCoord 1 q) = ((1 / 12 : ℝ) : ℂ) * (q.1 : ℂ) := by
  let p := crossingNormalCoord 1 q
  have hRe := abs_le.mp ((Complex.abs_re_le_norm (q.1 : ℂ)).trans_eq (Circle.norm_coe q.1))
  have hIm := (Complex.abs_im_le_norm (q.1 : ℂ)).trans_eq (Circle.norm_coe q.1)
  have hr : ‖p.1 + 1‖ = 1 - (q.1 : ℂ).re / 12 := by
    change ‖(1 - 1 * ((q.1 : ℂ).re / 12)) • (Complex.I * (q.2 : ℂ)) - 1 + 1‖ = _
    rw [one_mul, sub_add_cancel, norm_smul, norm_mul, Complex.norm_I, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [hRe.2]), mul_one]
  have hi : p.2 = (q.1 : ℂ).im / 12 := one_mul _
  have hb : ‖p.1 + 1‖ + |p.2| ≤ 2 := by
    rw [hr, hi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith [hRe.1]
  change -1 + (phaseCutoff p : ℂ) * ((2 - (‖p.1 + 1‖ : ℝ) : ℝ) + (p.2 : ℂ) * Complex.I)
    = ((1 / 12 : ℝ) : ℂ) * (q.1 : ℂ)
  rw [phaseCutoff_eq_one p hb, hr, hi]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem crossingPlottedPhase_torus (q : Circle × Circle) :
    crossingPlottedPhase (crossingPeripheralTorus q) = q.1 := by
  apply Circle.ext
  change PantsShear.phase (sphericalPhaseValue (chart (crossingNormalCoord 1 q))) = (q.1 : ℂ)
  rw [sphericalPhaseValue_chart, plottedPhaseValue_on_torus]
  exact PantsShear.phase_pos_mul (by norm_num) _

/-- The positive disk meridian has degree one in the plotted normal phase
(X, lines 947–955). -/
theorem crossingPlottedPhase_diskMeridian_degree :
    Circle.degree (crossingDiskMeridian.map crossingPlottedPhase.continuous) = 1 := by
  rw [← Circle.degree_expLoop]
  apply Circle.degree_congr
  intro t
  change crossingPlottedPhase (crossingPeripheralTorus (Circle.expLoop t, 1)) = Circle.expLoop t
  exact crossingPlottedPhase_torus _

/-- The compact meridian sign is the plotted normal winding of the positive
raw meridian on the actual compact tube (X, lines 947–958). -/
def crossingCompactMeridianSign : ℤ :=
  Circle.degree (((torusCurve 1 0).map (boundaryMap 1).continuous).map
    (crossingPlottedPhase.comp exteriorInComplement).continuous)

private theorem crossingPlottedPhase_slope_degree (n : ℤ) :
    Circle.degree (((torusCurve n 0).map boundaryIncluded.continuous).map
      crossingPlottedPhase.continuous) = n * crossingCompactMeridianSign := by
  let f := crossingPlottedPhase.comp exteriorInComplement
  let e := Circle.fundamentalGroupMulEquiv (f (boundaryMap 1 (1, 1)))
  have he := congrArg (fun x ↦ e (FundamentalGroup.map f (boundaryMap 1 (1, 1)) x))
    (exteriorCrossingRawMeridian_zpow n)
  change e (FundamentalGroup.map f (boundaryMap 1 (1, 1)) (exteriorCrossingRawMeridian ^ n)) =
    e (FundamentalGroup.map f (boundaryMap 1 (1, 1)) _) at he
  rw [map_zpow, map_zpow, exteriorCrossingRawMeridian,
    TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath] at he
  dsimp only [e] at he
  rw [Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath] at he
  have hd := congrArg Multiplicative.toAdd he
  rw [toAdd_zpow, zsmul_eq_mul] at hd
  calc
    _ = Circle.degree (((torusCurve n 0).map (boundaryMap 1).continuous).map f.continuous) :=
      Circle.degree_congr _ _ (fun _ ↦ rfl)
    _ = _ := hd.symm

private theorem degree_eq_of_basedComparison {x y : Circle} {γ : Path x x} {δ : Path y y}
    {p : Path x y} (h : (γ.trans p).Homotopic (p.trans δ)) : Circle.degree γ = Circle.degree δ := by
  have h' : (p.symm.trans (γ.trans p)).Homotopic δ := by
    rw [← Path.Homotopic.Quotient.eq] at h ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
    rw [h, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  exact (Circle.degree_symm_trans_trans γ p).symm.trans (Circle.degree_eq_of_homotopic h')

private theorem normalDegree_eq_sign {n : ℤ}
    {q : Path crossingParallelBase (boundaryIncluded (1, 1))}
    (hm : (crossingDiskMeridian.trans q).Homotopic
      (q.trans ((torusCurve n 0).map boundaryIncluded.continuous))) :
    n = crossingCompactMeridianSign ∧
      (crossingCompactMeridianSign = 1 ∨ crossingCompactMeridianSign = -1) := by
  have h := hm.map crossingPlottedPhase
  rw [Path.map_trans, Path.map_trans] at h
  have hp := degree_eq_of_basedComparison h
  rw [crossingPlottedPhase_diskMeridian_degree, crossingPlottedPhase_slope_degree] at hp
  have hs : crossingCompactMeridianSign = 1 ∨ crossingCompactMeridianSign = -1 := by
    rcases le_total 0 crossingCompactMeridianSign with hpos | hneg
    · exact Or.inl (Int.eq_one_of_mul_eq_one_left hpos hp.symm)
    · have hprod : (-n) * (-crossingCompactMeridianSign) = 1 := by
        rw [neg_mul_neg]
        exact hp.symm
      have he := Int.eq_one_of_mul_eq_one_left (neg_nonneg.mpr hneg) hprod
      exact Or.inr (by omega)
  refine ⟨?_, hs⟩
  rcases hs with hs | hs
  · rw [hs, mul_one] at hp
    rw [hs]
    exact hp.symm
  · rw [hs] at hp ⊢
    linarith

/-- The plotted normal phase measures orientation by a unit sign on the actual
raw meridian of the tube (X, lines 947–958). -/
theorem crossingCompactMeridianSign_cases :
    crossingCompactMeridianSign = 1 ∨ crossingCompactMeridianSign = -1 := by
  obtain ⟨_, _, hm, _⟩ := crossingDiskLoops_common_boundary
  exact (normalDegree_eq_sign hm).2

/-- A common boundary marking for the signed compact meridian and the positive
preferred longitude (X, lines 947–958). -/
theorem crossingDiskLoops_common_signed_boundary :
    ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      (crossingDiskMeridian.trans q).Homotopic (q.trans
        ((torusCurve crossingCompactMeridianSign 0).map boundaryIncluded.continuous)) ∧
      (crossingDiskParallel.trans q).Homotopic (q.trans crossingPreferredLoop) := by
  obtain ⟨_, q, hm, hl⟩ := crossingDiskLoops_common_boundary
  exact ⟨q, (normalDegree_eq_sign hm).1 ▸ hm, hl⟩

/-- Under `capExteriorRead`, the positive raw meridian maps to the cap meridian raised
to the negative of its plotted-normal sign, and the longitude maps in the same marking
with the inversion from composition to traversal order (X, lines 947–958 and 1034–1039). -/
theorem capExteriorRead_common_signed_boundary :
    ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      capExteriorRead (twistToCrossingParallel.trans q) exteriorCrossingRawMeridian =
        capCrossingMeridian ^ (-crossingCompactMeridianSign) ∧
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
          (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
            (pathClass upperMeridian₁)⁻¹ * upperTwistWord)⁻¹ := by
  obtain ⟨q, hm, hl⟩ := crossingDiskLoops_common_signed_boundary
  obtain ⟨h, hLongitude⟩ := capExteriorRead_of_boundaryComparison hm hl
  refine ⟨q, ?_, hLongitude⟩
  rcases crossingCompactMeridianSign_cases with hs | hs
  · simpa only [hs, zpow_one, zpow_neg] using h
  · rw [hs, zpow_neg, zpow_one, inv_inj] at h
    simpa only [hs, neg_neg, zpow_one] using h

end

end ExoticS4.KnotBar.Satellite.FourPlat
