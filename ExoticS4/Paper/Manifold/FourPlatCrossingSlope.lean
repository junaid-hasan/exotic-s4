import ExoticS4.Paper.Manifold.FourPlatCrossingDisk
import ExoticS4.Paper.Manifold.MarkedSatelliteGluing
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Homotopy.Path
import ExoticS4.Paper.Manifold.PantsDegree
import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup
import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming

/-!
# The preferred crossing-circle longitude

The positive crossing-disk parallel is homotopic to the preferred longitude of
the half-radius tube used for the marked satellite gluing. The homotopy records
its basepoint path (X l.947–958, l.1034–1037).
-/

open TauCeti Manifold Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem crossingChartEmbedding :
    IsSmoothEmbedding 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ chart := by
  unfold chart
  exact isSmoothEmbedding_comp_continuousLinearEquiv _ (isSmoothEmbedding_stereographic'_symm _)

private theorem crossingChartContinuous : Continuous chart := crossingChartEmbedding.contMDiff.continuous

private def radialCrossing : C(ℝ × Circle, AmbientSphere) where
  toFun p := chart (p.1 • (p.2 : ℂ) - 1, 0)
  continuous_toFun := crossingChartContinuous.comp (by
    have h : Continuous (fun p : ℝ × Circle ↦ p.1 • (p.2 : ℂ)) :=
      continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
    exact (h.sub continuous_const).prodMk continuous_const)

private theorem radialCrossing_one (u : Circle) : radialCrossing (1, u) = link 1 u := by
  change chart ((1 : ℝ) • (u : ℂ) - 1, 0) = chart (crossing u)
  simp [crossing]

private abbrev EntersHalfTube (r : ℝ) :=
  ∀ s ∈ Icc r 1, ∀ u : Circle,
    radialCrossing (s, u) ∈ crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}

private theorem radial_near_tube :
    ∃ r ∈ Ioo (11 / 12 : ℝ) 1, EntersHalfTube r := by
  let U : Set AmbientSphere := crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}
  have hU : IsOpen U := crossingTube_isNeighborhood.isOpen_image
  have h₀ : ({1} : Set ℝ) ×ˢ (univ : Set Circle) ⊆ radialCrossing ⁻¹' U := by
    rintro ⟨s, u⟩ ⟨hs, -⟩
    have he : s = 1 := hs
    subst s
    change radialCrossing (1, u) ∈ U
    rw [radialCrossing_one]
    exact crossingTube_isNeighborhood.range_subset_image (mem_range_self u)
  obtain ⟨A, B, hA, hB, h1, hCircle, hab⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (hU.preimage radialCrossing.continuous) h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA 1 (h1 (mem_singleton 1))
  let ε := min δ (1 / 12) / 2
  have he : 0 < ε := half_pos (lt_min hδ (by norm_num))
  have hel : ε < δ := (half_lt_self (lt_min hδ (by norm_num))).trans_le (min_le_left _ _)
  have heu : ε < 1 / 12 := (half_lt_self (lt_min hδ (by norm_num))).trans_le (min_le_right _ _)
  refine ⟨1 - ε, ⟨by linarith, by linarith⟩, fun s hs u ↦ ?_⟩
  exact hab ⟨hball (by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith [hs.1]), hCircle (mem_univ u)⟩

private def tubeRead (r : ℝ)
    (h : EntersHalfTube r) :
    C(Icc r 1 × Circle, SolidTorus) :=
  let e := crossingTube_isNeighborhood.isEmbedding.toHomeomorph
  e.symm.toContinuousMap.comp ⟨fun p ↦ ⟨radialCrossing (p.1.val, p.2),
    image_subset_range _ _ (h p.1.val p.1.property p.2)⟩,
    (radialCrossing.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩

private theorem crossingTube_read (r : ℝ) (h : EntersHalfTube r) (p : Icc r 1 × Circle) :
    crossingTube (tubeRead r h p) = radialCrossing (p.1.val, p.2) := by
  exact congrArg Subtype.val (crossingTube_isNeighborhood.isEmbedding.toHomeomorph
    |>.apply_symm_apply ⟨radialCrossing (p.1.val, p.2),
      image_subset_range _ _ (h p.1.val p.1.property p.2)⟩)

private theorem tubeRead_one (r : ℝ) (hr : r ≤ 1) (h : EntersHalfTube r) (u : Circle) :
    tubeRead r h (⟨1, hr, le_rfl⟩, u) = (0, u) := by
  apply crossingTube_isNeighborhood.isEmbedding.injective
  rw [crossingTube_read, radialCrossing_one, crossingTube_isNeighborhood.apply_zero]

private def radialInterval (r : ℝ) (hr : r ≤ 1) (t : I) : Icc r 1 :=
  ⟨r + (t : ℝ) * (1 - r), by
    have ha := mul_nonneg t.property.1 (sub_nonneg.mpr hr)
    have hb := mul_le_of_le_one_left (sub_nonneg.mpr hr) t.property.2
    exact ⟨by linarith only [ha], by linarith only [hb]⟩⟩

private theorem radialInterval_continuous (r : ℝ) (hr : r ≤ 1) :
    Continuous (radialInterval r hr) := by unfold radialInterval; fun_prop

private theorem radialInterval_zero (r : ℝ) (hr : r ≤ 1) :
    radialInterval r hr 0 = ⟨r, le_rfl, hr⟩ := Subtype.ext (by simp [radialInterval])

private theorem radialInterval_one (r : ℝ) (hr : r ≤ 1) :
    radialInterval r hr 1 = ⟨1, hr, le_rfl⟩ := Subtype.ext (by simp [radialInterval])

private def axialFamily (r : ℝ) (hr : r ≤ 1) (h : EntersHalfTube r) : C(I × Circle, Circle) where
  toFun p := (tubeRead r h (radialInterval r hr p.1, p.2)).2
  continuous_toFun :=
    continuous_snd.comp ((tubeRead r h).continuous.comp
      (((radialInterval_continuous r hr).comp continuous_fst).prodMk continuous_snd))

private theorem axialFamily_one (r : ℝ) (hr : r ≤ 1) (h : EntersHalfTube r) (u : Circle) :
    axialFamily r hr h (1, u) = u := by
  change (tubeRead r h (radialInterval r hr 1, u)).2 = u
  rw [radialInterval_one, tubeRead_one r hr]

/-- On sufficiently near circular parallels to the crossing circle, the angular
projection along the core of the chosen half-radius tube is homotopic to the
positive parametrization of the core (X l.947–955). -/
theorem exists_nearAxial_homotopic :
    ∃ (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1)
      (h : EntersHalfTube r),
      let f : C(Circle, Circle) :=
        ⟨fun u ↦ (tubeRead r h (⟨r, le_rfl, hr.2.le⟩, u)).2,
          continuous_snd.comp ((tubeRead r h).continuous.comp
            (continuous_const.prodMk continuous_id))⟩
      f.Homotopic (ContinuousMap.id Circle) := by
  obtain ⟨r, hr, h⟩ := radial_near_tube
  refine ⟨r, hr, h, ⟨?_⟩⟩
  exact {
    toFun := axialFamily r hr.2.le h
    continuous_toFun := (axialFamily r hr.2.le h).continuous
    map_zero_left := by
      intro u
      change (tubeRead r h (radialInterval r hr.2.le 0, u)).2 = _
      rw [radialInterval_zero]
      rfl
    map_one_left := axialFamily_one r hr.2.le h }

private theorem crossingTube_mem_linkComplement (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    crossingTube q ∈ LinkComplement := by
  intro h
  obtain ⟨i, u, hu⟩ := mem_iUnion.mp h
  fin_cases i
  · have ha : crossingTube q ∈ range (tubes 0) := by
      rw [← hu]
      exact ⟨(0, u), (tubes_isNeighborhood.neighborhood 0).apply_zero u⟩
    have hb : crossingTube q ∈ range (tubes 1) := ⟨SolidTorus.halve q, rfl⟩
    exact disjoint_left.mp
      (tubes_isNeighborhood.pairwiseDisjoint_range (by decide : (0 : Fin 2) ≠ 1)) ha hb
  · exact hq ((crossingTube_isNeighborhood.apply_mem_range_iff q).mp ⟨u, hu⟩)

private theorem radial_ne_first (r : ℝ) (hr₀ : 11 / 12 ≤ r) (hr₁ : r < 1) (u : Circle) :
    radialCrossing (r, u) ∉ range (fun v : Circle ↦ link 0 v) := by
  rintro ⟨v, he⟩
  have h : strand v = (r • (u : ℂ) - 1, 0) := crossingChartEmbedding.isEmbedding.injective he
  have hz : (strand v).2 = 0 := congrArg Prod.snd h
  have hx : (strand v).1 + 1 = r • (u : ℂ) := by rw [congrArg Prod.fst h]; ring
  have hn : ‖(strand v).1 + 1‖ = r := by
    rw [hx, norm_smul, Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 11 / 12).trans hr₀),
      Circle.norm_coe, mul_one]
  have hneg : (v : ℂ).re < 0 := (inside_crossingDisk hz).mp (hn.trans_lt hr₁)
  have hs := Real.sq_sqrt (show 0 ≤ (33 : ℝ) by norm_num)
  have hl : 5 < Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg 33]
  have hu : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg 33]
  have ht : turn (v : ℂ).im = 1 := by
    rcases (at_crossing_level v).mp hz with he | he
    · apply turn_low
      linarith
    · apply turn_high
      linarith
  have him : |(v : ℂ).im| < 7 / 8 := by
    rcases (at_crossing_level v).mp hz with he | he <;>
      rw [he, abs_lt] <;> constructor <;> linarith
  have hre : (v : ℂ).re < -1 / 4 := by
    have hv := Circle.normSq_coe v
    rw [Complex.normSq_apply] at hv
    have hsq := (sq_lt_sq₀ (abs_nonneg ((v : ℂ).im)) (by norm_num)).mpr him
    rw [sq_abs] at hsq
    by_contra! hb
    have := mul_nonneg (sub_nonneg.mpr hneg.le) (sub_nonneg.mpr hb)
    nlinarith
  have hbound := (abs_le.mp (Complex.abs_re_le_norm (v : ℂ))).1
  rw [Circle.norm_coe] at hbound
  have hn' : ‖(strand v).1 + 1‖ = (v : ℂ).re + 1 := by
    simp only [strand, ht, Circle.coe_one, mul_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  linarith

private theorem radial_ne_crossing (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (u : Circle) :
    radialCrossing (r, u) ∉ range (fun v : Circle ↦ link 1 v) := by
  rintro ⟨v, he⟩
  have h : crossing v = (r • (u : ℂ) - 1, 0) := crossingChartEmbedding.isEmbedding.injective he
  have hc : (v : ℂ) = r • (u : ℂ) := sub_left_injective (congrArg Prod.fst h)
  have hn : ‖r • (u : ℂ)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr₀, Circle.norm_coe, mul_one]
  rw [← hc, Circle.norm_coe] at hn
  linarith

private theorem radial_mem_linkComplement (r : ℝ) (hr₀ : 11 / 12 ≤ r) (hr₁ : r < 1) (u : Circle) :
    radialCrossing (r, u) ∈ LinkComplement := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  fin_cases i
  · exact radial_ne_first r hr₀ hr₁ u hi
  · exact radial_ne_crossing r ((by norm_num : (0 : ℝ) ≤ 11 / 12).trans hr₀) hr₁ u hi

private def radialCircle (r : ℝ) (hr₀ : 11 / 12 ≤ r) (hr₁ : r < 1) : C(Circle, LinkComplement) :=
  ⟨fun u ↦ ⟨radialCrossing (r, u), radial_mem_linkComplement r hr₀ hr₁ u⟩,
    (radialCrossing.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private theorem tubeRead_normal_ne_zero (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1)
    (h : EntersHalfTube r) (u : Circle) :
    ((tubeRead r h (⟨r, le_rfl, hr.2.le⟩, u)).1 : ℂ) ≠ 0 := by
  intro he
  have ht := (crossingTube_isNeighborhood.apply_mem_range_iff _).2 he
  rw [crossingTube_read] at ht
  exact radial_ne_crossing r (by linarith [hr.1]) hr.2 u ht

private def normalizeNormal (z : ℂ) (hz : z ≠ 0) : Circle := PantsShear.circlePhase z hz

private theorem normalizeNormal_continuous :
    Continuous (fun z : {z : ℂ // z ≠ 0} ↦ normalizeNormal z.val z.property) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : {z : ℂ // z ≠ 0} ↦ z.val / (‖z.val‖ : ℂ))
  exact continuous_subtypeVal.div
    (Complex.continuous_ofReal.comp continuous_subtypeVal.norm)
    (fun z ↦ by simpa using z.property)

private def atRadius (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) (h : EntersHalfTube r) :
    C(Circle, SolidTorus) :=
  (tubeRead r h).comp ⟨fun u ↦ (⟨r, le_rfl, hr.2.le⟩, u), continuous_const.prodMk continuous_id⟩

private def normPhaseMap : C({z : ℂ // z ≠ 0}, Circle) :=
  ⟨fun z ↦ normalizeNormal z.val z.property, normalizeNormal_continuous⟩

private def atRadiusNormal (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) (h : EntersHalfTube r) :
    C(Circle, {z : ℂ // z ≠ 0}) where
  toFun u := ⟨((atRadius r hr h u).1 : ℂ), tubeRead_normal_ne_zero r hr h u⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp (continuous_fst.comp (atRadius r hr h).continuous)).subtype_mk
      (tubeRead_normal_ne_zero r hr h)

private def torusLoopCoordinates (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) (h : EntersHalfTube r) :
    C(Circle, Circle × Circle) :=
  (normPhaseMap.comp (atRadiusNormal r hr h)).prodMk (ContinuousMap.snd.comp (atRadius r hr h))

/-- The inclusion of the compact geometric exterior in the complement of the
two link components (X l.947–958). -/
def exteriorInComplement : C(Exterior, LinkComplement) :=
  ContinuousMap.inclusion fun x hx hn ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hn
    exact (mem_linkExterior.mp hx i)
      ((tubes_isNeighborhood.neighborhood i).comp_halve.range_subset_image hi)

private abbrev boundaryIncluded : C(Circle × Circle, LinkComplement) :=
  exteriorInComplement.comp (boundaryMap 1)

private def expandNormal (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) (t : I) : SolidTorus :=
  (⟨((1 - (t : ℝ)) * ‖(q.1 : ℂ)‖ + (t : ℝ)) • (normalizeNormal q.1.val hq : ℂ), by
    apply mem_closedBall_zero_iff.mpr
    have hnon : 0 ≤ (1 - (t : ℝ)) * ‖(q.1 : ℂ)‖ + (t : ℝ) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg _)) t.property.1
    rw [norm_smul, Real.norm_of_nonneg hnon, Circle.norm_coe, mul_one]
    have h := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp q.1.property)
      (sub_nonneg.mpr t.property.2)
    linarith only [h]⟩, q.2)

private theorem expandNormal_ne_zero (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) (t : I) :
    ((expandNormal q hq t).1 : ℂ) ≠ 0 := by
  apply smul_ne_zero _ (normalizeNormal q.1.val hq).coe_ne_zero
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using (norm_ne_zero_iff.mpr hq)
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
      (norm_nonneg _)) (lt_of_le_of_ne t.property.1 (Ne.symm ht))).ne'

private theorem expandNormal_zero (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    expandNormal q hq 0 = q := by
  apply Prod.ext
  · apply Subtype.ext
    change ((1 - ((0 : I) : ℝ)) * ‖(q.1 : ℂ)‖ + ((0 : I) : ℝ)) •
      (normalizeNormal q.1.val hq : ℂ) = _
    simp [normalizeNormal, PantsShear.circlePhase, PantsShear.phase, Complex.real_smul,
      mul_div_cancel₀ _ (show (‖(q.1 : ℂ)‖ : ℂ) ≠ 0 by simpa using (norm_ne_zero_iff.mpr hq))]
  · rfl

private theorem expandNormal_one (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    expandNormal q hq 1 = SolidTorus.boundaryInclusion (normalizeNormal q.1.val hq, q.2) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((1 - ((1 : I) : ℝ)) * ‖(q.1 : ℂ)‖ + ((1 : I) : ℝ)) •
      (normalizeNormal q.1.val hq : ℂ) = (normalizeNormal q.1.val hq : ℂ)
    simp
  · rfl

private theorem expandNormal_continuous :
    Continuous (fun p : I × {q : SolidTorus // (q.1 : ℂ) ≠ 0} ↦
      expandNormal p.2.val p.2.property p.1) := by
  let C := (I × {q : SolidTorus // (q.1 : ℂ) ≠ 0})
  have hw : Continuous (fun p : C ↦ (p.2.val.1 : ℂ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
  have hv : Continuous (fun p : C ↦ (p.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
  let arg (p : C) : {z : ℂ // z ≠ 0} := ⟨p.2.val.1.val, p.2.property⟩
  have ha : Continuous arg := hw.subtype_mk (fun p : C ↦ p.2.property)
  have hf : Continuous (fun p : C ↦ normPhaseMap (arg p)) := normPhaseMap.continuous.comp ha
  have hd : Continuous (fun p : C ↦ (normPhaseMap (arg p) : ℂ)) :=
    (continuous_subtypeVal : Continuous (Subtype.val : Circle → ℂ)).comp hf
  have hh : Continuous (fun p : C ↦ (expandNormal p.2.val p.2.property p.1).1.val) :=
    (((continuous_const.sub hv).mul hw.norm).add hv).smul hd
  exact (hh.subtype_mk (fun p : C ↦ (expandNormal p.2.val p.2.property p.1).1.property)).prodMk
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))

/-- The boundary coordinates obtained by normalizing the nonzero normal coordinate
in the actual crossing tube (X, lines 953–958). -/
def crossingTubeBoundaryCoordinates {X : Type*} [TopologicalSpace X]
    (q : C(X, SolidTorus)) (hn : ∀ x, (q x).1.val ≠ 0) : C(X, Circle × Circle) :=
  (normPhaseMap.comp ⟨fun x ↦ ⟨(q x).1.val, hn x⟩,
    ((continuous_subtypeVal.comp continuous_fst).comp q.continuous).subtype_mk hn⟩).prodMk
    (ContinuousMap.snd.comp q)

/-- Radially move a map in the punctured crossing tube to its compact boundary
as a single homotopy, so every marked loop uses the same base track
(X, lines 953–958). -/
theorem crossingTube_expand_to_boundary {X : Type*} [TopologicalSpace X]
    (p : C(X, LinkComplement)) (q : C(X, SolidTorus))
    (hq : ∀ x, crossingTube (q x) = (p x).val) (hn : ∀ x, (q x).1.val ≠ 0) :
    p.Homotopic (boundaryIncluded.comp (crossingTubeBoundaryCoordinates q hn)) := by
  let q' (x : X) : {q : SolidTorus // (q.1 : ℂ) ≠ 0} := ⟨q x, hn x⟩
  have hcq : Continuous q' := q.continuous.subtype_mk hn
  let input (p : I × X) : I × {q : SolidTorus // (q.1 : ℂ) ≠ 0} := (p.1, q' p.2)
  have ht : Continuous input := continuous_fst.prodMk (hcq.comp continuous_snd)
  let F := (fun p : I × {q : SolidTorus // (q.1 : ℂ) ≠ 0} ↦
    expandNormal p.2.val p.2.property p.1) ∘ input
  have hc : Continuous F := expandNormal_continuous.comp ht
  let e : C(I × X, LinkComplement) :=
    ⟨fun p ↦ ⟨crossingTube (F p), crossingTube_mem_linkComplement (F p)
      (expandNormal_ne_zero _ _ _)⟩,
      (crossingTube_isNeighborhood.isEmbedding.continuous.comp hc).subtype_mk _⟩
  refine ⟨{
    toFun := e
    continuous_toFun := e.continuous
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change crossingTube (expandNormal (q x) (hn x) 0) = (p x).val
    exact (congrArg crossingTube (expandNormal_zero _ _)).trans (hq x)
  · intro x
    apply Subtype.ext
    change crossingTube (expandNormal (q x) (hn x) 1) = _
    exact congrArg crossingTube (expandNormal_one _ _)

private theorem radialCircle_torus (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) (h : EntersHalfTube r) :
    (radialCircle r hr.1.le hr.2).Homotopic (boundaryIncluded.comp (torusLoopCoordinates r hr h)) :=
  crossingTube_expand_to_boundary (radialCircle r hr.1.le hr.2) (atRadius r hr h)
    (fun u ↦ crossingTube_read r h (⟨r, le_rfl, hr.2.le⟩, u))
    (tubeRead_normal_ne_zero r hr h)

private def inflateRadius (r : ℝ) (t : I) : ℝ :=
  11 / 12 + (t : ℝ) * (r - 11 / 12)

private theorem inflateRadius_mem (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) (t : I) :
    inflateRadius r t ∈ Ico (11 / 12 : ℝ) 1 := by
  have ha := mul_nonneg t.property.1 (sub_nonneg.mpr hr.1.le)
  have hb := mul_le_of_le_one_left (sub_nonneg.mpr hr.1.le) t.property.2
  dsimp [inflateRadius]
  exact ⟨by linarith only [ha], by linarith only [hb, hr.2]⟩

private theorem radialCircle_homotopic (r : ℝ) (hr : r ∈ Ioo (11 / 12 : ℝ) 1) :
    (radialCircle (11 / 12) le_rfl (by norm_num)).Homotopic (radialCircle r hr.1.le hr.2) := by
  have hs : Continuous (fun p : I × Circle ↦ (inflateRadius r p.1, p.2)) := by
    unfold inflateRadius
    fun_prop
  let e : C(I × Circle, LinkComplement) :=
    ⟨fun p ↦ ⟨radialCrossing (inflateRadius r p.1, p.2),
      radial_mem_linkComplement _ (inflateRadius_mem r hr p.1).1
        (inflateRadius_mem r hr p.1).2 p.2⟩,
      (radialCrossing.continuous.comp hs).subtype_mk _⟩
  refine ⟨{
    toFun := e
    continuous_toFun := e.continuous
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro u
    apply Subtype.ext
    change radialCrossing (inflateRadius r 0, u) = radialCrossing (11 / 12, u)
    simp [inflateRadius]
  · intro u
    apply Subtype.ext
    change radialCrossing (inflateRadius r 1, u) = radialCrossing (r, u)
    simp [inflateRadius]

/-- Rotate the crossing parameter to the upper disk mark (X, lines 947–958). -/
def rotateCrossingParameter : C(Circle, Circle) :=
  ⟨fun u ↦ Circle.exp (Real.pi / 2) * u, continuous_const.mul continuous_id⟩

/-- Rotating to the marked point preserves the axial orientation
(X, lines 947–958). -/
theorem rotateCrossingParameter_homotopic :
    rotateCrossingParameter.Homotopic (ContinuousMap.id Circle) := by
  refine ⟨{
    toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * (Real.pi / 2)) * p.2
    continuous_toFun := by fun_prop
    map_zero_left := by intro u; simp [rotateCrossingParameter]
    map_one_left := by intro u; simp }⟩

private def radialCircleRotate : C(Circle, LinkComplement) :=
  (radialCircle (11 / 12) le_rfl (by norm_num)).comp rotateCrossingParameter

private theorem radialCircleRotate_eq :
    crossingDiskParallel = (Circle.expLoop.map radialCircleRotate.continuous).cast
      (by apply Subtype.ext; rw [← crossingDiskParallel.source, crossingDiskParallel_chart];
          simp [radialCircleRotate, radialCircle, rotateCrossingParameter, radialCrossing])
      (by apply Subtype.ext; rw [← crossingDiskParallel.source, crossingDiskParallel_chart];
          simp [radialCircleRotate, radialCircle, rotateCrossingParameter, radialCrossing]) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [crossingDiskParallel_chart]
  change chart ((11 / 12 : ℝ) • (Circle.exp (Real.pi / 2 + 2 * Real.pi * t) : ℂ) - 1, 0) =
    chart ((11 / 12 : ℝ) • ((Circle.exp (Real.pi / 2) * Circle.expLoop t : Circle) : ℂ) - 1, 0)
  rw [Circle.expLoop_apply, Circle.exp_add]

/-- The positive disk parallel is freely homotopic to a loop on the actual
half-radius crossing tube. The projection of its torus parameters to the
longitudinal circle is homotopic to the positive identity (X l.947–958). -/
theorem crossingDiskParallel_to_tube :
    ∃ g : C(Circle, Circle × Circle),
      (ContinuousMap.snd.comp g).Homotopic (ContinuousMap.id Circle) ∧
      ∃ p : Path crossingParallelBase (boundaryIncluded (g 1)),
        (crossingDiskParallel.trans p).Homotopic
          (p.trans (Circle.expLoop.map (boundaryIncluded.comp g).continuous)) := by
  obtain ⟨r, hr, h⟩ := radial_near_tube
  let g := (torusLoopCoordinates r hr h).comp rotateCrossingParameter
  have hAxis : (ContinuousMap.snd.comp (torusLoopCoordinates r hr h)).Homotopic
      (ContinuousMap.id Circle) := by
    refine ⟨{
      toFun := axialFamily r hr.2.le h
      continuous_toFun := (axialFamily r hr.2.le h).continuous
      map_zero_left := ?_
      map_one_left := axialFamily_one r hr.2.le h }⟩
    intro u
    change (tubeRead r h (radialInterval r hr.2.le 0, u)).2 =
      (tubeRead r h (⟨r, le_rfl, hr.2.le⟩, u)).2
    rw [radialInterval_zero]
  have hG : (ContinuousMap.snd.comp g).Homotopic (ContinuousMap.id Circle) := by
    have H := hAxis.comp (ContinuousMap.Homotopic.refl rotateCrossingParameter)
    have H' : (ContinuousMap.snd.comp g).Homotopic rotateCrossingParameter := by
      simpa only [g, ContinuousMap.comp_assoc, ContinuousMap.id_comp] using H
    exact H'.trans rotateCrossingParameter_homotopic
  refine ⟨g, hG, ?_⟩
  have h₁ := (radialCircle_homotopic r hr).trans (radialCircle_torus r hr h)
  have h₂ : radialCircleRotate.Homotopic (boundaryIncluded.comp g) := by
    simpa only [radialCircleRotate, g, ContinuousMap.comp_assoc] using
      h₁.comp (ContinuousMap.Homotopic.refl rotateCrossingParameter)
  let F := h₂.some
  refine Path.exists_trans_homotopic_trans_of_homotopicWith
    (γ₀ := crossingDiskParallel) (γ₁ := Circle.expLoop.map (boundaryIncluded.comp g).continuous)
    ⟨{
      toFun := fun p ↦ F (p.1, Circle.expLoop p.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd))
      map_zero_left := fun t ↦ (F.map_zero_left _).trans ?_
      map_one_left := fun t ↦ F.map_one_left _
      prop' := fun t ↦ congrArg (fun u ↦ F (t, u))
        (Circle.expLoop.source.trans Circle.expLoop.target.symm) }⟩
  rw [radialCircleRotate_eq]
  rfl

/-- The two winding numbers of a parametrized torus slope (X, lines 953–958). -/
theorem torusCurve_degree (a b : ℤ) :
    Circle.degree ((torusCurve a b).map continuous_fst) = a ∧
      Circle.degree ((torusCurve a b).map continuous_snd) = b := by
  constructor
  · calc
      _ = Circle.degree (Circle.expLoop.map (continuous_zpow a)) :=
        Circle.degree_congr _ _ fun t ↦ by
          rw [Path.map_coe, Function.comp_apply, torusCurve_apply]
          change Circle.exp (2 * Real.pi * (↑a * (t : ℝ))) = Circle.expLoop t ^ a
          rw [Circle.expLoop_apply, ← Circle.exp_zsmul, zsmul_eq_mul]
          ring_nf
      _ = a := by simp [Circle.degree_map_zpow, Circle.degree_expLoop]
  · calc
      _ = Circle.degree (Circle.expLoop.map (continuous_zpow b)) :=
        Circle.degree_congr _ _ fun t ↦ by
          rw [Path.map_coe, Function.comp_apply, torusCurve_apply]
          change Circle.exp (2 * Real.pi * (↑b * (t : ℝ))) = Circle.expLoop t ^ b
          rw [Circle.expLoop_apply, ← Circle.exp_zsmul, zsmul_eq_mul]
          ring_nf
      _ = b := by simp [Circle.degree_map_zpow, Circle.degree_expLoop]

/-- Move a loop of the boundary torus to the reference point along any given
path, retaining its two winding numbers (X, lines 953–958). -/
theorem crossing_torusCurve_transport {x : Circle × Circle} (γ : Path x x)
    (p : Path x (1, 1)) :
    (γ.trans p).Homotopic (p.trans (torusCurve
      (Circle.degree (γ.map continuous_fst)) (Circle.degree (γ.map continuous_snd)))) := by
  let δ := torusCurve (Circle.degree (γ.map continuous_fst)) (Circle.degree (γ.map continuous_snd))
  have hh : (p.symm.trans (γ.trans p)).Homotopic δ := by
    rw [← Path.Homotopic.Quotient.eq]
    have hEq : torusFundamentalGroupMulEquiv (1, 1)
        (FundamentalGroup.fromPath (.mk (p.symm.trans (γ.trans p)))) =
        torusFundamentalGroupMulEquiv (1, 1) (FundamentalGroup.fromPath (.mk δ)) := by
      rw [torusFundamentalGroupMulEquiv_fromPath, torusFundamentalGroupMulEquiv_fromPath]
      simp only [Path.map_trans, ← Path.map_symm, Circle.degree_symm_trans_trans]
      exact Prod.ext (congrArg Multiplicative.ofAdd (torusCurve_degree _ _).1.symm)
        (congrArg Multiplicative.ofAdd (torusCurve_degree _ _).2.symm)
    exact congrArg FundamentalGroup.toPath ((torusFundamentalGroupMulEquiv _).injective hEq)
  rw [← Path.Homotopic.Quotient.eq] at hh ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hh ⊢
  rw [← hh, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem move_to_torusCurve {x : Circle × Circle} (γ : Path x x)
    (hb : Circle.degree (γ.map continuous_snd) = 1) :
    ∃ p : Path x (1, 1),
      (γ.trans p).Homotopic (p.trans (torusCurve (Circle.degree (γ.map continuous_fst)) 1)) := by
  let p := PathConnectedSpace.somePath x ((1 : Circle), (1 : Circle))
  exact ⟨p, by simpa only [hb] using crossing_torusCurve_transport γ p⟩

/-- Given a circle map homotopic to the identity, its image of the positive generator
has winding one (X §3.1, lines 953–961). -/
theorem degree_comp_expLoop_homotopic_id {f : C(Circle, Circle)}
    (hf : f.Homotopic (ContinuousMap.id Circle)) :
    Circle.degree (Circle.expLoop.map f.continuous) = 1 := by
  let H := hf.some
  rw [← Circle.degree_expLoop]
  apply Circle.degree_eq_of_homotopy _ _
    ⟨fun p ↦ H (p.1, Circle.expLoop p.2),
      H.continuous.comp (continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd))⟩
  · exact fun t ↦ H.map_zero_left _
  · exact fun t ↦ H.map_one_left _
  · intro t
    exact congrArg (fun u ↦ H (t, u)) (Circle.expLoop.source.trans Circle.expLoop.target.symm)

/-- Compose two homotopies comparing loops along basepoint paths
(X, lines 953–958). -/
theorem join_basedComparisons {X : Type*} [TopologicalSpace X] {a b c : X}
    {γ : Path a a} {δ : Path b b} {θ : Path c c} (p : Path a b) (q : Path b c)
    (hp : (γ.trans p).Homotopic (p.trans δ)) (hq : (δ.trans q).Homotopic (q.trans θ)) :
    (γ.trans (p.trans q)).Homotopic ((p.trans q).trans θ) := by
  rw [← Path.Homotopic.Quotient.eq] at hp hq ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at hp hq ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ), hp,
    Path.Homotopic.Quotient.trans_assoc, hq, Path.Homotopic.Quotient.trans_assoc]

private theorem crossingDiskParallel_to_rawSlope :
    ∃ n : ℤ, ∃ p : Path crossingParallelBase (boundaryIncluded (1, 1)),
        (crossingDiskParallel.trans p).Homotopic
          (p.trans ((torusCurve n 1).map boundaryIncluded.continuous)) := by
  obtain ⟨g, hg, p, hp⟩ := crossingDiskParallel_to_tube
  let γ := Circle.expLoop.map g.continuous
  have hγ : Circle.degree (γ.map continuous_snd) = 1 := by
    exact (Circle.degree_congr _ (Circle.expLoop.map (ContinuousMap.snd.comp g).continuous)
      (fun _ ↦ rfl)).trans (degree_comp_expLoop_homotopic_id hg)
  obtain ⟨q, hq⟩ := move_to_torusCurve γ hγ
  let q' := q.map boundaryIncluded.continuous
  refine ⟨Circle.degree (γ.map continuous_fst), p.trans q', ?_⟩
  have he := hq.map boundaryIncluded
  rw [Path.map_trans, Path.map_trans] at he
  exact join_basedComparisons p q' hp he

/-- Given a path transporting one based loop to another and a null-homotopy of the
first loop, the second loop is null-homotopic (X §3.1, lines 953–961). -/
theorem null_of_transported_null {X : Type*} [TopologicalSpace X] {x y : X}
    {γ : Path x x} {δ : Path y y} (p : Path x y) (h : (γ.trans p).Homotopic (p.trans δ))
    (hγ : γ.Homotopic (Path.refl x)) : δ.Homotopic (Path.refl y) := by
  rw [← Path.Homotopic.Quotient.eq] at h hγ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  rw [hγ, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at h
  have hh := congrArg (fun c ↦ (Path.Homotopic.Quotient.mk p).symm.trans c) h
  rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl, eq_comm] at hh

open TauCeti.HurewiczOne in
private theorem loopClass_null_of_homotopic_refl (X : TopCat) {x : X} (γ : Path x x)
    (h : γ.Homotopic (Path.refl x)) : loopClass ℤ γ = 0 := by
  exact ((loopClass_eq_iff γ (Path.refl x)).mpr
    (pathChain_sub_mem_boundaries₁_of_homotopy ℤ h.some)).trans (loopClass_refl ℤ x)

open TauCeti.HurewiczOne in
/-- Given a solid-torus neighborhood of an embedded circle and a null-homotopic loop
in its complement equal to the boundary slope `(n,1)`, that slope maps to zero in
first homology (X §3.1, lines 953–961). -/
theorem boundaryHomologyMap_eq_zero_of_torusCurve
    {X : Type} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {tube : SolidTorus → X} (h : IsSolidTorusNeighborhood f tube)
    (n : ℤ) {x : ↥((range f)ᶜ)} (β : Path x x) (hβ : β.Homotopic (Path.refl x))
    (he : ∀ t, (h.exteriorFrontierHomeomorph ((torusCurve n 1) t) : X) = (β t).val) :
    h.boundaryHomologyMap (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph n 1)
      = 0 := by
  let T := h.exteriorFrontierHomeomorph
  let includeFrontier := ContinuousMap.inclusion h.frontier_subset_compl_range
  let incl := includeFrontier.comp T.toContinuousMap
  let α := (torusCurve n 1).map incl.continuous
  have hαβ : loopClass (X := TopCat.of ↥((range f)ᶜ)) ℤ α =
      loopClass (X := TopCat.of ↥((range f)ᶜ)) ℤ β := by
    apply loopClass_eq_of_apply_eq (X := TopCat.of ↥((range f)ᶜ)) α β
    intro t
    apply Subtype.ext
    exact he t
  have hα : loopClass (X := TopCat.of ↥((range f)ᶜ)) ℤ α = 0 :=
    hαβ.trans (loopClass_null_of_homotopic_refl (TopCat.of ↥((range f)ᶜ)) β hβ)
  change ContinuousMap.singularHomologyMap ℤ 1 includeFrontier
    (FramedBoundaryTorus.torusCurveClass T n 1) = 0
  rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    ← ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_torusClass]
  change H₁AddEquivHomology ℤ (TopCat.of ↥((range f)ᶜ))
    (loopClass (X := TopCat.of ↥((range f)ᶜ)) ℤ α) = 0
  rw [hα, map_zero]

private theorem crossingRawSlope_homology_zero (n : ℤ)
    (p : Path crossingParallelBase (boundaryIncluded (1, 1)))
    (hp : (crossingDiskParallel.trans p).Homotopic
      (p.trans ((torusCurve n 1).map boundaryIncluded.continuous))) :
    crossingTube_isNeighborhood.boundaryHomologyMap
      (FramedBoundaryTorus.torusCurveClass crossingTube_isNeighborhood.exteriorFrontierHomeomorph
        n 1) = 0 := by
  have hγ : (crossingDiskParallel.map forgetFirstComponent.continuous).Homotopic (Path.refl _) := by
    apply Path.Homotopic.Quotient.eq.mp
    have he := crossingDiskParallel_forgetFirst
    rw [← pathClass_refl] at he
    exact congrArg FundamentalGroup.toPath (MulOpposite.op_injective he)
  have hp' := hp.map forgetFirstComponent
  rw [Path.map_trans, Path.map_trans] at hp'
  have hδ := null_of_transported_null (p.map forgetFirstComponent.continuous) hp' hγ
  let β := ((torusCurve n 1).map boundaryIncluded.continuous).map forgetFirstComponent.continuous
  exact boundaryHomologyMap_eq_zero_of_torusCurve crossingTube_isNeighborhood n β hδ
    (fun t ↦ crossingTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply (torusCurve n 1 t))

private abbrev sphereHOne :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)
private abbrev sphereHTwo :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

/-- The positive preferred longitude of the marked crossing boundary, with
basepoint given by the raw tube at `(1, 1)` (X l.953–958). -/
def crossingPreferredLoop : Path (exteriorInComplement (boundaryMap 1 (1, 1)))
    (exteriorInComplement (boundaryMap 1 (1, 1))) :=
  (torusCurve (-crossingFramingNumber) 1).map
    (exteriorInComplement.comp (boundaryMap 1)).continuous

/-- The preferred loop runs along the actual attaching map in its longitude
coordinate (X l.956–958). -/
theorem crossingPreferredLoop_apply (t : I) :
    crossingPreferredLoop t = exteriorInComplement (crossingBoundary (1, Circle.expLoop t)) := by
  change exteriorInComplement (boundaryMap 1 (torusCurve (-crossingFramingNumber) 1 t)) =
    exteriorInComplement (boundaryMap 1 (crossingCoordinates (1, Circle.expLoop t)))
  apply congrArg (fun q ↦ exteriorInComplement (boundaryMap 1 q))
  apply Prod.ext
  · change Circle.exp (2 * Real.pi * ((↑(-crossingFramingNumber) : ℝ) * (t : ℝ))) =
      1 * Circle.exp (2 * Real.pi * (t : ℝ)) ^ (-crossingFramingNumber)
    rw [one_mul, ← Circle.exp_intCast_mul]
    congr 1
    ring
  · change Circle.exp (2 * Real.pi * (1 * (t : ℝ))) = Circle.exp (2 * Real.pi * (t : ℝ))
    rw [one_mul]

/-- A based boundary slope with longitudinal winding one transported from the disk parallel
is the preferred longitude, with the same basepoint path (X, lines 953–958). -/
theorem crossingDiskParallel_rawSlope_preferred {n : ℤ}
    {p : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1)))}
    (hp : (crossingDiskParallel.trans p).Homotopic
      (p.trans ((torusCurve n 1).map (exteriorInComplement.comp (boundaryMap 1)).continuous))) :
    (crossingDiskParallel.trans p).Homotopic (p.trans crossingPreferredLoop) := by
  have h := (crossingTube_isNeighborhood.boundaryHomologyMap_eq_zero_iff sphereHOne sphereHTwo
    (FramedBoundaryTorus.torusCurveClass crossingTube_isNeighborhood.exteriorFrontierHomeomorph
      n 1)).mp (crossingRawSlope_homology_zero n p hp)
  rw [FramedBoundaryTorus.coord_torusCurveClass] at h
  have he : n = -crossingFramingNumber := by
    change n + crossingFramingNumber * 1 = 0 at h
    omega
  simpa only [he, crossingPreferredLoop] using hp

/-- The positive preferred longitude on the geometric satellite attaching
torus is homotopic to the crossing-disk parallel through the link complement,
with the corresponding basepoint transport (X l.953–958, l.1034–1037). -/
theorem crossingDiskParallel_preferredLongitude :
    ∃ p : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      (crossingDiskParallel.trans p).Homotopic (p.trans crossingPreferredLoop) := by
  obtain ⟨n, p, hp⟩ := crossingDiskParallel_to_rawSlope
  exact ⟨p, crossingDiskParallel_rawSlope_preferred hp⟩

/-- The preferred longitude on the geometric crossing boundary is represented
by the ordered two disk loops at the crossing-disk basepoint
(X l.947–958, l.1034–1037). -/
theorem crossingPreferredLoop_based_product :
    ∃ p : Path crossingDiskBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      pathClass ((p.trans crossingPreferredLoop).trans p.symm) =
        pathClass crossingDiskLeftLoop * pathClass crossingDiskRightLoop := by
  obtain ⟨p, hp⟩ := crossingDiskParallel_based_product
  obtain ⟨q, hq⟩ := crossingDiskParallel_preferredLongitude
  refine ⟨p.trans q, ?_⟩
  rw [← hp]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq] at hq ⊢
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  let D := Path.Homotopic.Quotient.mk crossingDiskParallel
  let L := Path.Homotopic.Quotient.mk crossingPreferredLoop
  change D.trans Q = Q.trans L at hq
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  change ((P.trans Q).trans L).trans (Q.symm.trans P.symm) = (P.trans D).trans P.symm
  rw [Path.Homotopic.Quotient.trans_assoc P Q L, ← hq,
    ← Path.Homotopic.Quotient.trans_assoc P D Q,
    Path.Homotopic.Quotient.trans_assoc (P.trans D) Q,
    ← Path.Homotopic.Quotient.trans_assoc Q Q.symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end

end ExoticS4.KnotBar.Satellite.FourPlat
