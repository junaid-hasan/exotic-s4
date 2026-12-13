module

import all Mathlib.Topology.OpenPartialHomeomorph.Basic

/-
Open gluing for the genus-two surface marked by the three bar cuffs.
-/
public import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
public import ExoticS4.Paper.Manifold.OpenGlueMap

/-!
# The surface underlying the knot-bar marking

In X l.652–656 the two self cuffs each pair two ends of one pants, and the
external cuff pairs one end from each pants. Glue the two planar pants to
three cylinders along their six local charts. The graph criterion for
`OpenGlue` gives Hausdorffness because each identification is a closed
equality of disk coordinates.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.StandardMarking

section DisjointCharts

universe u

variable {ι : Type*} {X Y : Type u} [Nonempty ι] [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
private noncomputable def sourceIndex (E : ι → OpenPartialHomeomorph X Y) (x : X) : ι :=
  if h : ∃ i, x ∈ (E i).source then h.choose else Classical.arbitrary ι

private theorem sourceIndex_eq (E : ι → OpenPartialHomeomorph X Y)
    (hE : Pairwise fun i j ↦ Disjoint (E i).source (E j).source)
    {i : ι} {x : X} (hx : x ∈ (E i).source) : sourceIndex E x = i := by
  classical
  let h : ∃ j, x ∈ (E j).source := ⟨i, hx⟩
  rw [sourceIndex, dite_eq_left h]
  by_contra hne
  exact disjoint_left.mp (hE hne) h.choose_spec hx

/-- Partial charts with pairwise disjoint sources and targets form one partial chart. -/
private noncomputable def assemble (E : ι → OpenPartialHomeomorph X Y)
    (hS : Pairwise fun i j ↦ Disjoint (E i).source (E j).source)
    (hT : Pairwise fun i j ↦ Disjoint (E i).target (E j).target) :
    OpenPartialHomeomorph X Y where
  toFun x := E (sourceIndex E x) x
  invFun y := (E (sourceIndex (fun i ↦ (E i).symm) y)).symm y
  source := ⋃ i, (E i).source
  target := ⋃ i, (E i).target
  map_source' x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [sourceIndex_eq E hS hi]
    exact mem_iUnion_of_mem i ((E i).map_source hi)
  map_target' y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [sourceIndex_eq (fun i ↦ (E i).symm) hT hi]
    exact mem_iUnion_of_mem i ((E i).map_target hi)
  left_inv' x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [sourceIndex_eq E hS hi, sourceIndex_eq (fun i ↦ (E i).symm) hT ((E i).map_source hi)]
    exact (E i).left_inv hi
  right_inv' y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [sourceIndex_eq (fun i ↦ (E i).symm) hT hi, sourceIndex_eq E hS ((E i).map_target hi)]
    exact (E i).right_inv hi
  open_source := isOpen_iUnion fun i ↦ (E i).open_source
  open_target := isOpen_iUnion fun i ↦ (E i).open_target
  continuousOn_toFun := by
    rw [continuousOn_iUnion_iff_of_isOpen fun i ↦ (E i).open_source]
    exact fun i ↦ (E i).continuousOn.congr fun _ hx ↦ by rw [sourceIndex_eq E hS hx]
  continuousOn_invFun := by
    rw [continuousOn_iUnion_iff_of_isOpen fun i ↦ (E i).open_target]
    exact fun i ↦ (E i).symm.continuousOn.congr fun _ hy ↦ by
      rw [sourceIndex_eq (fun j ↦ (E j).symm) hT hy]

private theorem graph_assemble (E : ι → OpenPartialHomeomorph X Y) (hS hT) :
    OpenGlue.graph (assemble E hS hT) = ⋃ i, OpenGlue.graph (E i) := by
  ext ⟨x, y⟩
  simp only [OpenGlue.graph, mem_ofPred_eq, mem_iUnion]
  rw [show (assemble E hS hT).source = ⋃ i, (E i).source from rfl, mem_iUnion]
  change ((∃ i, x ∈ (E i).source) ∧ E (sourceIndex E x) x = y) ↔
    ∃ i, x ∈ (E i).source ∧ E i x = y
  constructor
  · rintro ⟨⟨i, hi⟩, he⟩
    exact ⟨i, hi, by rwa [sourceIndex_eq E hS hi] at he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, by rwa [sourceIndex_eq E hS hi]⟩

end DisjointCharts

/-- The disjoint union of the three annular cuff charts. -/
abbrev CuffPieces := Σ _ : Fin 3, Circle × ℝ

/-- The disjoint union of the two planar pants charts. -/
abbrev PantsPieces := Σ _ : Fin 2, planarPants

private noncomputable def cuffTag (j : Fin 3) : OpenPartialHomeomorph (Circle × ℝ) CuffPieces :=
  IsOpenEmbedding.toOpenPartialHomeomorph (Sigma.mk (β := fun _ : Fin 3 ↦ Circle × ℝ) j)
    (show IsOpenEmbedding (Sigma.mk (β := fun _ : Fin 3 ↦ Circle × ℝ) j) from
      IsOpenEmbedding.sigmaMk)

private noncomputable def pantsTag (i : Fin 2) : OpenPartialHomeomorph planarPants PantsPieces :=
  IsOpenEmbedding.toOpenPartialHomeomorph (Sigma.mk (β := fun _ : Fin 2 ↦ planarPants) i)
    (show IsOpenEmbedding (Sigma.mk (β := fun _ : Fin 2 ↦ planarPants) i) from
      IsOpenEmbedding.sigmaMk)

private noncomputable def legChart (ir : Fin 2 × Fin 3) :
    OpenPartialHomeomorph CuffPieces PantsPieces :=
  ((cuffTag (pantsLegCuff ir.1 ir.2)).symm.trans (cuffToPants ir.1 ir.2)).trans (pantsTag ir.1)

private theorem cuffTag_symm_mk (j : Fin 3) (p : Circle × ℝ) :
    (cuffTag j).symm ⟨j, p⟩ = p :=
  IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

private theorem pantsTag_symm_mk (i : Fin 2) (z : planarPants) :
    (pantsTag i).symm ⟨i, z⟩ = z :=
  IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

private theorem legChart_apply (ir : Fin 2 × Fin 3) (p : Circle × ℝ) :
    legChart ir ⟨pantsLegCuff ir.1 ir.2, p⟩ = ⟨ir.1, cuffToPants ir.1 ir.2 p⟩ := by
  change pantsTag ir.1 (cuffToPants ir.1 ir.2
    ((cuffTag (pantsLegCuff ir.1 ir.2)).symm ⟨pantsLegCuff ir.1 ir.2, p⟩)) = _
  rw [cuffTag_symm_mk]
  rfl

private theorem mem_legChart_source (ir : Fin 2 × Fin 3) (p : CuffPieces) :
    p ∈ (legChart ir).source ↔
      p.1 = pantsLegCuff ir.1 ir.2 ∧ p.2 ∈ (cuffToPants ir.1 ir.2).source := by
  simp only [legChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]
  have hs : (pantsTag ir.1).source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have ht : (cuffTag (pantsLegCuff ir.1 ir.2)).target =
      range (Sigma.mk (β := fun _ : Fin 3 ↦ Circle × ℝ) (pantsLegCuff ir.1 ir.2)) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  simp only [hs, ht, mem_univ, and_true]
  obtain ⟨j, q⟩ := p
  constructor
  · rintro ⟨⟨q', h⟩, hp⟩
    cases h
    exact ⟨rfl, by simpa only [cuffTag_symm_mk] using hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨⟨q, rfl⟩, by simpa only [cuffTag_symm_mk] using hp⟩

private theorem mem_legChart_target (ir : Fin 2 × Fin 3) (z : PantsPieces) :
    z ∈ (legChart ir).target ↔
      z.1 = ir.1 ∧ z.2 ∈ (cuffToPants ir.1 ir.2).target := by
  simp only [legChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    mem_inter_iff, mem_preimage]
  have hs : (cuffTag (pantsLegCuff ir.1 ir.2)).source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have ht : (pantsTag ir.1).target =
      range (Sigma.mk (β := fun _ : Fin 2 ↦ planarPants) ir.1) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  simp only [hs, ht, mem_univ, and_true]
  obtain ⟨j, q⟩ := z
  constructor
  · rintro ⟨⟨q', h⟩, hz⟩
    cases h
    exact ⟨rfl, by simpa only [pantsTag_symm_mk] using hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨⟨q, rfl⟩, by simpa only [pantsTag_symm_mk] using hz⟩

private theorem cuffSide_injective :
    Injective (fun ir : Fin 2 × Fin 3 ↦
      (pantsLegCuff ir.1 ir.2, pantsLegReversed ir.1 ir.2)) := by decide

private theorem legChart_disjoint_sources : Pairwise fun ir js : Fin 2 × Fin 3 ↦
    Disjoint (legChart ir).source (legChart js).source := by
  intro ir js hne
  refine disjoint_left.mpr fun p hp hq ↦ ?_
  obtain ⟨hi, hp⟩ := (mem_legChart_source ir p).mp hp
  obtain ⟨hj, hq⟩ := (mem_legChart_source js p).mp hq
  rw [cuffToPants_source] at hp hq
  apply hne (cuffSide_injective (Prod.ext (hi.symm.trans hj) ?_))
  cases h₁ : pantsLegReversed ir.1 ir.2 <;> cases h₂ : pantsLegReversed js.1 js.2 <;>
    simp_all [legFlip, cuffFlip, cuffAngleFlip] <;> linarith

private theorem legChart_disjoint_targets : Pairwise fun ir js : Fin 2 × Fin 3 ↦
    Disjoint (legChart ir).target (legChart js).target := by
  intro ir js hne
  refine disjoint_left.mpr fun z hz hw ↦ ?_
  obtain ⟨hi, hz⟩ := (mem_legChart_target ir z).mp hz
  obtain ⟨hj, hw⟩ := (mem_legChart_target js z).mp hw
  rw [cuffToPants_target] at hz hw
  exact endCoords_disjoint z.2.property
    (fun h ↦ hne (Prod.ext (hi.symm.trans hj) h)) ⟨hz, hw⟩

/-- Simultaneously identify the two sides of each cuff with the prescribed pants ends. -/
noncomputable def markingGlue : OpenPartialHomeomorph CuffPieces PantsPieces :=
  assemble legChart legChart_disjoint_sources legChart_disjoint_targets

private theorem graph_legChart (ir : Fin 2 × Fin 3) (p : CuffPieces) (z : PantsPieces) :
    (p, z) ∈ OpenGlue.graph (legChart ir) ↔
      p.1 = pantsLegCuff ir.1 ir.2 ∧ z.1 = ir.1 ∧
      cuffDisk (legFlip (pantsLegReversed ir.1 ir.2) p.2) = endCoord ir.2 z.2 := by
  change (p ∈ (legChart ir).source ∧ legChart ir p = z) ↔ _
  rw [mem_legChart_source]
  constructor
  · rintro ⟨⟨hp, hs⟩, rfl⟩
    have happly : legChart ir p = ⟨ir.1, cuffToPants ir.1 ir.2 p.2⟩ := by
      obtain ⟨j, q⟩ := p
      cases hp
      exact legChart_apply _ _
    rw [happly]
    exact ⟨hp, rfl, (cuffToPants_eq_iff _ _ _ _).mp ⟨hs, rfl⟩⟩
  · rintro ⟨hp, hz, he⟩
    obtain ⟨hs, he⟩ := (cuffToPants_eq_iff _ _ _ _).mpr he
    refine ⟨⟨hp, hs⟩, ?_⟩
    obtain ⟨j, q⟩ := p
    obtain ⟨k, w⟩ := z
    cases hp
    cases hz
    change cuffToPants ir.1 ir.2 q = w at he
    change legChart ir ⟨pantsLegCuff ir.1 ir.2, q⟩ = ⟨ir.1, w⟩
    rw [legChart_apply, he]

/-- The actual topological surface of the three-cuff marking. -/
abbrev MarkedSurface := OpenGlue markingGlue

private theorem isClosed_graph_legChart (ir : Fin 2 × Fin 3) :
    IsClosed (OpenGlue.graph (legChart ir)) := by
  let j := pantsLegCuff ir.1 ir.2
  let flip := legFlip (pantsLegReversed ir.1 ir.2)
  let tag : (Circle × ℝ) × planarPants → CuffPieces × PantsPieces :=
    Prod.map (Sigma.mk (β := fun _ : Fin 3 ↦ Circle × ℝ) j)
      (Sigma.mk (β := fun _ : Fin 2 ↦ planarPants) ir.1)
  have hj : IsClosedEmbedding (Sigma.mk (β := fun _ : Fin 3 ↦ Circle × ℝ) j) :=
    IsClosedEmbedding.sigmaMk
  have hi : IsClosedEmbedding (Sigma.mk (β := fun _ : Fin 2 ↦ planarPants) ir.1) :=
    IsClosedEmbedding.sigmaMk
  have ht : IsClosedEmbedding tag := hj.prodMap hi
  have hc : Continuous (fun z : planarPants ↦ endCoord ir.2 z) := by
    obtain ⟨i, r⟩ := ir
    fin_cases r
    · exact continuous_subtypeVal
    · exact continuous_subtypeVal.sub continuous_const
    · exact (continuous_const.mul continuous_subtypeVal).inv₀
        fun z ↦ mul_ne_zero (by norm_num) z.property.1
  have he : OpenGlue.graph (legChart ir) =
      tag '' {p | cuffDisk (flip p.1) = endCoord ir.2 p.2} := by
    ext ⟨p, z⟩
    rw [graph_legChart]
    constructor
    · rintro ⟨hp, hz, h⟩
      obtain ⟨jp, pp⟩ := p
      obtain ⟨jz, zz⟩ := z
      cases hp
      cases hz
      exact ⟨(pp, zz), h, rfl⟩
    · rintro ⟨⟨pp, zz⟩, h, he⟩
      cases he
      exact ⟨rfl, rfl, h⟩
  rw [he]
  exact ht.isClosedMap _ (isClosed_eq
    (continuous_cuffDisk.comp (flip.continuous.comp continuous_fst)) (hc.comp continuous_snd))

/-- Each branch is a closed graph, and there are only six branches. -/
theorem isClosed_graph_markingGlue : IsClosed (OpenGlue.graph markingGlue) := by
  rw [markingGlue, graph_assemble]
  exact isClosed_iUnion_of_finite isClosed_graph_legChart

instance : T2Space MarkedSurface := OpenGlue.t2Space isClosed_graph_markingGlue

/-- The inclusion of one complete cuff cylinder. -/
noncomputable def cuffInclusion (j : Fin 3) (p : Circle × ℝ) : MarkedSurface :=
  OpenGlue.inl markingGlue ⟨j, p⟩

/-- The inclusion of one complete planar pants. -/
noncomputable def pantsInclusion (i : Fin 2) (z : planarPants) : MarkedSurface :=
  OpenGlue.inr markingGlue ⟨i, z⟩

theorem isOpenEmbedding_cuffInclusion (j : Fin 3) : IsOpenEmbedding (cuffInclusion j) :=
  OpenGlue.isOpenEmbedding_inl.comp IsOpenEmbedding.sigmaMk

theorem isOpenEmbedding_pantsInclusion (i : Fin 2) : IsOpenEmbedding (pantsInclusion i) :=
  OpenGlue.isOpenEmbedding_inr.comp IsOpenEmbedding.sigmaMk

/-- Exact gluing relation between a cuff point and a pants point. -/
theorem cuffInclusion_eq_pantsInclusion (j : Fin 3) (p : Circle × ℝ) (i : Fin 2)
    (z : planarPants) :
    cuffInclusion j p = pantsInclusion i z ↔
      ∃ r, j = pantsLegCuff i r ∧
        cuffDisk (legFlip (pantsLegReversed i r) p) = endCoord r z := by
  change (OpenGlue.inl markingGlue ⟨j, p⟩ = OpenGlue.inr markingGlue ⟨i, z⟩) ↔ _
  rw [OpenGlue.inl_eq_inr_iff]
  change ((⟨j, p⟩, ⟨i, z⟩) ∈ OpenGlue.graph markingGlue) ↔ _
  rw [markingGlue, graph_assemble, mem_iUnion]
  constructor
  · rintro ⟨⟨k, r⟩, h⟩
    obtain ⟨hj, hk, he⟩ := (graph_legChart _ _ _).mp h
    change i = k at hk
    subst k
    exact ⟨r, hj, he⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨(i, r), (graph_legChart _ _ _).mpr ⟨hr, rfl, he⟩⟩

private theorem cuffSide_surjective :
    Surjective (fun ir : Fin 2 × Fin 3 ↦
      (pantsLegCuff ir.1 ir.2, pantsLegReversed ir.1 ir.2)) := by decide

private theorem cuffDisk_flip_source (b : Bool) (p : Circle × ℝ)
    (hb : b = decide (0 < p.2)) (hp : p.2 ≠ 0) :
    0 < (legFlip b p).2 := by
  subst b
  by_cases ht : 0 < p.2
  · simp [ht, legFlip, cuffAngleFlip]
  · simpa [ht, legFlip, cuffFlip, cuffAngleFlip] using lt_of_le_of_ne (le_of_not_gt ht) hp

/-- Away from its middle circle, a cuff lies in one of the attaching pants. -/
theorem exists_pants_of_cuff (j : Fin 3) (p : Circle × ℝ) (hp : p.2 ≠ 0) :
    ∃ i r z, j = pantsLegCuff i r ∧ cuffInclusion j p = pantsInclusion i z ∧
      cuffDisk (legFlip (pantsLegReversed i r) p) = endCoord r z := by
  obtain ⟨⟨i, r⟩, h⟩ := cuffSide_surjective (j, decide (0 < p.2))
  have hj : j = pantsLegCuff i r := (congrArg Prod.fst h).symm
  have ht : 0 < (legFlip (pantsLegReversed i r) p).2 :=
    cuffDisk_flip_source _ p (congrArg Prod.snd h) hp
  let z := cuffToPants i r p
  have hs : p ∈ (cuffToPants i r).source := by
    rw [cuffToPants_source]
    exact ht
  have he := (cuffToPants_eq_iff i r p z).mp ⟨hs, rfl⟩
  exact ⟨i, r, z, hj, (cuffInclusion_eq_pantsInclusion _ _ _ _).mpr ⟨r, hj, he⟩, he⟩

/-- The marked circle is the zero-height slice of its embedded cuff chart. -/
noncomputable def markedCuff (j : Fin 3) : C(Circle, MarkedSurface) where
  toFun u := cuffInclusion j (u, 0)
  continuous_toFun := (isOpenEmbedding_cuffInclusion j).continuous.comp
    (continuous_id.prodMk continuous_const)

theorem isEmbedding_markedCuff (j : Fin 3) : IsEmbedding (markedCuff j) :=
  (isOpenEmbedding_cuffInclusion j).isEmbedding.comp (isEmbedding_prodMkLeft 0)

theorem disjoint_markedCuffs : Pairwise fun j k ↦ Disjoint (range (markedCuff j))
    (range (markedCuff k)) := by
  intro j k hjk
  refine disjoint_left.mpr ?_
  rintro _ ⟨u, rfl⟩ ⟨v, h⟩
  exact hjk ((congrArg Sigma.fst (OpenGlue.inl_injective h)).symm)

/-- The pants are precisely what remains after cutting along all three marked circles. -/
theorem pants_complement_cuffs :
    (⋃ i, range (pantsInclusion i)) = (⋃ j, range (markedCuff j))ᶜ := by
  ext x
  constructor
  · rintro hx
    rw [mem_iUnion] at hx
    obtain ⟨i, z, rfl⟩ := hx
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨j, u, h⟩
    obtain ⟨r, -, he⟩ := (cuffInclusion_eq_pantsInclusion j (u, 0) i z).mp h
    have hne := endCoord_ne_zero r z.property
    rw [← he] at hne
    have hzero : (legFlip (pantsLegReversed i r) (u, 0)).2 = 0 := by
      cases hb : pantsLegReversed i r <;> simp [legFlip, cuffFlip, cuffAngleFlip]
    have hpos := (cuffDisk_ne_zero_iff _).mp hne
    rw [hzero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · intro hx
    obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
    · obtain ⟨j, p⟩ := p
      have hne : p.2 ≠ 0 := by
        intro h
        apply hx
        exact mem_iUnion_of_mem j ⟨p.1, congrArg (cuffInclusion j) (Prod.ext rfl h.symm)⟩
      obtain ⟨i, r, z, -, he, -⟩ := exists_pants_of_cuff j p hne
      exact mem_iUnion_of_mem i ⟨z, he.symm⟩
    · exact mem_iUnion_of_mem z.1 ⟨z.2, rfl⟩

private theorem abs_legFlip_height (b : Bool) (p : Circle × ℝ) :
    |(legFlip b p).2| = |p.2| := by
  cases b
  · exact abs_neg _
  · rfl

private theorem abs_legFlip_symm_height (b : Bool) (p : Circle × ℝ) :
    |((legFlip b).symm p).2| = |p.2| := by
  rw [← abs_legFlip_height b ((legFlip b).symm p), Homeomorph.apply_symm_apply]

/-- The closed planar pants obtained by truncating the three marked ends. -/
def compactPants : Set ℂ :=
  {z | (1 / 4 : ℝ) ≤ ‖z‖ ∧ (1 / 4 : ℝ) ≤ ‖z - 1‖ ∧ ‖z‖ ≤ 2}

/-- The truncation used for both the genus-two surface and the knot-bar annulus is compact. -/
theorem isCompact_compactPants : IsCompact compactPants := by
  have h₀ := isClosed_le (f := fun _ : ℂ ↦ (1 / 4 : ℝ)) continuous_const continuous_norm
  have h₁ := isClosed_le (f := fun _ : ℂ ↦ (1 / 4 : ℝ)) continuous_const
    (continuous_norm.comp (continuous_id.sub continuous_const) :
      Continuous fun z : ℂ ↦ ‖z - 1‖)
  have h₂ := isClosed_le (g := fun _ : ℂ ↦ (2 : ℝ)) continuous_norm continuous_const
  exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (h₀.inter (h₁.inter h₂))
    fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.2

/-- The compact truncation avoids the two finite punctures (X l.857–864). -/
theorem compactPants_subset_pants : compactPants ⊆ PantsShear.pants := by
  intro z hz
  constructor
  · intro h
    have hh := hz.1
    norm_num [h] at hh
  · intro h
    have hh := hz.2.1
    norm_num [h] at hh

/-- All three end coordinates are bounded away from zero on the compact core (X l.857–864). -/
theorem mem_compactPants_iff (z : planarPants) :
    (z : ℂ) ∈ compactPants ↔ ∀ r, (1 / 4 : ℝ) ≤ ‖endCoord r z‖ := by
  have hp : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
  have h₂ : (1 / 4 : ℝ) ≤ ‖(2 * (z : ℂ))⁻¹‖ ↔ ‖(z : ℂ)‖ ≤ 2 := by
    rw [norm_outerCoord, ← one_div]
    rw [le_div_iff₀ (by positivity : 0 < 2 * ‖(z : ℂ)‖)]
    constructor <;> intro h <;> linarith
  constructor
  · intro hz r
    fin_cases r
    · exact hz.1
    · exact hz.2.1
    · exact h₂.mpr hz.2.2
  · intro h
    exact ⟨h 0, h 1, h₂.mp (h 2)⟩

private def cuffCompact : Set CuffPieces :=
  ⋃ j, Sigma.mk j '' ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)

private def pantsCompact : Set PantsPieces :=
  ⋃ i, Sigma.mk i '' ((↑) ⁻¹' compactPants : Set planarPants)

private theorem isCompact_cuffCompact : IsCompact cuffCompact :=
  isCompact_iUnion fun _ ↦ (isCompact_univ.prod isCompact_Icc).image continuous_sigmaMk

private theorem isCompact_pantsCompact : IsCompact pantsCompact :=
  isCompact_iUnion fun _ ↦ (IsInducing.subtypeVal.isCompact_preimage' isCompact_compactPants
    (by rw [Subtype.range_coe]; exact compactPants_subset_pants)).image continuous_sigmaMk

/-- Compactness of the closed marked surface follows from truncated pants and compact
height intervals in the three cuffs. -/
instance : CompactSpace MarkedSurface := by
  apply OpenGlue.compactSpace isCompact_cuffCompact isCompact_pantsCompact
  apply eq_univ_of_forall
  intro x
  obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
  · obtain ⟨j, p⟩ := p
    change cuffInclusion j p ∈ _
    by_cases hp : |p.2| ≤ 1
    · exact Or.inl ⟨⟨j, p⟩, mem_iUnion_of_mem j ⟨p, ⟨trivial, abs_le.mp hp⟩, rfl⟩, rfl⟩
    · have hp₀ : p.2 ≠ 0 := by intro h; simp [h] at hp
      obtain ⟨i, r, z, -, he, hd⟩ := exists_pants_of_cuff j p hp₀
      have ht : 0 < (legFlip (pantsLegReversed i r) p).2 :=
        (cuffDisk_ne_zero_iff _).mp (hd ▸ endCoord_ne_zero r z.property)
      have ht' : ¬ (legFlip (pantsLegReversed i r) p).2 ≤ 1 := by
        intro h
        apply hp
        rwa [← abs_legFlip_height (pantsLegReversed i r) p, abs_of_pos ht]
      have hq : (1 / 4 : ℝ) < ‖endCoord r z‖ := by
        rw [← hd, norm_cuffDisk]
        exact lt_of_not_ge (fun h ↦ ht' ((cuffRadius_le_quarter_iff ht).mp h))
      have hr : endCoord r z ∈ endDisk := by
        rw [← hd]
        exact cuffDisk_mem_endDisk _ ht
      have hc : (z : ℂ) ∈ compactPants := (mem_compactPants_iff z).mpr fun s ↦ by
        by_cases hsr : r = s
        · exact hsr ▸ hq.le
        · by_contra! hs
          exact endCoords_disjoint z.property hsr ⟨hr,
            norm_pos_iff.mpr (endCoord_ne_zero s z.property), by linarith⟩
      exact Or.inr ⟨⟨i, z⟩, mem_iUnion_of_mem i ⟨z, hc, rfl⟩, he.symm⟩
  · obtain ⟨i, z⟩ := z
    change pantsInclusion i z ∈ _
    by_cases hz : (z : ℂ) ∈ compactPants
    · exact Or.inr ⟨⟨i, z⟩, mem_iUnion_of_mem i ⟨z, hz, rfl⟩, rfl⟩
    · rw [mem_compactPants_iff, not_forall] at hz
      obtain ⟨r, hr⟩ := hz
      have hr' := lt_of_not_ge hr
      have hD : endCoord r z ∈ endDisk :=
        ⟨norm_pos_iff.mpr (endCoord_ne_zero r z.property), by linarith⟩
      let q := cuffDiskInv (endCoord r z)
      let f := legFlip (pantsLegReversed i r)
      let p := f.symm q
      have hf : f p = q := f.apply_symm_apply q
      have he : cuffDisk (f p) = endCoord r z := by rw [hf]; exact cuffDisk_cuffDiskInv hD
      have ht : 0 < q.2 := (cuffDisk_ne_zero_iff q).mp (by
        rw [← hf, he]
        exact endCoord_ne_zero r z.property)
      have hq : q.2 ≤ 1 := (cuffRadius_le_quarter_iff ht).mp (by
        rw [← norm_cuffDisk, ← hf, he]
        exact hr'.le)
      have hp : p.2 ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.mp
        change |((legFlip (pantsLegReversed i r)).symm q).2| ≤ 1
        rwa [abs_legFlip_symm_height, abs_of_pos ht]
      let j := pantsLegCuff i r
      have hpz : cuffInclusion j p = pantsInclusion i z :=
        (cuffInclusion_eq_pantsInclusion j p i z).mpr ⟨r, rfl, he⟩
      exact Or.inl ⟨⟨j, p⟩, mem_iUnion_of_mem j ⟨p, ⟨trivial, hp⟩, rfl⟩, hpz⟩

/-- The marked leg in the planar pants, regarded as a point of the open subtype. -/
noncomputable def pantsLegPoint (r : Fin 3) (t : I) : planarPants :=
  ⟨PantsShear.legLoop r t, PantsShear.legLoop_mem r t⟩

/-- The six positive pants loops have the prescribed cuff direction and height
in the actual quotient. -/
theorem pantsLegPoint_eq_cuff (i : Fin 2) (r : Fin 3) (t : I) :
    pantsInclusion i (pantsLegPoint r t) =
      cuffInclusion (pantsLegCuff i r)
        ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
          pantsLegHeight i r) := by
  symm
  apply (cuffInclusion_eq_pantsInclusion _ _ _ _).mpr
  refine ⟨r, rfl, ?_⟩
  change _ = endCoord r (PantsShear.legLoop r t)
  rw [endCoord_legLoop, expLoop_reverse]
  have hrad : cuffRadius 1 = (1 / 4 : ℝ) := by norm_num [cuffRadius]
  have hrev : ∀ i r, legFlip (pantsLegReversed i r)
      ((if pantsLegReversed i r then (Circle.expLoop t)⁻¹ else Circle.expLoop t),
        pantsLegHeight i r) = (Circle.expLoop t, 1) := by
    intro i r
    fin_cases i <;> fin_cases r <;>
      norm_num [pantsLegReversed, pantsLegHeight, legFlip, cuffFlip, cuffAngleFlip]
  rw [hrev]
  norm_num [cuffDisk, hrad]

end ExoticS4.KnotBar.StandardMarking
