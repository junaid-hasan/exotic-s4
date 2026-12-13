import ExoticS4.Paper.Manifold.FourPlatCrossingDisk
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The exterior as a deformation retract of the link complement

In X l.947–961 the compact exterior supplies the peripheral tori, while diagram
loops are naturally defined in the complement of the cores. Radial deformation
inside the disjoint tubes identifies the two based groups and fixes every
point of the peripheral tori.
-/

open Set Topology Metric unitInterval

namespace TauCeti.IsSolidTorusLinkNeighborhood

noncomputable section

variable {ι X : Type*} [TopologicalSpace X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

/-- The complement of the link cores in the ambient space. -/
abbrev coreComplement (f : ι → Circle → X) : Set X := (⋃ i, range (f i))ᶜ

private def radialFactor (t : I) (z : ℂ) : ℝ := (1 - (t : ℝ)) + (t : ℝ) / ‖z‖

private theorem norm_radialFactor_smul (t : I) {z : ℂ} (hz : z ≠ 0) :
    ‖radialFactor t z • z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) := by
  have hn := norm_pos_iff.mpr hz
  have hc : 0 ≤ radialFactor t z :=
    add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 hn.le)
  rw [norm_smul, Real.norm_of_nonneg hc, radialFactor]
  field_simp

private def radialExpand (t : I) (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) : SolidTorus :=
  (⟨radialFactor t q.1.val • q.1.val, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_radialFactor_smul t hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr (mem_closedBall_zero_iff.mp q.1.property))]⟩, q.2)

private theorem radialExpand_ne_zero (t : I) (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    ((radialExpand t q hq).1 : ℂ) ≠ 0 := by
  have hn := norm_pos_iff.mpr hq
  apply norm_pos_iff.mp
  change 0 < ‖radialFactor t q.1.val • q.1.val‖
  rw [norm_radialFactor_smul t hq]
  by_cases ht : 0 < (t : ℝ)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hn.le) ht
  · have he := le_antisymm (le_of_not_gt ht) t.property.1
    simpa [he] using hn

private theorem radialExpand_zero (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    radialExpand 0 q hq = q := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  simp [radialExpand, radialFactor]

private theorem radialExpand_fixed (t : I) (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0)
    (hn : ‖(q.1 : ℂ)‖ = 1) : radialExpand t q hq = q := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  have ht : radialFactor t q.1.val = 1 := by simp [radialFactor, hn]
  simp [radialExpand, ht]

private theorem radialExpand_boundary (q : SolidTorus) (hq : (q.1 : ℂ) ≠ 0) :
    ‖((radialExpand 1 q hq).1 : ℂ)‖ = 1 := by
  change ‖radialFactor 1 q.1.val • q.1.val‖ = 1
  rw [norm_radialFactor_smul 1 hq]
  simp

variable (h : IsSolidTorusLinkNeighborhood f Φ)

include h in
private theorem image_mem_coreComplement {i : ι} {q : SolidTorus}
    (hq : (q.1 : ℂ) ≠ 0) : Φ i q ∈ coreComplement f := by
  intro hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain rfl | hij := eq_or_ne i j
  · exact hq ((h.neighborhood i).apply_mem_range_iff q |>.mp hj)
  · exact disjoint_left.mp (h.pairwiseDisjoint_range hij) (mem_range_self q)
      (image_subset_range _ _ ((h.neighborhood j).range_subset_image hj))

include h in
private theorem nonzero_of_mem_coreComplement {i : ι} {q : SolidTorus}
    (hx : Φ i q ∈ coreComplement f) : (q.1 : ℂ) ≠ 0 := by
  intro hq
  exact hx (mem_iUnion_of_mem i ((h.neighborhood i).apply_mem_range_iff q |>.mpr hq))

omit [TopologicalSpace X] in
private theorem boundary_of_mem_exterior {i : ι} {q : SolidTorus}
    (hx : Φ i q ∈ linkExterior Φ) : ‖(q.1 : ℂ)‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.mp q.1.property)
    (le_of_not_gt fun hn ↦ mem_linkExterior.mp hx i ⟨q, hn, rfl⟩)

include h in
private theorem mem_exterior_of_boundary {i : ι} {q : SolidTorus}
    (hq : ‖(q.1 : ℂ)‖ = 1) : Φ i q ∈ linkExterior Φ := by
  apply mem_linkExterior.mpr
  intro j hj
  obtain rfl | hij := eq_or_ne i j
  · obtain ⟨u, hu, he⟩ := hj
    obtain rfl := (h.neighborhood i).isEmbedding.injective he
    exact hu.ne hq
  · exact disjoint_left.mp (h.pairwiseDisjoint_range hij) (mem_range_self q)
      (image_subset_range _ _ hj)

include h in
/-- Removing the interiors of the solid tori also removes the link cores. -/
theorem linkExterior_subset_coreComplement : linkExterior Φ ⊆ coreComplement f := by
  intro x hx hk
  obtain ⟨i, hi⟩ := mem_iUnion.mp hk
  exact mem_linkExterior.mp hx i ((h.neighborhood i).range_subset_image hi)

include h in
/-- Given disjoint solid-torus neighborhoods of a link and a continuous family
with nonzero normal coordinate in one tube, radial expansion gives a family on
its boundary without changing the core-circle projection (X §3.1, lines 947–961). -/
theorem tubeFamily_homotopic_boundary {Y : Type*} [TopologicalSpace Y] (i : ι)
    (q : C(Y, SolidTorus)) (hn : ∀ y, (q y).1.val ≠ 0) :
    ∃ (g : C(Y, Circle × Circle)) (F : C(I × Y, coreComplement f)),
      (∀ y, (g y).2 = (q y).2) ∧ (∀ y, (F (0, y)).val = Φ i (q y)) ∧
        ∀ y, (F (1, y)).val = Φ i (SolidTorus.boundaryInclusion (g y)) := by
  let G (p : I × Y) := radialExpand p.1 (q p.2) (hn p.2)
  have hz : Continuous (fun p : I × Y ↦ (q p.2).1.val) :=
    continuous_subtypeVal.comp (continuous_fst.comp (q.continuous.comp continuous_snd))
  have ht : Continuous (fun p : I × Y ↦ p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hr : Continuous (fun p : I × Y ↦ radialFactor p.1 (q p.2).1.val) :=
    (continuous_const.sub ht).add (ht.div hz.norm (fun p ↦ norm_ne_zero_iff.mpr (hn p.2)))
  have hG : Continuous G :=
    (((hr.smul hz).subtype_mk _).prodMk (continuous_snd.comp (q.continuous.comp continuous_snd)))
  let E (y : Y) := G (1, y)
  have hE : Continuous E := hG.comp (continuous_const.prodMk continuous_id)
  let g : C(Y, Circle × Circle) :=
    ⟨fun y ↦ (⟨(E y).1.val, mem_sphere_zero_iff_norm.mpr (radialExpand_boundary _ _)⟩, (E y).2),
      ((continuous_subtypeVal.comp (continuous_fst.comp hE)).subtype_mk _).prodMk
        (continuous_snd.comp hE)⟩
  let F : C(I × Y, coreComplement f) :=
    ⟨fun p ↦ ⟨Φ i (G p), h.image_mem_coreComplement (radialExpand_ne_zero _ _ _)⟩,
      ((h.neighborhood i).isEmbedding.continuous.comp hG).subtype_mk _⟩
  refine ⟨g, F, fun _ ↦ rfl, fun y ↦ ?_, fun _ ↦ rfl⟩
  exact congrArg (Φ i) (radialExpand_zero (q y) (hn y))

private abbrev TubeDomain (f : ι → Circle → X) (Φ : ι → SolidTorus → X) (i : ι) :
    Set (I × ↥(coreComplement f)) := {p | (p.2 : X) ∈ range (Φ i)}

private def readTube (i : ι) (p : TubeDomain f Φ i) : SolidTorus :=
  (h.neighborhood i).isEmbedding.toHomeomorph.symm ⟨p.val.2, p.property⟩

private theorem apply_readTube (i : ι) (p : TubeDomain f Φ i) :
    Φ i (h.readTube i p) = p.val.2 :=
  congrArg Subtype.val ((h.neighborhood i).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨p.val.2, p.property⟩)

private theorem readTube_ne_zero (i : ι) (p : TubeDomain f Φ i) :
    ((h.readTube i p).1 : ℂ) ≠ 0 :=
  h.nonzero_of_mem_coreComplement (h.apply_readTube i p ▸ p.val.2.property)

private theorem readTube_continuous (i : ι) : Continuous (h.readTube i) :=
  (h.neighborhood i).isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)

private def expandInTube (i : ι) (p : TubeDomain f Φ i) : ↥(coreComplement f) :=
  let q := radialExpand p.val.1 (h.readTube i p) (h.readTube_ne_zero i p)
  ⟨Φ i q, h.image_mem_coreComplement
    (radialExpand_ne_zero p.val.1 (h.readTube i p) (h.readTube_ne_zero i p))⟩

private theorem expandInTube_continuous (i : ι) : Continuous (h.expandInTube i) := by
  have ht : Continuous (fun p : TubeDomain f Φ i ↦ ((p.val.1 : I) : ℝ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hz : Continuous (fun p : TubeDomain f Φ i ↦ ((h.readTube i p).1 : ℂ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp (h.readTube_continuous i))
  have hn : Continuous (fun p : TubeDomain f Φ i ↦ radialFactor p.val.1 (h.readTube i p).1.val) :=
    (continuous_const.sub ht).add (ht.div hz.norm (fun p ↦ norm_ne_zero_iff.mpr
      (h.readTube_ne_zero i p)))
  exact ((h.neighborhood i).isEmbedding.continuous.comp
    (((hn.smul hz).subtype_mk _).prodMk (continuous_snd.comp (h.readTube_continuous i)))).subtype_mk _

open Classical in
private def expand (p : I × ↥(coreComplement f)) : ↥(coreComplement f) :=
  if hp : ∃ i, p ∈ TubeDomain f Φ i then
    h.expandInTube hp.choose ⟨p, hp.choose_spec⟩
  else p.2

private theorem expand_eq_of_mem_tube (i : ι) (p : TubeDomain f Φ i) :
    h.expand p.val = h.expandInTube i p := by
  have he : ∃ j, p.val ∈ TubeDomain f Φ j := ⟨i, p.property⟩
  have hi : he.choose = i := by
    by_contra hne
    exact disjoint_left.mp (h.pairwiseDisjoint_range hne) he.choose_spec p.property
  rw [expand, dite_eq_left he]
  have hpred (q) : q ∈ TubeDomain f Φ he.choose ↔ q ∈ TubeDomain f Φ i := by rw [hi]
  have hpair : (⟨he.choose, ⟨p.val, he.choose_spec⟩⟩ : Σ j, ↥(TubeDomain f Φ j)) = ⟨i, p⟩ :=
    Sigma.ext hi ((Subtype.heq_iff_coe_eq hpred).mpr rfl)
  exact congrArg (fun a : Σ j, ↥(TubeDomain f Φ j) ↦ h.expandInTube a.1 a.2) hpair

private theorem expand_eq_of_mem_exterior (p : I × ↥(coreComplement f))
    (hp : (p.2 : X) ∈ linkExterior Φ) : h.expand p = p.2 := by
  by_cases he : ∃ i, p ∈ TubeDomain f Φ i
  · obtain ⟨i, hi⟩ := he
    let a : TubeDomain f Φ i := ⟨p, hi⟩
    have hn := boundary_of_mem_exterior (h.apply_readTube i a ▸ hp)
    rw [h.expand_eq_of_mem_tube i a]
    apply Subtype.ext
    change Φ i (radialExpand p.1 (h.readTube i a) (h.readTube_ne_zero i a)) = p.2
    rw [radialExpand_fixed _ _ _ hn, h.apply_readTube]
  · rw [expand, dite_eq_right he]

variable [T2Space X] in
private theorem expand_continuous [Finite ι] : Continuous h.expand := by
  let E : Set (I × ↥(coreComplement f)) := {p | (p.2 : X) ∈ linkExterior Φ}
  have hE : IsClosed E :=
    h.isClosed_linkExterior.preimage (continuous_subtypeVal.comp continuous_snd)
  have hT (i : ι) : IsClosed (TubeDomain f Φ i) :=
    (h.neighborhood i).isClosedEmbedding.isClosed_range.preimage
      (continuous_subtypeVal.comp continuous_snd)
  have hcover : (⋃ i, TubeDomain f Φ i) ∪ E = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases he : ∃ i, p ∈ TubeDomain f Φ i
    · exact Or.inl (mem_iUnion.mpr he)
    · refine Or.inr (mem_linkExterior.mpr fun i hi ↦ he ⟨i, ?_⟩)
      exact image_subset_range _ _ hi
  rw [← continuousOn_univ, ← hcover,
    continuousOn_union_iff_of_isClosed (isClosed_iUnion_of_finite hT) hE]
  constructor
  · exact (locallyFinite_of_finite _).continuousOn_iUnion hT fun i ↦
      continuousOn_iff_continuous_domRestrict.mpr
        ((h.expandInTube_continuous i).congr fun p ↦ (h.expand_eq_of_mem_tube i p).symm)
  · exact continuous_snd.continuousOn.congr fun p hp ↦ h.expand_eq_of_mem_exterior p hp

private theorem expand_zero (x : ↥(coreComplement f)) : h.expand (0, x) = x := by
  by_cases he : ∃ i, (0, x) ∈ TubeDomain f Φ i
  · obtain ⟨i, hi⟩ := he
    let a : TubeDomain f Φ i := ⟨(0, x), hi⟩
    rw [h.expand_eq_of_mem_tube i a]
    apply Subtype.ext
    change Φ i (radialExpand 0 (h.readTube i a) (h.readTube_ne_zero i a)) = x
    rw [radialExpand_zero, h.apply_readTube]
  · rw [expand, dite_eq_right he]

private theorem expand_one (x : ↥(coreComplement f)) :
    (h.expand (1, x) : X) ∈ linkExterior Φ := by
  by_cases he : ∃ i, (1, x) ∈ TubeDomain f Φ i
  · obtain ⟨i, hi⟩ := he
    let a : TubeDomain f Φ i := ⟨(1, x), hi⟩
    rw [h.expand_eq_of_mem_tube i a]
    exact h.mem_exterior_of_boundary (radialExpand_boundary _ _)
  · rw [expand, dite_eq_right he]
    exact mem_linkExterior.mpr fun i hi ↦ he ⟨i, image_subset_range _ _ hi⟩

variable [T2Space X]

/-- Radial deformation towards the boundaries of disjoint solid tori fixes the
compact exterior and retracts the complement of the cores onto it (X l.947–961). -/
theorem exterior_deformationRetract [Finite ι] :
    ∃ r : C(↥(coreComplement f), ↥(linkExterior Φ)),
      Function.LeftInverse r (ContinuousMap.inclusion h.linkExterior_subset_coreComplement) ∧
      Nonempty ((ContinuousMap.id ↥(coreComplement f)).HomotopyRel
        ((ContinuousMap.inclusion h.linkExterior_subset_coreComplement).comp r)
        (range (ContinuousMap.inclusion h.linkExterior_subset_coreComplement))) := by
  let r : C(↥(coreComplement f), ↥(linkExterior Φ)) :=
    ⟨fun x ↦ ⟨h.expand (1, x), h.expand_one x⟩,
      (continuous_subtypeVal.comp (h.expand_continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨r, fun x ↦ ?_, ⟨?_⟩⟩
  · exact Subtype.ext (congrArg (fun c : ↥(coreComplement f) ↦ (c : X)) (h.expand_eq_of_mem_exterior
      (1, ContinuousMap.inclusion h.linkExterior_subset_coreComplement x) x.property))
  · exact
      { toFun := h.expand
        continuous_toFun := h.expand_continuous
        map_zero_left := h.expand_zero
        map_one_left := fun _ ↦ rfl
        prop' := fun t x ⟨a, ha⟩ ↦ ha ▸ h.expand_eq_of_mem_exterior
          (t, ContinuousMap.inclusion h.linkExterior_subset_coreComplement a) a.property }

/-- The compact exterior inclusion induces an isomorphism on the fundamental
group at each point of the compact exterior, including peripheral basepoints
(X l.947–961). -/
theorem exterior_inclusion_pi1_bijective [Finite ι] (x : linkExterior Φ) :
    Function.Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion h.linkExterior_subset_coreComplement) x) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exterior_deformationRetract
  exact (ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (ContinuousMap.inclusion h.linkExterior_subset_coreComplement) r hr
    ⟨H.symm.toHomotopy⟩).fundamentalGroup_map_bijective x

end

end TauCeti.IsSolidTorusLinkNeighborhood

namespace ExoticS4.KnotBar.Satellite.FourPlat

open TauCeti.IsSolidTorusLinkNeighborhood

/-- The inclusion of the actual four-plat exterior into the complement of its
two link components is bijective on each based group (X l.947–961). -/
theorem exterior_inclusion_pi1_bijective (x : Exterior) :
    Function.Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion
        tubes_isNeighborhood.comp_halve.linkExterior_subset_coreComplement :
        C(Exterior, LinkComplement)) x) :=
  tubes_isNeighborhood.comp_halve.exterior_inclusion_pi1_bijective x

end ExoticS4.KnotBar.Satellite.FourPlat
