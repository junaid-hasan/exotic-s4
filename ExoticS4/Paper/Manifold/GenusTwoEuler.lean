module

/-
Singular Euler characteristic of the planar pants and their collar overlaps.
-/
public import ExoticS4.Paper.Manifold.GenusTwoSurface
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.PuncturedEuclidean
public import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# Euler characteristic of the marked bar boundary

The cover used for the boundary marking of X l.652–656 has two pants and three
annular cuffs. The six overlap components are half cylinders. The singular
open-cover formula adds the two pants contributions of `−1`.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology TopologicalSpace
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.StandardMarking

/-- A plane with one puncture has rational singular Euler characteristic zero. -/
theorem euler_puncturedPlane (z : ℂ) :
    HasEulerCharacteristic ℚ (Punct z) 0 := by
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let e := Suspension.puncturedHomeomorph L.toHomeomorph (x := z) rfl
  apply HasEulerCharacteristic.homeomorph e.symm
  let A := chain ℚ (Punct (L z))
  have h : AugmentedComplex.RankOneAt A 2 := Suspension.concentrated_puncture (L z)
  have hfin (i : ℕ) : FiniteDimensional ℚ (A.H i) := by
    by_cases hi : i = 2
    · subst i
      exact Module.Finite.equiv h.rank_one.some.symm
    · let := AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere i hi)
      infer_instance
  have he := AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 2)
    (fun i hi ↦ h.vanishes_elsewhere i (by omega)) hfin
  have hz (i : ℕ) (hi : i ≠ 2) : Module.finrank ℚ (A.H i) = 0 := by
    let := AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere i hi)
    exact Module.finrank_zero_of_subsingleton
  have hr : Module.finrank ℚ (A.H 2) = 1 := by
    rw [h.rank_one.some.finrank_eq, Module.finrank_self]
  have ht : A.partialEulerSum 2 = 1 - (0 : ℤ) := by
    norm_num [AugmentedComplex.partialEulerSum, hr, hz 0 (by decide), hz 1 (by decide)]
  change A.HasEulerCharacteristic (1 - 0)
  exact ht ▸ he

/-- The complement of the two punctures has singular Euler characteristic `−1`. -/
theorem euler_planarPants : HasEulerCharacteristic ℚ planarPants (-1) := by
  let A : Set ℂ := punct 0
  let B : Set ℂ := punct 1
  have hA : IsOpen A := isClosed_singleton.isOpen_compl
  have hB : IsOpen B := isClosed_singleton.isOpen_compl
  have hc : univ ⊆ A ∪ B := by
    intro z _
    by_cases hz : z = 0
    · exact Or.inr (by simp [B, punct, hz])
    · exact Or.inl hz
  have h := HasEulerCharacteristic.intersection_of_cover
    (by rwa [hA.interior_eq, hB.interior_eq])
    (euler_puncturedPlane 0) (euler_puncturedPlane 1)
    (HasEulerCharacteristic.contractible (k := ℚ) (X := ℂ))
  have hs : A ∩ B = PantsShear.pants := by
    ext z
    simp [A, B, punct, PantsShear.pants]
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr hs) h

attribute [local instance] finrank_real_complex_fact'

/-- The annular cuff has singular Euler characteristic zero. -/
theorem euler_cuff : HasEulerCharacteristic ℚ (Circle × ℝ) 0 :=
  HasEulerCharacteristic.homeomorph
    (TauCeti.sphereProdRealDiffeomorph (V := ℂ) (n := 1)).toHomeomorph.symm
    (HasEulerCharacteristic.homeomorph
      (Homeomorph.setCongr (TauCeti.coe_puncturedSpace ℂ)).symm (euler_puncturedPlane 0))

/-- Euler characteristic is additive for a disjoint union of two open subsets. -/
theorem euler_disjoint_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    {a b : ℤ} (hs : IsOpen s) (ht : IsOpen t) (hd : Disjoint s t)
    (ha : HasEulerCharacteristic ℚ s a) (hb : HasEulerCharacteristic ℚ t b) :
    HasEulerCharacteristic ℚ (s ∪ t : Set X) (a + b) := by
  let U := s ∪ t
  let f : U → X := Subtype.val
  let S := f ⁻¹' s
  let T := f ⁻¹' t
  have hS : IsOpen S := hs.preimage continuous_subtypeVal
  have hT : IsOpen T := ht.preimage continuous_subtypeVal
  have hS' : s ⊆ range f := by
    rw [show range f = U from Subtype.range_coe]
    exact subset_union_left
  have hT' : t ⊆ range f := by
    rw [show range f = U from Subtype.range_coe]
    exact subset_union_right
  have hA := HasEulerCharacteristic.homeomorph
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hS').symm ha
  have hB := HasEulerCharacteristic.homeomorph
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hT').symm hb
  have h₀ : S ∩ T = ∅ := by
    change f ⁻¹' s ∩ f ⁻¹' t = ∅
    rw [← preimage_inter, disjoint_iff_inter_eq_empty.mp hd, preimage_empty]
  have hC : HasEulerCharacteristic ℚ (S ∩ T : Set U) 0 := by
    rw [h₀]
    exact HasEulerCharacteristic.empty
  have hc : univ ⊆ interior S ∪ interior T := by
    rw [hS.interior_eq, hT.interior_eq]
    exact fun x _ ↦ x.property
  simpa using HasEulerCharacteristic.open_cover hc hA hB hC

/-- Euler characteristic is additive for a finite disjoint union of open subsets. -/
theorem euler_finite_union {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (s : ι → Set X) (a : ι → ℤ) (ho : ∀ i, IsOpen (s i))
    (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (he : ∀ i, HasEulerCharacteristic ℚ (s i) (a i)) :
    HasEulerCharacteristic ℚ (⋃ i, s i : Set X) (∑ i, a i) := by
  classical
  have h (F : Finset ι) :
      HasEulerCharacteristic ℚ (⋃ i ∈ (F : Set ι), s i : Set X) (∑ i ∈ F, a i) := by
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.biUnion_empty, Finset.sum_empty]
      exact HasEulerCharacteristic.empty
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.coe_insert, Set.biUnion_insert]
      refine euler_disjoint_union (ho i) (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j)
        ?_ (he i) ih
      rw [disjoint_iUnion_right]
      intro j
      rw [disjoint_iUnion_right]
      intro hj
      exact hd (fun h ↦ hi (h ▸ hj))
  have heq : (⋃ i ∈ ((Finset.univ : Finset ι) : Set ι), s i) = ⋃ i, s i := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_univ, mem_iUnion]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, trivial, hi⟩⟩
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr heq) (h Finset.univ)

private noncomputable def cuffRanges : Set MarkedSurface := ⋃ j, range (cuffInclusion j)

private noncomputable def pantsRanges : Set MarkedSurface := ⋃ i, range (pantsInclusion i)

private theorem euler_cuffRanges : HasEulerCharacteristic ℚ cuffRanges 0 := by
  have hd : Pairwise fun j k ↦ Disjoint (range (cuffInclusion j)) (range (cuffInclusion k)) := by
    intro j k h
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact h (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))
  unfold cuffRanges
  have he := euler_finite_union (X := MarkedSurface) (fun j ↦ range (cuffInclusion j)) (fun _ ↦ 0)
    (fun j ↦ (isOpenEmbedding_cuffInclusion j).isOpen_range) hd
    (fun j ↦ HasEulerCharacteristic.homeomorph
      (isOpenEmbedding_cuffInclusion j).isEmbedding.toHomeomorph euler_cuff)
  rw [Finset.sum_const_zero] at he
  exact he

private theorem euler_pantsRanges : HasEulerCharacteristic ℚ pantsRanges (-2) := by
  have hd : Pairwise fun i j ↦ Disjoint (range (pantsInclusion i)) (range (pantsInclusion j)) := by
    intro i j h
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact h (congrArg Sigma.fst (OpenGlue.inr_injective he.symm))
  unfold pantsRanges
  have he := euler_finite_union (X := MarkedSurface) (fun i ↦ range (pantsInclusion i)) (fun _ ↦ -1)
    (fun i ↦ (isOpenEmbedding_pantsInclusion i).isOpen_range) hd
    (fun i ↦ HasEulerCharacteristic.homeomorph
      (isOpenEmbedding_pantsInclusion i).isEmbedding.toHomeomorph euler_planarPants)
  rw [Fin.sum_univ_two] at he
  exact he

private noncomputable def legRange (ir : Fin 2 × Fin 3) : Set MarkedSurface :=
  cuffInclusion (pantsLegCuff ir.1 ir.2) '' (cuffToPants ir.1 ir.2).source

private theorem legRanges_disjoint : Pairwise fun ir js ↦ Disjoint (legRange ir) (legRange js) := by
  intro ir js hne
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have he := OpenGlue.inl_injective h
  have htags := congrArg Sigma.fst he
  have hpos := congrArg (fun a : CuffPieces ↦ a.2) he
  change q = p at hpos
  subst q
  have hi : Function.Injective (fun a : Fin 2 × Fin 3 ↦
      (pantsLegCuff a.1 a.2, pantsLegReversed a.1 a.2)) := by decide
  apply hne (hi (Prod.ext htags.symm ?_))
  rw [cuffToPants_source] at hp hq
  cases h₁ : pantsLegReversed ir.1 ir.2 <;> cases h₂ : pantsLegReversed js.1 js.2 <;>
    simp_all [legFlip, cuffFlip, cuffAngleFlip] <;> linarith

private theorem overlap_eq_legRanges :
    cuffRanges ∩ pantsRanges = ⋃ ir, legRange ir := by
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨j, p, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨i, z, he⟩ := mem_iUnion.mp hy
    obtain ⟨r, hj, he⟩ := (cuffInclusion_eq_pantsInclusion j p i z).mp he.symm
    exact mem_iUnion_of_mem (i, r) ⟨p, ((cuffToPants_eq_iff i r p z).mpr he).1, by rw [hj]⟩
  · intro hx
    obtain ⟨⟨i, r⟩, p, hp, rfl⟩ := mem_iUnion.mp hx
    let j := pantsLegCuff i r
    let z := cuffToPants i r p
    have he := (cuffInclusion_eq_pantsInclusion j p i z).mpr
      ⟨r, rfl, (cuffToPants_eq_iff i r p z).mp ⟨hp, rfl⟩⟩
    exact ⟨mem_iUnion_of_mem j ⟨p, rfl⟩, mem_iUnion_of_mem i ⟨z, he.symm⟩⟩

private theorem euler_halfCuff (i : Fin 2) (r : Fin 3) :
    HasEulerCharacteristic ℚ (cuffToPants i r).source 0 := by
  let P := (OpenPartialHomeomorph.refl Circle).prod Real.expPartialHomeomorph
  have hP : P.source = univ := univ_prod_univ
  let e := (Homeomorph.setCongr hP.symm).trans P.toHomeomorphSourceTarget
  have h := HasEulerCharacteristic.homeomorph ((Homeomorph.Set.univ _).symm.trans e) euler_cuff
  rw [cuffToPants_source]
  exact HasEulerCharacteristic.homeomorph
    ((legFlip (pantsLegReversed i r)).subtype
      (p := fun x ↦ 0 < (legFlip (pantsLegReversed i r) x).2)
      (q := fun x ↦ x ∈ P.target)
      (fun x ↦ ⟨fun hx ↦ ⟨trivial, hx⟩, fun hx ↦ hx.2⟩)).symm h

private theorem euler_markingOverlap :
    HasEulerCharacteristic ℚ (cuffRanges ∩ pantsRanges : Set MarkedSurface) 0 := by
  rw [overlap_eq_legRanges]
  simpa using euler_finite_union legRange (fun _ ↦ 0)
    (fun ir ↦ (isOpenEmbedding_cuffInclusion _).isOpenMap _ (cuffToPants ir.1 ir.2).open_source)
    legRanges_disjoint
    (fun ir ↦ HasEulerCharacteristic.homeomorph
      ((isOpenEmbedding_cuffInclusion _).isEmbedding.homeomorphImage _)
      (euler_halfCuff ir.1 ir.2))

/-- The actual three-cuff marked boundary has singular Euler characteristic `−2`. -/
theorem euler_markedSurface : HasEulerCharacteristic ℚ MarkedSurface (-2) := by
  have hC : IsOpen cuffRanges :=
    isOpen_iUnion fun j ↦ (isOpenEmbedding_cuffInclusion j).isOpen_range
  have hP : IsOpen pantsRanges :=
    isOpen_iUnion fun i ↦ (isOpenEmbedding_pantsInclusion i).isOpen_range
  have hc : univ ⊆ interior cuffRanges ∪ interior pantsRanges := by
    rw [hC.interior_eq, hP.interior_eq]
    intro x _
    obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
    · exact Or.inl (mem_iUnion_of_mem p.1 ⟨p.2, rfl⟩)
    · exact Or.inr (mem_iUnion_of_mem z.1 ⟨z.2, rfl⟩)
  simpa using HasEulerCharacteristic.open_cover hc euler_cuffRanges euler_pantsRanges
    euler_markingOverlap

end ExoticS4.KnotBar.StandardMarking
