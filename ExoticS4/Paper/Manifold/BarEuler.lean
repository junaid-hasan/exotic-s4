module

import all TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle

public import ExoticS4.Lib.Interfaces.HomotopySphere
public import ExoticS4.Paper.Manifold.BarVanKampen
public import ExoticS4.Paper.Manifold.GenusTwoEuler
public import ExoticS4.Paper.Manifold.SeamBarCollars
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle

/-!
# Rational singular Euler characteristic of a bar attachment

The marked seam pair of bar 45 gives the two open pieces of the
Mayer–Vietoris cover. Its intersection is the disjoint sum of the two
actual pants collars, each a product with a circle (X l.610–623, 712–715).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

noncomputable section

open Set Topology OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped unitInterval

namespace ExoticS4.KnotBar

/-- Rational singular Euler characteristic adds over two disjoint open pieces. -/
theorem euler_disjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) (hd : Disjoint U V)
    {a b : ℤ} (hA : HasEulerCharacteristic ℚ U a) (hB : HasEulerCharacteristic ℚ V b) :
    HasEulerCharacteristic ℚ X (a + b) := by
  have hI : HasEulerCharacteristic ℚ ↥(U ∩ V) 0 := by
    rw [disjoint_iff_inter_eq_empty.mp hd]
    exact HasEulerCharacteristic.empty
  have h : univ ⊆ interior U ∪ interior V := by rw [hU.interior_eq, hV.interior_eq, hcover]
  simpa using HasEulerCharacteristic.open_cover h hA hB hI

/-- Rational singular Euler characteristic adds over a disjoint topological sum. -/
theorem euler_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ℤ} (hA : HasEulerCharacteristic ℚ X a) (hB : HasEulerCharacteristic ℚ Y b) :
    HasEulerCharacteristic ℚ (X ⊕ Y) (a + b) := by
  have hL : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := Topology.IsOpenEmbedding.inl
  have hR : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := Topology.IsOpenEmbedding.inr
  let eL := hL.isEmbedding.toHomeomorph
  let eR := hR.isEmbedding.toHomeomorph
  apply euler_disjointCover Topology.IsOpenEmbedding.inl.isOpen_range
    Topology.IsOpenEmbedding.inr.isOpen_range _ _
    (HasEulerCharacteristic.homeomorph eL hA) (HasEulerCharacteristic.homeomorph eR hB)
  · ext z
    cases z <;> simp
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    cases h

private def rightArc : Set Circle := {z | 0 < (z : ℂ).re}

private def leftArc : Set Circle := {z | (z : ℂ).re < 0}

private def arcSegment (p : I × rightArc) : ℂ :=
  (1 - (p.1 : ℝ)) • (p.2.val : ℂ) + (p.1 : ℝ) • (1 : ℂ)

private theorem arcSegment_re (p : I × rightArc) : 0 < (arcSegment p).re := by
  have hp : 0 < (p.2.val : ℂ).re := p.2.property
  simp only [arcSegment, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one]
  rcases eq_or_lt_of_le p.1.2.1 with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.2.2) hp.le) h

private theorem arcSegment_ne (p : I × rightArc) : arcSegment p ≠ 0 :=
  fun h ↦ by simpa [h] using arcSegment_re p

private theorem rightArc_contractible : ContractibleSpace rightArc := by
  let u : rightArc := ⟨1, by simp [rightArc]⟩
  let H : C(I × rightArc, Circle) :=
    ⟨fun p ↦ PantsShear.circlePhase (arcSegment p) (arcSegment_ne p),
      (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
        (show Continuous arcSegment by unfold arcSegment; fun_prop) arcSegment_ne).subtype_mk _⟩
  have hH (p : I × rightArc) : H p ∈ rightArc := by
    change 0 < (PantsShear.phase (arcSegment p)).re
    rw [PantsShear.phase, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (arcSegment_ne p))) (arcSegment_re p)
  refine (contractible_iff_id_nullhomotopic rightArc).2 ⟨u, ⟨{
    toFun := fun p ↦ ⟨H p, hH p⟩
    continuous_toFun := H.continuous.subtype_mk hH
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · intro z
    apply Subtype.ext
    apply Circle.ext
    change PantsShear.phase (arcSegment (0, z)) = (z.val : ℂ)
    simp [arcSegment, PantsShear.phase, Circle.norm_coe]
  · intro z
    apply Subtype.ext
    apply Circle.ext
    change PantsShear.phase (arcSegment (1, z)) = 1
    simp [arcSegment, PantsShear.phase]

private theorem leftArc_contractible : ContractibleSpace leftArc := by
  let e : rightArc ≃ₜ leftArc :=
    (Homeomorph.neg Circle).subtype (fun z ↦ by simp [rightArc, leftArc])
  let := rightArc_contractible
  exact e.symm.contractibleSpace

/-- A contractible factor preserves rational singular Euler characteristic. -/
theorem euler_contractibleFactor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] {e : ℤ} (h : HasEulerCharacteristic ℚ Y e) :
    HasEulerCharacteristic ℚ (X × Y) e := by
  let E : ContinuousMap.HomotopyEquiv (X × Y) Y :=
    ((Classical.choice (ContractibleSpace.hequiv_unit X)).prodCongr
      (ContinuousMap.HomotopyEquiv.refl Y)).trans
      (((Homeomorph.prodComm Unit Y).trans (Homeomorph.prodUnique Y Unit)).toHomotopyEquiv)
  exact HasEulerCharacteristic.homotopyEquiv E.symm h

private abbrev upperCircle : Set Circle := TauCeti.CircleArcs.upper
private abbrev lowerCircle : Set Circle := TauCeti.CircleArcs.lower

private instance : ContractibleSpace upperCircle := TauCeti.CircleArcs.contractibleSpace_upper
private instance : ContractibleSpace lowerCircle := TauCeti.CircleArcs.contractibleSpace_lower

open TauCeti.CircleArcs in
/-- If the other factor has a finite singular Euler characteristic, a circle
factor makes the product's rational singular Euler characteristic zero.
The open-arc cover has two components in its overlap (X l.713–715). -/
theorem euler_circleProd {Y : Type} [TopologicalSpace Y] {e : ℤ}
    (hY : HasEulerCharacteristic ℚ Y e) : HasEulerCharacteristic ℚ (Circle × Y) 0 := by
  let U : Set (Circle × Y) := upperCircle ×ˢ univ
  let V : Set (Circle × Y) := lowerCircle ×ˢ univ
  let L : Set ↥(U ∩ V) := Subtype.val ⁻¹' (leftArc ×ˢ univ)
  let R : Set ↥(U ∩ V) := Subtype.val ⁻¹' (rightArc ×ˢ univ)
  have hU : IsOpen U := isOpen_upper.prod isOpen_univ
  have hV : IsOpen V := isOpen_lower.prod isOpen_univ
  have hUV : univ ⊆ interior U ∪ interior V := by
    rw [hU.interior_eq, hV.interior_eq]
    intro p _
    have hp : p.1 ∈ upperCircle ∪ lowerCircle := upper_union_lower.symm ▸ mem_univ _
    exact hp.elim (fun hp ↦ .inl ⟨hp, trivial⟩) (fun hp ↦ .inr ⟨hp, trivial⟩)
  have hre : Continuous (fun z : Circle ↦ (z : ℂ).re) :=
    Complex.continuous_re.comp (show Continuous (fun z : Circle ↦ (z : ℂ)) from
      continuous_subtypeVal)
  have hL : IsOpen L := ((isOpen_lt hre (continuous_const (y := (0 : ℝ)))).prod
    isOpen_univ).preimage continuous_subtypeVal
  have hR : IsOpen R := ((isOpen_lt (continuous_const (y := (0 : ℝ))) hre).prod
    isOpen_univ).preimage continuous_subtypeVal
  have hLR : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (re_ne_zero_of_mem_inter ⟨p.property.1.1, p.property.2.1⟩).lt_or_gt with h | h
    · exact .inl ⟨h, trivial⟩
    · exact .inr ⟨h, trivial⟩
  have hd : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro p ⟨hl, -⟩ ⟨hr, -⟩
    change (p.val.1 : ℂ).re < 0 at hl
    change 0 < (p.val.1 : ℂ).re at hr
    exact lt_asymm hl hr
  have hArc (A : Set Circle) (hA : A ⊆ upperCircle ∩ lowerCircle) :
      ↥(Subtype.val ⁻¹' (A ×ˢ (univ : Set Y)) : Set ↥(U ∩ V)) ≃ₜ (A × Y) := by
    let j := (IsEmbedding.subtypeVal (p := fun x : Circle × Y ↦ x ∈ U ∩ V)).homeomorphOfSubsetRange
      (show A ×ˢ (univ : Set Y) ⊆ range (Subtype.val : ↥(U ∩ V) → Circle × Y) from by
        rw [Subtype.range_coe]
        intro p hp
        exact ⟨⟨(hA hp.1).1, trivial⟩, ⟨(hA hp.1).2, trivial⟩⟩)
    exact j.trans ((Homeomorph.Set.prod A univ).trans
      ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ Y)))
  have memArc {p : Circle} (hn : (p : ℂ).re ≠ 0) : p ∈ upperCircle ∩ lowerCircle := by
    exact ⟨fun h ↦ hn (by simp [h]), fun h ↦ hn (by simp [h])⟩
  have heL : HasEulerCharacteristic ℚ L e := by
    let := leftArc_contractible
    exact HasEulerCharacteristic.homeomorph (hArc leftArc (fun _ hp ↦ memArc (ne_of_lt hp))).symm
      (euler_contractibleFactor hY)
  have heR : HasEulerCharacteristic ℚ R e := by
    let := rightArc_contractible
    exact HasEulerCharacteristic.homeomorph (hArc rightArc (fun _ hp ↦ memArc (ne_of_gt hp))).symm
      (euler_contractibleFactor hY)
  have heU : HasEulerCharacteristic ℚ U e :=
    HasEulerCharacteristic.homeomorph
      (((Homeomorph.Set.prod upperCircle univ).trans
        ((Homeomorph.refl upperCircle).prodCongr (Homeomorph.Set.univ Y))).symm)
      (euler_contractibleFactor hY)
  have heV : HasEulerCharacteristic ℚ V e :=
    HasEulerCharacteristic.homeomorph
      (((Homeomorph.Set.prod lowerCircle univ).trans
        ((Homeomorph.refl lowerCircle).prodCongr (Homeomorph.Set.univ Y))).symm)
      (euler_contractibleFactor hY)
  simpa using HasEulerCharacteristic.open_cover hUV heU heV
    (euler_disjointCover hL hR hLR hd heL heR)

/-- Both actual open pants collars contribute zero to the Euler gluing
formula, including the extra degree-zero summand from their disjoint union. -/
theorem euler_barParameters : HasEulerCharacteristic ℚ BarAttachment.Parameters 0 := by
  have hp : HasEulerCharacteristic ℚ BarPantsCollar.pants (-1) :=
    StandardMarking.euler_planarPants
  have hprod : HasEulerCharacteristic ℚ (BarPantsCollar.pants × ℝ) (-1) :=
    HasEulerCharacteristic.homeomorph (Homeomorph.prodComm ℝ BarPantsCollar.pants)
      (euler_contractibleFactor hp)
  have hd := euler_circleProd hprod
  simpa using euler_sum hd hd

/-- Euler additivity for a partial-homeomorphism attachment. The overlap
is measured in any given homeomorphic parametrization (X l.712–715). -/
theorem euler_openGlue {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] (g : OpenPartialHomeomorph M N)
    (overlap : K ≃ₜ ↥(OpenGlue.leftImage g ∩ OpenGlue.rightImage g))
    {a b c : ℤ} (hM : HasEulerCharacteristic ℚ M a)
    (hN : HasEulerCharacteristic ℚ N b) (hK : HasEulerCharacteristic ℚ K c) :
    HasEulerCharacteristic ℚ (OpenGlue g) (a + b - c) :=
  HasEulerCharacteristic.open_cover (OpenGlue.interior_images_cover g).ge
    (HasEulerCharacteristic.homeomorph
      (OpenGlue.isOpenEmbedding_inl (e := g)).isEmbedding.toHomeomorph hM)
    (HasEulerCharacteristic.homeomorph
      (OpenGlue.isOpenEmbedding_inr (e := g)).isEmbedding.toHomeomorph hN)
    (HasEulerCharacteristic.homeomorph overlap hK)

/-- Attaching a marked circle-product bar preserves the rational singular
Euler characteristic of the receiving space. The two connected attaching
collars each contribute zero (X l.610–623, 712–715, 902–904). -/
theorem barAttachment_hasEulerCharacteristic {M : Type} [TopologicalSpace M]
    (S : BarAttachment.SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {e h : ℤ} (hM : HasEulerCharacteristic ℚ M e)
    (hH : HasEulerCharacteristic ℚ H.space.carrier h) :
    HasEulerCharacteristic ℚ (BarAttachment.Space S H a b) e := by
  change HasEulerCharacteristic ℚ (OpenGlue (BarAttachment.attachment S H a b)) e
  simpa using euler_openGlue (BarAttachment.attachment S H a b)
    (BarAttachment.overlapHomeomorph S H a b) hM (euler_circleProd hH) euler_barParameters

/-- The rational singular Euler gluing formula for the actual bar 45 seam
pair. The open exterior is a circle product, and its two disjoint attaching
collars have Euler characteristic zero (X l.610–623, 712–715, 902–904). -/
theorem barFortyFive_hasEulerCharacteristic (H : KnotBarPiece) (a b : Fin 2 → ℤ)
    {e h : ℤ} (hO : HasEulerCharacteristic ℚ OSpace e)
    (hH : HasEulerCharacteristic ℚ H.space.carrier h) :
    HasEulerCharacteristic ℚ (BarAttachment.Space barFortyFiveSeamPair H a b) e := by
  exact barAttachment_hasEulerCharacteristic barFortyFiveSeamPair H a b hO hH

end ExoticS4.KnotBar

namespace ExoticS4

open OAI.AlgebraicTopology.AugmentedComplex

/-- The rational Euler characteristic obtained by open-cover gluing agrees
with the four-dimensional sum used by the recognition theorem
(X l.902–907). -/
theorem eulerChar4_eq_of_hasEulerCharacteristic (X : ClosedSmooth4) {e : ℤ}
    (h : HasEulerCharacteristic ℚ X e) : eulerChar4 X = e := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E4 X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let A := chain ℚ X
  have hV : ∀ i ≥ 6, A.Vanishes i := by
    intro i hi
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
    exact vanishes_iff.mpr ((HomotopySphere.isZero_singularHomology_iff ℚ X (n + 1)).mp
      ((ratHomology_finite X (n + 1)).2 (by omega)))
  have h' : A.HasEulerCharacteristic (1 - e) := h
  have hsum := OAI.AlgebraicTopology.AugmentedComplex.HasEulerCharacteristic.unique
    (OAI.AlgebraicTopology.AugmentedComplex.HasEulerCharacteristic.of_vanishing_above
      (n := 5) hV h'.finite) h'
  have hz (i : ℕ) (hv : A.Vanishes i) : Module.finrank ℚ (A.H i) = 0 := by
    let := vanishes_iff.mp hv
    exact Module.finrank_zero_of_subsingleton
  have h0 : Module.finrank ℚ (ratHomology X 0) = 1 :=
    ((HomotopySphere.singularHomologyEquiv ℚ X 0).trans
      (Paths.hom0 (k := ℚ) (X := X)).some).finrank_eq.trans (Module.finrank_self ℚ)
  have hR (n : ℕ) :
      Module.finrank ℚ (A.H (n + 2)) = Module.finrank ℚ (ratHomology X (n + 1)) :=
    (HomotopySphere.singularHomologyEquiv ℚ X (n + 1)).finrank_eq.symm
  have hs : A.partialEulerSum 5 = 1 - eulerChar4 X := by
    norm_num [partialEulerSum, hz 0 Suspension.vanishes_augmentation_of_nonempty,
      hz 1 Paths.vanishes_reduced_zero, eulerChar4, Finset.sum_range_succ, h0,
      hR 0, hR 1, hR 2, hR 3]
    ring
  omega

end ExoticS4
