module

public import ExoticS4.Paper.Manifold.GenusTwoEuler

/-!
# Euler characteristic after cutting along disjoint collared circles

A finite union of disjoint open annuli and its overlap with the complement of the
central circles both have rational singular Euler characteristic zero. Mayer--Vietoris
thus gives the same Euler characteristic before and after the cuts (X l.652–656).
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open Set Topology
open OAI.AlgebraicTopology.AugmentedSingular

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

private abbrev puncturedAnnulus : Set (Circle × ℝ) := {p | p.2 ≠ 0}

private theorem euler_puncturedAnnulus : HasEulerCharacteristic ℚ puncturedAnnulus 0 := by
  let P := (OpenPartialHomeomorph.refl Circle).prod Real.expPartialHomeomorph
  have hs : P.source = univ := univ_prod_univ
  let e := (Homeomorph.Set.univ _).symm.trans
    ((Homeomorph.setCongr hs.symm).trans P.toHomeomorphSourceTarget)
  have hp := HasEulerCharacteristic.homeomorph e StandardMarking.euler_cuff
  let Pos : Set (Circle × ℝ) := {p | 0 < p.2}
  let Neg : Set (Circle × ℝ) := {p | p.2 < 0}
  have hPos : P.target = Pos := by ext p; simp [P, Pos]
  rw [hPos] at hp
  let neg : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
  have hn : HasEulerCharacteristic ℚ Neg 0 :=
    HasEulerCharacteristic.homeomorph
      (neg.subtype (p := fun p ↦ p ∈ Pos) (q := fun p ↦ p ∈ Neg)
        (fun p ↦ by simp [neg, Pos, Neg])) hp
  have hoP : IsOpen Pos := isOpen_lt continuous_const continuous_snd
  have hoN : IsOpen Neg := isOpen_lt continuous_snd continuous_const
  have hd : Disjoint Pos Neg := disjoint_left.mpr fun p (hp : 0 < p.2) (hn : p.2 < 0) ↦
    (hp.trans hn).false
  have hUnion : Pos ∪ Neg = puncturedAnnulus := by
    ext p
    exact ⟨fun h ↦ h.elim (fun h ↦ LT.lt.ne' h) (fun h ↦ LT.lt.ne h),
      fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [← hUnion]
  exact StandardMarking.euler_disjoint_union hoP hoN hd hp hn

/-- Cutting a space along finitely many disjoint two-sided collared circles preserves its
rational singular Euler characteristic. -/
theorem euler_of_cuff_complement {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (a : ι → OpenPartialHomeomorph (Circle × ℝ) X) (hs : ∀ i, (a i).source = univ)
    (c : ι → C(Circle,X)) (hz : ∀ i w, a i (w,0) = c i w)
    (hd : Pairwise fun i j ↦ Disjoint (a i).target (a j).target)
    {P : Set X} (ho : IsOpen P) (hc : P = (⋃ i, range (c i))ᶜ)
    {χ : ℤ} (he : HasEulerCharacteristic ℚ P χ) : HasEulerCharacteristic ℚ X χ := by
  classical
  let A := ⋃ i, (a i).target
  let V := fun i ↦ (a i).target ∩ P
  have hr (i : ι) : range (a i) = (a i).target := by
    rw [← image_univ, ← hs i]
    exact (a i).image_source_eq_target
  have hin (i : ι) : range (c i) ⊆ (a i).target := by
    rintro _ ⟨w,rfl⟩
    rw [← hz, ← hr]
    exact mem_range_self _
  have hpre (i : ι) : a i ⁻¹' V i = puncturedAnnulus := by
    ext q
    have hq : a i q ∈ (a i).target := hr i ▸ mem_range_self q
    change (a i q ∈ (a i).target ∩ P) ↔ q.2 ≠ 0
    rw [mem_inter_iff, and_iff_right hq, hc]
    constructor
    · intro h hzero
      apply h (mem_iUnion_of_mem i ⟨q.1,?_⟩)
      exact (hz i q.1).symm.trans (congrArg (a i) (Prod.ext rfl hzero.symm))
    · rintro h ⟨_,⟨j,rfl⟩,w,hw⟩
      have hsame : i = j := by
        by_contra hij
        exact (disjoint_left.mp (hd hij)) hq (hw ▸ hin j (mem_range_self w))
      subst j
      rw [← hz] at hw
      exact h (congrArg Prod.snd (((a i).isOpenEmbedding (hs i)).injective hw)).symm
  have hv (i : ι) : HasEulerCharacteristic ℚ (V i) 0 := by
    let e := ((a i).isOpenEmbedding (hs i)).isEmbedding.homeomorphOfSubsetRange
      (show V i ⊆ range (a i) by rw [hr]; exact inter_subset_left)
    apply HasEulerCharacteristic.homeomorph e
    rw [hpre]
    exact euler_puncturedAnnulus
  have hA : HasEulerCharacteristic ℚ A 0 := by
    simpa [A] using euler_finite_union (fun i ↦ (a i).target) (fun _ ↦ 0)
      (fun i ↦ (a i).open_target) hd (fun i ↦ by
        rw [← hr]
        exact HasEulerCharacteristic.homeomorph ((a i).isOpenEmbedding (hs i)).isEmbedding.toHomeomorph euler_cuff)
  have hAP : HasEulerCharacteristic ℚ (A ∩ P : Set X) 0 := by
    have hV : A ∩ P = ⋃ i, V i := by ext x; simp [V,A,exists_and_right]
    rw [hV]
    simpa using euler_finite_union V (fun _ ↦ 0) (fun i ↦ (a i).open_target.inter ho)
      (fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left) hv
  have hcover : univ ⊆ interior A ∪ interior P := by
    rw [(isOpen_iUnion fun i ↦ (a i).open_target).interior_eq,ho.interior_eq,hc]
    intro x _
    by_cases h : x ∈ ⋃ i, range (c i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inl (mem_iUnion_of_mem i (hin i hi))
    · exact Or.inr h
  simpa using HasEulerCharacteristic.open_cover hcover hA he hAP

end ExoticS4.KnotBar.StandardMarking
