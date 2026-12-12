import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

/-!
# Exchanging the self cuffs of a genus-two marking

Given a genus-two marking, exchange its two complementary pants and their self
cuffs on the same smooth oriented surface. Exchange the two sides of the
external collar and invert its circle coordinate to preserve the prescribed
pants leg equations (X, §2.2, lines 652–656, and §2.4, lines 864–883).
The construction relabels the supplied marking; realizing a knot exterior with
that marking remains a separate geometric construction.
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.GenusTwoMarking

noncomputable section

private def swapCuffIndex : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private def swapPantsIndex : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private def reverseCollar :
    (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ) where
  toFun p := (p.1⁻¹, -p.2)
  invFun p := (p.1⁻¹, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.inv.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.inv.prodMk contMDiff_snd.neg

variable (M : GenusTwoMarking)

private def swappedCuff (r : Fin 3) : C(Circle, M.carrier) :=
  if r = 2 then (M.cuff 2).comp (Homeomorph.inv Circle).toContinuousMap
  else M.cuff (swapCuffIndex r)

private def swappedCollar (r : Fin 3) : OpenPartialHomeomorph (Circle × ℝ) M.carrier :=
  if r = 2 then reverseCollar.toHomeomorph.transOpenPartialHomeomorph (M.cuffCollar 2)
  else M.cuffCollar (swapCuffIndex r)

private theorem swappedCuff_range (r : Fin 3) :
    range (swappedCuff M r) = range (M.cuff (swapCuffIndex r)) := by
  by_cases hr : r = 2
  · subst r
    have h : swapCuffIndex 2 = 2 := by decide
    rw [h]
    change range (M.cuff 2 ∘ (Homeomorph.inv Circle)) = range (M.cuff 2)
    rw [range_comp, (Homeomorph.inv Circle).surjective.range_eq, image_univ]
  · simp [swappedCuff, hr]

private theorem swappedCollar_target (r : Fin 3) :
    (swappedCollar M r).target = (M.cuffCollar (swapCuffIndex r)).target := by
  by_cases hr : r = 2
  · subst r
    have h : swapCuffIndex 2 = 2 := by decide
    rw [h]
    simp [swappedCollar, Homeomorph.transOpenPartialHomeomorph]
  · simp [swappedCollar, hr]

private theorem swappedCollar_source (r : Fin 3) : (swappedCollar M r).source = univ := by
  by_cases hr : r = 2
  · subst r
    simp [swappedCollar, Homeomorph.transOpenPartialHomeomorph, M.cuffCollar_source]
  · simpa [swappedCollar, hr] using M.cuffCollar_source (swapCuffIndex r)

private theorem union_swappedCuff_ranges :
    (⋃ r, range (swappedCuff M r)) = ⋃ r, range (M.cuff r) := by
  ext x
  simp only [mem_iUnion, swappedCuff_range]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨swapCuffIndex r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨swapCuffIndex.symm r, by simpa using hr⟩

private theorem swappedPants_leg_collar (i : Fin 2) (r : Fin 3) (t : I) :
    (M.pantsChart (swapPantsIndex i)).symm (PantsShear.legLoop r t) =
      swappedCollar M (pantsLegCuff i r)
        ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
          pantsLegHeight i r) := by
  fin_cases i <;> fin_cases r
  · exact M.pants_leg_collar 1 0 t
  · exact M.pants_leg_collar 1 1 t
  · change (M.pantsChart 1).symm (PantsShear.legLoop 2 t) =
      M.cuffCollar 2 ((Circle.expLoop t)⁻¹, -(-1 : ℝ))
    rw [← StandardMarking.expLoop_reverse, neg_neg]
    exact M.pants_leg_collar 1 2 t
  · exact M.pants_leg_collar 0 0 t
  · exact M.pants_leg_collar 0 1 t
  · change (M.pantsChart 0).symm (PantsShear.legLoop 2 t) =
      M.cuffCollar 2 ((Circle.expLoop.symm t)⁻¹, -1)
    rw [StandardMarking.expLoop_reverse, inv_inv]
    exact M.pants_leg_collar 0 2 t

/-- Given a genus-two marking `M`, swap its two self cuffs and pants, reversing
both coordinates of the external collar. The smooth oriented carrier is the
original surface (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def swapSelfCuffs : GenusTwoMarking where
  carrier := M.carrier
  orientation := M.orientation
  euler := M.euler
  cuff := swappedCuff M
  cuff_embedding r := by
    by_cases hr : r = 2
    · subst r
      exact (M.cuff_embedding 2).comp (Homeomorph.inv Circle).isEmbedding
    · simpa [swappedCuff, hr] using M.cuff_embedding (swapCuffIndex r)
  cuff_smooth r := by
    by_cases hr : r = 2
    · subst r
      exact (M.cuff_smooth 2).comp (contMDiff_inv (𝓡 1) ∞)
    · simpa [swappedCuff, hr] using M.cuff_smooth (swapCuffIndex r)
  cuffCollar := swappedCollar M
  cuffCollar_source := swappedCollar_source M
  cuffCollar_zero r u := by
    by_cases hr : r = 2
    · subst r
      simpa [swappedCollar, swappedCuff, Homeomorph.transOpenPartialHomeomorph, reverseCollar]
        using M.cuffCollar_zero 2 u⁻¹
    · simpa [swappedCollar, swappedCuff, hr] using M.cuffCollar_zero (swapCuffIndex r) u
  cuffCollar_smooth r := by
    by_cases hr : r = 2
    · subst r
      exact (M.cuffCollar_smooth 2).comp reverseCollar.contMDiff.contMDiffOn fun p hp ↦ hp
    · simpa [swappedCollar, hr] using M.cuffCollar_smooth (swapCuffIndex r)
  cuffCollar_symm_smooth r := by
    by_cases hr : r = 2
    · subst r
      exact reverseCollar.symm.contMDiff.comp_contMDiffOn (M.cuffCollar_symm_smooth 2)
    · simpa [swappedCollar, hr] using M.cuffCollar_symm_smooth (swapCuffIndex r)
  disjoint_cuffCollars := by
    intro r s hrs
    rw [swappedCollar_target, swappedCollar_target]
    exact M.disjoint_cuffCollars (swapCuffIndex.injective.ne hrs)
  disjoint_cuffs := by
    intro r s hrs
    rw [swappedCuff_range, swappedCuff_range]
    exact M.disjoint_cuffs (swapCuffIndex.injective.ne hrs)
  pantsChart i := M.pantsChart (swapPantsIndex i)
  pants_target i := M.pants_target (swapPantsIndex i)
  pants_smooth i := M.pants_smooth (swapPantsIndex i)
  pants_symm_smooth i := M.pants_symm_smooth (swapPantsIndex i)
  pants_leg_collar := swappedPants_leg_collar M
  pants_complement := by
    rw [union_swappedCuff_ranges]
    change (M.pantsChart 1).source ∪ (M.pantsChart 0).source = _
    rw [union_comm, M.pants_complement]
  torusRegion i := M.torusRegion (swapPantsIndex i)
  torusRegion_eq i := by
    rw [swappedCuff_range]
    fin_cases i <;> exact M.torusRegion_eq _
  disjoint_torusRegions := M.disjoint_torusRegions.symm
  connected_torusRegion i := M.connected_torusRegion (swapPantsIndex i)
  external_complement := by
    rw [swappedCuff_range]
    change (range (M.cuff 2))ᶜ = (M.torusRegion 1 : Set M.carrier) ∪ M.torusRegion 0
    rw [union_comm, M.external_complement]

/-- Given a genus-two marking `M`, its exchanged first self cuff is its original
second self cuff with the same parameter (X, §2.2, lines 652–656, and §2.4,
lines 872–879). -/
theorem swapSelfCuffs_cuff_zero (u : Circle) : M.swapSelfCuffs.cuff 0 u = M.cuff 1 u := rfl

/-- Given a genus-two marking `M`, its exchanged second self cuff is its original
first self cuff with the same parameter (X, §2.2, lines 652–656, and §2.4,
lines 872–879). -/
theorem swapSelfCuffs_cuff_one (u : Circle) : M.swapSelfCuffs.cuff 1 u = M.cuff 0 u := rfl

/-- Given a genus-two marking `M`, its exchanged external cuff inverts the circle
parameter (X, §2.2, lines 652–656, and §2.4, lines 872–883). -/
theorem swapSelfCuffs_cuff_two (u : Circle) :
    M.swapSelfCuffs.cuff 2 u = M.cuff 2 u⁻¹ := rfl

/-- Given a genus-two marking `M`, its exchanged external collar inverts the
circle parameter and reverses the normal coordinate (X, §2.2, lines 652–656,
and §2.4, lines 872–883). -/
theorem swapSelfCuffs_cuffCollar_two (u : Circle) (s : ℝ) :
    M.swapSelfCuffs.cuffCollar 2 (u, s) = M.cuffCollar 2 (u⁻¹, -s) := rfl

end

end ExoticS4.KnotBar.GenusTwoMarking
