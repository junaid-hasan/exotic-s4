import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Covering.Degree
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Compactly supported local diffeomorphisms of the collar cylinder

Given a smooth local diffeomorphism of the whole cylinder equal to the
identity outside a bounded interval in the real coordinate, it is proper.
The covering has one sheet, as witnessed by a fiber beyond the image of
the compact support. This supplies a general fact for the collar geometry
in Paper X, §2.2, lines 652–656 and §2.4, lines 864–883. It does not
construct a local diffeomorphism from a specified collar correction.
-/

open TauCeti Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4

/-- Given a continuous self map of a Hausdorff space equal to the identity
off a compact set, it is proper. This is the properness fact used for the
collars in Paper X, §2.2, lines 652–656 and §2.4, lines 864–883. -/
theorem isProperMap_of_eqOn_compl_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} {K : Set X} (hf : Continuous f) (hK : IsCompact K) (hfix : EqOn f id Kᶜ) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf, ?_, ?_⟩
  · intro s hs
    let F : Set X := {x | f x = x}
    have hF : IsClosed F := isClosed_eq hf continuous_id
    have hc : IsCompact (s ∩ K) := hK.of_isClosed_subset (hs.inter hK.isClosed) inter_subset_right
    have he : f '' s = f '' (s ∩ K) ∪ (s ∩ F) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyK : y ∈ K
        · exact Or.inl ⟨y, ⟨hy, hyK⟩, rfl⟩
        · have e : f y = y := hfix hyK
          exact Or.inr (e.symm ▸ ⟨hy, e⟩)
      · rintro (⟨y, hy, rfl⟩ | ⟨hx, hxf⟩)
        · exact ⟨y, hy.1, rfl⟩
        · exact ⟨x, hx, hxf⟩
    rw [he]
    exact (hc.image hf).isClosed.union (hs.inter hF)
  · intro y
    have hc : IsCompact (K ∪ {y}) := hK.union isCompact_singleton
    refine hc.of_isClosed_subset (isClosed_singleton.preimage hf) ?_
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl h
    · have he : f x = y := hx
      exact Or.inr ((hfix h).symm.trans he)

/-- Given a proper local homeomorphism with preconnected target and a
singleton fiber, the map is bijective. This is the covering-space fact used
for the collars in Paper X, §2.2, lines 652–656 and §2.4, lines 864–883. -/
theorem bijective_of_proper_localHomeomorph_of_singleton_fiber {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [PreconnectedSpace Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (y : Y) (x : X)
    (hxy : f ⁻¹' ({y} : Set Y) = {x}) : Bijective f := by
  let c (z : Y) := Nat.card (f ⁻¹' ({z} : Set Y))
  have hcov := hf.isCoveringMap_of_isProperMap hp
  have hc : IsLocallyConstant c := hcov.isLocallyConstant_natCard_fiber
  have hy : c y = 1 := by
    change Nat.card (f ⁻¹' ({y} : Set Y)) = 1
    rw [hxy]
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨x, rfl⟩, fun z ↦ Subtype.ext z.property⟩
  have huniq (z : Y) :=
    Nat.card_eq_one_iff_unique.mp ((hc.apply_eq_of_preconnectedSpace z y).trans hy)
  refine ⟨?_, fun z ↦ ?_⟩
  · intro u v huv
    let a : f ⁻¹' ({f v} : Set Y) := ⟨u, huv⟩
    let b : f ⁻¹' ({f v} : Set Y) := ⟨v, rfl⟩
    exact congrArg Subtype.val ((huniq (f v)).1.elim a b)
  · obtain ⟨u⟩ := (huniq z).2
    exact ⟨u.val, u.property⟩

namespace KnotBar.Satellite.MarkedSatellite

private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

private theorem supportedCylinder_bijective {f : Circle × ℝ → Circle × ℝ} {R : ℝ}
    (hf : IsLocalDiffeomorph CylinderModel CylinderModel ∞ f)
    (hfix : ∀ q : Circle × ℝ, R ≤ |q.2| → f q = q) : Bijective f := by
  let K : Set (Circle × ℝ) := univ ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hKfix : EqOn f id Kᶜ := by
    intro q hq
    apply hfix q
    apply le_of_not_ge
    intro h
    exact hq ⟨mem_univ _, abs_le.mp h⟩
  have hp := isProperMap_of_eqOn_compl_isCompact hf.contMDiff.continuous hK hKfix
  obtain ⟨a, ha⟩ := ((hK.image hf.contMDiff.continuous).image continuous_snd).bddAbove
  let y : Circle × ℝ := (1, max a R + 1)
  have hy : R ≤ |y.2| :=
    (le_max_right a R).trans ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))
  have hnot : y ∉ f '' K := by
    intro h
    have hn : y.2 ≤ a := ha ⟨y, h, rfl⟩
    change max a R + 1 ≤ a at hn
    linarith [le_max_left a R]
  refine bijective_of_proper_localHomeomorph_of_singleton_fiber hf.isLocalHomeomorph hp y y ?_
  ext q
  constructor
  · intro hq
    have hqK : q ∉ K := fun h ↦ hnot ⟨q, h, hq⟩
    exact (hKfix hqK).symm.trans hq
  · rintro rfl
    exact hfix y hy

/-- Given a smooth local diffeomorphism of the full collar cylinder equal to
the identity for `R ≤ |q.2|`, it is a global diffeomorphism
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def supportedCylinderDiffeomorph {f : Circle × ℝ → Circle × ℝ} {R : ℝ}
    (hf : IsLocalDiffeomorph CylinderModel CylinderModel ∞ f)
    (hfix : ∀ q : Circle × ℝ, R ≤ |q.2| → f q = q) :
    (Circle × ℝ) ≃ₘ⟮CylinderModel, CylinderModel⟯ (Circle × ℝ) :=
  hf.diffeomorphOfBijective (supportedCylinder_bijective hf hfix)

/-- Given the local diffeomorphism and the specified support bound, the
global diffeomorphism has the supplied forward map
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem supportedCylinderDiffeomorph_apply {f : Circle × ℝ → Circle × ℝ} {R : ℝ}
    (hf : IsLocalDiffeomorph CylinderModel CylinderModel ∞ f)
    (hfix : ∀ q : Circle × ℝ, R ≤ |q.2| → f q = q) (q : Circle × ℝ) :
    supportedCylinderDiffeomorph hf hfix q = f q :=
  congrFun (hf.coe_diffeomorphOfBijective (supportedCylinder_bijective hf hfix)) q

/-- Given the local diffeomorphism and support bound, its inverse fixes
every point with `R ≤ |q.2|`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem supportedCylinderDiffeomorph_symm_apply_of_le_abs {f : Circle × ℝ → Circle × ℝ} {R : ℝ}
    (hf : IsLocalDiffeomorph CylinderModel CylinderModel ∞ f)
    (hfix : ∀ q : Circle × ℝ, R ≤ |q.2| → f q = q) (q : Circle × ℝ) (hq : R ≤ |q.2|) :
    (supportedCylinderDiffeomorph hf hfix).symm q = q := by
  let d := supportedCylinderDiffeomorph hf hfix
  apply d.injective
  change d (d.symm q) = d q
  exact (d.apply_symm_apply q).trans
    ((supportedCylinderDiffeomorph_apply hf hfix q).trans (hfix q hq)).symm

end KnotBar.Satellite.MarkedSatellite
end ExoticS4
