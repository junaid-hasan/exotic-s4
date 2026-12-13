import ExoticS4.Paper.Manifold.GenusTwoSmooth
import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Supported cylinder diffeomorphisms on the marked surface

Given a cylinder diffeomorphism fixed past a bounded signed depth, extend it on
any of the standard cuff cylinders. The exact cuff chart gives smoothness
on that cylinder. The complement of its compact closed band gives
neighborhoods on which the extension is the identity
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.StandardMarking

private def smoothCuffCylinder (j : Fin 3) :
    PartialDiffeomorph cuffModel 𝓘(ℝ, ℂ) (Circle × ℝ) MarkedSurface ∞ where
  toPartialEquiv := (markedCuffCollar j).toPartialEquiv
  open_source := (markedCuffCollar j).open_source
  open_target := (markedCuffCollar j).open_target
  contMDiffOn_toFun := (cuffInclusion_smooth j).contMDiffOn
  contMDiffOn_invFun := markedCuffCollar_symm_smooth j

/-- Given an index of a standard marked cuff, its cylinder inclusion is a
smooth local diffeomorphism
into the marked surface
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedCuffInclusion_local (j : Fin 3) :
    IsLocalDiffeomorph cuffModel 𝓘(ℝ, ℂ) ∞ (cuffInclusion j) := by
  intro q
  apply PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ (smoothCuffCylinder j)
  change q ∈ (markedCuffCollar j).source
  rw [markedCuffCollar, IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ _

/-- Given a cylinder diffeomorphism equal to the identity for `R ≤ |q.2|`,
extend it at any standard cuff of the marked genus-two surface. The extension
has the prescribed cylinder formula, fixes the complement of the support
band, and fixes the other two cuff cylinders pointwise
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_marked_cuff_diffeomorph_of_cylinder (j : Fin 3)
    (E : (Circle × ℝ) ≃ₘ⟮cuffModel, cuffModel⟯ (Circle × ℝ))
    {R : ℝ} (hfar : ∀ q, R ≤ |q.2| → E q = q) :
    ∃ D : MarkedSurface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ MarkedSurface,
      (∀ q, D (cuffInclusion j q) = cuffInclusion j (E q)) ∧
      (∀ x ∉ cuffInclusion j '' {q | |q.2| < R}, D x = x) ∧
      ∀ (k : Fin 3), k ≠ j → ∀ q, D (cuffInclusion k q) = cuffInclusion k q := by
  obtain ⟨H, hH, hHfar⟩ := exists_marked_cuff_extension_at_of_cylinder j E.toHomeomorph hfar
  let c := cuffInclusion j
  have hc : IsLocalDiffeomorph cuffModel 𝓘(ℝ, ℂ) ∞ c := markedCuffInclusion_local j
  let K := c '' (univ ×ˢ Icc (-R) R)
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image
      (isOpenEmbedding_cuffInclusion j).continuous).isClosed
  have hSub : c '' {q | |q.2| < R} ⊆ K :=
    image_mono (fun q hq ↦ ⟨mem_univ _, abs_le.mp hq.le⟩)
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H := by
    intro x
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have he : H ∘ c = c ∘ E := funext hH
      have hcomp : IsLocalDiffeomorphAt cuffModel 𝓘(ℝ, ℂ) ∞ (H ∘ c) q :=
        he.symm ▸ (E.isLocalDiffeomorph q).comp (hg := hc (E q))
      exact IsLocalDiffeomorphAt.of_comp_right (f := H) hcomp (hc q)
    · have hnot : x ∉ K := fun ⟨q, _, he⟩ ↦ hx ⟨q, he⟩
      have hn : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isOpen_compl.mem_nhds hnot
      exact ((Diffeomorph.refl 𝓘(ℝ, ℂ) MarkedSurface ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
        (hn.mono fun y hy ↦ hHfar y (fun h ↦ hy (hSub h)))
  let D := hlocal.diffeomorphOfBijective H.bijective
  have hD : ⇑D = H := hlocal.coe_diffeomorphOfBijective H.bijective
  refine ⟨D, ?_, ?_, ?_⟩
  · intro q
    rw [hD]
    exact hH q
  · intro x hx
    rw [hD]
    exact hHfar x hx
  · intro k hk q
    rw [hD]
    apply hHfar
    rintro ⟨v, _, h⟩
    exact hk (congrArg Sigma.fst (OpenGlue.inl_injective h.symm))

end ExoticS4.KnotBar.StandardMarking
