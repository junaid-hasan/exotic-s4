module

public import ExoticS4.Paper.Manifold.ProductBarPantsLegs
public import ExoticS4.Paper.Manifold.BarVanKampen
import all ExoticS4.Paper.Manifold.ProductBarPantsLegs

/-! # The cut along the two self circles of bar 45 (X l.1619–1624) -/

public section

open Set Topology
namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private external_neg_height external_pos_height
  from ExoticS4.Paper.Manifold.ProductBarPantsLegs

private theorem pathConnected_target {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (h : IsPathConnected e.source) :
    IsPathConnected e.target := e.image_source_eq_target ▸ h.image' e.continuousOn

/-- The two original pants and the external annulus cover the complement of
the two self cuffs (X l.649–656, 1619–1624). -/
theorem selfCut_eq :
    (range (selfCuff true) ∪ range (selfCuff false))ᶜ =
      externalCuffCollar.target ∪ (roundedPantsChart true).source ∪
        (roundedPantsChart false).source := by
  let E := externalCuffCollar.target
  have hself (b) : Disjoint (range (selfCuff b)) E := by
    apply (selfStrip_disjoint_externalStrip b).mono _ (by simp [E])
    rintro _ ⟨z, rfl⟩
    rw [← selfCuffCollar_target, ← selfCuffCollar_zero]
    exact (selfCuffCollar b).map_source (by simp)
  have houter : range externalCuff ⊆ E := by
    rintro _ ⟨z, rfl⟩
    rw [← externalCuffCollar_zero]
    exact externalCuffCollar.map_source (by simp)
  rw [union_assoc, roundedPantsChart_complement]
  ext x
  have h1 (h : x ∈ range (selfCuff true)) := disjoint_left.mp (hself true) h
  have h2 (h : x ∈ range (selfCuff false)) := disjoint_left.mp (hself false) h
  have h3 (h : x ∈ range externalCuff) := houter h
  simp only [mem_compl_iff, mem_union] at *
  tauto

/-- Cutting along both self circles leaves a path-connected surface. The original
external annulus meets its two original planar charts at levels +1 and −1.
This uses the actual bar coordinates (X l.1619–1624). -/
theorem selfCut_pathConnected :
    IsPathConnected ((range (selfCuff true) ∪ range (selfCuff false))ᶜ : Set RoundedBoundary) := by
  let P b := (roundedPantsChart b).source
  let E := externalCuffCollar.target
  have hp (b) : IsPathConnected (P b) := by
    apply pathConnected_target (roundedPantsChart b).toOpenPartialHomeomorph.symm
    change IsPathConnected (roundedPantsChart b).target
    rw [roundedPantsChart_target]
    exact BarAttachment.isPathConnected_pants
  have he : IsPathConnected E := by
    apply pathConnected_target externalCuffCollar.toOpenPartialHomeomorph
    change IsPathConnected externalCuffCollar.source
    rw [externalCuffCollar_source]
    exact isPathConnected_univ
  have hmeet (b : Bool) : (E ∩ P b).Nonempty := by
    cases b
    · refine ⟨externalCuffCollar (1, -1), externalCuffCollar.map_source (by simp), ?_⟩
      exact mem_externalCuffCollar_pants false 1 (-1)
        external_neg_height
    · refine ⟨externalCuffCollar (1, 1), externalCuffCollar.map_source (by simp), ?_⟩
      exact mem_externalCuffCollar_pants true 1 1 (by simpa [sheetSign] using external_pos_height)
  have connected := (he.union (hp true) (hmeet true)).union (hp false)
    ((hmeet false).mono (inter_subset_inter_left _ subset_union_left))
  rw [selfCut_eq]
  exact connected

end ExoticS4.KnotBar.ProductBar.ThetaBand
