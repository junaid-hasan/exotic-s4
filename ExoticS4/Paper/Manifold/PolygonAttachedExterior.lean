module

public import ExoticS4.Paper.Manifold.PolygonCapClosure

/-!
# Recovering the marked exterior from the four polygon cap attachments

The exterior chart is exactly the complement of the four closed half-radius
caps. The induced homeomorphism carries the original collar meridians, with
their chosen tails, to the positive disk-coordinate loops in that complement
(X 692–712, 816–856).
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.PolygonCap

variable {W : Type} [TopologicalSpace W] [Nonempty W] (C : Fin 4 → Collar W)

private theorem inner_cap_not_mem_exterior (j : Fin 4) {p : Cap}
    (hp : p ∈ capTruncation (1 / 2)) : includeCap C j p ∉ range (includeExterior C) := by
  rintro ⟨x, hx⟩
  fin_cases j
  · exact inner_disjoint (C 0) hp ⟨x, OpenGlue.inl_injective (e := (secondCollar C).chart)
      (OpenGlue.inl_injective (e := (thirdCollar C).chart)
        (OpenGlue.inl_injective (e := (fourthCollar C).chart) hx))⟩
  · exact inner_disjoint (secondCollar C) hp ⟨_, OpenGlue.inl_injective (e := (thirdCollar C).chart)
      (OpenGlue.inl_injective (e := (fourthCollar C).chart) hx)⟩
  · exact inner_disjoint (thirdCollar C) hp
      ⟨_, OpenGlue.inl_injective (e := (fourthCollar C).chart) hx⟩
  · exact inner_disjoint (fourthCollar C) hp ⟨_, hx⟩

/-- Deleting the four closed half-radius cap images leaves exactly the original exterior. -/
theorem range_includeExterior_eq_compl :
    range (includeExterior C) = (⋃ j, includeCap C j '' capTruncation (1 / 2))ᶜ := by
  ext x
  constructor
  · intro hx h
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp h
    exact inner_cap_not_mem_exterior C j hp hx
  · intro hx
    rcases attachedFour_cover C x with h | ⟨j, p, rfl⟩
    · exact h
    · have hp : p ∈ annulus := by
        change (1 / 2 : ℝ) < ‖(p.2 : ℂ)‖
        apply lt_of_not_ge
        intro h
        exact hx (mem_iUnion.mpr ⟨j, p, h, rfl⟩)
      exact ⟨(C j).chart.symm p, (includeCap_eq_exterior C j hp).symm⟩

/-- The exterior homeomorphism is induced by the original inclusion into the four-cap gluing. -/
def attachedExteriorHomeomorph :
    W ≃ₜ ↥(⋃ j, includeCap C j '' capTruncation (1 / 2))ᶜ :=
  (isOpenEmbedding_includeExterior C).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_includeExterior_eq_compl C))

@[simp]
theorem attachedExteriorHomeomorph_apply_val (x : W) :
    (attachedExteriorHomeomorph C x).val = includeExterior C x := rfl

/-- Every point of the attaching annulus lies outside the four closed half-radius caps. -/
theorem includeCap_mem_exterior (j : Fin 4) {p : Cap} (hp : p ∈ annulus) :
    includeCap C j p ∈ (⋃ k, includeCap C k '' capTruncation (1 / 2))ᶜ := by
  rw [← range_includeExterior_eq_compl]
  exact ⟨_, (includeCap_eq_exterior C j hp).symm⟩

/-- The positively oriented disk meridian at a collar point, as a loop in the
complement of the four closed half-radius caps. -/
def attachedMeridian (j : Fin 4) (p : Cap) (hp : p ∈ annulus) :
    Path (attachedExteriorHomeomorph C ((C j).chart.symm p))
      (attachedExteriorHomeomorph C ((C j).chart.symm p)) where
  toFun t := ⟨includeCap C j (meridian p t), includeCap_mem_exterior C j (meridian_annulus hp t)⟩
  continuous_toFun := ((isOpenEmbedding_includeCap C j).continuous.comp
    (meridian p).continuous).subtype_mk _
  source' := Subtype.ext (by
    simpa only [Path.source, attachedExteriorHomeomorph_apply_val] using
      includeCap_eq_exterior C j hp)
  target' := Subtype.ext (by
    simpa only [Path.target, attachedExteriorHomeomorph_apply_val] using
      includeCap_eq_exterior C j hp)

@[simp]
theorem attachedMeridian_apply_val (j : Fin 4) (p : Cap) (hp : p ∈ annulus) (t : I) :
    (attachedMeridian C j p hp t).val = includeCap C j (meridian p t) := rfl

/-- The marked collar loop maps to the positive meridian as an equality of paths in the exterior. -/
theorem map_exteriorMeridian (j : Fin 4) (p : Cap) (hp : p ∈ annulus) :
    (exteriorMeridian (C j) p hp).map (attachedExteriorHomeomorph C).continuous =
      attachedMeridian C j p hp := by
  apply Path.ext
  funext t
  exact Subtype.ext (includeCap_eq_exterior C j (meridian_annulus hp t)).symm

/-- The comparison retains an arbitrary specified basing path to the collar. -/
theorem map_based_exteriorMeridian (j : Fin 4) (p : Cap) (hp : p ∈ annulus)
    {b : W} (tail : Path b ((C j).chart.symm p)) :
    (((tail.trans (exteriorMeridian (C j) p hp)).trans tail.symm).map
      (attachedExteriorHomeomorph C).continuous) =
      let t := tail.map (attachedExteriorHomeomorph C).continuous
      (t.trans (attachedMeridian C j p hp)).trans t.symm := by
  simp only [Path.map_trans, Path.map_symm, map_exteriorMeridian]

end ExoticS4.KnotBar.PolygonCap
