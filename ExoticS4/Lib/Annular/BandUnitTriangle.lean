module

public import ExoticS4.Lib.Annular.BandUnitNaturality

/-!
# The triangle identity for planar bands

F 354–374 and 1272–1302: inserting a parallel band on either side of a seam
gives the same foam after reassociation. The seam is retained throughout.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle Equiv
open scoped Web

variable {A B D F : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Reassociation pulls colours back along the inverse sum bijection. -/
theorem objAssocIso_isPullback (X : FoamCat P k (A ⊕ B))
    (Y : FoamCat P k (B ⊕ D)) (Z : FoamCat P k (D ⊕ F)) :
    FoamCat.IsPullback (objAssocIso X Y Z).hom (sumAssoc X.E Y.E Z.E).symm := by
  intro σ τ
  exact Web.chi_congr (and_congr_right (fun _ => (Equiv.eq_comp_symm _ τ σ).symm))

local instance [Subsingleton R] (X Y : FoamCat P k A) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => FoamCat.hom_ext (Subsingleton.elim _ _)⟩

variable [Fintype B] [DecidableEq B]

/-- The triangle identity holds as an equality of actual foam morphisms,
not only on homology (F 354–374, 1272–1302). -/
theorem unit_triangle (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) :
    map (rightUnitIso X).hom (𝟙 Y) ≫ (objAssocIso X (seamUnit B) Y).hom =
      map (𝟙 X) (leftUnitIso Y).hom := by
  nontriviality R
  have h₁ := map_isPullback (rightUnitIso_isPullback X) (identity_isPullback Y)
  have h₂ := objAssocIso_isPullback X (seamUnit B) Y
  apply pullback_ext (h₁.comp h₂ (pullback_admissible h₁))
    (map_isPullback (identity_isPullback X) (leftUnitIso_isPullback Y))
  intro σ hσ
  funext x
  rcases x with p | ((b | b) | y)
  · rfl
  · have hp : Sum.inr (Y.web.out (.inl b)) ∉ Set.range (web X.web Y.web).out := by
      rintro ⟨a | d, h⟩
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl (Y.web.out.injective (Sum.inr.inj h))
    exact (congrArg σ (web_next_out_right X.web Y.web (.inl b))).symm.trans (hσ _ hp)
  · have hp : Sum.inl (X.web.out (.inr b)) ∉ Set.range (web X.web Y.web).out := by
      rintro ⟨a | d, h⟩
      · exact Sum.inl_ne_inr (X.web.out.injective (Sum.inl.inj h))
      · exact Sum.inr_ne_inl h
    exact (hσ _ hp).symm.trans (congrArg σ (web_next_out_left X.web Y.web (.inr b)))
  · rfl

end ExoticS4.Annular.PlanarStack
