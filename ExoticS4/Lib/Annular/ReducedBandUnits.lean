module

public import ExoticS4.Lib.Annular.BandUnitTriangle
public import ExoticS4.Lib.Annular.ReducedBand

/-!
# Unit coherence after foam reduction

The unit cylinders and triangle identity descend through the homogeneous T=0
relation of F 1196–1200, using the same bands and the same seam as F 354–374.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle

variable {A B D : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  [Fintype B] [DecidableEq B]

/-- The parallel band in the reduced foam category (F 1196–1200). -/
abbrev reducedSeamUnit (B : Type) [Fintype B] [DecidableEq B] : FoamCat₀ P k (B ⊕ B) :=
  (FoamCat₀.reduce P k _).obj (seamUnit B)

/-- The right unit is the image of the actual subdivision cylinder. -/
def reducedRightUnitIso (X : FoamCat₀ P k (A ⊕ B)) : X ≅ reducedObj X (reducedSeamUnit B) :=
  (FoamCat₀.reduce P k _).mapIso (rightUnitIso X.as)

/-- The left unit is the image of the actual subdivision cylinder. -/
def reducedLeftUnitIso (X : FoamCat₀ P k (B ⊕ A)) : X ≅ reducedObj (reducedSeamUnit B) X :=
  (FoamCat₀.reduce P k _).mapIso (leftUnitIso X.as)

/-- The right unit comparison is natural on reduced foam arrows in every
quantum shift (F 1196–1200, 1272–1302). -/
theorem reducedRightUnitIso_natural {X X' : FoamCat₀ P k (A ⊕ B)} (f : X ⟶ X') :
    f ≫ (reducedRightUnitIso X').hom =
      (reducedRightUnitIso X).hom ≫ reducedMap f (𝟙 (reducedSeamUnit B)) := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  have h := congrArg (FoamCat₀.reduce P k _).map (rightUnitIso_natural f)
  simp only [Functor.map_comp, ← reducedMap_reduce] at h
  rw [(FoamCat₀.reduce P k _).map_id (seamUnit B)] at h
  exact h

/-- The left unit comparison is natural on reduced foam arrows in every
quantum shift (F 1196–1200, 1272–1302). -/
theorem reducedLeftUnitIso_natural {X X' : FoamCat₀ P k (B ⊕ A)} (f : X ⟶ X') :
    f ≫ (reducedLeftUnitIso X').hom =
      (reducedLeftUnitIso X).hom ≫ reducedMap (𝟙 (reducedSeamUnit B)) f := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  have h := congrArg (FoamCat₀.reduce P k _).map (leftUnitIso_natural f)
  simp only [Functor.map_comp, ← reducedMap_reduce] at h
  rw [(FoamCat₀.reduce P k _).map_id (seamUnit B)] at h
  exact h

/-- The triangle survives reduction as an equality of actual reduced foam
morphisms, retaining the seam (F 354–374, 1196–1200). -/
theorem reduced_unit_triangle (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ D)) :
    reducedMap (reducedRightUnitIso X).hom (𝟙 Y) ≫
      (reducedAssocIso X (reducedSeamUnit B) Y).hom =
        reducedMap (𝟙 X) (reducedLeftUnitIso Y).hom := by
  have h := congrArg (FoamCat₀.reduce P k _).map (unit_triangle X.as Y.as)
  simp only [Functor.map_comp, ← reducedMap_reduce] at h
  rw [(FoamCat₀.reduce P k _).map_id Y.as, (FoamCat₀.reduce P k _).map_id X.as] at h
  exact h

end ExoticS4.Annular.PlanarStack
