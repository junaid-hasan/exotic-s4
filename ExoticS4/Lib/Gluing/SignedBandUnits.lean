module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Annular.BandComplexUnits

/-!
# Band unit comparisons for the chosen signed marking

F 237–266, 1294–1302: use the very same reduced foam coefficients as the
signed ball evaluator. The planar band tensor and its unit cylinders are
constructed, with the existing signed tensor differential. No identification
with the open geometric tangle category or spatial placement action is asserted.
-/

@[expose] public noncomputable section

namespace ExoticS4.DerivedGluingTheory

open CategoryTheory Gl2.Tangle Annular.PlanarStack

variable {k : Type} [Field k] (G : DerivedGluingTheory k)

/-- Finite complexes of shaded bands in the coefficient model of this
signed ball marking (F 1196–1200, 1294–1302). -/
abbrev foamBand (p q : ℕ) :=
  Cx (FoamCat₀ G.marking.evaluator.signed.pigments k (Fin p ⊕ Fin q))

/-- The parallel band at the prescribed finite cut (F 245–266, 354–374). -/
def foamBandUnit (p : ℕ) : G.foamBand p p :=
  Cx.single (reducedSeamUnit (Fin p)) 0

/-- Composition of finite reduced band complexes in the same marked
coefficient theory, with its signed differential (F 354–374, 1281–1283). -/
def foamBandTensor {p q r : ℕ} (K : G.foamBand p q) (L : G.foamBand q r) :
    G.foamBand p r :=
  (reducedPairing G.marking.evaluator.signed.pigments k (Fin p) (Fin q) (Fin r)).tensor K L

/-- The right unit in the coefficient model of the chosen signed marking. -/
def foamBandRightUnit {p q : ℕ} (K : G.foamBand p q) :
    K ≅ G.foamBandTensor K (G.foamBandUnit q) :=
  reducedRightUnitComplexIso K

/-- The left unit in the coefficient model of the chosen signed marking. -/
def foamBandLeftUnit {p q : ℕ} (K : G.foamBand p q) :
    K ≅ G.foamBandTensor (G.foamBandUnit p) K :=
  reducedLeftUnitComplexIso K

/-- The two insertions of the middle identity band agree after reassociation
on actual reduced foams of this evaluator (F 354–374, 1294–1302). -/
theorem foamBandUnit_triangle {p q r : ℕ}
    (X : FoamCat₀ G.marking.evaluator.signed.pigments k (Fin p ⊕ Fin q))
    (Y : FoamCat₀ G.marking.evaluator.signed.pigments k (Fin q ⊕ Fin r)) :
    reducedMap (reducedRightUnitIso X).hom (𝟙 Y) ≫
      (reducedAssocIso X (reducedSeamUnit (Fin q)) Y).hom =
        reducedMap (𝟙 X) (reducedLeftUnitIso Y).hom :=
  reduced_unit_triangle X Y

end ExoticS4.DerivedGluingTheory
