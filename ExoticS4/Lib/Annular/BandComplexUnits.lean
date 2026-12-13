module

public import ExoticS4.Lib.Annular.ReducedBandUnits
public import ExoticS4.Lib.Gl2.Tangle.CxPairingUnits

/-!
# Unit cylinders in the finite foam enhancement

The constructed band units extend to finite foam complexes and to finite complexes
of reduced foams. Their chain equations use the signed differential of F 1281–1283.
The weak units here do not assert strict object equations for `Strict.DGBicat`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle

variable {A B : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  [Fintype B] [DecidableEq B]

/-- The right unit on finite foam complexes (F 354–374, 1281–1283). -/
def rightUnitComplexIso (K : Cx (FoamCat P k (A ⊕ B))) :
    K ≅ pairing.tensor K (Cx.single (seamUnit B) 0) :=
  Pairing.rightUnitComplexIso pairing (seamUnit B) rightUnitIso
    (fun f => rightUnitIso_natural f) K

/-- The left unit on finite foam complexes (F 354–374, 1281–1283). -/
def leftUnitComplexIso (K : Cx (FoamCat P k (B ⊕ A))) :
    K ≅ pairing.tensor (Cx.single (seamUnit B) 0) K :=
  Pairing.leftUnitComplexIso pairing (seamUnit B) leftUnitIso
    (fun f => leftUnitIso_natural f) K

/-- The right unit on finite reduced foam complexes (F 1196–1200, 1281–1283). -/
def reducedRightUnitComplexIso (K : Cx (FoamCat₀ P k (A ⊕ B))) :
    K ≅ (reducedPairing P k A B B).tensor K (Cx.single (reducedSeamUnit B) 0) :=
  Pairing.rightUnitComplexIso (reducedPairing P k A B B) (reducedSeamUnit B)
    reducedRightUnitIso (fun f => reducedRightUnitIso_natural f) K

/-- The left unit on finite reduced foam complexes (F 1196–1200, 1281–1283). -/
def reducedLeftUnitComplexIso (K : Cx (FoamCat₀ P k (B ⊕ A))) :
    K ≅ (reducedPairing P k B B A).tensor (Cx.single (reducedSeamUnit B) 0) K :=
  Pairing.leftUnitComplexIso (reducedPairing P k B B A) (reducedSeamUnit B)
    reducedLeftUnitIso (fun f => reducedLeftUnitIso_natural f) K

end ExoticS4.Annular.PlanarStack
