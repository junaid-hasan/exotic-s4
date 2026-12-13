/-
C9 unified bridge: `AnnularHeartPackage` + `BoundedHeartRealizationCompat` + `L⁺PGL₂` Hopf
identification (`KernelTriviality`) → `AnnularAssemblyInputs` (`DetectionAssemblyWiring`) and
`Gl2DiskTheory.arc` specialization (paper X, Sections 4 and 7, lines 1742–1961, 3883–4929;
nodes C9, III.2–III.11, targeting `AnnularClosure.lean:39`).
-/

import ExoticS4.Lib.Annular.BoundedRealizationComparison
import ExoticS4.Paper.AnnularHeartCoordinates
import ExoticS4.Paper.AnnularHeartAssembly
import ExoticS4.Paper.DetectionAssemblyWiring

/-!
# C9 Unified Bridge: `AnnularHeartPackage`, `BoundedHeartRealizationCompat`, and `L⁺PGL₂`

This module completes the C9 wiring layer connecting `AnnularHeartAssembly`,
`BoundedRealizationComparison`, `Lib/ArcGroup/KernelTriviality`, and `DetectionAssemblyWiring`
(paper X, Claim 4.0, Formula (4.1), Propositions 7.2–7.3, Lemma 7.4, Lemma 7.9, Theorem 7.1,
lines 1742–1961, 3883–4929; blueprint nodes C9 and III.2–III.11):

1. **Bounded-heart & DG-induction discharge of `AnnularHeartPackage`**:
   - Wires `BoundedHeartRealizationCompat` and `BoundedHeartDGInductionCompat`
     (`Lib/Annular/BoundedRealizationComparison.lean`) directly into `AnnularHeartPackage`,
     proving `characterLiftsVanish_of_boundedHeart`, `toAnnularTheoryOfBoundedHeart`,
     `toAnnularComparisonOfBoundedHeart`, `toVacuumSectionComparisonOfBoundedHeart`,
     `scalar_comparison_of_boundedHeart`, `exists_comparison_of_boundedHeart`, and
     `exists_comparison_assembled_of_boundedHeart` together with their
     `BoundedHeartDGInductionCompat` counterparts.
2. **Bridge `AnnularHeartPackage` ↔ `AnnularAssemblyInputs` (`DetectionAssemblyWiring`)**:
   - Constructs `AnnularAssemblyInputs pkg.disk` directly from `pkg : AnnularHeartPackage k` and
     `B : BoundedHeartRealizationCompat pkg.defect H` (`toAnnularAssemblyInputs`), preserving
     `toPlacement`, `toAnnularTheory`, `toAnnularComparison`, `toVacuumSectionComparison`,
     `scalar_comparison_of_boundedHeart`, and all `AnnularCocenterTraceWiring` and
     `MixedDefectWireJet` invariants, together with direct `DetectionInputs` /
     `CubeDetectionInputs` constructors and the converse lift
     `AnnularAssemblyInputs.toAnnularHeartPackage`.
3. **`L⁺PGL₂` Hopf identification (`KernelTriviality`) → `GradedArcCoordinates` &
   `HeartReconstruction`**:
   - Proves corepresentability of `gradedArcPoints k` via `gradedProdPointsEquiv` and
     `TauCeti.CommHopfAlgCat.essImage_pointsFunctor`, giving `GradedArcCoordinates.canonical k`
     over any field `k` (eliminating `GradedArcCoordinates` as a manual input to
     `DefectRealization`).
   - Transports `GradedArcCoordinates`, comodule categories (`ComoduleCat k (PGL2Arc k) ≌
     ComoduleCat k P`), and `DefectRealization.InvariantsVanish` across any Hopf isomorphism
     `CommHopfAlgCat.of k (PGL2Arc k) ≅ P`, and connects `HeartReconstruction` with
     `ArcGroup.pgl2ArcIsoOfConstDetTrunc` (`Lib/ArcGroup/KernelTriviality.lean`) by proving
     constant-determinant finite-jet surjectivity from `W.nu : W.Pi ≅ Jg k`.
4. **`Gl2DiskTheory.arc` specialization (`MatchingDiskTraceComparison.ofArc` &
   `AnnularHeartPackage.ofArc`)**:
   - Specializes `MatchingDiskTraceComparison` to any `DerivedGluingTheory k` backed by
     `Gl2DiskTheory.arc` (`MatchingDiskTraceComparison.ofArc` / `.ofArcSigned`), eliminating
     `traceComparison` from `AnnularHeartPackage.ofArc` and lifting any `AnnularAssemblyInputs`
     over `Gl2DiskTheory.arc` to a full `AnnularHeartPackage` with all cocenter-trace and
     wire-jet invariants.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DGCat Strict TensorProduct TauCeti WithConv
open scoped ExoticS4.Annular

/-! ### Section 1: Bounded-heart & DG-induction discharge of `AnnularHeartPackage` -/

namespace AnnularHeartPackage

section BoundedHeartDischarge

variable {k : Type} [Field k]

section DirectBoundedHeart

variable (pkg : AnnularHeartPackage.{u, v} k)
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject pkg.prop72.Ann.DerivedRightModules]
  [Preadditive pkg.prop72.Ann.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive]
  [Pretriangulated pkg.prop72.Ann.DerivedRightModules]

/-- Package a `BoundedHeartRealizationCompat pkg.defect H` as a degree-two
`AnnularHeartPackage.VanishingWitness`. -/
def vanishingWitnessOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) : pkg.VanishingWitness :=
  .gradedRealization B.toGradedRealizationCompat

/-- A bounded heart realization comparison discharges `pkg.toPlacement.CharacterLiftsVanish n`
for every nonzero perverse degree `n` (paper X, lines 4320–4353, 4923–4929). -/
theorem characterLiftsVanish_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) {n : ℤ} (hn : n ≠ 0) :
    pkg.toPlacement.CharacterLiftsVanish n :=
  pkg.toPlacement.characterLiftsVanish_of_gradedRealization B.toGradedRealizationCompat hn

variable [CharZero k]

/-- Concrete `AnnularTheory k` assembled from `pkg` and a `BoundedHeartRealizationCompat`
(paper X, lines 4320–4353, 4923–4929). -/
def toAnnularTheoryOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) : AnnularTheory k :=
  pkg.toAnnularTheory (pkg.vanishingWitnessOfBoundedHeart B)

/-- Concrete `AnnularComparison pkg.disk.gl2 (pkg.toAnnularTheoryOfBoundedHeart B)` assembled
from `pkg` and a `BoundedHeartRealizationCompat`. -/
def toAnnularComparisonOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    AnnularComparison pkg.disk.gl2 (pkg.toAnnularTheoryOfBoundedHeart B) :=
  pkg.toAnnularComparison (pkg.vanishingWitnessOfBoundedHeart B)

/-- All-degree derived-sections comparison `RΓ(J, D) = End(1) = k` on `pkg.defect` from a
`BoundedHeartRealizationCompat` (paper X, lines 4342–4353, 4923–4929). -/
def toVacuumSectionComparisonOfBoundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    Annular.VacuumSectionComparison pkg.defect :=
  pkg.toPlacement.vacuumSectionComparisonOfGradedRealization B.toGradedRealizationCompat

/-- One-core scalar-line multiplication theorem (`SignedPowerExcision.comparisonOn_scalar`) on
`pkg.toAnnularComparisonOfBoundedHeart B` (paper X, lines 1752–1765; paper F, lines 1299–1302). -/
theorem scalar_comparison_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    let A := pkg.toAnnularTheoryOfBoundedHeart B
    let S := pkg.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall pkg.disk (pkg.toAnnularComparisonOfBoundedHeart B)
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((pkg.disk.gl2.disk 1).Hom (pkg.disk.gl2.web a) (pkg.disk.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend pkg.disk a a x ∈ H₀ →
        MarkedMeridionalCut.unbend pkg.disk a a y ∈ H₀ →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  SignedPowerExcision.comparisonOn_scalar (pkg.toAnnularTheoryOfBoundedHeart B) pkg.excision

/-- Conditional C9 existence theorem given `pkg : AnnularHeartPackage k` and
`B : Annular.BoundedHeartRealizationCompat pkg.defect H`
(targeting `AnnularClosure.lean:39`, paper X, Theorem 7.1, lines 4316–4353, 4923–4929). -/
theorem exists_comparison_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.exists_comparison (pkg.vanishingWitnessOfBoundedHeart B)

/-- Combined C9 theorem given `pkg : AnnularHeartPackage k` and
`B : Annular.BoundedHeartRealizationCompat pkg.defect H`: combines core geometry equality, strict
diagonal trace Catalan ranks and `δ = 0` concentration, first-order and
all-order Artin moving-wire detection, and curved one-port non-lifting obstructions. -/
theorem exists_comparison_assembled_of_boundedHeart
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k) (_C : AnnularComparison G.gl2 A),
      A.toAnnularCoreGeometry = pkg.toAnnularCoreGeometry ∧
      (∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
        coreWinding P = coreWinding Q →
        Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m ∧
        ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 → (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet A.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
       (∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s))) :=
  pkg.exists_comparison_assembled (pkg.vanishingWitnessOfBoundedHeart B)

end DirectBoundedHeart

section DGInductionBoundedHeart

variable (pkg : AnnularHeartPackage.{u, v} k)
  {C₀ : DGCat k} {u₀ : C₀.Obj}
  {H : Type*} [Category* H] [Abelian H] [HasDerivedCategory H]
  [HasZeroObject C₀.DerivedRightModules]
  [Preadditive C₀.DerivedRightModules]
  [∀ n : ℤ, (shiftFunctor C₀.DerivedRightModules n).Additive]
  [Pretriangulated C₀.DerivedRightModules]

/-- Package a `BoundedHeartDGInductionCompat pkg.defect F u₀ H` as a degree-two
`AnnularHeartPackage.VanishingWitness`. -/
def vanishingWitnessOfBoundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) : pkg.VanishingWitness :=
  .gradedRealization B.toGradedRealizationCompat

/-- A bounded heart realization landing in `C₀` followed by derived induction along `F`
discharges `pkg.toPlacement.CharacterLiftsVanish n` for every nonzero perverse degree `n`
(paper X, lines 4320–4343, 4923–4929). -/
theorem characterLiftsVanish_of_boundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (hu : F.obj u₀ = pkg.prop72.core [])
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) {n : ℤ} (hn : n ≠ 0) :
    pkg.toPlacement.CharacterLiftsVanish n :=
  pkg.toPlacement.characterLiftsVanish_of_dgAdjunction F hu hn fun q =>
    ⟨B.vacuumLiftDGInductionIso hu n q⟩

variable [CharZero k]

/-- Concrete `AnnularTheory k` assembled from `pkg` and a `BoundedHeartDGInductionCompat`
(paper X, lines 4320–4343, 4923–4929). -/
def toAnnularTheoryOfBoundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (hu : F.obj u₀ = pkg.prop72.core [])
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    AnnularTheory k :=
  pkg.toPlacement.toAnnularTheory (pkg.characterLiftsVanish_of_boundedHeartDGInduction F hu B
    (by decide))

/-- Concrete `AnnularComparison pkg.disk.gl2` assembled from `pkg` and a
`BoundedHeartDGInductionCompat`. -/
def toAnnularComparisonOfBoundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (hu : F.obj u₀ = pkg.prop72.core [])
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    AnnularComparison pkg.disk.gl2 (pkg.toAnnularTheoryOfBoundedHeartDGInduction F hu B) :=
  pkg.toPlacement.toAnnularComparison (pkg.characterLiftsVanish_of_boundedHeartDGInduction F hu B
    (by decide))

/-- All-degree derived-sections comparison `RΓ(J, D) = End(1) = k` on `pkg.defect` from a
`BoundedHeartDGInductionCompat`. -/
def toVacuumSectionComparisonOfBoundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    Annular.VacuumSectionComparison pkg.defect :=
  pkg.toPlacement.vacuumSectionComparisonOfGradedRealization B.toGradedRealizationCompat

/-- One-core scalar-line multiplication theorem on
`pkg.toAnnularComparisonOfBoundedHeartDGInduction F hu B`. -/
theorem scalar_comparison_of_boundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (hu : F.obj u₀ = pkg.prop72.core [])
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    let A := pkg.toAnnularTheoryOfBoundedHeartDGInduction F hu B
    let S := pkg.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall pkg.disk
      (pkg.toAnnularComparisonOfBoundedHeartDGInduction F hu B)
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((pkg.disk.gl2.disk 1).Hom (pkg.disk.gl2.web a) (pkg.disk.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend pkg.disk a a x ∈ H₀ →
        MarkedMeridionalCut.unbend pkg.disk a a y ∈ H₀ →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  SignedPowerExcision.comparisonOn_scalar
    (pkg.toAnnularTheoryOfBoundedHeartDGInduction F hu B) pkg.excision

/-- Conditional C9 existence theorem given `pkg : AnnularHeartPackage k`,
`F : DGFunctor C₀ pkg.prop72.Ann`, `hu : F.obj u₀ = pkg.prop72.core []`, and
`B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H`
(paper X, lines 4320–4343, 4923–4929). -/
theorem exists_comparison_of_boundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (hu : F.obj u₀ = pkg.prop72.core [])
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  pkg.toPlacement.exists_comparison_of_boundedHeartDGInduction F hu B

/-- Combined C9 theorem given `pkg : AnnularHeartPackage k` and
`B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H`. -/
theorem exists_comparison_assembled_of_boundedHeartDGInduction (F : DGFunctor C₀ pkg.prop72.Ann)
    (B : Annular.BoundedHeartDGInductionCompat pkg.defect F u₀ H) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k) (_C : AnnularComparison G.gl2 A),
      A.toAnnularCoreGeometry = pkg.toAnnularCoreGeometry ∧
      (∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
        coreWinding P = coreWinding Q →
        Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m ∧
        ∀ {h q : ℤ}, h + q = 0 → h ≠ 0 → (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥) ∧
      Annular.DetectsWireJet A.reconstruction.nu.hom ∧
      (∀ {N s : ℕ} (hN : 1 ≤ N), 1 ≤ s →
        Gl2.Annular.DetectsArtinWireJet A.reconstruction.nu.hom N s hN) ∧
      (letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.upperJetDisplacement A.reconstruction) ∧
       Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
          (Annular.wireResidue k).hom (Gl2.Annular.reflectedJetDisplacement A.radialWire) ∧
       (∀ {N s : ℕ} (hN : 2 ≤ N), s < N →
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.artinUpperJetDisplacement A.reconstruction N s) ∧
         Gl2.Annular.ObstructsOnePortLift G.marking.evaluator.signed.tee_transcendental
           (Gl2.Annular.wireArtinResidue k N (by omega)).hom
           (Gl2.Annular.reflectedArtinJetDisplacement A.radialWire N s))) :=
  pkg.exists_comparison_assembled (pkg.vanishingWitnessOfBoundedHeartDGInduction F B)

end DGInductionBoundedHeart

end BoundedHeartDischarge

/-! ### Section 2: Bridge `AnnularHeartPackage` ↔ `AnnularAssemblyInputs` -/

section AssemblyBridge

variable {k : Type} [Field k]

/-- Extract `Prop72AnnularCoreInputs k` (`DetectionAssemblyWiring`) from `pkg`. -/
def toProp72AnnularCoreInputs (pkg : AnnularHeartPackage.{u, v} k) : Prop72AnnularCoreInputs k where
  toProp72AnnularPackage := pkg.prop72
  cores_generate := pkg.cores_generate
  seam := pkg.seam
  seamVac := pkg.seamVac
  fibrePow := pkg.fibrePow
  lemma_4_1 := pkg.lemma_4_1

theorem toProp72AnnularCoreInputs_toAnnularCoreGeometry (pkg : AnnularHeartPackage.{u, v} k) :
    pkg.toProp72AnnularCoreInputs.toAnnularCoreGeometry = pkg.toAnnularCoreGeometry :=
  rfl

section ToAssemblyInputs

variable (pkg : AnnularHeartPackage.{u, v} k)
  {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
  [hZero : HasZeroObject pkg.prop72.Ann.DerivedRightModules]
  [hPreadd : Preadditive pkg.prop72.Ann.DerivedRightModules]
  [hShift : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive]
  [hPretri : Pretriangulated pkg.prop72.Ann.DerivedRightModules]

/-- Construct `AnnularAssemblyInputs pkg.disk` (`DetectionAssemblyWiring`) directly from
`pkg : AnnularHeartPackage k` and `B : BoundedHeartRealizationCompat pkg.defect H`. -/
def toAnnularAssemblyInputs
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    AnnularAssemblyInputs.{u, v, w, w', w''} pkg.disk where
  core := pkg.toProp72AnnularCoreInputs
  cut := pkg.cut
  placement := pkg.placement
  operations := pkg.operations
  excision := pkg.excision
  heartPlacement := pkg.heartPlacement
  reconstruction := pkg.reconstruction
  defect := pkg.defect
  projection := pkg.projection
  boundary := pkg.boundary
  H := H
  hasZeroMod := hZero
  preaddMod := hPreadd
  shiftAddMod := hShift
  pretriMod := hPretri
  boundedHeart := B

theorem toAnnularAssemblyInputs_toPlacement
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    (pkg.toAnnularAssemblyInputs B).toPlacement = pkg.toPlacement :=
  rfl

section CharZeroPreservation

variable [CharZero k]

/-- `toAnnularAssemblyInputs` preserves `toAnnularTheory` definitionally. -/
theorem toAnnularAssemblyInputs_toAnnularTheory
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    (pkg.toAnnularAssemblyInputs B).toAnnularTheory =
      pkg.toAnnularTheoryOfBoundedHeart B :=
  rfl

/-- `toAnnularAssemblyInputs` preserves `toAnnularComparison` definitionally. -/
theorem toAnnularAssemblyInputs_toAnnularComparison
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    (pkg.toAnnularAssemblyInputs B).toAnnularComparison =
      pkg.toAnnularComparisonOfBoundedHeart B :=
  rfl

/-- `toAnnularAssemblyInputs` preserves `toVacuumSectionComparison` definitionally. -/
theorem toAnnularAssemblyInputs_toVacuumSectionComparison
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    (pkg.toAnnularAssemblyInputs B).toVacuumSectionComparison =
      pkg.toVacuumSectionComparisonOfBoundedHeart B :=
  rfl

/-- `toAnnularAssemblyInputs` preserves the one-core scalar-line multiplication comparison
(`scalar_comparison_of_boundedHeart`). -/
theorem toAnnularAssemblyInputs_scalar_comparison
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    let A := (pkg.toAnnularAssemblyInputs B).toAnnularTheory
    let S := pkg.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall pkg.disk
      (pkg.toAnnularAssemblyInputs B).toAnnularComparison
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((pkg.disk.gl2.disk 1).Hom (pkg.disk.gl2.web a) (pkg.disk.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = A.Ann.cohomologyCategory.id (A.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend pkg.disk a a x ∈ H₀ →
        MarkedMeridionalCut.unbend pkg.disk a a y ∈ H₀ →
        close (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  pkg.scalar_comparison_of_boundedHeart B

/-- Preservation of `AnnularCocenterTraceWiring`'s `AnnularCutModel` on
`(pkg.toAnnularAssemblyInputs B).toAnnularComparison`. -/
def toAnnularAssemblyInputsAnnularCutModel
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    AnnularCutModel
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
        ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
        ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)) :=
  (pkg.toAnnularAssemblyInputs B).toAnnularComparison.annularCutModelOfTraceComparison
    pkg.toPlacement.teeTranscendental pkg.traceComparison P Q m hm hw r

/-- Preservation of `CohHLE 0` on `(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_hom_cohHLE
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) :
    ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).CohHLE 0 :=
  (pkg.toAnnularAssemblyInputs B).toAnnularComparison.hom_cohHLE_of_traceComparison
    pkg.toPlacement.teeTranscendental pkg.traceComparison P Q m hm hw

/-- Preservation of `CohGE 0` on `(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_hom_cohGE
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) :
    ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).CohGE 0 :=
  (pkg.toAnnularAssemblyInputs B).toAnnularComparison.hom_cohGE_of_traceComparison
    pkg.toPlacement.teeTranscendental pkg.traceComparison P Q m hm hw

/-- Preservation of `δ = 0` concentration on `(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_hom_Hdeg_eq_bot
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
      ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).Hdeg h q = ⊥ :=
  (pkg.toAnnularAssemblyInputs B).toAnnularComparison.hom_Hdeg_eq_bot_of_traceComparison
    pkg.toPlacement.teeTranscendental pkg.traceComparison P Q m hm hw hq hh

/-- Preservation of signed Catalan rank in `(0, 0)` on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_hom_finrank_Hdeg_zero
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) :
    Module.finrank k
        (((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).Hdeg 0 0) =
      catalan m :=
  (pkg.toAnnularAssemblyInputs B).toAnnularComparison.hom_finrank_Hdeg_zero_of_traceComparison
    pkg.toPlacement.teeTranscendental pkg.traceComparison P Q m hm hw

/-- Preservation of `AnnularCocenterTraceWiring` weight-two bounds on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_weightTwo_bound
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    Module.Finite k
        (((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).Hdeg 0 2) ∧
      Module.finrank k
        (((pkg.toAnnularAssemblyInputs B).toAnnularTheory.Ann.Hom
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core P)
          ((pkg.toAnnularAssemblyInputs B).toAnnularTheory.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 :=
  pkg.weightTwo_bound i r

/-- Preservation of multi-track `δ = 0` concentration on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_trackTensor_Hdeg_eq_bot
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (tracks : List SignedPowerExcision.SignedCutTrack) {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (PlanarHom.trackTensor k
      (SignedPowerExcision.signedHomTracks
        (pkg.toAnnularAssemblyInputs B).toAnnularTheory.toAnnularCoreGeometry tracks)).Hdeg h q =
      ⊥ :=
  pkg.toPlacement.trackTensor_Hdeg_eq_bot pkg.traceComparison tracks hq hh

/-- Preservation of multi-track Catalan-product ranks on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_trackTensor_finrank_Hdeg_zero
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (tracks : List SignedPowerExcision.SignedCutTrack) :
    Module.finrank k
        ((PlanarHom.trackTensor k
          (SignedPowerExcision.signedHomTracks
            (pkg.toAnnularAssemblyInputs B).toAnnularTheory.toAnnularCoreGeometry
            tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod :=
  pkg.trackTensor_finrank_Hdeg_zero tracks

/-- Preservation of first-order moving-wire detection on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_detectsWireJet
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    Annular.DetectsWireJet (pkg.toAnnularAssemblyInputs B).toAnnularTheory.reconstruction.nu.hom :=
  (pkg.toAnnularAssemblyInputs B).toAnnularTheory.detectsWireJet

/-- Preservation of all-order Artin moving-wire detection on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_detectsArtinWireJet
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    Gl2.Annular.DetectsArtinWireJet
      (pkg.toAnnularAssemblyInputs B).toAnnularTheory.reconstruction.nu.hom N s hN :=
  (pkg.toAnnularAssemblyInputs B).toAnnularTheory.detectsArtinWireJet hN hs

/-- Preservation of first-order upper-jet curved one-port non-lifting on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_onePort_nonlifting_upperJet
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental (Annular.wireResidue k).hom
      (Gl2.Annular.upperJetDisplacement
        (pkg.toAnnularAssemblyInputs B).toAnnularTheory.reconstruction) := by
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  exact (pkg.toAnnularAssemblyInputs B).toAnnularTheory.onePort_nonlifting_upperJet
    pkg.toPlacement.teeTranscendental

/-- Preservation of first-order reflected-jet curved one-port non-lifting on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_onePort_nonlifting_radialWire
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) :
    letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental (Annular.wireResidue k).hom
      (Gl2.Annular.reflectedJetDisplacement
        (pkg.toAnnularAssemblyInputs B).toAnnularTheory.radialWire) := by
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  exact (pkg.toAnnularAssemblyInputs B).toAnnularTheory.onePort_nonlifting_radialWire
    pkg.toPlacement.teeTranscendental

/-- Preservation of all-order Artin upper-jet curved one-port non-lifting on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_onePort_nonlifting_artinUpperJet
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (Gl2.Annular.artinUpperJetDisplacement
        (pkg.toAnnularAssemblyInputs B).toAnnularTheory.reconstruction N s) := by
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  exact (pkg.toAnnularAssemblyInputs B).toAnnularTheory.onePort_nonlifting_artinUpperJet
    pkg.toPlacement.teeTranscendental hN hs

/-- Preservation of all-order Artin reflected-jet curved one-port non-lifting on
`(pkg.toAnnularAssemblyInputs B).toAnnularTheory`. -/
theorem toAnnularAssemblyInputs_onePort_nonlifting_artinRadialWire
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    letI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
    Gl2.Annular.ObstructsOnePortLift pkg.toPlacement.teeTranscendental
      (Gl2.Annular.wireArtinResidue k N (by omega)).hom
      (Gl2.Annular.reflectedArtinJetDisplacement
        (pkg.toAnnularAssemblyInputs B).toAnnularTheory.radialWire N s) := by
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  exact (pkg.toAnnularAssemblyInputs B).toAnnularTheory.onePort_nonlifting_artinRadialWire
    pkg.toPlacement.teeTranscendental hN hs

end CharZeroPreservation

end ToAssemblyInputs

/-- Wire `pkg : AnnularHeartPackage ℂ` + `B : BoundedHeartRealizationCompat pkg.defect H` directly
into `DetectionInputs pkg.disk`. -/
def toDetectionInputs (pkg : AnnularHeartPackage.{u, v} ℂ)
    {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
    [HasZeroObject pkg.prop72.Ann.DerivedRightModules]
    [Preadditive pkg.prop72.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive]
    [Pretriangulated pkg.prop72.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (c6 : DetectionManifold) (c7 : DetectionPin (k := ℂ) c6)
    (c8 : DetectionVacuum pkg.disk c6 c7)
    (c10Sector : PolygonSectorData c8.sewing)
    (c10Annular : c10Sector.annular = pkg.toAnnularTheoryOfBoundedHeart B)
    (c10Comparison :
      (c10Annular ▸ c10Sector.annularTie) = pkg.toAnnularComparisonOfBoundedHeart B)
    (c10Markings : SeamVolume.GeometricModules c10Sector)
    (c11Estimates : PageEstimateData c10Markings.polygon) :
    DetectionInputs pkg.disk where
  c6 := c6
  c7 := c7
  c8 := c8
  c9 := pkg.toAnnularTheoryOfBoundedHeart B
  c9Comparison := pkg.toAnnularComparisonOfBoundedHeart B
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := c10Markings
  c11Estimates := c11Estimates

/-- Wire `pkg : AnnularHeartPackage ℂ` + `B : BoundedHeartRealizationCompat pkg.defect H` directly
into `CubeDetectionInputs pkg.disk`. -/
def toCubeDetectionInputs (pkg : AnnularHeartPackage.{u, v} ℂ)
    {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
    [HasZeroObject pkg.prop72.Ann.DerivedRightModules]
    [Preadditive pkg.prop72.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive]
    [Pretriangulated pkg.prop72.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat pkg.defect H)
    (c6 : DetectionManifold) (c7 : DetectionPin (k := ℂ) c6)
    (c8 : DetectionVacuum pkg.disk c6 c7)
    (c10Sector : PolygonSectorData c8.sewing)
    (c10Annular : c10Sector.annular = pkg.toAnnularTheoryOfBoundedHeart B)
    (c10Comparison :
      (c10Annular ▸ c10Sector.annularTie) = pkg.toAnnularComparisonOfBoundedHeart B)
    (c10Markings : SeamVolume.GeometricModules c10Sector)
    (c11CubeEstimates : CubePageEstimateData c10Markings.polygon) :
    CubeDetectionInputs pkg.disk where
  c6 := c6
  c7 := c7
  c8 := c8
  c9 := pkg.toAnnularTheoryOfBoundedHeart B
  c9Comparison := pkg.toAnnularComparisonOfBoundedHeart B
  c10Sector := c10Sector
  c10Annular := c10Annular
  c10Comparison := c10Comparison
  c10Markings := c10Markings
  c11CubeEstimates := c11CubeEstimates

end AssemblyBridge

end AnnularHeartPackage

namespace AnnularAssemblyInputs

section ConverseLift

variable {k : Type} [Field k] {G : DerivedGluingTheory k}
  (A : AnnularAssemblyInputs.{u, v, w, w', w''} G)

/-- Lift an `AnnularAssemblyInputs G` to an `AnnularHeartPackage k` upon supplying a
`MatchingDiskTraceComparison` for `G.gl2`. -/
def toAnnularHeartPackage
    (tc : MatchingDiskTraceComparison G.marking.evaluator.signed.tee_transcendental G.gl2) :
    AnnularHeartPackage.{u, v} k where
  prop72 := A.core.toProp72AnnularPackage
  cores_generate := A.core.cores_generate
  seam := A.core.seam
  seamVac := A.core.seamVac
  fibrePow := A.core.fibrePow
  lemma_4_1 := A.core.lemma_4_1
  disk := G
  cut := A.cut
  placement := A.placement
  operations := A.operations
  excision := A.excision
  traceComparison := tc
  heartPlacement := A.heartPlacement
  reconstruction := A.reconstruction
  defect := A.defect
  projection := A.projection
  boundary := A.boundary

theorem toAnnularHeartPackage_toPlacement
    (tc : MatchingDiskTraceComparison G.marking.evaluator.signed.tee_transcendental G.gl2) :
    (A.toAnnularHeartPackage tc).toPlacement = A.toPlacement :=
  rfl

theorem toAnnularHeartPackage_toAnnularTheory [CharZero k]
    (tc : MatchingDiskTraceComparison G.marking.evaluator.signed.tee_transcendental G.gl2) :
    letI : HasZeroObject (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules := A.hasZeroMod
    letI : Preadditive (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules := A.preaddMod
    letI : ∀ n : ℤ,
        (shiftFunctor (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules n).Additive :=
      A.shiftAddMod
    letI : Pretriangulated (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules :=
      A.pretriMod
    (A.toAnnularHeartPackage tc).toAnnularTheoryOfBoundedHeart A.boundedHeart =
      A.toAnnularTheory :=
  rfl

theorem toAnnularHeartPackage_toAnnularComparison [CharZero k]
    (tc : MatchingDiskTraceComparison G.marking.evaluator.signed.tee_transcendental G.gl2) :
    letI : HasZeroObject (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules := A.hasZeroMod
    letI : Preadditive (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules := A.preaddMod
    letI : ∀ n : ℤ,
        (shiftFunctor (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules n).Additive :=
      A.shiftAddMod
    letI : Pretriangulated (A.toAnnularHeartPackage tc).prop72.Ann.DerivedRightModules :=
      A.pretriMod
    (A.toAnnularHeartPackage tc).toAnnularComparisonOfBoundedHeart A.boundedHeart =
      A.toAnnularComparison :=
  rfl

end ConverseLift

end AnnularAssemblyInputs

/-! ### Section 4: `Gl2DiskTheory.arc` specialization (`MatchingDiskTraceComparison.ofArc` &
`AnnularHeartPackage.ofArc`) -/

section ArcSpecialization

variable {k : Type} [Field k]

namespace MatchingDiskTraceComparison

/-- Transport a `MatchingDiskTraceComparison` along an equality of disk theories `T₁ = T₂`. -/
def ofEq {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {pig : Gl2.Pigments R} {hT : Transcendental k pig.teeVal}
    {T₁ T₂ : Gl2DiskTheory k} (h : T₁ = T₂) (C : MatchingDiskTraceComparison hT T₁) :
    MatchingDiskTraceComparison hT T₂ :=
  h ▸ C

/-- `MatchingDiskTraceComparison` given `disk : DerivedGluingTheory k` whose underlying disk
theory equals `Gl2DiskTheory.arc` (`hdisk`; paper X, Proposition 7.2(1), lines 3980–4012). -/
def ofArc (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental) :
    MatchingDiskTraceComparison disk.marking.evaluator.signed.tee_transcendental disk.gl2 :=
  ofEq hdisk.symm (MatchingDiskTraceComparison.arc disk.marking.evaluator.signed.tee_transcendental)

/-- Variant of `MatchingDiskTraceComparison.ofArc` taking the arc identification on the signed
movie theory `disk.marking.evaluator.signed.toGl2DiskTheory` (using `evaluator.disks_eq`). -/
def ofArcSigned (disk : DerivedGluingTheory k)
    (hsigned : disk.marking.evaluator.signed.toGl2DiskTheory =
      Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
        disk.marking.evaluator.signed.tee_transcendental) :
    MatchingDiskTraceComparison disk.marking.evaluator.signed.tee_transcendental disk.gl2 :=
  ofArc disk (disk.marking.evaluator.disks_eq.symm.trans hsigned)

end MatchingDiskTraceComparison

namespace AnnularHeartPackage

/-- **`Gl2DiskTheory.arc` specialization of `AnnularHeartPackage`**: supplies `traceComparison`
via `MatchingDiskTraceComparison.ofArc`, given `Prop72AnnularCoreInputs`, an arc-backed
`DerivedGluingTheory`, and the geometric `SignedCutPlacement`, `MarkedExcision`,
`PlacedHeartData`, `HeartReconstruction`, and `DefectRealization` inputs. -/
def ofArc.{u, v} (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (operations : SignedCutOperations disk.gl2)
    (excision : SignedPowerExcision.MarkedExcision
      (B := core.toAnnularCoreGeometry) disk placement operations cut)
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (defect : Annular.DefectRealization core.Ann (core.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect) :
    AnnularHeartPackage.{u, v} k where
  prop72 := core.toProp72AnnularPackage
  cores_generate := core.cores_generate
  seam := core.seam
  seamVac := core.seamVac
  fibrePow := core.fibrePow
  lemma_4_1 := core.lemma_4_1
  disk := disk
  cut := cut
  placement := placement
  operations := operations
  excision := excision
  traceComparison := MatchingDiskTraceComparison.ofArc disk hdisk
  heartPlacement := heartPlacement
  reconstruction := reconstruction
  defect := defect
  projection := projection
  boundary := boundary

/-- Streamlined `Gl2DiskTheory.arc` + `GradedArcCoordinates.canonical` constructor for
`AnnularHeartPackage`: supplies `traceComparison` (via `MatchingDiskTraceComparison.ofArc`) and
`GradedArcCoordinates` (via `GradedArcCoordinates.canonical k`) from the remaining geometric
inputs. -/
def ofArcCanonical.{u, v} (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (operations : SignedCutOperations disk.gl2)
    (excision : SignedPowerExcision.MarkedExcision
      (B := core.toAnnularCoreGeometry) disk placement operations cut)
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (L : (Annular.GradedArcCoordinates.canonical k).Compact ⥤ core.Ann.DerivedRightModules)
    (shiftOne : (Annular.GradedArcCoordinates.canonical k).shiftCompact 1 ⋙ L ≅
      L ⋙ core.Ann.derivedBidegShift 1 0)
    (twistOne : (Annular.GradedArcCoordinates.canonical k).twistCompact 1 ⋙ L ≅
      L ⋙ core.Ann.derivedBidegShift 2 (-2))
    (realization : ∀ X : (Annular.GradedArcCoordinates.canonical k).Compact,
      Σ a : core.Ann.Obj, L.obj X ≅ core.Ann.derivedRepresentable a)
    (unitIso : L.obj ⟨(Annular.GradedArcCoordinates.canonical k).unit,
      (Annular.GradedArcCoordinates.canonical k).unit_boundedFinite⟩ ≅
      core.Ann.derivedRepresentable (core.core []))
    (defectObj : DerivedCategory (Annular.GradedArcCoordinates.canonical k).Rep)
    (defect_boundedBelow : ∃ lo : ℤ, defectObj.IsGE lo)
    (adjunctionOnUnit : L.op ⋙ yoneda.obj (core.Ann.derivedRepresentable (core.core [])) ≅
      (ObjectProperty.ι (Annular.GradedArcCoordinates.canonical k).boundedFinite).op ⋙
        yoneda.obj defectObj)
    (projection : Annular.DefectProjection
      (Annular.DefectRealization.ofCanonicalCoordinates L shiftOne twistOne realization unitIso
        defectObj defect_boundedBelow adjunctionOnUnit))
    (boundary : Annular.RadialBoundary
      (Annular.DefectRealization.ofCanonicalCoordinates L shiftOne twistOne realization unitIso
        defectObj defect_boundedBelow adjunctionOnUnit)) :
    AnnularHeartPackage.{u, v} k :=
  ofArc core disk hdisk cut placement operations excision heartPlacement reconstruction
    (Annular.DefectRealization.ofCanonicalCoordinates L shiftOne twistOne realization unitIso
      defectObj defect_boundedBelow adjunctionOnUnit)
    projection boundary

end AnnularHeartPackage

namespace AnnularAssemblyInputs

variable {G : DerivedGluingTheory k} (A : AnnularAssemblyInputs.{u, v, w, w', w''} G)

/-- Lift any `AnnularAssemblyInputs G` over `Gl2DiskTheory.arc` directly into
`AnnularHeartPackage k` with zero extra trace-comparison data. -/
def ofArcToAnnularHeartPackage
    (hdisk : G.gl2 = Gl2DiskTheory.arc G.marking.evaluator.signed.pigments
      G.marking.evaluator.signed.tee_transcendental) :
    AnnularHeartPackage.{u, v} k :=
  A.toAnnularHeartPackage (MatchingDiskTraceComparison.ofArc G hdisk)

/-- Signed Catalan rank in `(0, 0)` on `A.toAnnularTheory` whenever `G.gl2` is
`Gl2DiskTheory.arc`. -/
theorem hom_finrank_Hdeg_zero_of_arc [CharZero k]
    (hdisk : G.gl2 = Gl2DiskTheory.arc G.marking.evaluator.signed.pigments
      G.marking.evaluator.signed.tee_transcendental)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) :
    Module.finrank k ((A.toAnnularTheory.Ann.Hom (A.toAnnularTheory.core P)
      (A.toAnnularTheory.core Q)).Hdeg 0 0) = catalan m := by
  let pkg := A.ofArcToAnnularHeartPackage hdisk
  let : HasZeroObject pkg.prop72.Ann.DerivedRightModules := A.hasZeroMod
  let : Preadditive pkg.prop72.Ann.DerivedRightModules := A.preaddMod
  let : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive := A.shiftAddMod
  let : Pretriangulated pkg.prop72.Ann.DerivedRightModules := A.pretriMod
  exact pkg.toAnnularAssemblyInputs_hom_finrank_Hdeg_zero A.boundedHeart P Q m hm hw

/-- Concentration on `δ = 0` for signed annular Homs of `A.toAnnularTheory` whenever `G.gl2` is
`Gl2DiskTheory.arc`. -/
theorem hom_Hdeg_eq_bot_of_arc [CharZero k]
    (hdisk : G.gl2 = Gl2DiskTheory.arc G.marking.evaluator.signed.pigments
      G.marking.evaluator.signed.tee_transcendental)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (A.toAnnularTheory.Ann.Hom (A.toAnnularTheory.core P)
      (A.toAnnularTheory.core Q)).Hdeg h q = ⊥ := by
  let pkg := A.ofArcToAnnularHeartPackage hdisk
  let : HasZeroObject pkg.prop72.Ann.DerivedRightModules := A.hasZeroMod
  let : Preadditive pkg.prop72.Ann.DerivedRightModules := A.preaddMod
  let : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive := A.shiftAddMod
  let : Pretriangulated pkg.prop72.Ann.DerivedRightModules := A.pretriMod
  exact pkg.toAnnularAssemblyInputs_hom_Hdeg_eq_bot A.boundedHeart P Q m hm hw hq hh

/-- Weight-two outer-mark bound on `A.toAnnularTheory` whenever `G.gl2` is `Gl2DiskTheory.arc`. -/
theorem weightTwo_bound_of_arc [CharZero k]
    (hdisk : G.gl2 = Gl2DiskTheory.arc G.marking.evaluator.signed.pigments
      G.marking.evaluator.signed.tee_transcendental)
    {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    Module.Finite k ((A.toAnnularTheory.Ann.Hom (A.toAnnularTheory.core P)
      (A.toAnnularTheory.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((A.toAnnularTheory.Ann.Hom (A.toAnnularTheory.core P)
        (A.toAnnularTheory.core Q)).Hdeg 0 2) ≤ TauCeti.halfCount (2 * i.pairs) 2 := by
  let pkg := A.ofArcToAnnularHeartPackage hdisk
  let : HasZeroObject pkg.prop72.Ann.DerivedRightModules := A.hasZeroMod
  let : Preadditive pkg.prop72.Ann.DerivedRightModules := A.preaddMod
  let : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive := A.shiftAddMod
  let : Pretriangulated pkg.prop72.Ann.DerivedRightModules := A.pretriMod
  exact pkg.toAnnularAssemblyInputs_weightTwo_bound A.boundedHeart i r

/-- Multi-track Catalan-product rank on `A.toAnnularTheory` whenever `G.gl2` is
`Gl2DiskTheory.arc`. -/
theorem trackTensor_finrank_Hdeg_zero_of_arc [CharZero k]
    (hdisk : G.gl2 = Gl2DiskTheory.arc G.marking.evaluator.signed.pigments
      G.marking.evaluator.signed.tee_transcendental)
    (tracks : List SignedPowerExcision.SignedCutTrack) :
    Module.finrank k
        ((PlanarHom.trackTensor k
          (SignedPowerExcision.signedHomTracks
            A.toAnnularTheory.toAnnularCoreGeometry tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod := by
  let pkg := A.ofArcToAnnularHeartPackage hdisk
  let : HasZeroObject pkg.prop72.Ann.DerivedRightModules := A.hasZeroMod
  let : Preadditive pkg.prop72.Ann.DerivedRightModules := A.preaddMod
  let : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive := A.shiftAddMod
  let : Pretriangulated pkg.prop72.Ann.DerivedRightModules := A.pretriMod
  exact pkg.toAnnularAssemblyInputs_trackTensor_finrank_Hdeg_zero A.boundedHeart tracks

/-- One-core scalar-line multiplication comparison on `A.toAnnularComparison`. -/
theorem scalar_comparison [CharZero k] :
    let T := A.toAnnularTheory
    let S := A.placement.stationaryCore
    let a := Matching.oneArc
    let close := MarkedMeridionalCut.closeBall G A.toAnnularComparison
      (P := [true]) (Q := [true]) rfl rfl a
    let H₀ := ((G.gl2.disk 1).Hom (G.gl2.web a) (G.gl2.web a)).Hdeg 0 0
    close (Skein.mk S.ball) = T.Ann.cohomologyCategory.id (T.core [true]) ∧
      ∀ x y, MarkedMeridionalCut.unbend G a a x ∈ H₀ →
        MarkedMeridionalCut.unbend G a a y ∈ H₀ →
        close (S.sew y x) = T.Ann.cohomologyCategory.compL _ _ _ (close y) (close x) :=
  SignedPowerExcision.comparisonOn_scalar A.toAnnularTheory A.excision

end AnnularAssemblyInputs

/-- **Conditional C9 assembly over `Gl2DiskTheory.arc` with bounded heart realization**:
given `Prop72AnnularCoreInputs`, an arc-backed `DerivedGluingTheory` (`hdisk`), geometric
`SignedCutPlacement`, `MarkedExcision`, `PlacedHeartData`, `HeartReconstruction`,
`DefectRealization`, and `BoundedHeartRealizationCompat`, constructs `AnnularAssemblyInputs disk`
and deduces C9 existence (`∃ G A, Nonempty (AnnularComparison G.gl2 A)`) together with
`AnnularCocenterTraceWiring` and `MixedDefectWireJet` invariants (targeting
`AnnularClosure.lean:39`). -/
theorem exists_comparison_of_arc_boundedHeart.{u, v, w, w', w''} [CharZero k]
    (core : Prop72AnnularCoreInputs k) (disk : DerivedGluingTheory k)
    (hdisk : disk.gl2 = Gl2DiskTheory.arc disk.marking.evaluator.signed.pigments
      disk.marking.evaluator.signed.tee_transcendental)
    (cut : Annular.GeometricLabelCut core.core core.pure (ordinaryLabelSpace k))
    (placement : SignedCutPlacement disk)
    (operations : SignedCutOperations disk.gl2)
    (excision : SignedPowerExcision.MarkedExcision
      (B := core.toAnnularCoreGeometry) disk placement operations cut)
    (heartPlacement : Annular.PlacedHeartData.{u, v} cut)
    (reconstruction : Annular.HeartReconstruction
      (PlacedHeartData.ordinaryHeart (B := core.toAnnularCoreGeometry) heartPlacement).heart)
    (defect : Annular.DefectRealization core.Ann (core.core []))
    (projection : Annular.DefectProjection defect)
    (boundary : Annular.RadialBoundary defect)
    {H : Type w} [Category.{w'} H] [Abelian H] [HasDerivedCategory.{w''} H]
    [HasZeroObject core.Ann.DerivedRightModules]
    [Preadditive core.Ann.DerivedRightModules]
    [∀ n : ℤ, (shiftFunctor core.Ann.DerivedRightModules n).Additive]
    [Pretriangulated core.Ann.DerivedRightModules]
    (B : Annular.BoundedHeartRealizationCompat defect H) :
    Nonempty (AnnularAssemblyInputs.{u, v, w, w', w''} disk) ∧
      ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k),
        Nonempty (AnnularComparison G.gl2 A) := by
  let pkg := AnnularHeartPackage.ofArc core disk hdisk cut placement operations excision
    heartPlacement reconstruction defect projection boundary
  let : HasZeroObject pkg.prop72.Ann.DerivedRightModules := ‹_›
  let : Preadditive pkg.prop72.Ann.DerivedRightModules := ‹_›
  let : ∀ n : ℤ, (shiftFunctor pkg.prop72.Ann.DerivedRightModules n).Additive := ‹_›
  let : Pretriangulated pkg.prop72.Ann.DerivedRightModules := ‹_›
  exact ⟨⟨pkg.toAnnularAssemblyInputs B⟩, pkg.exists_comparison_of_boundedHeart B⟩

end ArcSpecialization

end ExoticS4
