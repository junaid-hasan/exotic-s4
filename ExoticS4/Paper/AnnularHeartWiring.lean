/-
C9 unified bridge: `AnnularHeartPackage` + `BoundedHeartRealizationCompat` + `L⁺PGL₂` Hopf
identification (`KernelTriviality`) → `AnnularAssemblyInputs` (`DetectionAssemblyWiring`) and
`Gl2DiskTheory.arc` specialization (paper X, Sections 4 and 7, lines 1742–1961, 3883–4929;
nodes C9, III.2–III.11, targeting `AnnularClosure.lean:39`).
-/

import ExoticS4.Lib.Annular.BoundedRealizationComparison
import ExoticS4.Lib.ArcGroup.KernelTriviality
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

/-! ### Section 3: `L⁺PGL₂` Hopf Identification (`KernelTriviality`) → `GradedArcCoordinates` &
`HeartReconstruction` -/

namespace Annular

section CanonicalGradedArcCoordinates

variable (k : Type) [Field k]

/-- Naturality of `gradedProdPointsEquiv` under algebra morphisms (matching
`GradedArcSemidirect.gradedProdPointsEquiv_comp`). -/
private theorem gradedProdPointsEquiv_natural {A A' : CommAlgCat.{0} k} (f : A ⟶ A')
    (g : LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k →ₐ[k] A) :
    gradedProdPointsEquiv A' (f.hom.comp g) =
      ((gradingTorus k).map f (gradedProdPointsEquiv A g).1,
       (HopfAlgebra.positiveLoopGroup k
         (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
         (gradedProdPointsEquiv A g).2) := by
  apply Prod.ext
  · change MultiplicativeGroup.pointsMulEquiv (R := k) (A := A')
        (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeLeft)) =
      Units.map (f.hom : A →* A') (MultiplicativeGroup.pointsMulEquiv (R := k) (A := A)
        (toConv (g.comp Algebra.TensorProduct.includeLeft)))
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeLeft =
        f.hom.comp (g.comp Algebra.TensorProduct.includeLeft) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact MultiplicativeGroup.pointsMulEquiv_mapValue f.hom
      (toConv (g.comp Algebra.TensorProduct.includeLeft))
  · have hnat : (arcPointsIso k).hom.app A'
        (AlgHom.mapValue f.hom (toConv (g.comp Algebra.TensorProduct.includeRight))) =
      (HopfAlgebra.positiveLoopGroup k
        (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f
        ((arcPointsIso k).hom.app A (toConv (g.comp Algebra.TensorProduct.includeRight))) :=
      congrArg (fun h => h (toConv (g.comp Algebra.TensorProduct.includeRight)))
        (congrArg GrpCat.Hom.hom ((arcPointsIso k).hom.naturality f))
    change (arcPointsIso k).hom.app A'
      (toConv ((f.hom.comp g).comp Algebra.TensorProduct.includeRight)) = _
    have hcomp : (f.hom.comp g).comp Algebra.TensorProduct.includeRight =
        f.hom.comp (g.comp Algebra.TensorProduct.includeRight) := rfl
    rw [hcomp, ← AlgHom.mapValue_apply]
    exact hnat

/-- Corepresentability of the underlying type-valued functor of `gradedArcPoints k` by the
commutative `k`-algebra `LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k`
(paper X, lines 3868–3888). -/
def gradedArcPointsCorepresentableBy :
    (gradedArcPoints k ⋙ forget GrpCat.{0}).CorepresentableBy
      (CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k)) where
  homEquiv {A} :=
    { toFun := fun f =>
        let p := gradedProdPointsEquiv (k := k) A f.hom
        SemidirectProduct.mk p.2 p.1
      invFun := fun x =>
        CommAlgCat.ofHom ((gradedProdPointsEquiv (k := k) A).symm (x.right, x.left))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        exact (gradedProdPointsEquiv (k := k) A).symm_apply_apply f.hom
      right_inv := fun x => by
        have h := (gradedProdPointsEquiv (k := k) A).apply_symm_apply (x.right, x.left)
        exact SemidirectProduct.ext (congrArg Prod.snd h) (congrArg Prod.fst h) }
  homEquiv_comp {A A'} f g := by
    change SemidirectProduct.mk
        (gradedProdPointsEquiv (k := k) A' (f.hom.comp g.hom)).2
        (gradedProdPointsEquiv (k := k) A' (f.hom.comp g.hom)).1 =
      (gradedArcPoints k).map f
        (SemidirectProduct.mk
          (gradedProdPointsEquiv (k := k) A g.hom).2
          (gradedProdPointsEquiv (k := k) A g.hom).1)
    rw [gradedProdPointsEquiv_natural k f g.hom]
    rfl

/-- `gradedArcPoints k ⋙ forget GrpCat` is corepresentable over every field `k`. -/
theorem gradedArcPoints_isCorepresentable :
    (gradedArcPoints k ⋙ forget GrpCat.{0}).IsCorepresentable :=
  ⟨CommAlgCat.of k (LaurentPolynomial k ⊗[k] ArcGroup.PGL2Arc k),
    ⟨gradedArcPointsCorepresentableBy k⟩⟩

/-- **Canonical `GradedArcCoordinates k`** over any field `k`, constructed from corepresentability
of `gradedArcPoints k` via `TauCeti.CommHopfAlgCat.essImage_pointsFunctor`
(paper X, lines 3868–3888). -/
def GradedArcCoordinates.canonical : GradedArcCoordinates k :=
  have hmem : (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).essImage (gradedArcPoints k) := by
    rw [TauCeti.CommHopfAlgCat.essImage_pointsFunctor]
    exact gradedArcPoints_isCorepresentable k
  { coordinate := hmem.witness.unop
    points := hmem.getIso }

end CanonicalGradedArcCoordinates

section HopfCoordinateTransport

variable {k : Type} [Field k]

/-- Transport a `GradedArcCoordinates k` along any Hopf-algebra isomorphism
`e : B.coordinate ≅ Q`. -/
def GradedArcCoordinates.transport (B : GradedArcCoordinates k) {Q : _root_.CommHopfAlgCat.{0} k}
    (e : B.coordinate ≅ Q) : GradedArcCoordinates k where
  coordinate := Q
  points := (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).mapIso e.op ≪≫ B.points

theorem GradedArcCoordinates.transport_coordinate (B : GradedArcCoordinates k)
    {Q : _root_.CommHopfAlgCat.{0} k} (e : B.coordinate ≅ Q) :
    (B.transport e).coordinate = Q :=
  rfl

/-- Any Hopf-algebra isomorphism `e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P` (such as from
`ArcGroup.pgl2ArcIsoOfConstDetTrunc` in `Lib/ArcGroup/KernelTriviality.lean`) identifies the
functor of points of `P` with `L⁺PGL₂`. -/
def pgl2PointsIsoOfHopfIso {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    HopfAlgebra.pointsFunctor (R := k) (H := P) ≅
      HopfAlgebra.positiveLoopGroup k
        (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) :=
  (TauCeti.CommHopfAlgCat.pointsFunctor (R := k)).mapIso e.op ≪≫ arcPointsIso k

/-- Transport the loop-rotation grading action on `L⁺PGL₂` to `Spec P` along a Hopf isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def gradingActionOfHopfIso {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) (A : CommAlgCat.{0} k) :
    (gradingTorus k).obj A →*
      MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) where
  toFun a :=
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    isoA.trans ((gradingAction k A a).trans isoA.symm)
  map_one' := by
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    apply MulEquiv.ext
    intro x
    simp only [MulAut.one_apply, MulEquiv.trans_apply, map_one, MulEquiv.symm_apply_apply]
  map_mul' a b := by
    let isoA := ((pgl2PointsIsoOfHopfIso e).app A).groupIsoToMulEquiv
    apply MulEquiv.ext
    intro x
    simp only [MulAut.mul_apply, MulEquiv.trans_apply, map_mul, MulEquiv.apply_symm_apply]

/-- Naturality of `gradingActionOfHopfIso e` under algebra morphisms. -/
theorem gradingActionOfHopfIso_natural {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P)
    {A B : CommAlgCat.{0} k} (f : A ⟶ B) (a : (gradingTorus k).obj A)
    (x : (HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) :
    (HopfAlgebra.pointsFunctor (R := k) (H := P)).map f (gradingActionOfHopfIso e A a x) =
      gradingActionOfHopfIso e B ((gradingTorus k).map f a)
        ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f x) := by
  let ψ := pgl2PointsIsoOfHopfIso e
  apply (ψ.app B).groupIsoToMulEquiv.injective
  have hnat_hom (y : (HopfAlgebra.pointsFunctor (R := k) (H := P)).obj A) :
      ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f y) =
        (HopfAlgebra.positiveLoopGroup k
          (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f (ψ.hom.app A y) :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.hom.naturality f)) y
  have hinv (y : (HopfAlgebra.positiveLoopGroup k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj B) :
      ψ.hom.app B (ψ.inv.app B y) = y :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app B)) y
  have hinvA (y : (HopfAlgebra.positiveLoopGroup k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
      ψ.hom.app A (ψ.inv.app A y) = y :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) y
  change ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f
      (ψ.inv.app A (gradingAction k A a (ψ.hom.app A x)))) =
    ψ.hom.app B (ψ.inv.app B (gradingAction k B ((gradingTorus k).map f a)
      (ψ.hom.app B ((HopfAlgebra.pointsFunctor (R := k) (H := P)).map f x))))
  rw [hnat_hom, hinvA, hinv, hnat_hom]
  exact gradingAction_natural k f a (ψ.hom.app A x)

/-- Construct `GradedArcCoordinates k` directly on a coordinate Hopf algebra `Q` whose points
represent the semidirect product `Spec P ⋊ 𝔾ₘ` for a Hopf algebra `P` identified with
`PGL2Arc k` via `e` (paper X, lines 3868–3888, 4796–4826). -/
def GradedArcCoordinates.ofSemidirectHopfIso {P Q : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P)
    (pointsQ : HopfAlgebra.pointsFunctor (R := k) (H := Q) ≅
      TauCeti.GrpCat.semidirectProductFunctor
        (HopfAlgebra.pointsFunctor (R := k) (H := P))
        (gradingTorus k)
        (gradingActionOfHopfIso e)
        (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x)) :
    GradedArcCoordinates k where
  coordinate := Q
  points :=
    let ψ := pgl2PointsIsoOfHopfIso e
    let toGraded :
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) ⟶
        gradedArcPoints k :=
      TauCeti.GrpCat.semidirectProductMap ψ.hom (𝟙 (gradingTorus k)) fun A a x => by
        change ψ.hom.app A (ψ.inv.app A (gradingAction k A a (ψ.hom.app A x))) =
          gradingAction k A a (ψ.hom.app A x)
        exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) _
    let fromGraded :
        gradedArcPoints k ⟶
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) :=
      TauCeti.GrpCat.semidirectProductMap ψ.inv (𝟙 (gradingTorus k)) fun A a x => by
        change ψ.inv.app A (gradingAction k A a x) =
          ψ.inv.app A (gradingAction k A a (ψ.hom.app A (ψ.inv.app A x)))
        have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) x
        exact congrArg (fun y => ψ.inv.app A (gradingAction k A a y)) h.symm
    let semiIso :
        TauCeti.GrpCat.semidirectProductFunctor
          (HopfAlgebra.pointsFunctor (R := k) (H := P))
          (gradingTorus k)
          (gradingActionOfHopfIso e)
          (fun {_ _} f a x => gradingActionOfHopfIso_natural e f a x) ≅
        gradedArcPoints k :=
      { hom := toGraded
        inv := fromGraded
        hom_inv_id := by
          ext A x
          apply SemidirectProduct.ext
          · exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.hom_inv_id_app A)) x.left
          · rfl
        inv_hom_id := by
          ext A x
          apply SemidirectProduct.ext
          · exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ψ.inv_hom_id_app A)) x.left
          · rfl }
    pointsQ ≪≫ semiIso

/-- Equivalence of rational comodule categories induced by any isomorphism `e : H₁ ≅ H₂` in
`CommHopfAlgCat.{0} k`. -/
def comoduleEquivOfHopfIso {H₁ H₂ : _root_.CommHopfAlgCat.{0} k} (e : H₁ ≅ H₂) :
    ComoduleCat.{0, 0, 0} k H₁ ≌ ComoduleCat.{0, 0, 0} k H₂ where
  functor := ComoduleCat.corestrict e.hom.hom.toCoalgHom
  inverse := ComoduleCat.corestrict e.inv.hom.toCoalgHom
  unitIso := NatIso.ofComponents
    (fun M =>
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              change TensorProduct.map LinearMap.id LinearMap.id (Comodule.coact m) =
                TensorProduct.map LinearMap.id e.inv.hom.toLinearMap
                  (TensorProduct.map LinearMap.id e.hom.hom.toLinearMap (Comodule.coact m))
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.inv.hom.toLinearMap.comp e.hom.hom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
              rw [hcomp] }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [LinearMap.comp_apply, TensorProduct.map_id,
                Comodule.corestrict_coact_apply]
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.inv.hom.toCoalgHom.toLinearMap.comp
                  e.hom.hom.toCoalgHom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
              rw [hcomp, TensorProduct.map_id]
              rfl }
        hom_inv_id := Comodule.Hom.ext fun _ => rfl
        inv_hom_id := Comodule.Hom.ext fun _ => rfl })
    (fun _ => Comodule.Hom.ext fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun N =>
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext n
              simp only [LinearMap.comp_apply, TensorProduct.map_id,
                Comodule.corestrict_coact_apply]
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.hom.hom.toCoalgHom.toLinearMap.comp
                  e.inv.hom.toCoalgHom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₂ ⟶ H₂ => g.hom x) e.inv_hom_id
              rw [hcomp, TensorProduct.map_id]
              rfl }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext n
              change TensorProduct.map LinearMap.id LinearMap.id (Comodule.coact n) =
                TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
                  (TensorProduct.map LinearMap.id e.inv.hom.toLinearMap (Comodule.coact n))
              rw [TensorProduct.map_map, LinearMap.comp_id]
              have hcomp : e.hom.hom.toLinearMap.comp e.inv.hom.toLinearMap = LinearMap.id := by
                ext x
                exact congrArg (fun g : H₂ ⟶ H₂ => g.hom x) e.inv_hom_id
              rw [hcomp] }
        hom_inv_id := Comodule.Hom.ext fun _ => rfl
        inv_hom_id := Comodule.Hom.ext fun _ => rfl })
    (fun _ => Comodule.Hom.ext fun _ => rfl)

/-- Corestriction along a Hopf-algebra isomorphism `e : H₁ ≅ H₂` preserves and reflects
comodule-fixed vectors. -/
theorem mem_fixedSubcomodule_corestrict_iff_of_hopfIso {H₁ H₂ : _root_.CommHopfAlgCat.{0} k}
    (e : H₁ ≅ H₂) (M : ComoduleCat.{0, 0, 0} k H₁) (v : M) :
    v ∈ (Comodule.fixedSubcomodule k H₂
        ((ComoduleCat.corestrict e.hom.hom.toCoalgHom).obj M)).toSubmodule ↔
      v ∈ (Comodule.fixedSubcomodule k H₁ M).toSubmodule := by
  change Comodule.coact (R := k) (C := H₂)
      (M := (ComoduleCat.corestrict e.hom.hom.toCoalgHom).obj M) v = v ⊗ₜ[k] (1 : H₂) ↔
    Comodule.coact (R := k) (C := H₁) (M := M) v = v ⊗ₜ[k] (1 : H₁)
  constructor
  · intro hv
    have happ := congrArg (TensorProduct.map LinearMap.id e.inv.hom.toLinearMap) hv
    change TensorProduct.map LinearMap.id e.inv.hom.toLinearMap
        (TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
          (Comodule.coact (R := k) (C := H₁) (M := M) v)) =
      TensorProduct.map LinearMap.id e.inv.hom.toLinearMap (v ⊗ₜ[k] (1 : H₂)) at happ
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id] at happ
    have hcomp : e.inv.hom.toLinearMap.comp e.hom.hom.toLinearMap = LinearMap.id := by
      ext x
      exact congrArg (fun g : H₁ ⟶ H₁ => g.hom x) e.hom_inv_id
    rw [hcomp, TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_tmul,
      LinearMap.id_apply] at happ
    exact happ.trans (by
      change v ⊗ₜ[k] e.inv.hom 1 = v ⊗ₜ[k] (1 : H₁)
      rw [map_one])
  · intro hv
    change TensorProduct.map LinearMap.id e.hom.hom.toLinearMap
        (Comodule.coact (R := k) (C := H₁) (M := M) v) = v ⊗ₜ[k] (1 : H₂)
    rw [hv, TensorProduct.map_tmul, LinearMap.id_apply]
    change v ⊗ₜ[k] e.hom.hom 1 = v ⊗ₜ[k] (1 : H₂)
    rw [map_one]

/-- Coordinate restriction `B.coordinate ⟶ P` obtained by transporting `B.restrict` across a
Hopf-algebra isomorphism `e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def GradedArcCoordinates.restrictToHopf (B : GradedArcCoordinates k)
    {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    B.coordinate ⟶ P :=
  B.restrict ≫ e.hom

/-- Forget-grading functor landing in rational `P`-comodules along a Hopf-algebra isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P`. -/
def GradedArcCoordinates.forgetGradingToHopf (B : GradedArcCoordinates k)
    {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    B.Rep ⥤ ComoduleCat.{0, 0, 0} k P :=
  B.forgetGrading ⋙ ComoduleCat.corestrict e.hom.hom.toCoalgHom

/-- `DefectRealization.InvariantsVanish` (vanishing of `L⁺PGL₂`-fixed vectors in `H²(D)`) is
equivalent to vanishing of `P`-fixed vectors in `H²(D)` across any Hopf-algebra isomorphism
`e : CommHopfAlgCat.of k (PGL2Arc k) ≅ P` (paper X, lines 3896, 4796–4826, 4923–4926). -/
theorem DefectRealization.invariantsVanish_iff_of_hopfIso {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) {P : _root_.CommHopfAlgCat.{0} k}
    (e : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P) :
    D.InvariantsVanish ↔
      let H₂ := (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect
      let M := (D.coordinates.forgetGradingToHopf e).obj H₂
      ∀ v : M, v ∈ (Comodule.fixedSubcomodule k P M).toSubmodule → v = 0 := by
  dsimp only [DefectRealization.InvariantsVanish, GradedArcCoordinates.forgetGradingToHopf,
    Functor.comp_obj]
  refine forall_congr' fun v => ?_
  rw [mem_fixedSubcomodule_corestrict_iff_of_hopfIso e]

/-- Construct a `DefectRealization C one` using `GradedArcCoordinates.canonical k` (eliminating
`GradedArcCoordinates` as a manual input). -/
def DefectRealization.ofCanonicalCoordinates {C : DGCat k} {one : C.Obj}
    (L : (GradedArcCoordinates.canonical k).Compact ⥤ C.DerivedRightModules)
    (realization : ∀ X : (GradedArcCoordinates.canonical k).Compact,
      Σ a : C.Obj, L.obj X ≅ C.derivedRepresentable a)
    (unit_compact : (GradedArcCoordinates.canonical k).boundedFinite
      (GradedArcCoordinates.canonical k).unit)
    (unitIso : L.obj ⟨(GradedArcCoordinates.canonical k).unit, unit_compact⟩ ≅
      C.derivedRepresentable one)
    (defect : DerivedCategory (GradedArcCoordinates.canonical k).Rep)
    (defect_boundedBelow : ∃ lo : ℤ, defect.IsGE lo)
    (adjunctionOnUnit : L.op ⋙ yoneda.obj (C.derivedRepresentable one) ≅
      (ObjectProperty.ι (GradedArcCoordinates.canonical k).boundedFinite).op ⋙
        yoneda.obj defect) :
    DefectRealization C one where
  coordinates := GradedArcCoordinates.canonical k
  L := L
  realization := realization
  unit_compact := unit_compact
  unitIso := unitIso
  defect := defect
  defect_boundedBelow := defect_boundedBelow
  adjunctionOnUnit := adjunctionOnUnit

end HopfCoordinateTransport

section HeartReconstructionTransport

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : AugmentedHeart C one positive}

/-- Reparametrize a `HeartReconstruction H` along any natural isomorphism `e : Pi' ≅ W.Pi` of
group functors. -/
def HeartReconstruction.reparam (W : HeartReconstruction H)
    {Pi' : CommAlgCat k ⥤ GrpCat} (e : Pi' ≅ W.Pi) : HeartReconstruction H where
  Pi := Pi'
  act A := (W.act A).comp (e.hom.app A).hom
  act_injective A :=
    (W.act_injective A).comp (e.app A).groupIsoToMulEquiv.injective
  act_range A g := by
    rw [← W.act_range A g]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.hom.app A x, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.inv.app A y, ?_⟩
      change W.act A (e.hom.app A (e.inv.app A y)) = W.act A y
      have h := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv_hom_id_app A)) y
      exact congrArg (W.act A) h
  act_baseChange {A B} f g a v := by
    have hnat := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom.naturality f)) g
    change TensorProduct.map (CommAlgCat.Hom.hom f).toLinearMap LinearMap.id
        (H.actOn A (W.act A (e.hom.app A g)) a v) =
      H.actOn B (W.act B (e.hom.app B (Pi'.map f g))) a
        (TensorProduct.map f.hom.toLinearMap LinearMap.id v)
    rw [W.act_baseChange f (e.hom.app A g) a v]
    exact congrArg (fun y => H.actOn B (W.act B y) a
      (TensorProduct.map f.hom.toLinearMap LinearMap.id v)) hnat.symm
  wire := W.wire
  residueIso := W.residueIso
  reduction := W.reduction
  wireBasis := W.wireBasis
  reduction_read := W.reduction_read
  nu := e ≪≫ W.nu
  nu_eval A g s i j m n := W.nu_eval A (e.hom.app A g) s i j m n

/-- Construct a `HeartReconstruction H` from a natural transformation `nuHom : Pi ⟶ ArcGroup.Jg k`
whose components are pointwise bijective (upgrading `nuHom` automatically to `Pi ≅ Jg k`). -/
def HeartReconstruction.ofPointwiseBijective
    (Pi : CommAlgCat k ⥤ GrpCat)
    (act : ∀ A, Pi.obj A →* Aut (H.fiberAt A))
    (act_injective : ∀ A, Function.Injective (act A))
    (act_range : ∀ A (g : Aut (H.fiberAt A)), g ∈ (act A).range ↔
      ∀ n, g.asIso.hom.hom.app (H.unitShift n) = 𝟙 _)
    (act_baseChange : ∀ {A B} (f : A ⟶ B) (g : Pi.obj A) (a : H.Obj)
      (v : A ⊗[k] H.fiber.obj a),
      TensorProduct.map (CommAlgCat.Hom.hom f).toLinearMap LinearMap.id (H.actOn A (act A g) a v) =
        H.actOn B (act B (Pi.map f g)) a (TensorProduct.map f.hom.toLinearMap LinearMap.id v))
    (wire : ℕ → H.Obj)
    (residueIso : wire 0 ≅ H.core)
    (reduction : ∀ s, wire (s + 1) ⟶ wire s)
    (wireBasis : ∀ s, Module.Basis (Fin 2 × Fin (s + 1)) k (H.fiber.obj (wire s)))
    (reduction_read : ∀ (s : ℕ) (j : Fin 2) (n : Fin (s + 2)),
      H.fiber.map (reduction s) (wireBasis (s + 1) (j, n)) =
        if h : n.val < s + 1 then wireBasis s (j, ⟨n.val, h⟩) else 0)
    (nuHom : Pi ⟶ ArcGroup.Jg k)
    (nu_bijective : ∀ A, Function.Bijective (nuHom.app A))
    (nu_eval : ∀ (A : CommAlgCat k) (g : Pi.obj A) (s : ℕ)
      (i j : Fin 2) (m n : Fin (s + 1)),
      (wireBasis s |>.baseChange A).repr
          (H.actOn A (act A g) (wire s) ((wireBasis s |>.baseChange A) (j, n))) (i, m) =
        if n.val ≤ m.val then PowerSeries.coeff (m.val - n.val) ((nuHom.app A g).val.val i j)
        else 0) :
    HeartReconstruction H where
  Pi := Pi
  act := act
  act_injective := act_injective
  act_range := act_range
  act_baseChange := act_baseChange
  wire := wire
  residueIso := residueIso
  reduction := reduction
  wireBasis := wireBasis
  reduction_read := reduction_read
  nu :=
    haveI : ∀ A, IsIso (nuHom.app A) := fun A =>
      (ConcreteCategory.isIso_iff_bijective (nuHom.app A)).mpr (nu_bijective A)
    haveI : IsIso nuHom := NatIso.isIso_of_isIso_app nuHom
    asIso nuHom
  nu_eval := nu_eval

/-- Any `W : HeartReconstruction H` automatically discharges constant-determinant finite-jet
truncation surjectivity (`htrunc` of `ArcGroup.pgl2ArcIsoOfConstDetTrunc`) via `W.nu.inv`. -/
theorem HeartReconstruction.constDet_trunc_surjective (W : HeartReconstruction H)
    (N : ℕ) (g : ArcGroup.constDetSubgroup k) :
    ∃ z : W.Pi.obj (CommAlgCat.of k k), ∀ i j,
      PowerSeries.trunc N ((W.nu.hom.app (CommAlgCat.of k k) z).val.val i j) =
        PowerSeries.trunc N (g.val.val i j) := by
  refine ⟨W.nu.inv.app (CommAlgCat.of k k) g, fun i j => ?_⟩
  have h : W.nu.hom.app (CommAlgCat.of k k) (W.nu.inv.app (CommAlgCat.of k k) g) = g :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv_hom_id_app (CommAlgCat.of k k))) g
  rw [h]

/-- **Faithful flatness of the projective quotient morphism from `HeartReconstruction`**:
wiring `W.constDet_trunc_surjective` into `ArcGroup.faithfullyFlat_of_constDet_trunc`
(`Lib/ArcGroup/ProjectiveQuotientJets.lean`, paper X, lines 4796–4808). -/
theorem HeartReconstruction.faithfullyFlat_of_projectiveQuotient [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z))) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  ArcGroup.faithfullyFlat_of_constDet_trunc two_ne_zero f toP
    (fun z => W.nu.hom.app (CommAlgCat.of k k) z) hquot W.constDet_trunc_surjective

/-- **Hopf-algebra isomorphism `PGL2Arc k ≅ P` directly from `HeartReconstruction`** via
`ArcGroup.pgl2ArcIsoOfConstDetTrunc` (`Lib/ArcGroup/KernelTriviality.lean`, node III.9;
paper X, lines 4796–4826). Constant-determinant jet surjectivity is discharged automatically from
`W.nu : W.Pi ≅ Jg k`. -/
def HeartReconstruction.pgl2ArcIso [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ≅ P :=
  ArcGroup.pgl2ArcIsoOfConstDetTrunc f toP (fun z => W.nu.hom.app (CommAlgCat.of k k) z)
    hquot W.constDet_trunc_surjective hP1 htorus hunip

theorem HeartReconstruction.pgl2ArcIso_hom [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    (W.pgl2ArcIso f toP hquot hP1 htorus hunip).hom = f :=
  ArcGroup.pgl2ArcIsoOfConstDetTrunc_hom f toP (fun z => W.nu.hom.app (CommAlgCat.of k k) z)
    hquot W.constDet_trunc_surjective hP1 htorus hunip

/-- Induced comodule equivalence `ComoduleCat k (PGL2Arc k) ≌ ComoduleCat k P` from
`HeartReconstruction` + `KernelTriviality.pgl2ArcIsoOfConstDetTrunc`. -/
def HeartReconstruction.comoduleEquiv [IsAlgClosed k] [CharZero k]
    (W : HeartReconstruction H) {P : _root_.CommHopfAlgCat.{0} k}
    (f : _root_.CommHopfAlgCat.of k (ArcGroup.PGL2Arc k) ⟶ P)
    (toP : W.Pi.obj (CommAlgCat.of k k) → WithConv (P →ₐ[k] k))
    (hquot : ∀ z, ArcGroup.loopOfSourcePoint f (toP z) =
      ArcGroup.projectiveMatrixPoint k _
        (ArcGroup.projectivizeConstDet (W.nu.hom.app (CommAlgCat.of k k) z)))
    (hP1 : Limits.IsZero (ArcGroup.rationalCohomology k P 1))
    (htorus :
      letI hf := W.faithfullyFlat_of_projectiveQuotient f toP hquot
      letI := ArcGroup.adjointKernelPrimitiveComodule
        (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hf)
      ∀ (u : kˣ) (x : k ⊗[k]
          ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))),
        ArcGroup.rationalLoopAction k _
          (ArcGroup.Unipotent.PrimitiveFunctions k
            (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) k
          (ArcGroup.projectiveMatrixPoint k _ (ArcGroup.constantArcDiagonal u)) x = x)
    (hunip : TauCeti.unipotentCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient P (TauCeti.CommHopfAlgCat.kernelHopfIdeal f))) :
    ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k) ≌ ComoduleCat.{0, 0, 0} k P :=
  comoduleEquivOfHopfIso (W.pgl2ArcIso f toP hquot hP1 htorus hunip)

end HeartReconstructionTransport

end Annular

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
    (realization : ∀ X : (Annular.GradedArcCoordinates.canonical k).Compact,
      Σ a : core.Ann.Obj, L.obj X ≅ core.Ann.derivedRepresentable a)
    (unit_compact : (Annular.GradedArcCoordinates.canonical k).boundedFinite
      (Annular.GradedArcCoordinates.canonical k).unit)
    (unitIso : L.obj ⟨(Annular.GradedArcCoordinates.canonical k).unit, unit_compact⟩ ≅
      core.Ann.derivedRepresentable (core.core []))
    (defectObj : DerivedCategory (Annular.GradedArcCoordinates.canonical k).Rep)
    (defect_boundedBelow : ∃ lo : ℤ, defectObj.IsGE lo)
    (adjunctionOnUnit : L.op ⋙ yoneda.obj (core.Ann.derivedRepresentable (core.core [])) ≅
      (ObjectProperty.ι (Annular.GradedArcCoordinates.canonical k).boundedFinite).op ⋙
        yoneda.obj defectObj)
    (projection : Annular.DefectProjection
      (Annular.DefectRealization.ofCanonicalCoordinates L realization unit_compact unitIso
        defectObj defect_boundedBelow adjunctionOnUnit))
    (boundary : Annular.RadialBoundary
      (Annular.DefectRealization.ofCanonicalCoordinates L realization unit_compact unitIso
        defectObj defect_boundedBelow adjunctionOnUnit)) :
    AnnularHeartPackage.{u, v} k :=
  ofArc core disk hdisk cut placement operations excision heartPlacement reconstruction
    (Annular.DefectRealization.ofCanonicalCoordinates L realization unit_compact unitIso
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
