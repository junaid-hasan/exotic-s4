# Audit of Merged Outside Contributions (8–12 December 2026)

Audit of the 390 pull requests merged to `main` between 2026-12-08 and 2026-12-11 from
outside contributors (`ahmadhashi`, `karimrvm`, `sqrt-of-2`, `saforem2`), checked against
`AGENTS.md`, `blueprint/paper-issues.md`, `blueprint/astra-skeleton-review.md`, and
`blueprint/astra-skeleton-review-2.md` at commit `05d8c469e` (PR #1811).

## 1. Executive Summary and Contributor Breakdown

Across the 390 merged outside PRs, 447 new files (446 Lean modules plus
`blueprint/difftop-discharge-log.md`) were added and 34 pre-existing files were modified.

| Contributor | Merged PRs | Added files | >1000 lines | Overclaim-flagged files | Jargon filenames | Jargon declarations | Input structures w/ unused fields |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ahmadhashi` (Hashim Ahmad) | 210 | 231 | 180 | 108 | 18 | 226 | 47 |
| `sqrt-of-2` (√2) | 63 | 141 | 14 | 0 | 0 | 1 (`LeafEntry`) | 2 (internal chart fields) |
| `karimrvm` | 69 | 43 | 0 | 0 | 0 | 0 | 0 |
| `saforem2` (Sam Foreman) | 48 | 32 (31 `.lean`) | 0 | 0 | 0 | 0 | 0 |
| **Total** | **390** | **447** | **194** | **108** | **18** | **227** | **49** |

### Core `AGENTS.md` Integrity Checks

- **`axiom`, `native_decide`, and `sorry` in added code**: **0** occurrences across all 446
  added Lean files (all five code matches for `admit` were a parameter literally named
  `admit` in `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean`).
- **`ExoticS4/Main.lean` and `.github/`**: **0** commits since 2026-12-07; completely untouched.
- **Differential topology admissions (`ExoticS4/External/DiffTop*.lean`)**: all 11 remaining
  `sorry` proofs in `DiffTop.lean` (6), `DiffTopBlowup.lean` (1), `DiffTopCurveCollar.lean`
  (1), `DiffTopCurveRounding.lean` (1), `DiffTopSurfaceCapping.lean` (1), and
  `DiffTopTangent.lean` (1) were discharged by `sqrt-of-2`, `ahmadhashi`, and `saforem2`.
  Theorem signatures were verified against the pre-Dec-8 commit `3ebd38197`; none were
  weakened, and two (`exists_movingBlowupAtlas` and `continuous_ambientTangentProlongation`)
  were strengthened by dropping redundant topological typeclass hypotheses.
- **Import-graph isolation**: of the 446 added Lean modules, **only 9** are imported by any
  pre-existing file on `main` (`ChebyshevCharacter`, `DeletionBound`, `BallInputSections`,
  `CurveCollar`, `LinearInputSections`, `NeatCollar`, `NeatTube`, `PositiveInputJet`,
  `TangentMap`); 44 more are imported only by other outside-added files; and **393 of 446**
  are imported nowhere except `ExoticS4/CILint.lean`.

### Cleanup PRs Opened from This Audit

- **PR #1910**: rewrote overclaiming and nonstandard-jargon docstrings in the 5 conditional
  headline-detection files (`DetectionAssemblyWiring`, `FullDetectionBridge`,
  `GeometricCapRealizationBridge`, `SeamModulesEndgameBridge`, `MarkedCollarSupportBridge`).
- **PR #1913**: removed unconsumed field `SeamDetectionIntegralPackage.estimates` and unused
  hypothesis `_hx` on `oneArcTraceRaw_comm`, and cleaned docstrings across 6 C8–C10 `Paper/`
  modules (`SeamVolumeDetectionReadingAssembly`, `MatchingGeneratorsExcisionBridge`,
  `TannakianHeartRealizationBridge`, `SweepPageLocalizationBridge`, `VacuumSewingWiring`,
  `MeridionalExcisionAssembly`).
- **PR #1916**: removed 18 unused parameters/hypotheses (`_hu` in `SectorIdempotents`, `_B`
  in `CurrentCohomologyJetDensityAssembly`, 5× `_P` in `ArcKernelDeRhamComparisonAssembly`,
  11× `_P` in `RotationJetWeightComparisonAssembly`) and cleaned docstrings in those 4 files.
- **PR #1918**: removed unconsumed fields `thom_eq` and `radius_eq` from
  `MeridionalLiftCollarSystem` and cleaned docstrings across 6 `Lib/{Annular,Gluing,Strict}`
  modules (`MeridionalLiftCollarAssembly`, `DerivedHeartTStructureAssembly`,
  `KhovanovLasagnaAssembly`, `LeeBendMarkingBridge`, `MultiInputKhovanovBridge`,
  `VerdierTelescopeBridge`).
- **PR #1921**: removed unconsumed field `PointedHandleFiltrationPackage.stageZeroCableEq`
  and cleaned docstrings across 5 `Paper/` subdirectory assemblies
  (`PointedHandleFiltrationAssembly`, `MatchedExternalCharacterRigidityAssembly`,
  `SkeinWidthAssembly`, `PositiveWidthMiddleAssembly`, `RouteBSeamSlotFillingAssembly`).
- **PRs #1925, #1926, #1928, #1929, #1931, #1934**: cleaned conditional docstrings across all
  41 remaining overclaim-flagged files in `ExoticS4/Lib/` (`Algebra`, `Annular`, `ArcGroup`,
  `Gl2`, `Gluing`, `Homological`, `Movie`, and `Strict`), stating explicit hypotheses and
  removing "end-to-end" / "unconditional" / "flagship" / "master theorem" phrasing.
- **PRs #1937, #1938, #1940, #1941, #1942, #1943, #1944**: cleaned conditional docstrings
  across all 45 remaining overclaim-flagged files in `ExoticS4/Paper/` (`Characters`,
  `Manifold`, `Handles`, `Heart`, `HomotopySphere`, `NeutralSewing`, `PageEstimate`,
  `PlanarHom`, top-level `Paper/`, and standalone `AnnularHeartWiring.lean`).
- **PR #1945**: expanded `ExoticS4/Paper/FullDetectionBridge.lean`'s docstring on
  `smooth_poincare_dimension_four_false_of_fullPackage` to state plainly that it discards
  14 of 16 conjuncts of `exists_full_exotic_s4_of_fullPackage`, uses only
  `DetectionSetup.isEmpty_diffeo` together with `KnotBarEulerCover.homotopyEquiv_sphere`,
  and enumerates every assumed input in `FullDetectionPackage`.

## 2. Overclaiming Docstrings

### 2.1 High-Severity Conditional Headline Claims (All Fixed in PR #1910)

Five files by `ahmadhashi` defined conditional negations of Mathlib's
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4` taking large bundled input
structures (`AssembledDetectionInputs`, `FullDetectionPackage`,
`FramedCapFullDetectionPackage`, `SeamEndgameInputs`, `CollarDetectionInputs`) that assume
all open geometric constructions (derived gluing theory, knot-bar manifold, pin, vacuum
sewing, annular comparison, polygon markings, and page estimates), yet described them as
"Headline exotic `S⁴` theorem", "Failure of the smooth 4D Poincaré conjecture ... with zero
`sorry`s and strictly standard Lean axioms", or "Full end-to-end exotic `S⁴` detection
theorem".

Note also an architectural defect in `FullDetectionBridge.lean`:
`exists_full_exotic_s4_of_fullPackage` bundles 16 conjuncts (re-echoing auxiliary fields of
`FullDetectionPackage` such as `c8WidthReg` and `c9`), and
`smooth_poincare_dimension_four_false_of_fullPackage` immediately discards 14 of those 16
conjuncts (`obtain ⟨_, D, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨e⟩, hne⟩`), reducing
directly to `DetectionSetup.isEmpty_diffeo` from `ExoticS4/Paper/Detection.lean`.

| File | Conditional theorem(s) | Status |
| --- | --- | --- |
| `ExoticS4/Paper/DetectionAssemblyWiring.lean` | `exists_exotic_sphere_of_cubeInputs`, `smooth_poincare_dimension_four_false_of_cubeInputs`, `exists_exotic_s4_detection_of_assembledInputs`, `smooth_poincare_dimension_four_false_of_assembledInputs` | Docstrings fixed in PR #1910 |
| `ExoticS4/Paper/FullDetectionBridge.lean` | `exists_full_exotic_s4_of_fullPackage`, `smooth_poincare_dimension_four_false_of_fullPackage` | Docstrings fixed in PR #1910; detailed input/proof audit in PR #1945 |
| `ExoticS4/Paper/GeometricCapRealizationBridge.lean` | `FramedCapDetectionInputs.smooth_poincare_dimension_four_false`, `smooth_poincare_dimension_four_false_of_framedCapFullPackage`, `smooth_poincare_dimension_four_false_of_framedCapInputs` | Docstrings fixed in PR #1910 |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | `exists_exotic_sphere_of_seamEndgameInputs`, `smooth_poincare_dimension_four_false_of_seamEndgameInputs` | Docstrings fixed in PR #1910 |
| `ExoticS4/Paper/PageEstimate/MarkedCollarSupportBridge.lean` | `smooth_poincare_dimension_four_false_of_collarInputs` | Docstrings fixed in PR #1910 |

### 2.2 Follow-Up Cleanup of the 86 Files with "end-to-end" / "unconditional" / "flagship" Phrasing

Automated scanning flagged **108** outside-added files (all by `ahmadhashi`) with
overclaiming docstring phrases (`end-to-end`, `unconditional`, `zero sorrys`, `headline`,
`flagship`). Twenty-six high-priority files were cleaned in PRs #1910–#1921, and all
**86** remaining files (including 4 borderline files with `unconditional` in filenames/imports)
have now been cleaned in comments-only PRs **#1925–#1944** (**0** remaining):

Cleaned overclaim-flagged files (86 of 86; 0 remaining):

| File | Original hits | Cleanup PR | Original sample line |
| --- | ---: | --- | --- |
| `ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean` | 1 | PR #1925 | L875: ``/-- End-to-end separability, formal unramifiedness, translation invariance, and direct-summand`` |
| `ExoticS4/Lib/Annular/CurvedBeadArcTraceAssembly.lean` | 4 | PR #1925 | L31: ``and 'portCocycle' modulo 'curvedRelations', unconditional vanishing of`` |
| `ExoticS4/Lib/Annular/MatchingTraceComparison.lean` | 15 | PR #1925 | L31: ``2. Unconditional Proposition 7.2(1) support ('CohHLE 0', 'CohGE 0'), concentration on 'δ = 0'`` |
| `ExoticS4/Lib/Annular/RadialAdjunctionDefectAssembly.lean` | 4 | PR #1925 | L52: ``unconditionally an involutive natural group automorphism of 'W.Flag', and derives explicit`` |
| `ExoticS4/Lib/ArcGroup/KernelTriviality.lean` | 2 | PR #1925 | L1911: ``/-- End-to-end isomorphism 'L⁺PGL₂ ≅ Spec P' (in coordinates 'PGL2Arc K ≅ P') from projective`` |
| `ExoticS4/Lib/ArcGroup/Reduction/ComoduleShapiroShearReductionAssembly.lean` | 18 | PR #1925 | L39: ``linearly reductive coalgebras, unconditional vanishing of positive Hochschild and cosimplicial`` |
| `ExoticS4/Lib/ArcGroup/Unipotent/UnipotentJetCohomologyAssembly.lean` | 2 | PR #1925 | L1211: ``/-- End-to-end isomorphism 'PGL2Arc K ≅ P' from projective matrix jet coverage. -/`` |
| `ExoticS4/Lib/Gl2/BrundanStroppel/AllArityBound.lean` | 3 | PR #1926 | L8: ``This file closes node 'III.2f' ('GComplex.BrundanStroppelBound') unconditionally for every arity`` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM10TetrahedronRecutAssembly.lean` | 1 | PR #1926 | L1613: ``'algebraMap k R' is injective, then 'c = 1' unconditionally (even over a subsingleton ring). -/`` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6RecutUnitAssembly.lean` | 4 | PR #1926 | L77: ``interface, unconditional and injective-scalar bundled assemblies, and`` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/ReidemeisterRecutTypeIAssembly.lean` | 2 | PR #1926 | L44: ``homotopy comparison), and the unconditional bare-circle obstruction (two orthogonal nontrivial`` |
| `ExoticS4/Lib/Gl2/Tangle/Reidemeister/ReidemeisterOneTwoContractionAssembly.lean` | 1 | PR #1926 | L1405: ``vanish unconditionally. -/`` |
| `ExoticS4/Lib/Gl2/Tangle/SweepAround/SweepNestedR2BraidWordAssembly.lean` | 1 | PR #1926 | L79: ``fifteen leaf modules into a single end-to-end coherence interface.`` |
| `ExoticS4/Lib/Gl2/Tangle/TangleDiagramKoszulMirrorAssembly.lean` | 5 | PR #1926 | L1790: ``/-- Unconditional entry transposition for 'mirrorMap' (removing the admissibility hypothesis by`` |
| `ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean` | 4 | PR #1928 | L2: ``Arc-theory 'SphericalFunctoriality', concrete equatorial unknot 'FramedLink', and end-to-end`` |
| `ExoticS4/Lib/Gluing/OneInputDiskMovies.lean` | 1 | PR #1928 | L997: ``/-- **Unconditional one-input exterior** (MWW l.1045–1076; F l.203–207, 1294–1302): every`` |
| `ExoticS4/Lib/Gluing/SmallDiskMovieLaws.lean` | 5 | PR #1928 | L10: ``This module wires the unconditional nullary and one-input disk movies of`` |
| `ExoticS4/Lib/Gluing/SweepAlgebra/CollisionWidthCapAssembly.lean` | 1 | PR #1928 | L1558: ``/-- End-to-end paired-unit summary instantiated from 'width_regularization_paired_unit'`` |
| `ExoticS4/Lib/Gluing/SweepAlgebra/CyclicSweepTrace.lean` | 1 | PR #1928 | L1002: ``/-! ## Section 4: End-to-end assembly from a commuting regularized sweep family -/`` |
| `ExoticS4/Lib/Gluing/SweepAlgebra/SweepDescentRealization.lean` | 4 | PR #1928 | L10: ``# End-to-end sweep descent realization, width-regularized cap compression, and completion transfer`` |
| `ExoticS4/Lib/Gluing/SweepAlgebra/WidthRegularization.lean` | 1 | PR #1928 | L1680: ``/-- End-to-end algebraic width-'m' sweep regularization and paired leading-unit theorem`` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 1 | PR #1928 | L1064: ``/-- Specialized end-to-end assembly of 'SweepTheory k F G' from a 'CyclicSweepFamily'`` |
| `ExoticS4/Lib/Homological/DGCat/RelativeBarSkeletaSupportAssembly.lean` | 1 | PR #1929 | L2150: ``/-- **Master Theorem 4 (End-to-End Vanishing of Bar Cohomology & Stabilized Relative Skeleta`` |
| `ExoticS4/Lib/Homological/DoubleComplexEdge.lean` | 2 | PR #1929 | L1075: ``/-- The unconditional top-edge projection 'edgeToE2Zero n : K.HTot n →ₗ[R] K.E2 0 n', sending a`` |
| `ExoticS4/Lib/Homological/GComplexRetractKoszulAssembly.lean` | 1 | PR #1929 | L2599: ``/-- **Master Theorem 4 (End-to-End Field Formality, Relative Bound, Sign Descent & Telescope`` |
| `ExoticS4/Lib/Homological/Hochschild/CyclicInsertionRankAssembly.lean` | 3 | PR #1929 | L45: ``4. **End-to-end cyclic-evaluation survival & rank theorem**: combines a balanced`` |
| `ExoticS4/Lib/Homological/Hochschild/DualNumbers.lean` | 1 | PR #1929 | L17: ``'blueprint/notes-B-sec6-7.md' Headline 2 & §C.3(a)).`` |
| `ExoticS4/Lib/Homological/Hochschild/ReducedUnreducedHochschildAssembly.lean` | 1 | PR #1929 | L1814: ``/-- Canonical end-to-end assembly of 'ReducedUnreducedHochschildMasterPackage' for any`` |
| `ExoticS4/Lib/Homological/PantsLocalHomology.lean` | 9 | PR #1929 | L32: ``* 'properCuffMap_injective': unconditional injectivity of the restricted cuff map for every`` |
| `ExoticS4/Lib/Homological/RayReduction.lean` | 1 | PR #1929 | L884: ``/-- **Paper X Lemma 10.4 (headline ray-reduction lower bound).**`` |
| `ExoticS4/Lib/Movie/ExceptionalQuadrupleModelAssembly.lean` | 5 | PR #1931 | L79: ``the end-to-end germ-to-reference normalization pipeline`` |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 5 | PR #1931 | L60: ``branch charts with projection extensions, and the end-to-end MM8 partial-`` |
| `ExoticS4/Lib/Movie/LeeGraftOrientationAssembly.lean` | 12 | PR #1931 | L43: ``and outer ('B'-side) spectator sheet preservation, unconditional empty-seam ('0'-circle) graft`` |
| `ExoticS4/Lib/Movie/LeeLasagnaSphere.lean` | 1 | PR #1931 | L2210: ``/-- Unconditional ball substitution for 'evaluateClosed' along any index`` |
| `ExoticS4/Lib/Movie/LeeLasagnaTheory.lean` | 6 | PR #1931 | L2: ``The unconditional, concrete, nontrivial lasagna algebra and skein lasagna theory`` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 7 | PR #1931 | L46: ``post-chosen outer collars, unconditional 'RelativeSlabRealization' of pole`` |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 7 | PR #1931 | L57: ``supported framed ambient diffeotopies into an end-to-end normal-form`` |
| `ExoticS4/Lib/Movie/SphericalCobordismAssembly.lean` | 6 | PR #1931 | L18: ``('SphericalEvaluation', 'SphericalLee'), and the unconditional Lee lasagna theory`` |
| `ExoticS4/Lib/Strict/DGHullMoritaTowerAssembly.lean` | 5 | PR #1934 | L4: ``end-to-end Route S Morita descent (Paper F §2.4 & §3 l.299–311, 1328–1340; nodes K.0, K.3,`` |
| `ExoticS4/Lib/Strict/HochschildSlidePrefixRigidityAssembly.lean` | 2 | PR #1934 | L1012: ``'c • b_∅ = 0 → c = 0' unconditionally. -/`` |
| `ExoticS4/Lib/Strict/RelativeFubiniGluingAssembly.lean` | 3 | PR #1934 | L68: ``seven master synthesis theorems delivering end-to-end strict relative gluing, Fubini`` |
| `ExoticS4/Paper/AnnularCocenterTraceWiring.lean` | 25 | PR #1943 | L25: ``2. **Unconditional matching foam and arc disk trace comparisons**:`` |
| `ExoticS4/Paper/AnnularHeartAssembly.lean` | 6 | PR #1943 | L23: ``package ('MatchingDiskTraceComparison') with unconditional instantiation for`` |
| `ExoticS4/Paper/AnnularHeartWiring.lean` | 10 | PR #1944 | L40: ``'TauCeti.CommHopfAlgCat.essImage_pointsFunctor', giving an unconditional`` |
| `ExoticS4/Paper/Characters/ComplexRigidPin.lean` | 10 | PR #1937 | L9: ``# Unconditional rigid two-prime matched pins directly over 'ℂ' and C7 wiring`` |
| `ExoticS4/Paper/Characters/ConcreteMatchedPin.lean` | 2 | PR #1937 | L17: ``symbolic Jacobian rank-three criterion, constituent density, and unconditional existence of a`` |
| `ExoticS4/Paper/Characters/ConcretePinExternalRigidity.lean` | 7 | PR #1937 | L25: ``4. The 'satellitePin_*' theorems and the headline theorem`` |
| `ExoticS4/Paper/Characters/ConcretePinIntegralCycleFace.lean` | 27 | PR #1937 | L2: ``import ExoticS4.Paper.Characters.UnconditionalCycleFace`` |
| `ExoticS4/Paper/Characters/ConcretePinIntegralDescent.lean` | 10 | PR #1937 | L3: ``import ExoticS4.Paper.Characters.UnconditionalPinTests`` |
| `ExoticS4/Paper/Characters/CycleFaceMultiplicativeIndependence.lean` | 6 | PR #1937 | L31: ``'exists_unconditional_cycleFace_trace_prescriptions_of_nonzero_defects_functionField'`` |
| `ExoticS4/Paper/Characters/CycleFacePinAssembly.lean` | 12 | PR #1937 | L9: ``external rigidity and pole exclusion ('ConcretePinExternalRigidity'), and unconditional 'ℂ'-valued`` |
| `ExoticS4/Paper/Characters/DetectionPinAssembly.lean` | 10 | PR #1938 | L4: ``import ExoticS4.Paper.Characters.UnconditionalCycleFace`` |
| `ExoticS4/Paper/Characters/DoubleTwistMatchingRigidityAssembly.lean` | 4 | PR #1938 | L402: ``/-- Every 'DoubleTwistCurveDiscriminantPackage' exists unconditionally whenever '5 ≤ \|n\|'. -/`` |
| `ExoticS4/Paper/Characters/GoodPrimeSequenceAssembly.lean` | 2 | PR #1938 | L475: ``/-- Unconditional assembly of 'GoodPrimeSequencePackage' from`` |
| `ExoticS4/Paper/Characters/SatellitePinMatchingAssembly.lean` | 1 | PR #1938 | L416: ``/-- Unconditional construction of 'PSL2AutomorphismData' for every automorphism`` |
| `ExoticS4/Paper/Characters/TwoPrimeRigidMatchedPin.lean` | 1 | PR #1938 | L22: ``unconditional finite-word pole exclusion over every Noetherian ring 'R'.`` |
| `ExoticS4/Paper/Characters/UnconditionalCycleFace.lean` | 19 | PR #1938 | L6: ``import ExoticS4.Paper.Characters.UnconditionalPinTests`` |
| `ExoticS4/Paper/Characters/UnconditionalPinTests.lean` | 11 | PR #1938 | L9: ``# Unconditional pin-slice test points and projective prescriptions`` |
| `ExoticS4/Paper/FramedCollarOperadAssembly.lean` | 6 | PR #1943 | L369: ``/-- Construct the unified 'FramedShellOperadPackage' unconditionally from any`` |
| `ExoticS4/Paper/Handles/BoundaryStrictnessAssembly.lean` | 2 | PR #1941 | L37: ``bidegree '(2, -2)' two-sided homotopy inverse and therefore transfers unconditionally across`` |
| `ExoticS4/Paper/Handles/CableCuffTransportAssembly.lean` | 2 | PR #1941 | L400: ``/-- Unconditional self-collar and Heegaard-splitting package on the rounded genus-two bar 45 end`` |
| `ExoticS4/Paper/Handles/CuffJetSplittingLocalizationAssembly.lean` | 1 | PR #1941 | L78: ``end-to-end localization and three-cuff vanishing theorems.`` |
| `ExoticS4/Paper/Heart/Lemma11_4Assembly.lean` | 13 | PR #1941 | L2: ``Paper X, Lemma 11.4 (lines 6970–7067): end-to-end assembly of signed Euler character accounting,`` |
| `ExoticS4/Paper/Heart/PageSupportAssembly.lean` | 26 | PR #1941 | L2: ``Paper X, Sections 11.2–11.6 & Theorems 11.1 / 13.1: end-to-end wiring of 'Lemma11_4Assembly',`` |
| `ExoticS4/Paper/Heart/QuantumSorting.lean` | 4 | PR #1941 | L49: ``'DGCat.SimpleFiltration.exists_bottomLayer_of_simple': unconditional bottom-layer packages`` |
| `ExoticS4/Paper/HomotopySphere/AugmentedSingularLocalHomologyAssembly.lean` | 3 | PR #1941 | L67: ``establishing end-to-end subdivision–excision–local-homology coherence, complete Euclidean`` |
| `ExoticS4/Paper/HomotopySphere/HomotopySphereRecognitionAssembly.lean` | 2 | PR #1941 | L1390: ``(mathlibEulerChar4 X)' holds unconditionally via 'Finiteness.finiteHomology_of_manifold'. -/`` |
| `ExoticS4/Paper/HomotopySphere/SingularHomologyExcisionAssembly.lean` | 1 | PR #1941 | L66: ``acyclicity synthesis, disjoint-cover splitting, and an end-to-end Eilenberg–Steenrod axiom`` |
| `ExoticS4/Paper/Manifold/AEndFramedIsotopyAssembly.lean` | 2 | PR #1940 | L80: ``seam-3 slots ('1\|3', '2\|3', '0\|3') and proves three flagship end-to-end master theorems`` |
| `ExoticS4/Paper/Manifold/BarHeegaardPantsAssembly.lean` | 6 | PR #1940 | L33: ``'PolygonSectorCollar', and 'DrilledBarRetainedPerimeter'. Proves unconditionally that`` |
| `ExoticS4/Paper/Manifold/BundleCornerArtinMonodromyAssembly.lean` | 4 | PR #1940 | L80: ``'pathGroupEquiv') and proves three flagship end-to-end master theorems bridging all 15 leaves.`` |
| `ExoticS4/Paper/Manifold/FourPlatCrossingAssembly.lean` | 4 | PR #1940 | L266: ``/-- Canonical instance of 'FourPlatOverlapPackage' built unconditionally from`` |
| `ExoticS4/Paper/Manifold/KnotBarSphereAssembly.lean` | 4 | PR #1940 | L41: ``3. **Four-bar closed manifold & end-to-end C6 constructors**:`` |
| `ExoticS4/Paper/Manifold/ProductBarThetaRoundingAssembly.lean` | 7 | PR #1940 | L81: ``'SmoothRoundedOuterCuffData', and proves the end-to-end smooth rounded-cuff surface-word`` |
| `ExoticS4/Paper/Manifold/SatelliteKnotBarAssembly.lean` | 6 | PR #1940 | L26: ``with the unconditional companion words of 'SatelliteCompanionCoverWords' to produce a`` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 9 | PR #1942 | L25: ``'CohHLE'. We also provide the unconditional chain retraction, cohomology splitting, and`` |
| `ExoticS4/Paper/PageEndComparisonWiring.lean` | 1 | PR #1943 | L776: ``/-! ### End-to-end Verdier fraction theorems from variables and face slides -/`` |
| `ExoticS4/Paper/PageEstimate/FourHoledPageTraceAssembly.lean` | 11 | PR #1942 | L16: ``proves unconditionally by induction that 'pass D n', 'cheb (pass D n) m',`` |
| `ExoticS4/Paper/PageEstimate/PageEstimateSupportTruncationAssembly.lean` | 5 | PR #1942 | L56: ``Unifies all 14 'Paper.PageEstimate' leaves into 'PageEstimateMasterCertificate', an end-to-end`` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 16 | PR #1943 | L2439: ``/-! ### Unconditional fraction clearing and torsion for 'C.loc.perverseFiniteFunctor' -/`` |
| `ExoticS4/Paper/PageQuotientFaithfulness.lean` | 1 | PR #1943 | L892: ``/-- End-to-end thick-envelope full faithfulness from 'PageEndComparison' and`` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 12 | PR #1943 | L72: ``Unifies all fourteen leaf modules into unconditional`` |
| `ExoticS4/Paper/PlanarHom/CutComplexTensorTransfer.lean` | 8 | PR #1942 | L37: ``and specializes unconditionally to reduced-foam and matching-disk diagonal endobimodules`` |
| `ExoticS4/Paper/PlanarHom/MatchingFoamConcentration.lean` | 18 | PR #1942 | L8: ``# Unconditional matching foam concentration and multi-track tensor bounds`` |
| `ExoticS4/Paper/PlanarHom/Prop7_2Assembly.lean` | 10 | PR #1942 | L414: ``discharging 'bs' unconditionally. -/`` |
| `ExoticS4/Paper/PolarBlowupShellMotionAssembly.lean` | 2 | PR #1943 | L2169: ``/-- Construct 'SimultaneousPolarProjectionPackage' unconditionally from a chamber 'U ⊆ R'`` |

## 3. Proposed File and Declaration Renames (Not Renamed Yet)

Per audit instructions, **no files or declarations were renamed** in this pass because open
outside PRs import these modules. Every nonstandard-jargon filename (18 files, all by
`ahmadhashi`) and every nonstandard-jargon declaration name (227 declarations across 66 files,
226 by `ahmadhashi` and 1 by `sqrt-of-2`) is tabulated below with a proposed standard
mathematical replacement.

### 3.1 Proposed File Renames (18 Files)

| Current file path | Proposed standard path | Reason |
| --- | --- | --- |
| `ExoticS4/Lib/Gluing/LeeBendMarkingBridge.lean` | `ExoticS4/Lib/Gluing/LeeBendCalibration.lean` | Bridge -> Calibration / Comparison |
| `ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean` | `ExoticS4/Lib/Gluing/MultiInputKhovanovAssembly.lean` | Bridge -> Assembly |
| `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean` | `ExoticS4/Lib/Movie/SignedBallEvaluationAssembly.lean` | Reading -> Evaluation |
| `ExoticS4/Lib/Strict/VerdierTelescopeBridge.lean` | `ExoticS4/Lib/Strict/VerdierTelescopeComparison.lean` | Bridge -> Comparison |
| `ExoticS4/Paper/AnnularCocenterTraceWiring.lean` | `ExoticS4/Paper/AnnularCocenterTraceAssembly.lean` | Wiring -> Assembly |
| `ExoticS4/Paper/AnnularHeartWiring.lean` | `ExoticS4/Paper/AnnularHeartComparison.lean` | Wiring -> Comparison |
| `ExoticS4/Paper/DetectionAssemblyWiring.lean` | `ExoticS4/Paper/ConditionalDetectionAssembly.lean` | Wiring -> Conditional...Assembly |
| `ExoticS4/Paper/FullDetectionBridge.lean` | `ExoticS4/Paper/ConditionalFullDetection.lean` | Bridge -> Conditional... |
| `ExoticS4/Paper/GeometricCapRealizationBridge.lean` | `ExoticS4/Paper/GeometricCapRealization.lean` | Bridge -> (drop) |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | `ExoticS4/Paper/MatchingGeneratorsExcision.lean` | Bridge -> (drop) |
| `ExoticS4/Paper/PageEndComparisonWiring.lean` | `ExoticS4/Paper/PageEndComparisonAssembly.lean` | Wiring -> Assembly |
| `ExoticS4/Paper/PageEstimate/MarkedCollarSupportBridge.lean` | `ExoticS4/Paper/PageEstimate/MarkedCollarSupport.lean` | Bridge -> (drop) |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | `ExoticS4/Paper/SeamModulesBallCompression.lean` | EndgameBridge -> BallCompression |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | `ExoticS4/Paper/SeamVolumeDetectionAssembly.lean` | Reading -> (drop) |
| `ExoticS4/Paper/SignedDiskComparisonBridge.lean` | `ExoticS4/Paper/SignedDiskComparisonAssembly.lean` | Bridge -> Assembly |
| `ExoticS4/Paper/SweepPageLocalizationBridge.lean` | `ExoticS4/Paper/SweepPageLocalizationComparison.lean` | Bridge -> Comparison |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | `ExoticS4/Paper/TannakianHeartRealization.lean` | Bridge -> (drop) |
| `ExoticS4/Paper/VacuumSewingWiring.lean` | `ExoticS4/Paper/VacuumSewingSweepComparison.lean` | Wiring -> SweepComparison |

### 3.2 Proposed Declaration Renames (227 Declarations Across 66 Files)

Note: `ExoticS4/Lib/Gl2/Tangle/Movie/MM6PairRecut.lean:232` (`LeafEntry`, by `sqrt-of-2`)
refers to a leaf of a binary resolution tree rather than module jargon; it is retained in
the table only for completeness and does not require renaming.

| File | Line | Current declaration | Proposed standard name |
| --- | ---: | --- | --- |
| `ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean` | 2343 | `SquareRootSectorSeparabilityMasterPackage` | `SquareRootSectorSeparabilitySummary` |
| `ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean` | 2364 | `SquareRootSectorSeparabilityMasterPackage.ofMultiRootExt` | `SquareRootSectorSeparabilitySummary.ofMultiRootExt` |
| `ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean` | 2378 | `SquareRootSectorSeparabilityMasterPackage.exists_of_finite` | `SquareRootSectorSeparabilitySummary.exists_of_finite` |
| `ExoticS4/Lib/Annular/BoundedRealizationComparison.lean` | 291 | `killAcyclic_of_triangEnvelope` | `killAcyclic_of_triangSubcategory` |
| `ExoticS4/Lib/Annular/DerivedHeartTStructureAssembly.lean` | 2020 | `DerivedHeartTStructureMasterPackage` | `DerivedHeartTStructureSummary` |
| `ExoticS4/Lib/Annular/DerivedHeartTStructureAssembly.lean` | 2044 | `derivedHeartTStructureMasterPackage` | `derivedHeartTStructureSummary` |
| `ExoticS4/Lib/Annular/MeridionalLiftCollarAssembly.lean` | 178 | `matchedBanksSlabEquiv` | `collarSidesSlabEquiv` |
| `ExoticS4/Lib/Annular/RadialAdjunctionDefectAssembly.lean` | 2266 | `RadialAdjunctionDefectMasterPackage` | `RadialAdjunctionDefectSummary` |
| `ExoticS4/Lib/Annular/RadialAdjunctionDefectAssembly.lean` | 2284 | `radialAdjunctionDefectMasterPackage` | `radialAdjunctionDefectSummary` |
| `ExoticS4/Lib/Annular/WireMeridionalRepresentationAssembly.lean` | 744 | `splitHoop_crossing_geometry` | `splitCollarCircle_crossing_geometry` |
| `ExoticS4/Lib/ArcGroup/CurrentCohomologyJetDensityAssembly.lean` | 1626 | `ArcJetDensityFaithfulFlatnessBridge` | `ArcJetDensityFaithfulFlatnessComparison` |
| `ExoticS4/Lib/ArcGroup/Unipotent/UnipotentDeRhamJetAssembly.lean` | 1818 | `UnipotentDeRhamJetMasterPackage` | `UnipotentDeRhamJetSummary` |
| `ExoticS4/Lib/ArcGroup/Unipotent/UnipotentDeRhamJetAssembly.lean` | 1830 | `unipotentDeRhamJetMasterPackage` | `unipotentDeRhamJetSummary` |
| `ExoticS4/Lib/ArcGroup/Unipotent/UnipotentJetCohomologyAssembly.lean` | 1009 | `UnipotentNatEndoBridge` | `UnipotentNatEndoComparison` |
| `ExoticS4/Lib/ArcGroup/Unipotent/UnipotentJetCohomologyAssembly.lean` | 1129 | `KernelTrivialityNilpotenceBridge` | `KernelTrivialityNilpotenceComparison` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6PairRecut.lean` | 232 | `LeafEntry` | (keep: resolution-tree leaf) |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6Recut.lean` | 861 | `targetBridgeRecut` | `targetComparisonRecut` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6RecutUnitAssembly.lean` | 2039 | `targetBridgeRecut_iso_eq_movie` | `targetComparisonRecut_iso_eq_movie` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6RecutUnitAssembly.lean` | 2047 | `targetBridgeRecut_comp_target_false` | `targetComparisonRecut_comp_target_false` |
| `ExoticS4/Lib/Gl2/Tangle/Movie/MM6RecutUnitAssembly.lean` | 2056 | `targetBridgeRecut_inv_comp_target_true` | `targetComparisonRecut_inv_comp_target_true` |
| `ExoticS4/Lib/Gl2/Tangle/Reidemeister/NegativeSignedReidemeisterThreeAssembly.lean` | 1972 | `NegativeSignedR3MasterAssembly` | `NegativeSignedR3Summary` |
| `ExoticS4/Lib/Gl2/Tangle/Reidemeister/NegativeSignedReidemeisterThreeAssembly.lean` | 1989 | `negativeSignedR3MasterAssembly` | `negativeSignedR3Summary` |
| `ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean` | 718 | `toDiskTurnBallReadings` | `toDiskTurnBallEvaluations` |
| `ExoticS4/Lib/Gluing/BandSlideLocalizationAssembly.lean` | 564 | `BankCrossingExtensionPackage` | `CollarSideCrossingExtensionPackage` |
| `ExoticS4/Lib/Gluing/BandSlideLocalizationAssembly.lean` | 630 | `LocalizedBankMarkPackage` | `LocalizedCollarSideMarkPackage` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 173 | `seam_displacedBank_disjoint` | `seam_displacedSide_disjoint` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 183 | `seam_displacedBank_subset_bank` | `seam_displacedSide_subset_collarSide` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 259 | `restrictBank_both_match_and_agree` | `restrictSide_both_match_and_agree` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 1571 | `collaredReading_boundary_localIndex_zero` | `collaredEvaluation_boundary_localIndex_zero` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 2018 | `exists_lift_extending_negativeBank` | `exists_lift_extending_negativeCollarSide` |
| `ExoticS4/Lib/Gluing/CutGeometryReconnectionWidthAssembly.lean` | 2078 | `cutTangle_of_positiveBank_extension_vacuum` | `cutTangle_of_positiveCollarSide_extension_vacuum` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 133 | `toBallReadings` | `toBallEvaluations` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 136 | `toBallReadings_represents` | `toBallEvaluations_represents` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 151 | `toBallReadings_eval_eq_evalFilling` | `toBallEvaluations_eval_eq_evalFilling` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 155 | `toBallReadings_eval_update_add` | `toBallEvaluations_eval_update_add` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 161 | `toBallReadings_eval_update_smul` | `toBallEvaluations_eval_update_smul` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 167 | `toBallReadings_eval_mem_grade` | `toBallEvaluations_eval_mem_grade` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 217 | `splitReading` | `splitEvaluation` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 228 | `splitReading_eq_reading` | `splitEvaluation_eq_evaluation` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 235 | `toBallReadings` | `toBallEvaluations` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 239 | `represents_splitReading` | `represents_splitEvaluation` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 244 | `toBallReadings_operation_eq_op` | `toBallEvaluations_operation_eq_op` |
| `ExoticS4/Lib/Gluing/KhovanovLasagnaAssembly.lean` | 251 | `toBallReadings_eval_eq_op` | `toBallEvaluations_eval_eq_op` |
| `ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean` | 878 | `toBallReadings` | `toBallEvaluations` |
| `ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean` | 891 | `toBallReadings_eval` | `toBallEvaluations_eval` |
| `ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean` | 913 | `radialSplitReading` | `radialSplitEvaluation` |
| `ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean` | 929 | `radialSplitReading_evaluate` | `radialSplitEvaluation_evaluate` |
| `ExoticS4/Lib/Gluing/OmittedDiskThomLiftAssembly.lean` | 725 | `sewBankOrders_strict_of_deg_zero` | `sewCollarSideOrders_strict_of_deg_zero` |
| `ExoticS4/Lib/Gluing/OmittedDiskThomLiftAssembly.lean` | 956 | `PositiveBankOrderPackage` | `PositiveCollarSideOrderPackage` |
| `ExoticS4/Lib/Gluing/SmallDiskMovieLaws.lean` | 161 | `nullaryReading` | `nullaryEvaluation` |
| `ExoticS4/Lib/Gluing/SmallDiskMovieLaws.lean` | 169 | `nullaryReading_evaluate_tprod` | `nullaryEvaluation_evaluate_tprod` |
| `ExoticS4/Lib/Gluing/SmallDiskMovieLaws.lean` | 180 | `oneInputReading` | `oneInputEvaluation` |
| `ExoticS4/Lib/Gluing/SmallDiskMovieLaws.lean` | 186 | `oneInputReading_evaluate_tprod` | `oneInputEvaluation_evaluate_tprod` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 145 | `bankMovieReading` | `collarSideMovieEvaluation` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 155 | `bankMovieReading_coeff_below` | `collarSideMovieEvaluation_coeff_below` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 166 | `bankMovieReading_change_cut` | `collarSideMovieEvaluation_change_cut` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 189 | `bankMovieReading_exchange_order` | `collarSideMovieEvaluation_exchange_order` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 203 | `bankMovieComposeReading_exchange_order` | `collarSideMovieComposeEvaluation_exchange_order` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 221 | `bankMovieComposeReading_exchange_order_change_cut` | `collarSideMovieComposeEvaluation_exchange_order_change_cut` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 246 | `markedLinkReading` | `markedLinkEvaluation` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 259 | `markedLinkReading_change_cut` | `markedLinkEvaluation_change_cut` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 273 | `markedLinkReading_coeff_below` | `markedLinkEvaluation_coeff_below` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 288 | `markedLinkReading_evaluate_cut` | `markedLinkEvaluation_evaluate_cut` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 319 | `markedLinkReading_exchange_order` | `markedLinkEvaluation_exchange_order` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 361 | `markedLinkReading_leadingArrow_change_cut` | `markedLinkEvaluation_leadingArrow_change_cut` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 753 | `sweepWidthClause_of_segmentReadings` | `sweepWidthClause_of_segmentEvaluations` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 906 | `vacValueOfReading` | `vacValueOfEvaluation` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 911 | `vacValueOfReading_closed_aux` | `vacValueOfEvaluation_closed_aux` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 917 | `vacValueOfReading_class_aux` | `vacValueOfEvaluation_class_aux` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 925 | `vacValueOfReading_closed` | `vacValueOfEvaluation_closed` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 932 | `vacValueOfReading_class` | `vacValueOfEvaluation_class` |
| `ExoticS4/Lib/Gluing/SweepTheoryAssembly.lean` | 944 | `_root_.ExoticS4.SweepTheory.ofExchangeReadings` | `_root_.ExoticS4.SweepTheory.ofExchangeEvaluations` |
| `ExoticS4/Lib/Homological/DGCat/DGCatBarAcyclicSplittingAssembly.lean` | 2287 | `DGCatBarAcyclicSplittingMasterPackage` | `DGCatBarAcyclicSplittingSummary` |
| `ExoticS4/Lib/Homological/DGCat/DGCatBarAcyclicSplittingAssembly.lean` | 2303 | `mkDGCatBarAcyclicSplittingMasterPackage` | `mkDGCatBarAcyclicSplittingSummary` |
| `ExoticS4/Lib/Homological/DGCat/DGCatBishiftBarConeAssembly.lean` | 2035 | `DGCatBishiftBarConeMasterPackage` | `DGCatBishiftBarConeSummary` |
| `ExoticS4/Lib/Homological/DGCat/DGCatBishiftBarConeAssembly.lean` | 2061 | `mkDGCatBishiftBarConeMasterPackage` | `mkDGCatBishiftBarConeSummary` |
| `ExoticS4/Lib/Homological/DGCat/RelativeBarSkeletaSupportAssembly.lean` | 2022 | `RelativeBarSkeletaSupportMasterPackage` | `RelativeBarSkeletaSupportSummary` |
| `ExoticS4/Lib/Homological/DGCat/RelativeBarSkeletaSupportAssembly.lean` | 2032 | `mkRelativeBarSkeletaSupportMasterPackage` | `mkRelativeBarSkeletaSupportSummary` |
| `ExoticS4/Lib/Homological/DGCat/WidthKanSewingConeAssembly.lean` | 1936 | `WidthKanSewingConeMasterPackage` | `WidthKanSewingConeSummary` |
| `ExoticS4/Lib/Homological/DGCat/WidthKanSewingConeAssembly.lean` | 1946 | `mkWidthKanSewingConeMasterPackage` | `mkWidthKanSewingConeSummary` |
| `ExoticS4/Lib/Homological/DGCat/WidthKanSewingConeAssembly.lean` | 1958 | `mkWidthKanSewingConeMasterPackageOfWordModel` | `mkWidthKanSewingConeSummaryOfWordModel` |
| `ExoticS4/Lib/Homological/Hochschild/ReducedUnreducedHochschildAssembly.lean` | 1786 | `ReducedUnreducedHochschildMasterPackage` | `ReducedUnreducedHochschildSummary` |
| `ExoticS4/Lib/Homological/Hochschild/ReducedUnreducedHochschildAssembly.lean` | 1816 | `ReducedUnreducedHochschildMasterPackage.canonical` | `ReducedUnreducedHochschildSummary.canonical` |
| `ExoticS4/Lib/Lasagna/KhovanovSplitStates.lean` | 730 | `toReading` | `toEvaluation` |
| `ExoticS4/Lib/Lasagna/KhovanovSplitStates.lean` | 826 | `nullaryPresentationOf_toReading_eq_ofNullaryShell` | `nullaryPresentationOf_toEvaluation_eq_ofNullaryShell` |
| `ExoticS4/Lib/Lasagna/KhovanovSplitStates.lean` | 858 | `unaryPresentation_toReading_evaluate` | `unaryPresentation_toEvaluation_evaluate` |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 249 | `IntrinsicMorseReadingPackage` | `IntrinsicMorseEvaluationPackage` |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 290 | `exists_intrinsicMorseReadingPackage` | `exists_intrinsicMorseEvaluationPackage` |
| `ExoticS4/Lib/Movie/ExceptionalQuadrupleModelAssembly.lean` | 651 | `boundaryReading_compares_all_members` | `boundaryEvaluation_compares_all_members` |
| `ExoticS4/Lib/Movie/ExceptionalQuadrupleModelAssembly.lean` | 2141 | `ExceptionalQuadrupleGermPipeline` | `ExceptionalQuadrupleGermReduction` |
| `ExoticS4/Lib/Movie/ExceptionalQuadrupleModelAssembly.lean` | 2179 | `ExceptionalQuadrupleGermPipeline.exists_of_hypotheses` | `ExceptionalQuadrupleGermReduction.exists_of_hypotheses` |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 495 | `timeLeafDirection_shiftReducedBranchFlag` | `timeComponentDirection_shiftReducedBranchFlag` |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 518 | `fderiv_time_timeLeafDirection` | `fderiv_time_timeComponentDirection` |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 530 | `fderiv_height_timeLeafDirection` | `fderiv_height_timeComponentDirection` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 549 | `meridianReadingShear_zero` | `meridianEvaluationShear_zero` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 554 | `meridianReadingShear_add` | `meridianEvaluationShear_add` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 562 | `meridianSweepReading_zero` | `meridianSweepEvaluation_zero` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 568 | `meridianSweepReading_trans` | `meridianSweepEvaluation_trans` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 586 | `meridianSweepReading_map_comp` | `meridianSweepEvaluation_map_comp` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 664 | `inversionReading_bridge` | `inversionEvaluation_bridge` |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 1297 | `PoleMeridianTubeMasterAssembly` | `PoleMeridianTubeSummary` |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 1066 | `SplitGraphToFramedMM7Pipeline` | `SplitGraphToFramedMM7Reduction` |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 1591 | `CertifiedStillCrossingReading` | `CertifiedStillCrossingEvaluation` |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 1792 | `DoubleFoldReadingPackage` | `DoubleFoldEvaluationPackage` |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 1918 | `exists_compatible_crossingReading` | `exists_compatible_crossingEvaluation` |
| `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean` | 72 | `AdaptedReadingBallData` | `AdaptedEvaluationBallData` |
| `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean` | 185 | `AdaptedReadingBallData.exists_cutLinkPackage` | `AdaptedEvaluationBallData.exists_cutLinkPackage` |
| `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean` | 262 | `AdaptedReadingBallSystem` | `AdaptedEvaluationBallSystem` |
| `ExoticS4/Lib/Strict/CyclicTraceShuffleCategoryAssembly.lean` | 1797 | `TraceConeOrbitSlideBridge` | `TraceConeOrbitSlideComparison` |
| `ExoticS4/Lib/Strict/RelativeFubiniGluingAssembly.lean` | 1059 | `ExteriorFubiniBankPackage` | `ExteriorFubiniCollarSidePackage` |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 1927 | `PositiveInputJetMasterAssembly` | `PositiveInputJetSummary` |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 1950 | `positiveInputJetMasterAssembly_of_subset_interior` | `positiveInputJetSummary_of_subset_interior` |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 2009 | `F8InputJetCollarMasterCertificate` | `F8InputJetCollarSummary` |
| `ExoticS4/Paper/DetectionAssemblyWiring.lean` | 1039 | `comparisonBijective_triangEnvelope` | `comparisonBijective_triangSubcategory` |
| `ExoticS4/Paper/DetectionAssemblyWiring.lean` | 1051 | `comparisonReflectsIso_triangEnvelope` | `comparisonReflectsIso_triangSubcategory` |
| `ExoticS4/Paper/FramedCollarOperadAssembly.lean` | 1117 | `ConeFillingBridge` | `ConeFillingComparison` |
| `ExoticS4/Paper/FramedCollarOperadAssembly.lean` | 1178 | `mkConeFillingBridge` | `mkConeFillingComparison` |
| `ExoticS4/Paper/Heart/PerfectAnnularConeAssembly.lean` | 826 | `MonoidalDefectProjectionBridge.` | `MonoidalDefectProjectionComparison.` |
| `ExoticS4/Paper/HomotopySphere/AugmentedComplexFaceSystemAssembly.lean` | 2550 | `AugmentedComplexFaceSystemMasterPackage` | `AugmentedComplexFaceSystemSummary` |
| `ExoticS4/Paper/HomotopySphere/AugmentedComplexFaceSystemAssembly.lean` | 2568 | `augmentedComplexFaceSystemMasterPackage_mk` | `augmentedComplexFaceSystemSummary_mk` |
| `ExoticS4/Paper/HomotopySphere/AugmentedSingularLocalHomologyAssembly.lean` | 2030 | `AugmentedSingularLocalHomologyMasterAssembly` | `AugmentedSingularLocalHomologySummary` |
| `ExoticS4/Paper/HomotopySphere/SimplexHomotopyGroupAssembly.lean` | 1772 | `SimplexHomotopyMasterAssembly` | `SimplexHomotopySummary` |
| `ExoticS4/Paper/HomotopySphere/SimplexHomotopyGroupAssembly.lean` | 1785 | `simplexHomotopyMasterAssembly` | `simplexHomotopySummary` |
| `ExoticS4/Paper/HomotopySphere/SingularHomologyExcisionAssembly.lean` | 1778 | `SingularHomologyExcisionMasterAssembly.` | `SingularHomologyExcisionSummary.` |
| `ExoticS4/Paper/HomotopySphere/VanKampenPathDescentAssembly.lean` | 1722 | `CyclicWindingFundamentalGroupBridge` | `CyclicWindingFundamentalGroupComparison` |
| `ExoticS4/Paper/HomotopySphere/VanKampenPathDescentAssembly.lean` | 1760 | `canonicalCyclicWindingBridge` | `canonicalCyclicWindingComparison` |
| `ExoticS4/Paper/HomotopySphere/VanKampenPathDescentAssembly.lean` | 1902 | `VanKampenPathDescentMasterAssembly` | `VanKampenPathDescentSummary` |
| `ExoticS4/Paper/HomotopySphere/VanKampenPathDescentAssembly.lean` | 1914 | `VanKampenPathDescentMasterAssembly.mkCanonical` | `VanKampenPathDescentSummary.mkCanonical` |
| `ExoticS4/Paper/Manifold/AEndFramedIsotopyAssembly.lean` | 1895 | `AEndSeamThreeMasterAssembly` | `AEndSeamThreeSummary` |
| `ExoticS4/Paper/Manifold/AEndFramedIsotopyAssembly.lean` | 1918 | `canonicalAEndSeamThreeMasterAssembly` | `canonicalAEndSeamThreeSummary` |
| `ExoticS4/Paper/Manifold/BundleCornerArtinMonodromyAssembly.lean` | 2332 | `BundleCornerArtinMonodromyMasterAssembly` | `BundleCornerArtinMonodromySummary` |
| `ExoticS4/Paper/Manifold/BundleCornerArtinMonodromyAssembly.lean` | 2347 | `canonicalBundleCornerArtinMonodromyMasterAssembly` | `canonicalBundleCornerArtinMonodromySummary` |
| `ExoticS4/Paper/Manifold/FourPlatCrossingAssembly.lean` | 1109 | `RetainedCoreHomologyBridge` | `RetainedCoreHomologyComparison` |
| `ExoticS4/Paper/Manifold/FourPlatCrossingAssembly.lean` | 1181 | `RetainedCoreHomologyBridge.canonical` | `RetainedCoreHomologyComparison.canonical` |
| `ExoticS4/Paper/Manifold/ProductBarThetaRoundingAssembly.lean` | 2346 | `ProductBarThetaRoundingMasterAssembly` | `ProductBarThetaRoundingSummary` |
| `ExoticS4/Paper/Manifold/ProductBarThetaRoundingAssembly.lean` | 2357 | `canonicalProductBarThetaRoundingMasterAssembly` | `canonicalProductBarThetaRoundingSummary` |
| `ExoticS4/Paper/Manifold/RouteBSeamSlotFillingAssembly.lean` | 2259 | `RouteBSeamSlotFillingMasterAssembly` | `RouteBSeamSlotFillingSummary` |
| `ExoticS4/Paper/Manifold/RouteBSeamSlotFillingAssembly.lean` | 2287 | `canonicalRouteBSeamSlotFillingMasterAssembly` | `canonicalRouteBSeamSlotFillingSummary` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 948 | `reflectedMeridian_splitHoop_summary` | `reflectedMeridian_splitCollarCircle_summary` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1073 | `C9ExcisionBridgeData.` | `C9ExcisionComparisonData.` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1084 | `C9ExcisionBridgeData.ofGradedRealization` | `C9ExcisionComparisonData.ofGradedRealization` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1095 | `C9ExcisionBridgeData.ofDGAdjunction` | `C9ExcisionComparisonData.ofDGAdjunction` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1110 | `C9ExcisionBridgeData.ofProjectedRadial` | `C9ExcisionComparisonData.ofProjectedRadial` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1121 | `C9ExcisionBridgeData.annularTheory` | `C9ExcisionComparisonData.annularTheory` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1141 | `C9ExcisionBridgeData.annularComparison` | `C9ExcisionComparisonData.annularComparison` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1148 | `C9ExcisionBridgeData.normalizationPackage` | `C9ExcisionComparisonData.normalizationPackage` |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | 1164 | `C9ExcisionBridgeData.exists_c9_comparison` | `C9ExcisionComparisonData.exists_c9_comparison` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1768 | `homReading_cohGE_iff_barTensor` | `homEvaluation_cohGE_iff_barTensor` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1779 | `homReading_cohGE_iff_recut` | `homEvaluation_cohGE_iff_recut` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1798 | `pushSweepReading` | `pushSweepEvaluation` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1807 | `pushSweepReading_coeff` | `pushSweepEvaluation_coeff` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1903 | `BankSweepNeutralBridge` | `CollarSideSweepNeutralComparison` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1959 | `activeBankHom` | `activeCollarSideHom` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 1963 | `spectatorBankHom` | `spectatorCollarSideHom` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 2141 | `negativeBankNeutralSweep` | `negativeCollarSideNeutralSweep` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 2149 | `negativeBankNeutralSweep_coeff` | `negativeCollarSideNeutralSweep_coeff` |
| `ExoticS4/Paper/NeutralSewing/NeutralSewingAssembly.lean` | 2160 | `negativeBankNeutralSweep_regular_of_disks` | `negativeCollarSideNeutralSweep_regular_of_disks` |
| `ExoticS4/Paper/PageEstimate/FourHoledPageTraceAssembly.lean` | 1125 | `FourHoledPageTraceMasterPackage` | `FourHoledPageTraceSummary` |
| `ExoticS4/Paper/PageEstimate/FourHoledPageTraceAssembly.lean` | 1135 | `fourHoledPageTraceMasterPackage` | `fourHoledPageTraceSummary` |
| `ExoticS4/Paper/PageEstimate/MarkedCollarSupportBridge.lean` | 72 | `capBankRestrictLeftEquiv` | `capCollarSideRestrictLeftEquiv` |
| `ExoticS4/Paper/PageEstimate/PageCounitResidueAssembly.lean` | 303 | `testedReflectedHoop_barPair` | `testedReflectedCollarCircle_barPair` |
| `ExoticS4/Paper/PageEstimate/PageCounitResidueAssembly.lean` | 319 | `testedReflectedHoop_sew` | `testedReflectedCollarCircle_sew` |
| `ExoticS4/Paper/PageEstimate/PageCounitResidueAssembly.lean` | 332 | `testedReflectedHoop_sewAlong` | `testedReflectedCollarCircle_sewAlong` |
| `ExoticS4/Paper/PageEstimate/PageCounitResidueAssembly.lean` | 349 | `testedReflectedHoop_collar_sew` | `testedReflectedCollarCircle_collar_sew` |
| `ExoticS4/Paper/PageEstimate/PageCounitResidueAssembly.lean` | 468 | `ReflectedHoopCalculus` | `ReflectedCollarCircleCalculus` |
| `ExoticS4/Paper/PageEstimate/PageEstimateSupportTruncationAssembly.lean` | 266 | `framingDelta_lowerI_middleHoop_cancel` | `framingDelta_lowerI_middleCollarCircle_cancel` |
| `ExoticS4/Paper/PageEstimate/PageEstimateSupportTruncationAssembly.lean` | 1821 | `PageEstimateMasterCertificate` | `PageEstimateSummary` |
| `ExoticS4/Paper/PageEstimate/PageEstimateSupportTruncationAssembly.lean` | 1840 | `PageEstimateMasterCertificate.ofPageEstimate` | `PageEstimateSummary.ofPageEstimate` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 1286 | `targetFractionObjects_triangEnvelope` | `targetFractionObjects_triangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 1296 | `targetPageFractionMapOfTriangEnvelope` | `targetPageFractionMapOfTriangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 2819 | `perverseFiniteFunctor_target_ker_torsion_triangEnvelope` | `perverseFiniteFunctor_target_ker_torsion_triangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 2851 | `perverseFiniteFunctor_target_clear_triangEnvelope` | `perverseFiniteFunctor_target_clear_triangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3346 | `geometricQuotientComparison_bijective_of_hullTriangEnvelope` | `geometricQuotientComparison_bijective_of_hullTriangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3360 | `geometricQuotientComparison_universal_target_localization_of_hullTriangEnvelope` | `geometricQuotientComparison_universal_target_localization_of_hullTriangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3371 | `geometricQuotientComparison_bijective_triangEnvelope` | `geometricQuotientComparison_bijective_triangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3386 | `geometricQuotientComparison_reflectsIso_triangEnvelope` | `geometricQuotientComparison_reflectsIso_triangSubcategory` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3398 | `geometricQuotientComparison_bijective_triangEnvelope_of_variables` | `geometricQuotientComparison_bijective_triangSubcategory_of_variables` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3411 | `geometricQuotientComparison_bijective_triangEnvelope_of_nonIdentity_variables` | `geometricQuotientComparison_bijective_triangSubcategory_of_nonIdentity_variables` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3424 | `geometricQuotientComparison_reflectsIso_triangEnvelope_of_nonIdentity_variables` | `geometricQuotientComparison_reflectsIso_triangSubcategory_of_nonIdentity_variables` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3436 | `geometricQuotientComparison_bijective_triangEnvelope_of_face` | `geometricQuotientComparison_bijective_triangSubcategory_of_face` |
| `ExoticS4/Paper/PageLocalizationAssembly.lean` | 3462 | `geometricQuotientComparison_reflectsIso_triangEnvelope_of_face` | `geometricQuotientComparison_reflectsIso_triangSubcategory_of_face` |
| `ExoticS4/Paper/PageQuotientFaithfulness.lean` | 878 | `geometricQuotientComparison_bijective_of_triangEnvelope` | `geometricQuotientComparison_bijective_of_triangSubcategory` |
| `ExoticS4/Paper/PageQuotientFaithfulness.lean` | 951 | `geometricQuotientComparison_reflectsIso_of_triangEnvelope` | `geometricQuotientComparison_reflectsIso_of_triangSubcategory` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 697 | `BasedLoopsVacuumWiringPackage` | `BasedLoopsVacuumAssemblyPackage` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 747 | `mkBasedLoopsVacuumWiringPackage` | `mkBasedLoopsVacuumAssemblyPackage` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 765 | `JointConeVacuumWiringPackage` | `JointConeVacuumAssemblyPackage` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 783 | `mkJointConeVacuumWiringPackage` | `mkJointConeVacuumAssemblyPackage` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 2752 | `PageVerdierFractionsConeMasterPackage` | `PageVerdierFractionsConeSummary` |
| `ExoticS4/Paper/PageVerdierFractionsConeAssembly.lean` | 2778 | `mkPageVerdierFractionsConeMasterPackage` | `mkPageVerdierFractionsConeSummary` |
| `ExoticS4/Paper/PlanarHom/SignedCollaredCutAssembly.lean` | 99 | `homReading` | `homEvaluation` |
| `ExoticS4/Paper/PlanarHom/SignedCollaredCutAssembly.lean` | 109 | `homReading_obj_eq` | `homEvaluation_obj_eq` |
| `ExoticS4/Paper/PlanarHom/SignedCollaredCutAssembly.lean` | 457 | `positiveBank_capOrder_coherence` | `positiveCollarSide_capOrder_coherence` |
| `ExoticS4/Paper/PolarBlowupShellMotionAssembly.lean` | 958 | `markings_ray_zero_mem_fixedBank` | `markings_ray_zero_mem_fixedCollarSide` |
| `ExoticS4/Paper/PolarBlowupShellMotionAssembly.lean` | 2235 | `PolarBlowupShellMotionMasterAssembly` | `PolarBlowupShellMotionSummary` |
| `ExoticS4/Paper/PolarBlowupShellMotionAssembly.lean` | 2276 | `mkPolarBlowupShellMotionMasterAssembly` | `mkPolarBlowupShellMotionSummary` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 75 | `BankPageData` | `CollarPageData` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 253 | `CylinderMarking.ofBankReading` | `CylinderMarking.ofCollarSideEvaluation` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 267 | `BankReadingModulesData` | `CollarSideEvaluationModulesData` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 292 | `GeometricModules.ofBankReading` | `GeometricModules.ofCollarSideEvaluation` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 725 | `DetectionInputs.ofBankReadingAndBallComparison` | `DetectionInputs.ofCollarSideEvaluationAndBallComparison` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 755 | `SeamEndgameInputs` | `SeamDetectionInputs` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 861 | `exists_exotic_sphere_of_seamEndgameInputs` | `exists_exotic_sphere_of_seamDetectionInputs` |
| `ExoticS4/Paper/SeamModulesEndgameBridge.lean` | 869 | `smooth_poincare_dimension_four_false_of_seamEndgameInputs` | `smooth_poincare_dimension_four_false_of_seamDetectionInputs` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 250 | `liftReading_val` | `liftEvaluation_val` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 257 | `liftReading_eq_of_core0` | `liftEvaluation_eq_of_core0` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 263 | `liftReading_cores_eq` | `liftEvaluation_cores_eq` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 268 | `liftReading_negCollars_eq` | `liftEvaluation_negCollars_eq` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 273 | `liftReading_add_val` | `liftEvaluation_add_val` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 280 | `liftReading_neg_val` | `liftEvaluation_neg_val` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 976 | `bankSheetReading_onPage_eq` | `collarSideSheetEvaluation_onPage_eq` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 991 | `integralPageOfBankReading` | `integralPageOfCollarSideEvaluation` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 1029 | `geometricModulesOfBankReading` | `geometricModulesOfCollarSideEvaluation` |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | 2244 | `SeamVolumeDetectionReadingMasterAssembly.` | `SeamVolumeDetectionEvaluationSummary.` |
| `ExoticS4/Paper/Sewing/PositiveWidthMiddleAssembly.lean` | 65 | `CommonPrimeFactorReading` | `CommonPrimeFactorEvaluation` |
| `ExoticS4/Paper/Sewing/PositiveWidthMiddleAssembly.lean` | 102 | `CommonPrimeFactorReading.toSignedStringAt` | `CommonPrimeFactorEvaluation.toSignedStringAt` |
| `ExoticS4/Paper/Sewing/PositiveWidthMiddleAssembly.lean` | 120 | `CommonPrimeFactorReading.collar_mem_of_neg` | `CommonPrimeFactorEvaluation.collar_mem_of_neg` |
| `ExoticS4/Paper/Sewing/PositiveWidthMiddleAssembly.lean` | 136 | `CommonPrimeFactorReading.subsingleton_of_pos` | `CommonPrimeFactorEvaluation.subsingleton_of_pos` |
| `ExoticS4/Paper/Sewing/SewingExcisionSupportAssembly.lean` | 688 | `ExcisionCapBridge` | `ExcisionCapComparison` |
| `ExoticS4/Paper/SignedDiskComparisonBridge.lean` | 983 | `SignedBankPairingPackage` | `SignedCollarSidePairingPackage` |
| `ExoticS4/Paper/SignedDiskComparisonBridge.lean` | 1020 | `posBankTest_eq_residueAug` | `posSideTest_eq_residueAug` |
| `ExoticS4/Paper/SignedDiskComparisonBridge.lean` | 1026 | `negBankTest_eq_inducedAug` | `negSideTest_eq_inducedAug` |
| `ExoticS4/Paper/SignedDiskComparisonBridge.lean` | 1130 | `torusPairs_linearIndependent_of_localizedBankTests` | `torusPairs_linearIndependent_of_localizedCollarSideTests` |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | 326 | `singleZero_mem_triangEnvelope` | `singleZero_mem_triangSubcategory` |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | 349 | `single_mem_triangEnvelope` | `single_mem_triangSubcategory` |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | 686 | `ofTriangEnvelopeTests` | `ofTriangSubcategoryTests` |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | 1078 | `TannakianHeartBridge` | `TannakianHeartComparison` |
| `ExoticS4/Paper/TannakianHeartRealizationBridge.lean` | 1233 | `TannakianDGInductionBridge` | `TannakianDGInductionComparison` |

## 4. Unconsumed Structure Fields and Unused Hypotheses

### 4.1 Removed in This Audit (22 Obligations Removed)

| File | Declaration | Removed field / hypothesis | PR |
| --- | --- | --- | --- |
| `ExoticS4/Paper/SeamVolumeDetectionReadingAssembly.lean` | `SeamDetectionIntegralPackage` | field `estimates : PageEstimateData modules.polygon` | #1913 |
| `ExoticS4/Paper/MatchingGeneratorsExcisionBridge.lean` | `oneArcTraceRaw_comm` | hypothesis `_hx` (and unused `q₂`) | #1913 |
| `ExoticS4/Lib/Algebra/SectorIdempotents.lean` | `sum_sectorIdempotent` | hypothesis `_hu : ∀ i, u i * u i = 1` | #1916 |
| `ExoticS4/Lib/ArcGroup/CurrentCohomologyJetDensityAssembly.lean` | `projectiveJet_surjective_all` | parameter `_B : ArcJetDensityFaithfulFlatnessBridge P Γ` | #1916 |
| `ExoticS4/Lib/ArcGroup/Reduction/ArcKernelDeRhamComparisonAssembly.lean` | `semidirectEquiv`, `termInducedIso`, `fixedHomogeneousIso`, `currentJetDecomp`, `currentRelativeComplexIso` | 5× unused `_P` package parameter | #1916 |
| `ExoticS4/Lib/ArcGroup/Reduction/RotationJetWeightComparisonAssembly.lean` | `arc_injective`, `coefficient_mem_jetRange`, `rotationWeights_span`, `unitBialgEquiv`, `fixedUnitIso`, `weightZeroSubalgebra`, `fixedWeight_coe`, `stabilizationIso`, `fixedJetWeight_eigenvector`, `sl2UnitEquiv`, `pgl2UnitEquiv` | 11× unused `_P` package parameter | #1916 |
| `ExoticS4/Lib/Annular/MeridionalLiftCollarAssembly.lean` | `MeridionalLiftCollarSystem` | fields `thom_eq`, `radius_eq` | #1918 |
| `ExoticS4/Paper/Handles/PointedHandleFiltrationAssembly.lean` | `PointedHandleFiltrationPackage` | field `stageZeroCableEq` | #1921 |

### 4.2 Remaining Unconsumed Fields / Unused Parameters Not Yet Removed

1. **Additional `_P` package-ignoring methods**:
   - `ExoticS4/Lib/ArcGroup/Reduction/ComoduleShapiroShearReductionAssembly.lean`:
     L1285, L1293 (`_P : HomogeneousSplitInducedResolutionPackage f s hs hD`, called via
     dot notation at L2052).
   - `ExoticS4/Lib/Gl2/Tangle/MatchingLeeBendAssembly.lean`: L1062–1073 (`_e`, `_f`).
   - `ExoticS4/Lib/Gl2/BrundanStroppel/GlobalGrade.lean`: L193 (`skipPair`, `_hi`).
   - `ExoticS4/Lib/Algebra/TemperleyLiebAction.lean`: L925 (`spliceWord`, `_h`).
   - `ExoticS4/Lib/Annular/MatchingTraceComparison.lean`: L108 (`homExtend`, `_hC`).
2. **Remaining input/summary structures with unprojected fields** (46 structures remaining
   from the 49-structure scan after removing fields from `SeamDetectionIntegralPackage`,
   `MeridionalLiftCollarSystem`, and `PointedHandleFiltrationPackage`). Note that many of
   the `Movie/*Assembly`, `Topology/PositiveInputJetCollarAssembly`, and `Characters/*Assembly`
   records are output-certificate structures constructed by existence theorems rather than
   unproved input assumptions; each should be inspected individually before pruning so
   proved conclusions are not weakened. The two `sqrt-of-2` hits (`CriticalValueCrossings.Box.isOpen_J'`
   and `CurveRounding.VertexChart.map_p`) are geometric chart properties stored on internal
   structures constructed inside discharged DiffTop proofs.

| File | Line | Structure | Author | Unreferenced fields |
| --- | ---: | --- | --- | --- |
| `ExoticS4/Lib/Annular/WireMeridionalRepresentationAssembly.lean` | 887 | `MeridionalBigonGeometryPackage` | Hashim Ahmad | `posCore`, `negCore` (2/7) |
| `ExoticS4/Lib/Gluing/SweepAlgebra/SweepTraceMixedDigonAssembly.lean` | 1915 | `MixedDigonParallelBendSheetBundle` | Hashim Ahmad | `norm_eq` (1/9) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 150 | `AmbientMorseHeightAtlas` | Hashim Ahmad | `small_displacement`, `morse`, `transports_defining`, `fixes_defining_outside` (4/14) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 308 | `MorsePassageTracksPackage` | Hashim Ahmad | `morseTrack_zero`, `verticalSection_zero`, `constrainedTrack_zero`, `constrained_iff`, `morse_iff` (5/9) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 651 | `MM7PhysicalHeightGapPackage` | Hashim Ahmad | `critical_iff`, `physical_gap` (2/6) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 714 | `MM7SupportedShearPackage` | Hashim Ahmad | `isCompact_support`, `support_subset`, `germ_shear_and_normal` (3/7) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 1061 | `MM9CuspSeparationPackage` | Hashim Ahmad | `interval_mem_nhds`, `depth_order` (2/4) |
| `ExoticS4/Lib/Movie/ExceptionalHeightMorseAssembly.lean` | 1104 | `MM11BirthDeathSeparationPackage` | Hashim Ahmad | `sigma_center`, `deriv_sigma_ne_zero`, `center_mem`, `center_eq`, `time_preserve`, `inv_time_preserve`, `sourceNbhd_mem` (7/13) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 394 | `HeightDepthBranchGraphPackage` | Hashim Ahmad | `source_subset`, `smooth_inv`, `smooth_graph` (3/7) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 941 | `SignedBranchReductionPackage` | Hashim Ahmad | `signed_eq`, `smooth_joint`, `projection_pullback` (3/7) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 1190 | `MixedGraphDensityPackage` | Hashim Ahmad | `norm_lt`, `smooth_perturbed`, `regular_everywhere` (3/4) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 1394 | `RegularTripleGraphPackage` | Hashim Ahmad | `zero_iff`, `eventually_mem_multiple` (2/5) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 1662 | `QuadrupleSideCutsPackage` | Hashim Ahmad | `height_center` (1/2) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 1875 | `QuadrupleTangentModelPackage` | Hashim Ahmad | `ranked` (1/4) |
| `ExoticS4/Lib/Movie/FlagQuadrupleBranchChartsAssembly.lean` | 1949 | `QuadrupleCompleteSuite` | Hashim Ahmad | `tripleGraphs`, `pairUniqueness` (2/5) |
| `ExoticS4/Lib/Movie/LeeGraftOrientationAssembly.lean` | 2205 | `LeeFillingCompleteInterface` | Hashim Ahmad | `finiteSheets` (1/4) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 78 | `PolygonalLinkPresentation` | Hashim Ahmad | `dir_ne_zero` (1/4) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 121 | `PlanarLiftPackage` | Hashim Ahmad | `isCompact_support` (1/7) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 224 | `RelativeExtensionStabilityPackage` | Hashim Ahmad | `ambientField_smooth`, `ambientField_compact`, `ambientField_extends`, `threshold_pos` (4/8) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 626 | `SphericalMeridianAtlas` | Hashim Ahmad | `radius_lt` (1/8) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 760 | `PoleTransportPackage` | Hashim Ahmad | `outerRadius_pos`, `track_subset` (2/8) |
| `ExoticS4/Lib/Movie/PoleMeridianTubeAssembly.lean` | 862 | `EndpointPoleCollarHeightPackage` | Hashim Ahmad | `tag_eq`, `isOpen_spatial`, `isOpen_height`, `target_subset` (4/11) |
| `ExoticS4/Lib/Movie/ProjectionGenericityAssembly.lean` | 82 | `GenericFlagProjectionData` | Hashim Ahmad | `mixedComparisons`, `criticalHeights` (2/5) |
| `ExoticS4/Lib/Movie/ProjectionGenericityAssembly.lean` | 526 | `ExceptionalQuadrupleRealization` | Hashim Ahmad | `tangentMapEq`, `depthFlattening`, `cutoffSmooth`, `cutoffCompact`, `cutoffSubset`, `cutoffFixedOutside`, `tracksRegular`, `slopesInjective`, `tripleTrackCharacterization`, `uniformSideOrder` (10/16) |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 589 | `ReducedMM7ChartPackage` | Hashim Ahmad | `smooth_symm`, `normal_form` (2/12) |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 761 | `FramedMM7NormalizationPackage` | Hashim Ahmad | `paramMap_zero`, `smooth_paramMap`, `deriv_paramMap_ne_zero`, `sign_eq`, `kappa_pos`, `smooth_shift`, `scale_smooth_pos` (7/13) |
| `ExoticS4/Lib/Movie/ProjectionMultisheetMM7Assembly.lean` | 1792 | `DoubleFoldReadingPackage` | Hashim Ahmad | `criticalSection_zero`, `zero_mem_source`, `foldChart_zero`, `smooth_foldChart`, `smooth_foldChart_symm` (5/13) |
| `ExoticS4/Lib/Movie/SignedBallReadingAssembly.lean` | 262 | `AdaptedReadingBallSystem` | Hashim Ahmad | `centerAt`, `covers` (2/4) |
| `ExoticS4/Lib/Topology/CriticalValueCrossings.lean` | 266 | `Box` | √2 | `isOpen_J'` (1/11) |
| `ExoticS4/Lib/Topology/CurveRounding.lean` | 490 | `VertexChart` | √2 | `map_p` (1/8) |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 327 | `FibreLinearizationData` | Hashim Ahmad | `isOpen_V`, `V_subset_U`, `pairwise_disjoint_V`, `a_pos`, `b_pos`, `linear_range_subset` (6/15) |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 1004 | `SupportedBallMotionData` | Hashim Ahmad | `isCompact_L`, `L_subset_U`, `apply_ref`, `apply_of_notMem` (4/9) |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 1433 | `NeatEmbeddingInwardFields` | Hashim Ahmad | `smooth_v`, `inward_v` (2/7) |
| `ExoticS4/Lib/Topology/PositiveInputJetCollarAssembly.lean` | 1623 | `RoundedCircleResult` | Hashim Ahmad | `isEmbedding_d`, `smooth_d`, `immersed_d`, `stage_embedding` (4/7) |
| `ExoticS4/Paper/Characters/DoubleTwistMatchingRigidityAssembly.lean` | 299 | `SquarefreeDiscriminantWitness` | Hashim Ahmad | `g_ne_zero`, `chebC_degree` (2/6) |
| `ExoticS4/Paper/Characters/DoubleTwistMatchingRigidityAssembly.lean` | 362 | `DoubleTwistCurveDiscriminantPackage` | Hashim Ahmad | `to_curve`, `realize_point`, `squarefree_model_point`, `remaining_constant` (4/7) |
| `ExoticS4/Paper/Characters/DoubleTwistMatchingRigidityAssembly.lean` | 610 | `AbelianSpecializationRealization` | Hashim Ahmad | `commutator_ne_two` (1/11) |
| `ExoticS4/Paper/Characters/DoubleTwistMatchingRigidityAssembly.lean` | 701 | `DoubleTwistGenericSpecializationPackage` | Hashim Ahmad | `transcendental_param`, `meridian_sq_transcendental`, `longitude_transcendental`, `exists_generic_representation`, `realize_branch` (5/8) |
| `ExoticS4/Paper/Characters/MatchedExternalCharacterRigidityAssembly.lean` | 346 | `DoubleTwistLongitudeWitness` | Hashim Ahmad | `rel` (1/6) |
| `ExoticS4/Paper/Characters/MatchedExternalCharacterRigidityAssembly.lean` | 561 | `TraceCompanionLongitudeDensityPackage` | Hashim Ahmad | `longitude_param` (1/4) |
| `ExoticS4/Paper/Characters/MatchedExternalCharacterRigidityAssembly.lean` | 1805 | `MatchedExternalCharacterRigidityMaster` | Hashim Ahmad | `satellite_coherence` (1/5) |
| `ExoticS4/Paper/Heart/PageSupportAssembly.lean` | 445 | `CubeCrossingStep` | Hashim Ahmad | `d'`, `g'` (2/36) |
| `ExoticS4/Paper/HomotopySphere/DifferentialTopologyRetractAssembly.lean` | 1432 | `CompatibleAtlasPackage` | Hashim Ahmad | `covers`, `all_isSmooth` (2/5) |
| `ExoticS4/Paper/HomotopySphere/SimplexHomotopyGroupAssembly.lean` | 85 | `ShellRelationHom` | Hashim Ahmad | `map_zero'`, `map_rel'` (2/3) |
| `ExoticS4/Paper/Manifold/AEndFramedIsotopyAssembly.lean` | 594 | `AEndDiskTransportData` | Hashim Ahmad | `R_gt_four`, `centerRadius_gt_four`, `at_zero_s`, `at_zero_t`, `disk_bound`, `center_sep`, `center_bound` (7/12) |
| `ExoticS4/Paper/Manifold/AEndFramedIsotopyAssembly.lean` | 1124 | `AEndFiberFlowPackage` | Hashim Ahmad | `at_zero` (1/4) |

3. **Output-only summary bundles**: 268 additional structures (all by `ahmadhashi`, typically
   named `*MasterPackage`, `*MasterCertificate`, `*MasterAssembly`, `*AxiomVerification`)
   are constructed solely as output containers bundling already-proved theorems from
   pre-existing files and are never consumed as inputs by any theorem. They add substantial
   compilation weight (180 of `ahmadhashi`'s 231 files exceed the 1000-line guideline, up to
   3810 lines in `PageLocalizationAssembly.lean`) without advancing the dependency chain of
   `ExoticS4/Main.lean`.

## 5. Duplicates of Material Already on `main`

Several merged outside PRs (primarily from `saforem2`, `karimrvm`, and `ahmadhashi`)
duplicate definitions and lemmas already on `main` or duplicate each other:

1. **Match matrices and polygon torsion (`ExoticS4/Lib/Algebra/MatchTorsion.lean`)**:
   `saforem2` (#1635) defines `matchT`, `matchT_two_one_sq`, `matchT_one_two_sq`,
   `matchT_one_cube`, `matchT_zero_sq`, duplicating pre-existing `matchMatrix`,
   `matchMatrix_two_one_sq`, `matchMatrix_one_two_sq`, `matchMatrix_one_cube`,
   `matchMatrix_zero_sq` in `ExoticS4/Lib/Algebra/Trace.lean`.
2. **Trace-form nondegeneracy (`TraceFormRadical.lean` vs `Gram.lean`)**:
   `saforem2` (#1641) adds `ExoticS4/Lib/Algebra/TraceFormRadical.lean` proving
   `eq_zero_of_forall_trace_mul_eq_zero`, duplicating `ExoticS4/Lib/Algebra/Gram.lean`
   (#1626, also `saforem2`).
3. **Sector idempotents and square-root extensions**:
   `ExoticS4/Lib/Algebra/SectorIdempotents.lean` (`saforem2`, #1613) duplicates the
   orthogonal idempotent calculus `(1 ± u)/2` of `ExoticS4/Lib/Algebra/SignIdempotents.lean`
   (`karimrvm`, #1530). Similarly, `SquareSplit.lean` (#1611) and `SquareRootIntegral.lean`
   (#1634) (`saforem2`) overlap pre-existing `SquareRootExtension.lean` and
   `MultiSquareRootExtension.lean`, while `SquareRootSectorSeparabilityAssembly.lean`
   (`ahmadhashi`, 2390 lines) re-wraps all of them.
4. **Interface charge and Proposition 5.2 torsion**:
   `karimrvm` added `ChargeTorsion.lean` (#1428), `PageChargeTorsion.lean` (#1433), and
   `ChargeRecipients.lean` (#1516); `saforem2` independently added `PageTorsionSum.lean`
   (#1647), `GammaTorsion.lean` (#1669), `MatchLattice.lean` (#1670), `SignCharge.lean`
   (#1720), and `ChargeStructure.lean` (#1721), overlapping both `karimrvm`'s files and
   pre-existing `ExoticS4/Paper/NeutralSewing/InterfaceCharge.lean`.
5. **`SL₂` trace / Fricke identities**:
   `ExoticS4/Lib/Algebra/Fricke.lean` (`saforem2`, #1622) and
   `ExoticS4/Lib/Algebra/SurfaceTraceIdentities.lean` (`ahmadhashi`) overlap pre-existing
   `ExoticS4/Paper/Characters/Trace.lean` and `ExoticS4/Lib/Algebra/Trace.lean`.
6. **`SL₂` adjoint representation irreducibility and Burnside**:
   `ExoticS4/Lib/Algebra/AdjointSL2.lean` (`ahmadhashi`) overlaps
   `AdjointAbsoluteIrreducibility.lean` (#1761) and `AdjointBurnside.lean` (#1784)
   (`saforem2`; note open PR #1879 also edits `AdjointBurnside.lean`).
7. **Radial lattice third cohomology**:
   `ExoticS4/Lib/Algebra/RadialAssociator.lean` (`saforem2`, #1731) overlaps
   `ExoticS4/Lib/Algebra/LatticeThirdCohomology.lean` (`ahmadhashi`).
8. **Five overlapping conditional detection endpoints**:
   `DetectionAssemblyWiring.lean`, `FullDetectionBridge.lean`,
   `GeometricCapRealizationBridge.lean`, `SeamModulesEndgameBridge.lean`, and
   `MarkedCollarSupportBridge.lean` (`ahmadhashi`) all wrap the existing
   `ExoticS4/Paper/Detection.lean` (`DetectionInputs` → `DetectionSetup` → `isEmpty_diffeo`).
   No files were deleted in this audit because open PRs (#1879, #1882, #1883, etc.) are
   actively referencing adjacent files.

## 6. Vacuous Definitions and Alignment with `paper-issues.md` and `astra-skeleton-review.md`

- **No vacuous `Prop := True` or empty-type exploits found**: scanning all 446 added Lean
  files found no trivial `SweepTheory` (`Word := Unit`, `width := 0`) or trivial
  `AnnularComparison` (`defect := k`) constructions exploiting the loopholes noted in
  `blueprint/astra-skeleton-review-2.md` items 1 and 3, and no `NarrowMarking` loophole
  constructions exploiting item 2.
- **Skeleton defects remain unclosed by the conditional assembly files**: the five
  conditional detection modules in Section 2.1 all inherit the existing skeleton interfaces
  (`KnotBarSphere`, `DerivedGluingTheory`, `SweepTheory`, `AnnularTheory`, `TorusCap`)
  without resolving the open geometric/interface items in `astra-skeleton-review-2.md`
  (items 1–6: constructing the actual smooth 4-manifold and marked fundamental group,
  identifying Khovanov skein lasagna modules with the geometric filling quotient, fixing
  `TorusCap` singular derivatives, constructing non-trivial sweeps, and closing the
  ordinary-to-localized page comparison).
- **Alignment with `blueprint/paper-issues.md`**:
  - Outside edits to `blueprint/paper-issues.md` (5 commits by `sqrt-of-2` updating
    `PI-001c`, 2 commits by `saforem2` updating `PI-058`) were checked and are accurate,
    leaving open items explicitly marked open.
  - Several `ahmadhashi` assembly docstrings (`FramedCollarOperadAssembly.lean`,
    `PolarBlowupShellMotionAssembly.lean`, `SignedDiskComparisonBridge.lean`,
    `DetectionAssemblyWiring.lean`, `FullDetectionBridge.lean`) originally used
    "unconditional" or "end-to-end" wording over topics that `blueprint/paper-issues.md`
    tracks as open gaps (`PI-002`, `PI-004`, `PI-005`, `PI-005a`, `PI-005x`, `PI-006`,
    `PI-009`, `PI-015`, `PI-023`). In Lean code, those files do not contradict
    `paper-issues.md`—each open geometric step is taken as a hypothesis field in an input
    structure—so the defect was docstring overclaiming rather than a false Lean statement.
  - No new paper errors were found in this audit; `blueprint/paper-issues.md` required no
    new rows.
