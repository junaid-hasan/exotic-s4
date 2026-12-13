# Audit of conditional detection-input packages (node C11)

This note audits five conditional assembly packages merged onto `main` against `DetectionInputs G` ([`ExoticS4/Paper/Detection.lean`](../../ExoticS4/Paper/Detection.lean)) and the remaining `sorry` in `exists_detectionSetup` (`Detection.lean:212`):

1. `ExoticS4/Paper/DetectionAssemblyWiring.lean` (`CubePageEstimateData`, `CubeDetectionInputs`, `SplitPresentationGluingInputs`, `AnnularAssemblyInputs`, `AssembledDetectionInputs`)
2. `ExoticS4/Paper/FullDetectionBridge.lean` (`C3GluingSource`, `EulerCoveredDetectionManifold`, `SatellitePinData`, `WidthRegularizationWitness`, `AnnularHeartPackage`, `CleavedSectorData`, `MatchedArcTraceData`, `FullDetectionPackage`)
3. `ExoticS4/Paper/GeometricCapRealizationBridge.lean` (`FramedCapRealizationData`, `IntegralCylinderReduction`, `FramedCapDetectionInputs`, `FramedCapFullDetectionPackage`)
4. `ExoticS4/Paper/SeamModulesEndgameBridge.lean` (`BankPageData`, `IntegralSheetExtension`, `BankReadingModulesData`, `BallComparisonData`, `SeamEndgameInputs`, `TorusBallCompression`)
5. `ExoticS4/Paper/PageEstimate/MarkedCollarSupportBridge.lean` (`CollarCapAdjunction`, `CollarCubePageData`, `CollarDetectionInputs`, `IntersectionSupport.ofParallelCollar`, `thm_11_1_of_parallelCollarBounds`)

Paper line references are one-based in the shared text extracts: **X** is *Exotic four-spheres detected by Khovanov homology* and **F** is *Gluing, sweep operators and skein width in dimension four*.

## 1. Baseline: what `DetectionInputs G` currently asks for

Given a derived gluing theory `G : DerivedGluingTheory ℂ` from `exists_derivedGluingTheory ℂ` (node C3; F Sections 1–2), `DetectionInputs G` (`Detection.lean:151–174`) takes 11 fields covering nodes C6–C11:

| Field | Node | Mathematical content (Paper X) |
| --- | --- | --- |
| `c6 : DetectionManifold` | C6 | Distinct primes `p₁, p₂ ≥ 5`, a smooth homotopy 4-sphere `KnotBarSphere p₁ p₂` with 4 framed torus caps, 3 placed bars, and `eulerChar4 X = 2` (X 815–963, 1103–1116), plus `SphereGroupMarking` identifying the cap exterior fundamental group with `F₄` on the 4 meridians and the bar groups with `satelliteBarGroups p₁ p₂`. |
| `c7 : DetectionPin (k := ℂ) c6` | C7 | An affine-rigid `MatchedPin ℂ` on the 3 bar groups, narrow Heegaard/pants markings with multiplicatively independent cuff eigenvalue ratios, `pin_bar` matching the placed bar spaces, and based representatives of the page loops (`BasedPageLoops`, X 1330–1468, 1998–2004). |
| `c8 : DetectionVacuum G c6 c7` | C8 | `ordinary : RationalFillingComparison G.lasagna c6.sphere` (scalar extension from `ℚ` to `ℂ` on fillings, X 273–280), `sewing : VacuumSewing G c6.sphere c7.pin` (width-zero localization and vacuum sewing, X 1984–2028), and `pageSewing : DetectionPageSewing` (three-page refinement with cap-supported lifts, X 8164–8169). |
| `c9`, `c9Comparison` | C9 | The annular dg category `AnnularTheory ℂ` for `S¹ × D²` and its meridional self-cut comparison `AnnularComparison G.gl2 c9` (X 1752–1760, 3883–4929). |
| `c10Sector`, `c10Annular`, `c10Comparison` | C10 | `PolygonSectorData c8.sewing` (handle/slot/cable strictness, matched-arc scalar ring `A_f`, cleaved bar skeleta, and sign-sector projection `N_f^±`, `K_f^±`; X 5155–6523), tied to `c9` and `c9Comparison`. (Note: `c10Sector` already carries `annular` and `annularTie`, so `c9`, `c9Comparison`, `c10Annular`, `c10Comparison` are merely an explicit projection of fields already inside `c10Sector`.) |
| `c10Markings` | C10 | `SeamVolume.GeometricModules c10Sector`: horizontal disk cuts for the 8 seam cores and 11 slots, ordinary handle/cable/slot evaluations, horizontal page attachment, framed cap-0-to-slot collar slide, and pointed final cap maps (X 6498–6523, 8096–8127, 8162–8173). Discharges both `+`-sector signs and the cap intertwining square. |
| `c10Trace` | C10 | `PolygonTraceLocalization c10Markings.polygon`: identification of the ordinary and first-jet matched-arc coordinate rings with the localized polygon trace operators (X 6090–6177). |
| `c11Estimates` | C11 | `PageEstimateData c10Markings.polygon`: the omitted-seam algebra `R'_o`, placed four-holed page geometry `pageGeometry`, truncated-test support bounds `pageTests : PageTestModel pageGeometry` (Sections 11.2–11.6), counit cell resolutions `resK` and `resCone` (Lemma 11.2, X 6840–6870), first-jet localization comparison `markedLocalization` (X 7624–7632), and sectorwise diagram (13.1) (X 7979–8094). |

All downstream theorems in `Detection.lean` (`toFin_torusClass`, `localized_pair`, `torus_detection`, `torusPairs_linearIndependent`, `rational_torusPairs_linearIndependent`, `isEmpty_diffeo`) and `Main.lean` (`exists_exotic_sphere`, `smooth_poincare_dimension_four_false`) are proved unconditionally from `DetectionSetup G`.

## 2. Summary verdict across the five packages

| Package / Structure | Relation to `DetectionInputs G` | Verdict |
| --- | --- | --- |
| `DetectionAssemblyWiring.CubePageEstimateData` / `CubeDetectionInputs` | Refines `PageEstimateData.pageTests` using `CubeSupportInputs` (`SurgeryCubeFiltration` + `SwitchedSurgeryCube` + socle map) over a chain-nonpositive `R3o`. | **Genuine partial reduction** of C11 (`CrossingStep` and `TubeReduction`), with one caveat on chain-level vs cohomological nonpositivity of `R3o` (§3.1). |
| `DetectionAssemblyWiring.SplitPresentationGluingInputs` | Targets C3 (`DerivedGluingTheory`), not `DetectionInputs G`. | **Out of scope for `DetectionInputs G`** (genuine partial decomposition of C3 for arity `n ≤ 1`). |
| `DetectionAssemblyWiring.AnnularAssemblyInputs` | Targets `c9`/`c9Comparison` via `Prop72AnnularPackage` and `BoundedHeartRealizationCompat`. | **Do not use.** Two severe obstructions: uninstantiated triangulated/preadditive typeclasses on `DerivedRightModules`, and `PureLabelCutTensorModel` is as strong as the conclusion for higher-weight irreducibles (§3.2). |
| `DetectionAssemblyWiring.AssembledDetectionInputs` | Bundles the above and adds an **unconsumed** field `c8PageEnd : ∀ b r, c8.pageSewing.PageEndComparison b r`. | **Do not use** (unconsumed obligation + inherits `AnnularAssemblyInputs` defects). |
| `FullDetectionBridge.EulerCoveredDetectionManifold` | Replaces `KnotBarSphere.euler : eulerChar4 X = 2` with an iterated Mayer–Vietoris open cover `KnotBarEulerCover X` (X 705–715, 889–907). | **Genuine (small) reduction** of one `Prop` field of C6. |
| `FullDetectionBridge.SatellitePinData` | Transports a supplied `MatchedPinData ℂ` and `AffineRigid` from `satelliteBarGroups` to `m.sphere.bars`. | **Superseded on `main`** by `ComplexRigidPin.lean`, which unconditionally constructs `(p₁, p₂)` and a rigid complex `MatchedPinData ℂ`, eliminating `pinData` and `affineRigid` completely (§3.3). |
| `FullDetectionBridge.WidthRegularizationWitness` | Added as `c8WidthReg` in `FullDetectionPackage`; **never consumed** by `toDetectionInputs` or `toSetup` (`VacuumSewing` already requires `signedWidthTests`). | **Do not use** (unconsumed duplicate obligation). |
| `FullDetectionBridge.AnnularHeartPackage` + `VanishingWitness` | Wraps `Prop72AnnularPackage`, adds an **unconsumed** `traceComparison : MatchingDiskTraceComparison`, and allows `BoundedHeartRealizationCompat`. | **Do not use** (unconsumed obligation + `Prop72AnnularPackage` defect). |
| `FullDetectionBridge` (`CleavedPolygonPackage` + `CleavedSectorData` + `MatchedArcTraceData`) | Re-wraps `CleavedPolygonPackage` and `PolygonTraceLocalization.ofMatchedArcs` (already on `main` in `Handles/CleavedPolygonAssembly.lean`). | **Genuine reduction** of C10 (`afDomain`, `thm_10_6_N`, `word`, `skel`, `v0_lowest` in `PolygonData`; 9 of 15 fields of `PolygonTraceLocalization`). Use `CleavedPolygonAssembly.lean` directly. |
| `FullDetectionBridge.FullDetectionPackage` | Bundles all of the above (including unconsumed `c8WidthReg`, `c9.traceComparison`, and defective `AnnularHeartPackage`). | **Do not use as a whole.** |
| `GeometricCapRealizationBridge.FramedCapRealizationData` / `FramedCapDetectionInputs` | Literal 1-to-1 flattened copy of `SeamVolume.GeometricModules` (`ofGeometricModules_toGeometricModules : rfl`). | **Zero reduction. Do not use.** |
| `GeometricCapRealizationBridge.FramedCapFullDetectionPackage` | Adds an **unconsumed** field `c10IntegralReduction : IntegralCylinderReduction`. | **Do not use** (unconsumed obligation). |
| `SeamModulesEndgameBridge.BallComparisonData` | Wraps `RationalFillingComparison.ofBallComparison` (already on `main` in `DetectionRationalFillings.lean`), discharging `fillings` and `filling_eq` via `Skein.lift`. | **Genuine reduction** of `c8.ordinary` (6 fields → 4). Use `RationalFillingComparison.ofBallComparison` directly. |
| `SeamModulesEndgameBridge.BankPageData` / `BankReadingModulesData` / `SeamEndgameInputs` | `BankPageData` takes all 9 fields of `HorizontalPage` plus extra relative-category factorization data (`MarkedBanks`, `BankSheetReading`); `BankReadingModulesData` also adds an **unconsumed** `integral : IntegralSheetExtension`. | **Do not use** (strictly stronger input + unconsumed obligation). |
| `SeamModulesEndgameBridge.TorusBallCompression` | Proves `IsEmpty (D.sphere.X.Diffeo standardS4)` over `ℂ` directly from `D.torus_detection` and `Skein.exists_mk_eq_smul_mk_empty`, bypassing `LasagnaTheory.invariance`, `sphere_rank`, and rational descent. | **Valid alternative endgame**, but does not reduce `DetectionInputs G` while `DetectionSetup` retains `ordinary : RationalFillingComparison` and `Main.lean` is fixed (§3.5). |
| `MarkedCollarSupportBridge.CollarCubePageData` / `CollarDetectionInputs` | Wraps `CubePageEstimateData` and adds 3 **completely discarded** fields (`collar`, `emptyStrips`, `capAdjunction`). | **Do not use** (zero reduction; adds unconsumed obligations). |
| `MarkedCollarSupportBridge.IntersectionSupport.ofParallelCollar` & `thm_11_1_of_parallelCollarBounds` | Takes an `IntersectionSupport` on a strictly larger support predicate (which already proves `nonnegative`, discharging `small` and `large` vacuously) or takes the conclusion `(barTensor (T.upperTruncation n) (labelParallelTest l)).CohGE 0` directly as a hypothesis. | **Hypothesis as strong as conclusion. Do not use** (§3.6). |

## 3. Detailed mathematical findings

### 3.1. Section 11 page estimates: `CubeSupportInputs` vs `SupportInputs` vs `PageTestModel`

On `main`, `PageEstimate/TestModel.lean` and `Heart/PageInputs.lean` already prove:
- `PageTestModel.ofSupportInputs` (`PageEstimate/SupportDerivation.lean`): derives `PageTestModel pageGeometry` from `hR : R3o.NonpositiveHomological` and `SupportInputs pageGeometry (T.upperTruncation hR n)` for all connective right `R3o`-modules `T` and all `n : ℕ`.
- `PageTestModel.relative_bound_of_hom_upper` (`PageEstimate/TestModel.lean:122`): derives the relative bound `∀ l, (pageGeometry.test l).HasRelativeBound 0` using only the weaker cohomological hypothesis `∀ a b, (R3o.Hom a b).CohHLE 0`, by passing to the canonical nonpositive dg model `R3o.nonpositiveModel` (X 6877–6885).

`CubeSupportInputs` (`Heart/PageSupportAssembly.lean`, wrapped by `DetectionAssemblyWiring.CubePageEstimateData`) genuinely refines two components of `SupportInputs`:
1. **Large-intersection crossing steps (`CrossingStep`, Section 11.6, X 6983–7068, 7565–7575):** replaces raw `BottomLayer`, `StackFactors`, and negative-fiber simple filtrations with a `SurgeryCubeFiltration` for the positive crossing stack, a `SwitchedSurgeryCube` for the fiber of the negative-stack projection, `QuantumSemiorthogonal`, and a `δ = 0`-injective socle map into the extracted bottom quantum layer `posCube.quantumLayer Q`. The quantum sorting theorem (`Heart/QuantumSorting.lean`) discharges the existence of the bottom-layer triangle.
2. **Exceptional-tube reduction (`TubeReduction`, Lemma 11.5, X 7113–7135):** replaces the raw map `proj : Hom X (L (n + 2))`, its nonvanishing `proj_ne`, and the power-filtration fields with a `SurgeryCubeFiltration` and a socle map nonzero on `id (L (n + 2))`, discharging `proj_ne` via `SimpleLabels.socle_injective_of_unit_ne_zero` and `BottomLayer.proj_cls_ne_zero`.

Two limitations remain in `CubePageEstimateData`:
- **Chain-level nonpositivity of `R3o`:** `CubePageEstimateData` requires `R3o.NonpositiveHomological` (zero chains in `h > 0`), whereas Paper X (lines 6878–6881) establishes only cohomological nonpositivity (`H^h = 0` for `h > 0`) and replaces `R'_o` by a quasi-isomorphic nonpositive dg model. Since `R3o` is an abstract field of `PageEstimateData`, choosing `R3o` to be that nonpositive model makes `R3o.NonpositiveHomological` satisfiable, though a cleaner Section 11 interface can also accept `∀ a b, (R3o.Hom a b).CohHLE 0` directly via `nonpositiveModelIncl`.
- **Uniformity in the right test module `T`:** `CubePageEstimateData.cubeInputs` quantifies `∀ T, T.CohGE 0 → ∀ n, CubeSupportInputs pageGeometry (T.upperTruncation hR n)`. While `UpperInputs` and `PassFamily` depend on `T` (via the tested shifts and bounded-above tests), the underlying page-category geometry (`ExactStacking`, `QuantumSemiorthogonal`, `SurgeryCubeFiltration`, `SwitchedSurgeryCube`, socle maps, and `FreeRetract`) is independent of `T` and `n`.

### 3.2. Annular assembly (`AnnularAssemblyInputs`, `Prop72AnnularPackage`, `BoundedHeartRealizationCompat`)

Two concrete obstructions rule out using `AnnularAssemblyInputs` (`DetectionAssemblyWiring.lean:557–830`) or `AnnularHeartPackage` (`FullDetectionBridge.lean:432–525`):

1. **Uninstantiated triangulated/preadditive typeclasses on `DerivedRightModules`.**
   In `ExoticS4/Lib/Annular/DerivedModules.lean:37`, `DGCat.DerivedRightModules C` is defined as `(rightModuleQuasiIso C).Localization`. Across the repository, it has only `Category` (from Mathlib's localization) and `HasShift ... ℤ` (constructed in `Lib/Annular/BoundedRealizationComparison.lean:122`). No instances of `HasZeroObject C.DerivedRightModules`, `Preadditive C.DerivedRightModules`, `∀ n, (shiftFunctor C.DerivedRightModules n).Additive`, or `Pretriangulated C.DerivedRightModules` exist anywhere in `ExoticS4`. Both `BoundedHeartRealizationCompat` and `AnnularAssemblyInputs` carry these four typeclasses as raw hypotheses. By contrast, `GradedRealizationCompat` (`Lib/Annular/RealizationAdjunction.lean`, already on `main`) discharges `CharacterLiftsVanish 2` (`AnnularComparisonPlacement.characterLiftsVanish_of_gradedRealization`) using only `DerivedRightModules` as a plain category with `derivedBidegShift`, without requiring any of the four missing typeclass instances.

2. **`PureLabelCutTensorModel` in `Prop72AnnularPackage` does not match the paper's proof of Proposition 7.2(2) and is as strong as the conclusion for irreducibles of weight `≥ 2`.**
   `Prop72AnnularPackage` (`PlanarHom/Prop7_2Assembly.lean:1487–1522`) requires:
   - `pureModel : ∀ a b, PureLabelCutTensorModel (Ann.Hom (pure a) (pure b))`
   - `pure_diag_rank : ∀ a, finrank ((trackTensor k (pureModel a a).tracks).Hdeg 0 0) = 1`
   - `pure_off_rank : ∀ a b, a ≠ b → finrank ((trackTensor k (pureModel a b).tracks).Hdeg 0 0) = 0`

   Unpacking `PureLabelCutTensorModel X` (`Prop7_2Assembly.lean:884–899`) and `PureLabelPaddingModel X` (`PureLabelPadding.lean:1830–1850`), it requires a chain of quasi-isomorphisms `X ≃_qi S ≃_qi P ≃_qi C` where `C` carries a full `CutComplexTensorModel k S_spine C A tracks`. By `CutComplexModel` (`PlanarHom/Recovery.lean:77–102`), `C` must have zero chains in `h > 0` and `δ < 0`, its `δ = 0` chains must be bijectively spanned by all crossingless-matching bar words `S_spine.Word`, and `C.Hdeg 0 0 ≃ C.deg 0 0 ≃ (trackTensor k tracks).Hdeg 0 0`.

   In Paper X (lines 4137–4201), this is **not** how Proposition 7.2(2) is proved for pure labels (irreducible `GL₂` representations `L(n, w)`):
   - The paper first contracts the adjacent-pair / short-arc padding resolution to identify `Hom(std, costd)` with the **quotient** `C_pow / K_pad` of the power-level cut complex by the padding subcomplexes (X 4178–4180). That quotient kills all matchings containing a short arc, so for `n ≥ 2` it is strictly smaller than `C_pow` (whose `(0, 0)` dimension is the Catalan number `C_n ≥ 2`, not `1`) and does **not** carry a `CutComplexModel` on the spine of the power.
   - The paper then deduces `δ = 0` concentration (`H^{h,-h} = 0` for `h ≠ 0`) and Kronecker-delta rank on `H^{0,0}` not by exhibiting a `CutComplexTensorModel` on the pure-label Hom, but by embedding/surjecting each pure label into/from a sum of tensor powers (X 4185–4201) so that `H^0_δ` injects into the power-level `H^0_δ`.

   Consequently, for `n ≥ 2` (such as `Sym² V`), `PureLabelCutTensorModel` cannot be instantiated by the paper's cut complex. It is technically satisfiable only by cheating via formality over a field: replacing `C` with the cohomology complex `H(X)` (zero differential) paired with a dummy spine (`E = Empty` on the diagonal so `S_spine.Word` has 1 element; an odd-foot spine `k e = 1` off the diagonal so `S_spine.Word` is empty). Constructing that artificial witness requires **already knowing** `CohHLE 0`, `CohGE 0`, `δ = 0` concentration at `(0, 0)`, and `finrank (Hdeg 0 0) = δ_{ab}`—the entire conclusion of Proposition 7.2(2).

   Note that the power-level half `CutComplexTensorRealization` (`coreModel`, `surfaceModel`) **is** mathematically faithful to Paper X lines 4035–4136 for matching boundary winding numbers (and trivially satisfied by an odd-foot empty-word spine when `coreWinding P ≠ coreWinding Q` and the Hom is acyclic).

### 3.3. C7 pins: `ComplexRigidPin.lean` supersedes `FullDetectionBridge.SatellitePinData`

`FullDetectionBridge.SatellitePinData` (`FullDetectionBridge.lean:255–349`) still asks the caller to supply `pinData : MatchedPinData ℂ (satelliteBarGroups ...)` and `affineRigid : pinData.AffineRigid`. However, `ExoticS4/Paper/Characters/ComplexRigidPin.lean` (already on `main`) proves unconditionally (`exists_two_prime_rigid_matchedPin_complex_rat`, lines 260–277, using the Steinitz transcendence-basis embedding `#TwoPrimePinField ≤ 𝔠`) that there exist distinct odd primes `5 ≤ p₁ < p₂` and a rigid, affine-rigid, realizable `pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)` directly over `ℂ`.

Combined with `DetectionPin.ofComplexTwoPrimePin` (`ComplexRigidPin.lean:342–352`), this **completely eliminates** `MatchedPinData` and `AffineRigid` from `DetectionInputs` for those primes: once `p₁, p₂` and `pin₀` are chosen unconditionally, C7 reduces strictly to:
- `marking : ∀ i, PlacedBarNarrowMarking (k := ℂ) m i ((pin₀.transport m.groups.bars.symm).ρ i)` (the Heegaard splitting, pants decomposition, and multiplicative independence of cuff eigenvalue ratios; Proposition 3.4, X 1456–1629).

`BasedPageLoops.ofMatchedPin` chooses `base` and `tail` automatically from connectedness of the
surface and connectedness and local path connectedness of the marked bar (X 1998–2004).
`ReducedDetectionPin.toDetectionPin` consumes this construction, so basing adds no remaining input.

Note on the quantifier order: fixing `(p₁, p₂, pin₀)` *before* constructing `m : DetectionManifold` is faithful to the paper (X 1103–1116, 1330–1468), provided `p₁, p₂` can be chosen arbitrarily large if any later prime exclusion is needed (`exists_two_prime_rigid_matchedPin_complex_rat N P hP` already allows arbitrary `N` and arbitrary nonzero peripheral polynomial `P`, and `exists_detectionSetup` works in characteristic zero over `ℂ` where no finite-characteristic prime exclusion is required).

### 3.4. C10 polygon & seam-volume modules (`CleavedPolygonPackage`, `GeometricCapRealizationBridge`, `SeamModulesEndgameBridge`)

- **Genuine reductions already on `main`:**
  1. `CleavedPolygonPackage` (`Handles/CleavedPolygonAssembly.lean`) discharges 8 fields of `PolygonData` (`afDomain`, `thm_10_6_N`, `word`, `word_cohGE`, `skel`, `skel_zero`, `skel_layer`, `v0_lowest`) from `OrderZeroRing` integrality, `exteriorMinorTest` membership, `CleavedPolygonModel`, strict jet functors, and `v0_cone_cohGE` (X 6076–6449).
  2. `PolygonTraceLocalization.ofMatchedArcs` (`Handles/CleavedPolygonAssembly.lean`) discharges 9 of the 15 fields of `PolygonTraceLocalization` (`chart`, `arcs`, `polygonTrace`, `arc`, `universal`, `arcToFinal`, `tower`, `localization`, `trace_eq`) from `OrderZeroRing` and `orderZeroUniversalArc` (X 6090–6177).
  3. `RationalFillingComparison.ofBallComparison` (`DetectionRationalFillings.lean`) discharges `fillings` and `filling_eq` of `c8.ordinary` from the ball-level scalar-extension comparison `label`, `label_grade`, `ball_eq` via `Skein.lift` (X 273–280; F 199–210).
- **Non-reductions and unconsumed obligations:**
  1. `GeometricCapRealizationBridge.FramedCapRealizationData` is a definitional 1-to-1 flattening of `SeamVolume.GeometricModules` (`rfl` round-trip). `FramedCapFullDetectionPackage` adds `c10IntegralReduction : IntegralCylinderReduction`, which is never consumed by `toDetectionInputs` or `toSetup`.
  2. `SeamModulesEndgameBridge.BankPageData` takes all 9 fields of `SeamVolume.HorizontalPage` (`SeamCylinderCuts.lean:348–364`) **plus** an additional relative-category factorization (`seam`, `collar`, `banks : MarkedBanks`, `bankReading : BankSheetReading`, from `DetectionSheetReading.lean`), so it requires strictly more input data than `HorizontalPage`. `BankReadingModulesData` additionally carries an unconsumed `integral : IntegralSheetExtension` field.

### 3.5. `SeamModulesEndgameBridge.TorusBallCompression`

`DetectionSetup.isEmpty_diffeo_of_ballCompression` (`SeamModulesEndgameBridge.lean:773–800`) observes that `Skein.exists_mk_eq_smul_mk_empty` (in `Lib/Lasagna/Skein.lean`) proves directly that any filling of `standardS4` is a scalar multiple of the empty filling over `ℂ`, so linear independence of the torus pairs over `ℂ` (`D.torusPairs_linearIndependent`) already yields `IsEmpty (D.sphere.X.Diffeo standardS4)` without invoking `LasagnaTheory.invariance`, `LasagnaTheory.sphere_rank`, or rational descent `D.ordinary`. However, `DetectionSetup` (and `DetectionGeometry`) still carries `ordinary : RationalFillingComparison` to support Theorem 1.1(1) over `ℚ` (`DetectionSetup.rational_torusPairs_linearIndependent`, X 273–280), so `TorusBallCompression` does not remove `c8.ordinary` from `DetectionInputs G` without narrowing `DetectionSetup`.

### 3.6. `MarkedCollarSupportBridge`: unconsumed fields and circular support bounds

`ExoticS4/Paper/PageEstimate/MarkedCollarSupportBridge.lean` has two fatal defects:
1. **Discarded fields:** `CollarCubePageData` (lines 895–945) takes a complete `cubeData : CubePageEstimateData M` together with three extra fields (`collar : MarkedPageCollar`, `emptyStrips`, `capAdjunction : CollarCapAdjunction`). Its reduction to `PageEstimateData` is literally `D.cubeData.toPageEstimateData`, ignoring all three new fields. `CollarDetectionInputs` inherits the exact same discarded fields.
2. **Hypotheses stronger than the conclusion:**
   - `IntersectionSupport.ofParallelCollar` (lines 793–807) and `IntersectionSupport.ofCapCoend` (lines 810–822) take `S : IntersectionSupport G.nodeInt (H.parallelSupport T)` (or `capCoendSupport`) as a hypothesis. Since `G.testedSupport T l h q → H.parallelSupport T l h q`, `S.nonnegative` already proves `0 ≤ h + q` on `G.testedSupport T`, and the constructors discharge the `small` and `large` induction steps **vacuously** (`absurd hn (not_lt.mpr (S.nonnegative ...))`).
   - `thm_11_1_of_parallelCollarBounds` (lines 824–857) and `thm_13_1_of_capCoendBounds` (lines 860–892) directly assume `∀ T, T.CohGE 0 → ∀ n l, (barTensor (T.upperTruncation hR n) (H.labelParallelTest l)).CohGE 0`—literally the full relative-bound conclusion on every truncated test and every label—as a hypothesis.

## 4. Recommended faithful reduction of `exists_detectionSetup`

Combining **only** the genuine, satisfiable, zero-unconsumed-obligation reductions identified above, `exists_detectionSetup` (`Detection.lean:209–213`) can be factored cleanly without adding any unconsumed obligations and without changing `ExoticS4/Main.lean` or `DetectionSetup`:

1. **C3 (unchanged):** obtain `G : DerivedGluingTheory ℂ` from `exists_derivedGluingTheory ℂ`.
2. **C7 pin algebra (unconditionally proved on `main`):** obtain `(p₁, p₂, hp₁, hp₂, pin₀)` with `5 ≤ p₁ < p₂`, `p₁.Prime`, `p₂.Prime`, `pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)`, and `pin₀.Rigid` from `Characters.exists_two_prime_rigid_matchedPin_complex_rat 5 1 one_ne_zero` (`ComplexRigidPin.lean`).
3. **Smallest faithful remaining input record `ReducedDetectionInputs G p₁ p₂ hp₁ hp₂ pin₀`:**
   - **C6 (`KnotBarSphere` minus `euler` + `SphereGroupMarking`):** smooth knot-bar 4-manifold on the fixed primes `(p₁, p₂)` with `KnotBarEulerCover` (discharging `eulerChar4 X = 2` via Mayer–Vietoris) and `SphereGroupMarking`.
   - **C7 (geometry only):** `PlacedBarNarrowMarking` for the transported complex pin `pin₀.transport groups.bars.symm`, with page basing supplied by `BasedPageLoops.ofMatchedPin`. `MatchedPinData`, `AffineRigid`, and `pin_bar` are completely discharged.
   - **C8 (`BallComparison` + `VacuumSewing` + `DetectionPageSewing`):** replaces `RationalFillingComparison` (6 fields) with `RationalFillingComparison.ofBallComparison`'s 4 ball-level fields (`rational`, `label`, `label_grade`, `ball_eq`).
   - **C9 + C10 (`CleavedPolygonPackage` + sector fields + `GeometricModules` + `ofMatchedArcs` trace fields):** replaces `PolygonData` with `CleavedPolygonPackage` (discharging `afDomain`, `thm_10_6_N`, `word`, `skel`, `v0_lowest`), keeps the 5 sector fields of `PolygonSectorData` (noting `c9`/`c9Comparison` are already projected from `c10Sector.annular`/`annularTie`), keeps `SeamVolume.GeometricModules` directly (without `FramedCapRealizationData` or `BankReadingModulesData`), and replaces `PolygonTraceLocalization` (15 fields) with the 6 non-algebraic inputs of `PolygonTraceLocalization.ofMatchedArcs`.
   - **C11 (`CubePageEstimateData`):** replaces `PageEstimateData.pageTests` with `nonpositiveR3o` + `CubeSupportInputs` (discharging `BottomLayer`, `StackFactors`, `TubeReduction.proj_ne`, and negative-fiber filtrations via `SurgeryCubeFiltration` and `SwitchedSurgeryCube`), while keeping `resK`, `resCone`, `markedLocalization`, and diagram (13.1).

The packages **excluded** from this reduction are `AnnularAssemblyInputs`, `AssembledDetectionInputs`, `FullDetectionPackage` (specifically `c8WidthReg`, `AnnularHeartPackage`, `VanishingWitness.boundedHeart`), `GeometricCapRealizationBridge` (`FramedCapRealizationData`, `IntegralCylinderReduction`), `SeamModulesEndgameBridge` (`BankPageData`, `BankReadingModulesData`, `SeamEndgameInputs`), and all of `MarkedCollarSupportBridge`.

## 5. High-leverage remaining proof targets

After refactoring `exists_detectionSetup` onto the genuine reduction above, the highest-value algebraic/homological proof targets inside C11 and Propositions 7.2–7.3 are:

1. **Section 11 (`PageEstimate/` and `Heart/`):**
   - Decouple the test-module-independent page-category geometry (`ExactStacking`, `QuantumSemiorthogonal`, `SurgeryCubeFiltration`, `SwitchedSurgeryCube`, socle maps) from the `∀ T n` quantifier in `CubeSupportInputs` / `SupportInputs`, and support cohomologically nonpositive `R3o` (`∀ a b, (R3o.Hom a b).CohHLE 0`) directly without forcing chain-level `R3o.NonpositiveHomological`.
   - Discharge the remaining combinatorial/homological pieces of Sections 11.2–11.6 (e.g., `UpperInputs` width-zero / sweep-cone lemmas, Lemma 11.3(1) `FreeRetract` consequences, and the Section 11.5 pass/closure shift arithmetic of X 7279–7468).
2. **Propositions 7.2 and 7.3 (`PlanarHom/` and `Heart/`):**
   - Replace the defective `PureLabelCutTensorModel` path for Proposition 7.2(2) with a faithful formalization of the paper's actual argument (X 4178–4201): quotient of the power-level cut complex by the padding subcomplexes for `CohHLE 0` and `CohGE 0`, combined with the embedding/surjection into/from sums of powers (`H^0_δ` injection) for `δ = 0` concentration, rank `δ_{ab}`, and Proposition 7.2(3) placement cofiber bounds on pure labels.
   - Advance Proposition 7.3 (`Heart/Statement.lean`, `Heart/ExactStacking` / collar-block retract arguments, X 4202–4315) from the heart sorting and simple-label machinery already on `main`.

## 6. Current status of `ReducedDetectionInputs` and remaining geometric inputs

Following the audit above, `exists_detectionSetup` in [`ExoticS4/Paper/Detection.lean`](../../ExoticS4/Paper/Detection.lean) has been refactored onto a single `sorry` for `Nonempty (ReducedDetectionInputs G₀ ...)` (PRs #1920, #1932, #1936, #1951, #1972, #1973, #1978, #1979), while Propositions 7.2(2)–(3) from powers (#1914) and Proposition 7.3 exact stacking from crossing resolutions (#1924) are proved independently. All downstream detection theorems in `Detection.lean` and `Main.lean` remain completely unchanged and unconditional given `DetectionSetup`.

### 6.1. What is now unconditionally discharged from `ReducedDetectionInputs`

| Node | Discharged fields / statements | Proved via (PRs) |
| --- | --- | --- |
| **C6** | Closed smooth 4-manifold `X`, four framed `TorusCap` embeddings `cap` and `cap_disjoint`, `bars := satelliteBarGroups p₁ p₂`, torus-knot companions `companion₁`/`companion₂`, free rank-4 fundamental group of the cap exterior at every basepoint (`exterior_free`, Theorem 2.2 transport), simple connectivity (`simplyConnected`, Proposition 2.3 via van Kampen), Euler characteristic `eulerChar4 X = 2` (eliminating `KnotBarEulerCover`), and **all twelve fields of `SphereGroupMarking`** (`odd₁`, `odd₂`, `bars`, `base`, `foot`, `tail`, `loop`, `torusPoint`, `radius`, `outside`, `normal_circle`, `basis`, `basis_eq`). | Cycle-free polygon-cap closure modules (`PolygonCapHelpers`, `PolygonCapRescale`, `PolygonCapSphereAssembly`) extracted from `KnotBarSphereAssembly.lean` + `normalClosure_freeGroupBasis` (#1978, #1979). |
| **C7** | Choice of distinct odd primes `5 ≤ p₁ < p₂`, the matched `SL₂(ℂ)` pin representation `pin₀ : MatchedPinData ℂ (satelliteBarGroups p₁ p₂)`, its affine rigidity `pin₀.AffineRigid`, and `pin_bar` matching the placed bar spaces. | Cycle-free `SL2BaseChange`, `MatchedPinTransport`, `ComplexPinData` extracted from `DetectionPinAssembly`/`ComplexRigidPin` (#1932, #1936). |
| **C8** | **All six fields of `ordinary : RationalFillingComparison`** (`rational`, `label`, `label_grade`, `ball_eq`, `fillings`, `filling_eq`) relating the rational and complex skein lasagna modules (X 273–280). | Scalar extension `DerivedGluingTheory.baseChange` from `G₀ : DerivedGluingTheory ℚ` to `ℂ` (`Lib/Homological/BaseChange`, `MultilinearBaseChange`, `Lib/Lasagna/BaseChange`, `Lib/Gl2/Tangle/{Foam,ReducedHom,Diagram,Movie}BaseChange`, `Lib/Gluing/BaseChange`) + `RationalFillingComparison.ofBaseChange` (#1951, #1972, #1973). |
| **C9/C10** | Duplicate `c9`/`c9Comparison` fields; 8 algebraic fields of `PolygonData` (`afDomain`, `thm_10_6_N`, `word`, `word_cohGE`, `skel`, `skel_zero`, `skel_layer`, `v0_lowest`); 9 of 15 algebraic fields of `PolygonTraceLocalization` (`chart`, `arcs`, `polygonTrace`, `arc`, `universal`, `arcToFinal`, `tower`, `localization`, `trace_eq`); both `+`-sector signs and the cap intertwining square (via `SeamVolume.GeometricModules`). | `CleavedPolygonPackage`, `PolygonTraceLocalization.ofMatchedArcs`, `SeamVolume.GeometricModules` (#1920). |
| **C11** | `PageEstimateData.pageTests : PageTestModel` on all bounded-above truncations. | `PageTestModel.ofSupportInputs` (#1920; plus `PageTestModel.ofHomUpper` in #1911). |

### 6.2. Remaining inputs in `ReducedDetectionInputs` (in plain mathematical terms)

Given the unconditionally obtained rational local gluing theory `G₀ : DerivedGluingTheory ℚ` (extended to `G₀.baseChange ℂ`), distinct odd primes `5 ≤ p₁ < p₂`, and affine-rigid complex pin `pin₀` on `satelliteBarGroups p₁ p₂`, the single remaining `sorry` asks for a compatible joint witness consisting of five geometric/homological components:

1. **C6 — Open knot-bar 4-manifold exterior and four-cap attaching collars (`ReducedDetectionManifold`, X 692–715, 815–963):**
   - An open, Hausdorff, path-connected smooth 4-manifold exterior `W` with rational singular Euler characteristic `χ(W) = 2` and one basepoint `base ∈ W`.
   - A rank-4 free basis `freeBasis` of `π₁(W, base)` (Theorem 2.2 at a single basepoint).
   - Four pairwise disjoint smooth annular polygon-cap collars `caps : PolygonCapClosureData W base freeBasis` with closed attaching graphs, a compact exterior core covering `W` together with the truncated caps, and based readings of the four positive cap meridians onto `freeBasis` up to conjugacy.
   - An orientation `o` and smooth separating cut `cutY` along `Y = ∂O` on the glued closed manifold `caps.closedManifold` placing all four caps strictly on the positive side of `cutY`.
   - Three smoothly embedded open handle bars `S¹ × H_i ↪ caps.closedManifold` on the bar side of `cutY` whose 3-manifold factors carry marked fundamental-group identifications with `satelliteBarGroups p₁ p₂`. (Note: `FourBarSphereAssembly.lean` builds the 4-bar exterior `W` from supplied bar pieces, proves `χ(W) = 2`, proves `π₁(W)` is free, identifies the polygon meridians with that basis when their subdivision and placement are supplied, and constructs the product bar `45` marking. This stack is now module-compatible below Detection. The satellite boundary/peripheral markings for `H₁₂, H₀₃`, their meridian-subdivision collars on `W`, and the separating cut `cutY` remain; see §6.3.)

2. **C7 — Narrow Heegaard/pants geometry on the placed bars (`ReducedDetectionPin`, X 1456–1629):**
   - For each of the three placed bars `i : Fin 3`, a `PlacedBarNarrowMarking` for the transported complex representation `pin₀.ρ i`: an embedded Heegaard surface of genus at least two, complete disk systems, a pants decomposition with the prescribed cuff words, and verification that the cuff holonomy eigenvalue ratios are multiplicatively independent modulo algebraic constants (Proposition 3.4).
   - Satellite bars may require stabilization (X 1459–1461). The boundary-parallel genus-two surface without stabilization is asserted for the product bar (X 1474–1475, 1619–1629).
   - Page basepoints and tails are now constructed by `BasedPageLoops.ofMatchedPin` and consumed by `ReducedDetectionPin.toDetectionPin`; they are no longer fields of `ReducedDetectionPin`.

3. **C8 — Vacuum sewing and three-page refinement (`ReducedDetectionVacuum`, X 1984–2028, 8164–8169):**
   - `sewing : VacuumSewing (G₀.baseChange ℂ) sphere pin`: the chosen closed evaluation on `(X, o, cutY)`, the width-zero localization `R` and modules `N, K` with vacuum cycle `kO`, slot algebras and functors, signed width tests, and the map `toClv` intertwining parallel torus-pair insertions.
   - `pageSewing : DetectionPageSewing`: the actual three-page refinement carrying cap-supported integral lifts (`CapLift.ofPolygonPairs sewing.eval`).

4. **C9 & C10 — Annular theory, cleaved polygon Koszul package, volume eigensectors, seam-volume geometric modules, and matched-arc trace specialization (`c10Cleaved`, `c10Sectors`, `c10Volume*`, `c10Markings`, `c10Trace`, X 1752–1760, 5155–6523, 8096–8127):**
   - `c10Cleaved : CleavedPolygonPackage`: the annular theory `AnnularTheory ℂ` and its meridional comparison `AnnularComparison` with `(G₀.baseChange ℂ).gl2`, strict handle/slot/cable/jet functors, integrality of the order-zero matched-arc coordinate ring `OrderZeroRing`, the cleaved polygon Koszul model, and `CohGE 0` of the `v₀`-cone.
   - `c10Sectors` and `c10Volume*`: the `±1` eigensector splitting `DGCat.SectorSplitting` of `Rf` and the closed `(0, 0)` seam-volume cycle acting as `±1` on the two sectors.
   - `c10Markings : SeamVolume.GeometricModules`: horizontal disk cuts for the 8 seam cores and 11 slots, ordinary handle/cable/slot evaluations, horizontal page attachment, framed cap-0-to-slot collar slide, and pointed final cap maps.
   - `c10Trace : ReducedTraceLocalization`: the 6 geometric/holonomy comparison maps tying `OrderZeroRing` squared traces to `GL₂`-holonomy representations, specializing to `pin.ρ`, and identifying the 11 first-jet slot classes and their action on matched scalars.

5. **C11 — Three-page dg model, Section 11 support inputs, counit cell resolutions, marked localization, and sectorwise diagram (13.1) (`ReducedPageEstimateData`, X 6741–7632, 7979–8094):**
   - The nonpositive three-page omitted-seam dg category `R3o` with vacuum lift `kO3`, forgetful functor to `S.R`, `pageGeometry : PageTestGeometry`, and `supportInputs` on bounded-above truncations (Sections 11.2–11.6).
   - Counit cell resolutions `resK` and `resCone` by `pageGeometry.test` (Lemma 11.2).
   - The localized three-page category `R3f`, strict lower-page category `Fp`, localization `loc3` inverting slot first jets with `markedLocalization`, and the axis/cuff/boundary-seam sewing chain `Fp → F₁ → F₁♯ → F₂ → … → sectors.alg χ` satisfying common sewing diagram (13.1).

### 6.3. Four-bar modules below Detection and the remaining C6 construction

The continuation by `v-c6-c7-assembly` converts the 121 non-module dependencies of
the four-bar Euler characteristic, smooth atlas, polygon words and meridian subdivision
to modules. `FourBarSphereAssembly.lean` now contains `FourBarClosedManifold`,
`FourBarClosedSphere`, `KnotBarSphere.ofFourBarClosed` and
`SphereGroupMarking.ofFourBarClosed` below `Detection.lean`. The existing
`DetectionManifold.ofFourBarClosed` constructor is available directly from Detection;
`KnotBarSphereAssembly.lean` preserves the previous import path. These are the same
conditional constructions and proofs, with no new admission.

This does not construct a witness of `ReducedDetectionManifold`. In particular:

- `KnotBar.Satellite.satelliteKnotBarPiece` still takes
  `SatellitePeripheralMarking` and `SatelliteBoundaryMarking`. The latter includes a
  smooth marked genus-two boundary with its full pants coordinates and the two based
  self-cuff identifications. The existing topological boundary comparison and local
  smooth cuff parametrizations do not themselves supply this record (X 857–898).
- `FourBarAttachment.polygonMeridianSubdivisionWithCoreConnectors` still
  takes the four collars and the geometric placement of every subdivided meridian
  arc. It proves the based group identities from those placements (X 658–715).
- `ClosedCutAndBarData` still takes the orientation, separating cut, cap signs and
  placed bar embeddings, together with their satellite peripheral identifications
  (X 457–462, 711–715, 857–963).

These are remaining formalization requirements, not newly identified errors in the
paper. In particular the conditional constructors must not be cited as proofs of
their own input data.

### 6.4. Page basing and the remaining C7 marking construction

`BasedPageLoops.ofMatchedPin` constructs the choices used at X 1998–2004 for every
`MatchedPin`: the surface is nonempty because it is connected, and the marked bar is
path connected because it is a connected manifold modeled on `ℂ × ℝ`.
`ReducedDetectionPin` now asks only for placed narrow markings. The choices of paths
are noncanonical, as permitted by the definition of the based loop tests; any later
sewing comparison still uses the resulting chosen pin and loops.

This does not construct `PlacedBarNarrowMarking`. The product-bar splitting
`ProductBar.roundedBarHeegaardSplitting` and the theta-trace independence results
are available separately, but must be compared on the same embedded pants and based
cuffs before they supply the marking. For the satellite bars, the stabilized
Heegaard splittings, complete disk systems, embedded pants, and realization of the
selected word matrices on those cuffs remain to be constructed. The cycle-face
independence theorems are conditional on matching these actual cuffs with the
certified words; whole-bar density and affine rigidity alone do not give that match.
These are the existing placement and full-component requirements recorded in
PI-040 (X 1445–1455, 1489–1522, 1567–1575, 1604–1629) and PI-042 (X 1595–1618).
No new paper error is asserted here. The correction from genus two to possibly
stabilized genus corrects the earlier continuation note, not Proposition 3.4.
