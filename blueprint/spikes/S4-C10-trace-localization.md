# C9/C10 geometric trace-localization inputs

Worker: `k-c10-trace-localization`. Base: PR #1920; volume-cycle construction: [#1949](https://github.com/kim-em/exotic-s4/pull/1949); removal of unused trace inputs: [#1956](https://github.com/kim-em/exotic-s4/pull/1956); volume identities: [#1960](https://github.com/kim-em/exotic-s4/pull/1960). Scope: the C9/C10 fields of
`ReducedDetectionInputs`, excluding C6/C7/C8 and Section 11.

## Constructed inputs

[`DGCat.SectorSplitting.volume`](../../ExoticS4/Lib/Homological/DGCat/SectorVolume.lean) constructs a closed endomorphism of bidegree `(0,0)`
from the supplied splitting. Its two projections are `+id` and `-id` on cohomology;
`volume_proj` supplies the boundary equations used by `PolygonSectorData`.
`volume_class_unique` proves that any class with those projections equals this class.
[`volumeClass_central`, `volumeClass_square` and `volume_square_boundary`](../../ExoticS4/Lib/Homological/DGCat/SectorVolumeIdentities.lean)
prove centrality, square one on cohomology, and a primitive for the difference of
the square of the chosen cycle and the identity. These statements still presuppose
the compatible dg sector decomposition.
[`CleavedPolygonPackage.withSectors`](../../ExoticS4/Paper/Handles/CleavedSectorVolume.lean) consumes the construction, removing the four separate
volume-cycle fields from `ReducedDetectionInputs`. This does not construct the splitting
or identify its signs with the geometric sheets: that comparison is still
`CylinderMarking.volume_eq` (X 6370–6379, 6498–6523, 8081–8087).

## Removed trace-comparison obligation

All eight inputs of `ReducedTraceLocalization` were previously propagated into
`DetectionSetup.traceLocalization`, but no detection theorem used any projection of that
record. The only dependent theorems identified its stored projections by `rfl`.
The scalar nonconstancy and power independence use `PolygonModule.t_nonconstant` and
`t_transcendental` on the explicit matched scalar ring; the cap calculation uses
`GeometricModules.polygon` and its scalar normalization. Consequently the trace record
has been removed from the detection inputs and their wrappers. `PolygonTraceLocalization`,
`ofMatchedArcs`, and the standalone `MatchedArcTraceData` comparison remain available
independently. Removing an unused obligation does not prove the comparison.

## Remaining geometric constructions

The source interfaces are [the cleaved package](../../ExoticS4/Paper/Handles/CleavedPolygonAssembly.lean),
[cleaved exterior-module comparisons](../../ExoticS4/Paper/PageEstimate/Interfaces.lean),
[sector decompositions](../../ExoticS4/Lib/Homological/Survival.lean),
[geometric modules](../../ExoticS4/Paper/GeometricDetectionModules.lean) and
[the independent trace comparison](../../ExoticS4/Paper/DetectionComparison.lean).

| Named input | Mathematical content still required | Paper X |
| --- | --- | --- |
| `CleavedPolygonPackage.annular`, `.annularTie` | The annular dg category for the same disk theory and the meridional-cut quasi-isomorphism, retaining its grading and module actions. This is C9 and is also required by C10. | 1752–1760; 3883–4929 |
| `.classicalToHandle`, `.handlePositive` | The geometric handle map with its two filtered coefficient actions and their relative bounds. The ring `SH` is still abstract data. | 5155–5174, 5388–5393, 6417–6423 |
| `.jetToSlot`, `.thm_8_5_1`, `.classicalToSeam`, `.thm_8_5_2`, `.boundary`, `.boundaryFirstJet` | The slot and pants scalar maps, the placed cuff maps and the central boundary-sewing comparisons, including the prescribed first jets. | 5454–5487, 5551–5561 |
| `.Rcab`, `.cableCounit` | The actual cable module over its two ordered leg coefficient algebras and the localized pointed counit filtration. The existing theorem derives Proposition 9.3 once this comparison is supplied. | 5840–6010 |
| `.matchedActive`, `.matchedTests`, `.orderZeroDomain`, `.exteriorMinor_mem` | Active constants from the fixed pin, compatible ordinary denominators nonzero there, integrality of the selected order-zero component and an inverted Jacobian minor. The all-order Koszul calculation and domain transfer are already proved for these inputs. | 6076–6177 |
| `.ordinaryCleaved`, `.finalCleaved`, the strict jet functors and relative bounds | The geometric excision comparison with the cleaved derived tensor, as a span of exterior-module quasi-isomorphisms, and the bounds after restriction to the joint jet algebra. | 6401–6441 |
| `.v0`, `.v0_cone_cohGE` | The pointed length-zero comparison and connectivity of its cofiber, from the polygon unit and positive handle terms. Existing theorems then prove the scalar injection. | 6441–6453 |
| `c10Sectors` | A compatible dg decomposition of the actual localized algebra and both endpoint modules into volume eigensectors. The algebraic cycle constructed above presupposes this decomposition. | 6370–6379; 8039–8094 |
| `GeometricModules.cylinders` | The eight core and eleven slot disk cuts, their ordinary coefficient evaluations, attachment to the original page and identification of the common normalized volume. The signed disk theorem compares the supplied cuts but does not construct their exteriors. | 6498–6523; 8096–8127 |
| `.collar`, `.pasting`, `.caps`, `.empty` | The framed cap-to-slot slide with its two coefficient identities, the pointed right and left localization maps, and normalization of the empty cap. These yield the cap pairing and all powers. | 8162–8173 |
| Optional trace comparison: trace functions, polygon matching, projective holonomy and pin evaluation | A comparison between the explicit order-zero matched coordinate ring and the characters of the actual bar groups. The five inputs are not implied by arbitrary `matchedActive` or by Koszul discreteness. | 6082–6089, 6102–6146 |
| Optional trace comparison: first-jet slot action | Compatibility of slot insertions with the joint match scalar action on the length-zero cleaved module. It concerns first jets, whereas the geometric volume cuts use order-zero squared traces. | 6077–6082, 6404–6416 |

The first ten rows are inputs to the detection assembly; the last two describe the
independent trace-comparison construction and are no longer detection obligations.
This report adds no Lean hypotheses or admissions. In particular it does not introduce a second copy of
`GeometricModules` or add an integral-comparison field that the assembly would discard.

## Paper check and obstruction

No new contradiction in Sections 9–10 was established. The outstanding comparisons are
already recorded in [the paper-issues ledger](../paper-issues.md) as PI-084 (X 5844–5901, 5975–6010), PI-086 (6090–6177), PI-088
(6401, 6417–6432), PI-089 (6480–6481, 6498–6523) and PI-095 (8039–8087).
The sector-cycle construction does not resolve the central-lift problem in PI-095.
The scalar injection in Theorem 10.6 remains conditional on the actual exterior-module
excision maps and their scalar actions; a quasi-isomorphism of bare complexes would not
suffice (PI-088). The optional first-jet action cannot be inferred by replacing it with the
order-zero volume-slot calculation.

The remaining obstruction to a joint C9/C10 witness is the construction of the actual
annular/cleaved coefficient comparisons, their module actions, and compatible
sector decomposition. Neither a scalar-ring calculation nor a choice of homogeneous
volume representative supplies these geometric maps. The assumptions must stay explicit
until those maps and their compatibility are constructed.
