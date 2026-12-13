# C9 annular placement and graded realization

The remaining `sorry` in `Paper/AnnularClosure.lean` now asks for
`Nonempty (AnnularComparisonPlacement.{0, 1} k)`. It no longer asks separately
for `CharacterLiftsVanish 2`. This is still an open geometric construction,
not an existence theorem proved from the signed disk comparison.

In X 4325–4329, the heart realization is exact and preserves internal shifts.
`DefectRealization` now carries the two natural isomorphisms needed for the
adjunction calculation: cohomological shift `[1]` realizes as `[1]⟨0⟩`, and
rotation weight one realizes as `[2]⟨-2⟩` (X 3868–3871). The existing integer
induction in `RealizationAdjunction.lean` therefore applies to every realization,
via `DefectRealization.gradedCompat`. Signed empty-disk excision supplies
`End(1) = k`. Consequently `AnnularComparisonPlacement.characterLiftsVanish`
proves the vanishing for every nonzero perverse degree, and
`.vacuumSectionComparison` gives the all-degree derived-sections comparison of
X 4923–4929. Neither theorem requires another grading hypothesis.

The trivial rational representation is a bounded finite test by
`GradedArcCoordinates.unit_boundedFinite`. This is the degree-zero case of the
existing finite-comodule stalk construction, now placed before the defect
interface. The canonical-coordinate constructors use this proof directly.

The named constructions still required are the following. Every row is consumed
by the existing comparison assembly; none is a new admission.

| Construction | Existing interface and proved reductions | Remaining geometric input |
| --- | --- | --- |
| Annular core and surface categories | `AnnularCoreGeometry`; `Prop72AnnularCoreInputs` and `Prop72AnnularPackage.toAnnularCoreGeometry` derive the stated Hom bounds and label calculations from supplied tensor models | The actual solid-torus and surface dg categories, generation, seam localization, tensor models and geometric labels |
| Signed excision | `GeometricLabelCut`, `SignedCutPlacement`, `SignedCutOperations`, `SignedPowerExcision.MarkedExcision`; scalar normalization follows from marked empty-disk excision | The marked meridional cut and its full signed Hochschild comparison with physical gluing (X 1752–1765; F 262–266) |
| Heart | `PlacedHeartData.ordinaryHeart` constructs the represented symmetric heart from the local tests | The geometric extension category and the tensor and exchange comparisons on extensions (X 4202–4222, 4294–4314) |
| Reconstruction | `HeartReconstruction`; existing canonical graded arc coordinates and Hopf-coordinate transport in `AnnularHeartCoordinates.lean` | The tensor-automorphism action, moving-core comparisons and identification with arcs (X 4355–4922) |
| Realization defect | `DefectRealization`; its required grading comparisons now imply character-lift vanishing; rational unit compactness is proved | The actual enhanced exact realization and bounded-below right-adjoint value with its natural adjunction (X 4316–4353) |
| Projection formula | `DefectProjection` identifies the two-variable Hom comparison with tensoring by the same defect | The tensor model, natural projection comparison and unit compatibility (X 4330–4332) |
| Radial boundary | `RadialBoundary`; the existing flag, reflected-meridian and rounded-dot reductions apply | The marked radial geometric realization and its connecting line in this same defect cofiber (X 4673–4745) |

The shift and rotation comparisons are consequences of the paper's enhanced
exact graded realization, but are not by themselves exactness. No triangulated
or enriched realization is constructed here. The existing bounded-heart descent
results remain conditional on such a realization and compatible triangulated
structures on derived modules. In particular, this change does not claim that a
bare functor is exact or that the seven geometric constructions exist.

Paper check: no new mathematical contradiction was found in X 4325–4329 or
4923–4929. PI-072 remains open for the enhanced realization and the bounded-below
rational comparison. `ExoticS4/Main.lean` is unchanged; no admissions are added.

## Construction audit on main after #2030

Worker `p4-c9-annular-placement` checked main at `2cdeadec7` on 2026-12-13.
None of the seven constructions above has all of its inputs constructed on
this revision. In particular, the existence hypothesis in
[`AdmitsSignedDiskComparison`](../../ExoticS4/Paper/AnnularClosure.lean)
already supplies a `DerivedGluingTheory`, but its `CoherentDiskAlgebra`
contains only `turn` and `turn_ff`. It does not supply the spatial action
asserted in F 243–247 or the self-gluing comparison in F 263–266.

The precise missing inputs to the current constructors are as follows.

| Placement input | First construction still required on this revision | Paper lines |
| --- | --- | --- |
| `base : AnnularCoreGeometry k` | The actual annular and surface dg categories and their geometric cut models; `Prop72AnnularPackage.toAnnularCoreGeometry` takes these models, generation and seam localization as inputs. | X 1742–1832, 1856–1961, 3934–4201; F 243–266 |
| `cut : GeometricLabelCut ...` | The normalized dg category of powers, ordinary matching action, enlarged label category and geometric gluing functor, including the label coefficient quasi-isomorphisms. Hom bounds alone do not supply these functors. | X 1752–1765, 3934–3938, 3976–3993, 4294–4302 |
| `placement`, `operations`, `excision` | Independently rounded open movies and their bend comparison, a stationary cylinder with two collared copies, signed stacking on full Hochschild chains, and the comparison with the same physical sewing. | X 1752–1765; F 263–266, 1294–1302 |
| `heartPlacement : PlacedHeartData cut` | The geometric extension category, its placement into annular towers, and the local cone, tensor and exchange tests. `ordinaryHeart` consumes these tests. | X 4202–4222, 4294–4314 |
| `reconstruction : HeartReconstruction ...` | The tensor-automorphism action on that geometric heart, moving-core objects and their basis comparisons, and the natural identification with `Jg`. Canonical Hopf coordinates alone do not construct these data. | X 4355–4470, 4915–4922 |
| `defect`, `projection` | The enhanced geometric realization, its bounded-below right-adjoint value and natural adjunction, and the cochain tensor model with the two-variable projection comparison. | X 3890–3896, 4316–4353 |
| `boundary : RadialBoundary defect` | The marked radial comparison triangle and adjoint identification for this same defect; the conditional connecting-image and cofiber-bound constructions still consume geometric comparisons. | X 4673–4745, 5026–5047 |

[#1961](https://github.com/kim-em/exotic-s4/pull/1961) supplies weak band
units in the signed evaluator's coefficient model. It explicitly leaves the
open geometric identification and spatial action unconstructed; the raw band
composition is not a `Strict.DGBicat`. Thus
[`IdentityBandGluing.lean`](../../ExoticS4/Lib/Annular/IdentityBandGluing.lean)
cannot yet supply `SignedCutOperations` for this disk theory.
[#1887](https://github.com/kim-em/exotic-s4/pull/1887) gives 43 algebraic
movie representatives, with geometric event identification still open.
[#2030](https://github.com/kim-em/exotic-s4/pull/2030) constructs closed
binding circles under gluing; complete facet genera and associative foam
composition are being constructed in
[#2031](https://github.com/kim-em/exotic-s4/pull/2031), which this audit does
not duplicate.

Likewise, [#1891](https://github.com/kim-em/exotic-s4/pull/1891) and
[#1930](https://github.com/kim-em/exotic-s4/pull/1930) prove grading and
exactness consequences for supplied realizations. The generic projection
formula in `RealizationProjection.lean` requires a strong monoidal functor
and its right adjoint. Neither is constructed by those consequences or by
the restricted adjunction on the unit in `DefectRealization`.

Consequently no placement field has been removed, and the original C9
existence `sorry` remains. No new paper discrepancy was found in the passages
checked above. The signed geometric comparison, bounded-below coefficient
comparison and full radial adjoint identification remain recorded in PI-013,
PI-015, PI-072 and PI-074a of [paper-issues.md](../paper-issues.md).
