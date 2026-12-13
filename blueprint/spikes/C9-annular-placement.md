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
