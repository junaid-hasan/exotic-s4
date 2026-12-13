# Signed disk operations and band units

F 237–266 requires coherent spatial placement functors, reflection and band
adjunctions. The marking of F 1294–1302 identifies the prescribed ordinary
fillings with signed movie maps. These are required together: arbitrary tensor
products on pairwise isomorphic Hom spaces do not construct that action.

The C9 review covered #1891 (grading compatibility of a supplied realization),
#1923 (the radial connecting line from supplied geometric data), #1930
(exactness of a supplied bounded realization), and #1952 (the ordinary and
reduced planar pentagons). None of these supplies a spatial action. The raw
stacking in `PlanarStack` has no strict object unit at a nonempty boundary,
because stacking retains the additional arc labels. This is a presentation
issue, not an error in F.

`BandSubdivision.lean` constructs simultaneous boundary subdivisions from the
existing finite birth-saddle and saddle-death cylinders. `BandUnits.lean`
identifies stacking with a parallel band with two such subdivisions at each
seam endpoint. It constructs the two unit isomorphisms and computes their
matrices as pullbacks of admissible colourings. The new arcs continue the
incoming and outgoing boundary colours, respectively (F 354–374, 1272–1283).
`BandUnitNaturality.lean` proves naturality for all foam arrows; quantum shifts
of their targets retain every quantum degree. `BandUnitTriangle.lean` proves
that the two insertions of the middle identity band agree after the existing
associator. The proof retains the seam and works over the zero coefficient
ring as well. `ReducedBandUnits.lean` descends these equalities through T=0
(F 1196–1200). No strictification is asserted.

`CxPairingUnits.lean` extends natural unit comparisons to finite complexes by
explicit sparse matrices. Its chain equation uses the existing signed tensor
differential, rather than a differential defined by transport. The singleton
unit has homological degree zero, so its sign is +1. `BandComplexUnits.lean`
applies this construction to ordinary and reduced foam complexes
(F 1281–1283).

`SignedBandUnits.lean` uses the very same pigments and reduced foam category as
`DerivedGluingTheory.marking.evaluator.signed`. It constructs `foamBand`,
`foamBandUnit`, `foamBandTensor`, both complex unit comparisons and the reduced
foam triangle. C3's `KhovanovInputs.lean` and C9's
`AnnularComparisonAssembly.lean` import these operations. In particular an
`AnnularComparisonPlacement` uses these comparisons through its existing
`disk`; no new assumption or arbitrary choice of coefficient theory is added.
This supplies unit comparisons in the marked coefficient model, not an
identification of the geometric open-tangle category with that model.

The full task remains blocked on the open signed foam comparison. The current
`FunctorialGl2Theory` has `SphericalMovieGeometry` and `SignedSphericalMovies`
at the empty boundary. It has no marked open-tangle equivalence compatible
with stacking, disk motions, bending and all boundary orientations. The
j-c3-foams-2 work (#1948, #1953, #1959) constructs binding contractions, a circle
membrane and closed-prefoam evaluation; its log records that open red/blue
foam gluing, invariance under red-facet relations and general comparison
foams remain open. #1927 proves the fixed-boundary pigment obstruction to
using the existing shaded model as a dot-reversing open comparison. Those
constructions are owned by the movie-foam work and are not duplicated here.
The continuation [#1965](https://github.com/kim-em/exotic-s4/pull/1965)
constructs external regular circle states and connected-facet sewing, and
[#1971](https://github.com/kim-em/exotic-s4/pull/1971) proves the local red-tube
detachment contractions. Neither supplies arbitrary open-prefoam composition
or general comparison foams. The draft
[#1977](https://github.com/kim-em/exotic-s4/pull/1977) claims binding intervals,
web boundaries with vertices and open-prefoam composition. All three remain
open in the fresh pass after publication of #1961; main is still at
`11738fc42`. These are prerequisites to the next spatial-action step, so their
claimed construction is not duplicated. A supplied closed ball marking alone
does not provide the missing open data.

After that comparison is available on main, the remaining steps are the
marked slide (F 1314–1354), its pasting equation (1355–1383), the assignment on
spaces of actual tangles (1413–1454), spatial recovery (1045–1180), and rotation,
reflection and adjunction compatibility (1455–1546). The enhancement must
retain all homological and quantum degrees and must either be strictified
with proved comparisons or use a trace for the weak band structure. Neither
ordinary disk closure nor the unit comparisons alone construct annular
excision. `CoherentDiskAlgebra`, `SignedBallMarking`, C3 and C9 retain their
current scope and original existence admissions.

No new discrepancy in the cited paper passages was found. PI-013 and PI-015
remain open for the signed geometric comparison; PI-016 records the derived
end qualification. The Lean construction above adds no admission.
