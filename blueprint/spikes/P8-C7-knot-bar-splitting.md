# Knot-bar Heegaard splittings and embedded pants

Worker: p8-c7-knot-bar-splitting. This branch starts from main after merged
[#2034](https://github.com/kim-em/exotic-s4/pull/2034). Line numbers refer to the
shared pdftotext transcription of X from `~/openai-math/preprints/`.

`BarCuffPlacement` records parametrized circles on one interior surface and
actual paths from the bar basepoint. `BarPantsComplement` supplies precisely
the disjoint smooth annuli, complementary pants charts, their covering
identity, and six parametrized legs. Completing these records gives the
original `BarPantsDecomposition`, with exactly the same mathematical
conditions. Its based cuff classes are definitionally those of the placement.
No collar, covering, or leg condition is dropped.

For bar 45, `ThetaBand.smoothThetaCuff` fixes one endpoint of the proved
relative corner rounding. `thetaCuff` consists of the two original self
circles and this band-sum circle. All three are smooth, embedded and pairwise
disjoint. `thetaPlacement` puts them on each negative collar level, with
explicit common-tail basing. Its actual loop classes are the two marked
self classes and their difference. The construction is transported to the
native placed product factor in `ReducedDetectionInputs`. The old
`productCuff` equation and the choice of cuff circles and their base paths
are removed from the remaining input. `productPants` now asks only for
`BarPantsComplement` on these constructed circles. The reduced C6 native
product-model equation was already required by #2034; no additional model
hypothesis is imposed. The eigenvalue-ratio conditions are unchanged.

The complete complementary pants remain unconstructed, including an outer
annular chart disjoint from both thin self collars, two global complementary
charts and their six normalized legs. The original genus-two boundary
marking cannot supply them: its separating external cuff represents the
commutator, while the theta band-sum represents the difference of the two
self classes. Replacing the third cuff without reconstructing the
complementary charts would not prove a pants decomposition.

For the knot bars, the requested splitting remains open. X 976–978 prescribes
extending the framed surgery ribbons to a stabilized splitting. X 1445–1455
prescribes adding the boundary handle to the positive side of a knot-exterior
splitting and preserving the surgery framings. The existing
`BarBoundaryHandleTransport` moves the feet of that handle; it supplies
neither the actual splitting of the satellite exterior nor the disk systems
and cut-open ball/product comparisons after attachment. The companion's
Clifford solid-torus decomposition is not a splitting of the whole satellite
bar. A boundary-parallel surface is constructed for every collared end, but
its positive core is not thereby a handlebody. No genus-two knot-bar
Heegaard splitting is claimed. X 1489–1522 additionally requires one geometric
realization of the zoned sphere cellulation, prescribed basis values,
handle slides, and based cuff curves on the same stabilized surface. These
remain the knot-marking inputs.

Paper check: PI-040 and PI-040a now distinguish the constructed smooth based
product cuffs from their still unconstructed full pants completion. The
qualification at X 1489–1496 and 1619–1623 remains: at genus two the dual
sphere has two triangular cells with identical boundaries, so it is a
cellulation rather than an abstract simplicial complex. The based equation
at X 1621–1624 checks on the same embedded curves and tails. The common
knot-bar realization at X 976–978, 1445–1455 and 1489–1522 is still not
verified in Lean. PI-042 remains open for the matching of full-component
tests to these same geometric cuffs at X 1595–1618; this change adds no
independence proof and no new contradiction in X.
