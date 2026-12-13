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
self classes and their difference. For the final pants decomposition
the construction uses another representative of the same free homotopy
class and applies the common basing argument to that representative.

The three theta circles have disjoint smooth annuli on that same surface.
The tubular neighborhood of the smooth band sum avoids both protected
strips. The other annuli retain the angular parameters of the self cuffs.
Their unit levels are at half the protected widths. This supplies the
tubular neighborhood used by `exists_six_theta_ends` and
`exists_productBarThetaPackage` (X 1619–1624).

The complement has exactly two connected components. To distinguish them,
map the outer annulus once around the circle in the normal direction,
extending by one. After cutting just the self cuffs this map lifts to the
real line by `selfCut_lift`. Indeed, on each original pair of pants it
extends over the two finite punctures, and the lifts agree up to a constant
on each connected overlap with the external annulus. Removing the band sum
gives another lift equal to zero at both unit levels. The difference of the
two lifts is constant on each component and changes by a full turn between
the levels. Together with `thetaCut_component_cover` this proves the claim.

Each component meets every cuff. For either self cuff the corresponding
torus coordinate, inverted for the second cuff, has degree one on the band
sum and is constant on the other self cuff. A homotopy makes this map
equal to the angular coordinate near the band sum. If both sides of the
chosen self cuff lay on one component, the signed normal coordinate would
extend across that self cuff. Multiplication by the absolute transverse
coordinate near the other self cuff would extend it by zero there.
Together these maps would give a map from the compact surface to the open
cylinder with a one-point fibre at which it is a local homeomorphism.
Its degree would be ±1, contradicting failure of surjectivity.
Thus `thetaSide` determines every signed half-annulus before the
parametrizations are chosen (X 1619–1624).

The construction of the two marked pairs of pants now proceeds as follows
(X 649–656, 1619–1629).

1. Cut just along the two self circles. Straighten the coordinate at
   infinity on each of the original pants near the external circle.
   Choose a small regular level of the opened radius. The logarithm of
   the rescaled radius extends across the joining annulus as a smooth
   odd coordinate. Using inversion on the lower sheet gives a single
   diffeomorphism to the plane punctured at 0, `k` and `1/k`, with
   `0 < k < 1`. Infinity is the fourth end. Each self collar has a smooth
   disk coordinate there and at the finite ends, using the same radial
   parameter on both sides.
2. The assignment `thetaSide` pairs one upper end with the finite lower
   end and the other with infinity. Translate the first upper end to zero.
   Diffeomorphisms of the plane with compact support away from the marked
   circle move the finite lower end to `r` and the other upper end to
   `1/r`. The entire marked circle lies in the annulus between these radii.
3. Project the marked circle radially to the unit circle. The projection
   has degree 1 or −1 because the first torus coordinate on the original
   circle has degree 1. Choose the orientation accordingly. This gives a
   free homotopy on the rounded surface. Applying `roundedCuffs_commonTail`
   to the resulting circle gives the three based classes A, B and AB⁻¹.
4. Use inversion on the exterior disk. On each disk send the ordered
   punctures to 0 and 1 and the outer leg to the circle of radius 2.
   The smooth disc theorem matches both finite legs inside disjoint
   disks of radius 1/3. Taking a common small width for both self collars
   gives all six pointwise leg identities, including their angular signs.

[`exists_rounded_theta_pants`](../../ExoticS4/Paper/Manifold/ProductBarThetaPants.lean)
constructs the full `BarPantsDecomposition` at any negative collar level.
Given the identification `c6.productSpace`, `exists_productThetaPants`
transports it to the placed bar. `ReducedDetectionPin.productMarking`
uses the decomposition and the three based classes directly.
`ReducedDetectionPin` now asks only for the two knot-bar markings.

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
