# Per-bar Heegaard and pants marking for C7

Worker: p6-c7-bar-pants-marking. Paper line numbers refer to
`~/spc4-work/Exotic-four-spheres-detected-by-Khovanov-homology.txt`, the shared
pdftotext transcription of X from `~/openai-math/preprints/`.

`ReducedDetectionManifold.ofFourBarClosed` now uses the actual closed four-bar
construction. Its resulting sphere equals `KnotBarSphere.ofFourBarClosed S`.
The additional `productSpace` equation fixes the native rounded product factor;
it is `rfl` in this constructor and supplies the proved complete splitting at
collar height −1. This specializes the previously arbitrary product-bar model,
without asserting existence of the remaining `FourBarClosedSphere` data.

For bar 45, `ProductBar.Theta` constructs genus two, the face words `1, A, B`,
three oriented edges and two faces, the triangle condition and two-face
incidence. The edge differences are `A, B, AB⁻¹`; the words generate the bar
group and every difference lies in its free constituent. The based classes are
`H.cuffClass 0`, `H.cuffClass 1`, and their difference. Their images under the
peripheral marking equal the edge differences. `ReducedDetectionPin` therefore
asks only for the actual complementary pants on the constructed splitting,
the equality of their oriented based classes with these classes, and one
multiplicative-independence condition for the three ratios. The two faces use
the same triple. The full `BarPantsDecomposition` is still an input: neither
separate cuff embeddings nor complete disk systems prove its complementary
charts, disjoint annular neighborhoods and six parametrized legs.

For bars 03 and 12, `Satellite.barGenerator` gives the two free-pair, three
link and two companion generators in the actual presented bar group, and
proves that they generate. The group comparison transports these families
to the placed groups. The reduced knot-bar input now prescribes their values
at reserved vertices, as in X 1505–1522. It supplies no separate `generates`
assertion: `generates_of_generatorVertex` proves it and the assembly consumes
it. This is a specialization of the old arbitrary generating word family to
the prescription used in the paper. Choosing the vertex positions, the rest
of the word assignment, the zoned sphere triangulation, and the common
embedded splitting/pants/cuff realization remain geometric inputs.

The splitting and pants obligations concern the same placed factor. X
976–978 requires the two framed surgery ribbons on a stabilized surface;
X 1445–1455 explains how to carry a knot-exterior splitting to the bar;
X 1489–1522 prescribes the triangulation and handle slides. These passages
do not yet have a Lean constructor for either satellite bar. In particular,
no boundary-parallel genus-two splitting is asserted for a satellite bar.

`PlacedBarPantsMarking.Independent` is exactly the assertion that for every
pants face, every choice of the three nonzero eigenvalue ratios in the
algebraic closure, and every nonzero integer exponent vector, the Laurent
monomial is not algebraic over ℚ. It is separate from the geometry and remains
an explicit input. The fixed `MatchedPinData` record includes density, but
no algebraic-independence assertion on its ordinary polygon coordinates.
The theta trace recovery theorem in `Characters/ThetaTraces.lean` is therefore
not enough to remove this condition for an arbitrary supplied pin.

PI-040 remains open for the common knot-bar surfaces and all complete
embedded pants placements. PI-042 remains open for matching the full-component
specializations in X 1595–1618 to those same cuff words. X 1619–1629 agrees
with the constructed theta combinatorics. In genus two the dual sphere is a
two-triangle cellulation, as already qualified in PI-040a; it is not an abstract
simplicial complex. No additional contradiction in X was found.
