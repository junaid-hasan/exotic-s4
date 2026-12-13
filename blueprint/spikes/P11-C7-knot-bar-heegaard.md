# Knot-bar Heegaard splittings and pants

This construction concerns the two knot bars in X 976–978, 1445–1455 and
1489–1522. The genus-two theta cellulation in X 1619–1623 is the product-bar
case. It does not calculate the genus of a splitting of the satellite knot
exterior. The knot bars require the three-zone construction and stabilization
in X 1497–1522.

The new declarations are in
[KnotBarPantsCombinatorics.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsCombinatorics.lean),
[KnotBarPantsLinks.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsLinks.lean),
[KnotBarPantsWords.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsWords.lean), and
[KnotBarPantsRealization.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsRealization.lean).

The finite incidence starts with six triangular latitude cycles capped at both
ends. Subdivide eight triangular faces at their centres: three in the free-pair
zone, three in the link zone, and two in the companion zone. The first of these
new vertices is vertex zero. The remaining seven carry the two free-pair, three
link and two companion generators. The separating cycles are vertices 4–6 and
13–15. There are 28 vertices, 78 edges and 52 faces, the counts prescribed by
X 1489–1496 for a genus-27 handlebody model. `triangle`, `two_faces`,
`vertex_links`, and `paths_to_zero` verify incidence, a single simple cycle at
every vertex link, and paths from every vertex to zero. These checks exclude
the singular example in U04, where triangle incidence and two faces per edge
hold but a vertex link is disconnected. They do not prove a smooth or
piecewise linear realization in the actual knot bar.

`reserved_separated`, `reserved_away_cycles`, `cycles`, `cycle_third_vertex`,
`face_inZone`, and `edge_inZone` verify the separation and zone conditions
in X 1497–1512. The seven generating words are fixed at their reserved vertices;
the cycle vertices carry the first three positive powers of the knot meridian
and the companion meridian. Four free-pair, six link and four companion
interior words remain arbitrary. There is no restriction on their lengths.
Every edge difference belongs to a single constituent image, without a
conjugation, and the complete vertex assignment generates the actual marked
bar group. These conclusions hold for both indexed knot bars and are
independent of all representations.

`KnotBarPantsRealization` states the remaining geometric obligation on the
actual `MarkedBarSpace`: a relative genus-27 `BarHeegaardSplitting` with both
complete disk systems, a `BarPantsDecomposition` on the common interior
surface, and the equations identifying its actual based oriented cuff classes
with the constructed edge differences. In Detection.lean,
`toPlacedBarPantsMarking` and `toPlacedKnotBarNarrowMarking` construct all the
finite incidence, reference-word, reserved-generator and narrowness fields.
`ReducedDetectionPin.ofKnotPantsRealizations` therefore accepts only these
geometric realizations and the existing independence conditions for the knot
bars, followed by the unchanged product-bar arguments. The general
`ReducedDetectionPin.knotMarking` input is retained: it allows arbitrary
stabilized genus. Forcing that input to have genus 27 would introduce an
unproved stabilization bound.

What remains is substantial. Neither the explicit four-plat group presentation
nor this finite incidence proves a Heegaard genus bound on the actual compact
factor. There is no construction here of the initial splitting of the knot
exterior, its extension over the boundary one-handle in X 1445–1455, its
stabilizations, both complete smooth disk systems, or the handle slides
realizing the word assignment in X 1513–1522. The surgery ribbons with their
prescribed framings in X 976–978 must also be carried on the common surface.
The realization record asserts none of that framing compatibility. Finally,
there is no construction here of the independent generic interior words from
X 1523–1618; that condition and its definition are unchanged.

No differential-topology admission is proposed. General relative Heegaard
existence, stabilization and realization of Nielsen moves by handle slides
would only supply parts of the argument. A theorem identifying these based
cuffs and the framed surgery curves on the actual knot bar is specific to the
paper and must not be admitted as textbook differential topology. No
contradiction to X is established. PI-040 remains open for these geometric
steps; PI-042 remains open for matching the finite specialization tests to
the realized knot-bar cuff words. Main.lean and PLAN.md are unchanged.
