# C3 complementary marked prefoam and complete coarsened pieces

Worker `p62-c3-marked-adapter-final` continues merged
[#2099](https://github.com/kim-em/exotic-s4/pull/2099), from main at
`2b29382d1`, in [#2103](https://github.com/kim-em/exotic-s4/pull/2103).
The target is main. This is partial progress on the first requested task;
the complete adapter to the original input web and the closed evaluation
comparison are not proved. Associativity and coherence remain outside
this work. Main.lean and PLAN.md are unchanged.

## Proved constructions

`RegularIntervalEndpoints` identifies the actual piece at either end of
a maximal regular interval. An original trivalent endpoint in a regular
support determines a unique such interval end. No endpoint of a proposed
interval is assumed. The first or last original piece is recovered exactly.

`ComplementaryIntervalFlags` identifies both endpoints of every actual
coarsened exterior and closing selection. On the exterior the original
edge and endpoint direction are reflected. On an arbitrary actual closing
prefoam the endpoint is that of the original output piece. This uses the
existing ordered-flag transport of #2094, without an extra flag-transport
assumption.

`ComplementaryTrivalentFlags` constructs the maximal complementary
interval incident to each original exterior flag outside the first
common web. It preserves its entire original piece. Its coarsened exterior
and closing occurrences have exactly the prescribed original oriented
ends and cyclic slots. Every complementary trivalent endpoint is external;
the interval at that endpoint is unique. Closing endpoints are regular
ports exactly when the original endpoints are regular ports.

`ComplementaryMarkedWeb` constructs the full actual
`complementaryMarkedWebSewing : MarkedWebSewing G.reverse H`. Its common
vertices are precisely the unsewn exterior vertices, its common flags
retain all three original cyclic slots, and the flag map is injective.
Every other endpoint is a regular port on both actual boundaries. Both
global port conditions are proved; neither is a new hypothesis.

`ComplementaryMarkedPrefoam` derives ordered blue-side compatibility
from the actual compatible closing test and the existing ordered blue-side
transport. The exact input is
`(D.webPrefoam h).BlueCornersCompatible H`, the same closing compatibility
used by the existing universal construction, and it is consumed in the
proof. Arbitrary `WebPrefoam` corner permutations alone do not assert this
condition. The resulting `complementarySewnPrefoam` has its actual output
web, interval and circular bindings, all ordered attachments, constructed
nonnegative sewn genera and summed blue dots. Its connected facet quotient,
componentwise Euler characteristic and componentwise blue dots agree with
#2099's contracted complementary presentation. No sewn genus comparison
is inferred from the Euler formula without boundary counts.

`ComplementaryMarkedVertices` recovers exactly all original input
vertices. A complementary exterior vertex comes from its unique original
common-vertex label; a retained unsewn first-input vertex is unchanged.
Every original cyclic slot retains its induced endpoint direction. This
is not yet a bijection on the complete regular intervals or circles.

`SuppressedIntervalPieces` classifies **every** coarsened closed piece
as either a selected whole maximal interval or an untouched original unit
piece. Both original labels and both endpoints are retained. The two
families are disjoint and exhaustive, and oriented adjacency is exactly
equality of the original terminal and initial endpoints.
`MarkedCoarsenedEdgePieces` and `MarkedCoarsenedCirclePieces` apply the
classification to actual coarsened finite positions. Both existing
selected-interval embeddings and newly included untouched-piece embeddings
are identified with that bijection. Every actual coarsened position on an
original edge or on a circle with its constructed unselected cut belongs
to one of these two families. Counts of independent markings are never
equated, and no new circle-cut condition is assumed.

## Exact continuation

1. Compare the complete actual coarsened boundary permutations with
   `contractedNext`, including all retained original binding pieces,
   untouched original regular pieces and restored old whole circles.
   The new exhaustive local classifications provide all edge and cut-circle
   pieces. Still identify their `RetainedPosition` labels with the original
   complement of the regular support and prove the global successor
   comparison, including the chosen circle rotations and cyclic wraparound.
   The generic endpoint-adjacency theorem alone is not that global comparison.
   Deduce the actual remaining boundary-circle bijections, boundary counts
   and sewn-genus comparisons. None is assumed in this PR.
2. Recover the entire original input web, including its maximal regular
   intervals and vertex-free circles, from the complementary sewn output.
   Transport the constructed prefoam to that original web, prove its ordered
   blue-corner compatibility there, and prove independence from the first
   filling. The vertex bijection here is only the vertex part of this work.
3. Construct the full isomorphism of the two actual closed prefoams,
   retaining bindings, ordered attachments, connected facets, boundary
   counts, genera and dots. Apply closed evaluation invariance. The Euler
   comparison and the full complementary prefoam here do not prove this
   closed evaluation equality.
4. Only after that equality, use the arbitrary-closing signed equations
   already on main for both signs of general open saddle insertion at
   BHPW l.774. Then construct linear partial composition, prove preservation
   of the evaluation radicals in both arguments, and descend to the quotients.
5. Assemble what those constructions permit toward
   `exists_derivedGluingTheory`. Its inherited sorry is unchanged.
   The embedded comparison, rounded and graded Hom and its undeformed
   geometric matching-disk identification, signed dg disk turn and bends,
   all-input spatial ball presentations including nullary inputs and Koszul
   reindexing, and ordinary lasagna marking against the same evaluator
   remain as recorded in [the p41 note](notes-p41-c3-signed-saddle.md).
   No new hypothesis or structure field replaces these constructions.
   Associativity and coherence belong to p61.

## Paper check

The checked passages are BHPW Figure 1, l.478–487, (2.19)–(2.20),
l.597–627, and the closed evaluation and (2.10) exercise at l.728–779,
particularly l.774. No new discrepancy is established. The missing global
comparisons above are formalization obligations. PI-013 records this exact
progress without retracting any earlier evidence.

## Validation

Final full local `nice -n 10 lake build` passed (35,389 jobs), without
new warnings. Full local `nice -n 10 lake lint` passed for
`ExoticS4.CILint`. `ExoticS4/CILint.lean` was regenerated immediately
before each final command; it imports all nine new modules, of
78, 85, 127, 170, 58, 124, 110, 94 and 104 lines respectively.

All 68 public declaration kernel audits report only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`; no new declaration
inherits an admission. `git diff --check` passes, there are no added
sorry/axiom/native_decide lines, all new Lean lines are at most 100
characters, and active paper-issue IDs are unique. No new external
admission, structure field or unused obligation. Main.lean, PLAN.md,
ExoticS4.lean and dependency files are unchanged.

One lake process at a time, shared prepared packages and cached artifacts
only, with the prescribed disk, available-memory and load checks. No
GitHub comments were posted. The worktree build output is removed after
the final push.
