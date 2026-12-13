# C3: regular-circle gluing and the remaining interval problem

Worker: p7-c3-composition-associativity. Both prerequisites
[#2030](https://github.com/kim-em/exotic-s4/pull/2030) and
[#2031](https://github.com/kim-em/exotic-s4/pull/2031) were merged before this branch
started from main at d8b29f54c. References below use the shared BHPW pdftotext
transcription, l.458–487, 597–627, 728–740, 759–774, and F l.1213–1219,
1272–1283.

## Proved and constructed

[`FacetGraph`](../ExoticS4/Lib/Gl2/Blanchet/FacetGraph.lean) constructs the graph of
regular-circle identifications on each actual quotient component. It proves
connectedness from the generated equivalence relation, then proves
`original facet count ≤ sewing circle count + 1`. Multiple sewing circles
between the same two facets count separately; original components disjoint
from the sewing circles are retained.

[`CircleGluing`](../ExoticS4/Lib/Gl2/Blanchet/CircleGluing.lean) uses this bound to
construct `FacetSurface.sew` for surfaces with boundary types `B ⊕ E` and
`C ⊕ E`. Only the circles indexed by `E` are sewn. The remaining boundary is
`B ⊕ C`, with its original attachments. On a sewn component the genus is

```
sum of original genera + sewing circle count + 1 − original facet count.
```

The graph bound proves the subtraction is exact. The componentwise boundary
count identity and Euler additivity are proved for the actual resulting
surface, without a supplied parity, bound, genus or composite. The formula
includes nonseparating sewing created by multiple circles. Boundary
relabelling preserves genus, boundary count and Euler characteristic.

[`CircleWebGluing`](../ExoticS4/Lib/Gl2/Blanchet/CircleWebGluing.lean) identifies
these components and boundary attachments with #2031's `GluedFacet` and
`gluedBoundary` for **vertex-free** common webs. It proves
`gluedGenus_conditions_of_isEmptyVertex` and
`existsUnique_gluedGenus_of_isEmptyVertex` on those existing components, with
arbitrary original facet genera, dots and circular bindings. The blue corner
condition is proved vacuously in this case. `closedCircleComposite` is an
actual `ClosedPrefoam`, with both componentwise Euler formulas and total dot
additivity. This closes #2031's genus criterion only in the vertex-free case.

[`OpenCircleGluing`](../ExoticS4/Lib/Gl2/Blanchet/OpenCircleGluing.lean) constructs
`OpenPrefoam.sewCircles` along selected blue and red regular circles, retaining
all other regular circles and all ordered circular bindings. Both
componentwise Euler identities and total dot additivity are proved. This is
a partial-boundary operation for the regular-circle model, not yet the web
composition requested by [the signed spatial disk action
note](notes-p5-signed-spatial-disk-action.md).

## Next statement

For arbitrary `F G : WebPrefoam W` and their proved geometric blue corner
compatibility, prove on **each** `K : F.GluedFacet G red` that

```
F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K ≤ 2
Even (F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K).
```

For binding intervals, regular edges are proper subintervals of cut-boundary
circles. The circle-sewing graph bound alone does not establish this
statement: the remaining boundary circles must also be counted. One route
is to compress each alternating corner permutation to the regular edges,
identify its cycles with the original cut-boundary circles, and identify
the product permutation's cycles with the newly closed ordered binding
sides. The existing permutation genus theorem can then give the Euler
bound on the resulting surface components. Original connected facets may
contain several such boundary cycles; the proof must account for their
attachments, their genera and their old boundary circles. It must also
retain original components that meet no regular edge. None of these
identifications is supplied as a new hypothesis in this PR.

The general interval genus statement is not proved here. Complete gluing
along a part of a web boundary with vertices, associativity and units,
interchange with planar placement, and compatibility with **every**
complementary Blanchet closing evaluation remain open. In particular,
constructing `closedCircleComposite` does not prove evaluation compatibility
or identify the abstract prefoam with an embedded foam. BHPW relation (2.10)
and the exercise at l.774 are not reached. The existing sorry in
`exists_derivedGluingTheory` and the signed spatial disk action prerequisites
are unchanged. No new sorry, axiom, native decision procedure or unused
hypothesis is added; `Main.lean` and `PLAN.md` are unchanged.

## Paper check

No discrepancy was found in BHPW l.458–487, 597–627, 728–740, 759–774 or
F l.1213–1219, 1272–1283. The unproved interval and evaluation statements
above are formalization work, not a newly established paper gap, so no
paper-issues row is added. The exercise at BHPW l.774 remains unverified.

## Validation

The full local `nice -n 10 lake build` passed (34,877 jobs). After
`python3 scripts/generate-lint-imports.py`, `nice -n 10 lake lint` passed for
the complete `ExoticS4.CILint` environment. `git diff --check` passed.
The kernel axiom audit of the two constructors, both Euler formulas,
the genus conditions, uniqueness and dot additivity reports only
`propext`, `Classical.choice` and `Quot.sound`; it reports no `sorryAx`.
All four Lean files are below 1,000 lines.
