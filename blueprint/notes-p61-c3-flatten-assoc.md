# C3 flattening of both marked input boundaries

Worker p61-c3-flatten-assoc continues [#2100](https://github.com/kim-em/exotic-s4/pull/2100)
in [#2104](https://github.com/kim-em/exotic-s4/pull/2104). This is further progress on
task (1), not an open-web associator. Evaluation, saddle relations and radicals
remain with p62. Main.lean and PLAN.md are unchanged.

## Repair of the prerequisite

Merged origin/main into #2100 at `6720500eb`. Main's
`ExoticS4/Lib/Gl2/Blanchet/MarkedCircleCuts.lean` is retained byte-for-byte.
The different file formerly supplied by #2100 is now
`MarkedCircleCutShift.lean`; its dependent import and notes were updated.
There were no clashing declaration names. The duplicated PI-013 row was
consolidated, retaining both #2099 and #2100 evidence. A full local build
and lint passed after regenerating CILint immediately before each command;
the repair was pushed to #2100's branch and squash auto-merge enabled.

## Concatenation and actual marked boundaries

For an original segment with `k + 1` pieces and `e i` extra marks in old
piece `i`, `SubdivisionFlattenPositions` constructs the new marking count
`k + sum_i e i`. The new position of inner piece `(i,t)` is
`sum_{j<i} (e j + 1) + t`. It constructs an explicit bijection of finite
positions and proves preservation of the initial and terminal positions,
internal successors and joins between consecutive old pieces.

`SubdivisionFlatten` constructs the bijection on all actual segment
occurrences and proves conjugacy of the nested and single-subdivision
successors. Its circle bijection commutes with forgetting both sets of
marks. This last equality concerns these actual circle maps; it is not
categorical associator coherence.

`MarkedSubdivisionFlatten` extends extra counts on regular pieces by zero
on binding sides and computes the single new marking on every original
regular edge and unselected circle. The generic count is proved equal to
that actual marking count. The explicit segment bijection preserves the
actual marked-boundary successor, regularity, original component and
original cut-facet attachment. No equality of independent counts is assumed.

`MarkedFlattenSelections` embeds every old regular piece as its initial
new piece. An old selected interval with zero extra interior marks retains
both original trivalent endpoints. An arbitrary separated interval family
with this property remains separated, including cyclic wraparound. Every
ordered binding occurrence is fixed. The zero-extra-mark condition is
consumed in endpoint and separation proofs and expresses that the prescribed
closed sewing interval is retained as one selectable piece.

## Both sides of an actual sewing

`MarkedSewingFlatten` constructs both flattened original input markings
and their actual sewing, retaining the exact old interval and whole-circle
labels. `SubdivisionSum` and `SewingSubdivisionRelabel` compare the disjoint
input subdivisions and selected exchange. They prove that sewing the nested
positions and then flattening gives precisely the boundary successor of
the constructed marked sewing.

`MarkedFlattenBoundary` combines that conjugacy with #2100's actual sewing
subdivision theorem. It gives a bijection from all sewn circles in the
flattened marking to the original sewn circles; each flattened piece maps
to its original segment's actual sewn circle.

`MarkedFlattenFacets` constructs the connected sewn-facet equivalence from
both proved original attachment comparisons. It preserves every original
facet class, all additive facet contributions, the actual interval count,
componentwise Euler characteristics and blue-dot sums.
`MarkedFlattenSurfaces` extends the circle comparison to every actual cut
boundary, fixes old ordered circular-binding sides, and proves preservation
of every boundary attachment. Actual boundary counts agree. The Euler
formula then proves equality of the independently computed nonnegative
genera, giving an actual TauCeti `NilPreFoam.Iso` after the proved boundary
transport. No boundary bijection, genus equality or proposed surface
isomorphism is an input.

`MarkedWebFlatten` constructs a full flattened `MarkedWebSewing` in both
colors. Common trivalent vertices, all cyclic flag slots, regular ports,
ordered blue-side compatibility, and actual binding continuation are
retained. Every continued ordered binding side has its corresponding sewn
facet attachment. This also compares the actual output corner attachment
at each ordered continued interval side and the assembled prefoam genera
and blue dots.

## Precise continuation

1. Compare actual maximal regular intervals and regular circles after
   suppressing the selected sewing occurrences and all additional regular
   marks. Prove preservation of both interfaces and the regular endpoint
   bijection, hence the actual output edge and corner permutations. The
   cut-surface isomorphism and ordered-side attachment comparisons above
   alone do not imply these incidence equalities.
2. Relate the constructed `flattenMarks` presentations to the independently
   specified ordered endpoint presentations used by `commonRemarkLeft` and
   `commonRemarkRight`. Counts must be constructed from the actual endpoint
   refinements; suppressed selected-interior marks require the corresponding
   inverse comparisons. Retain whole-circle selections and independent
   circle cuts. Assemble the full `WebPrefoam.Iso` under arbitrary re-marking.
3. Compare both orders of the same prescribed open sewings and construct the
   open-web associator. The rounded-Hom adapter, units, coherence and planar
   interchange follow in that order. None is asserted by this PR.

No new sorry, axiom, native_decide, external admission, structure field or
unused mathematical hypothesis is added. The inherited admission in
`exists_derivedGluingTheory` is unchanged.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, the composition and rounded-Hom passages l.597–620, or
F l.1213–1219 and 1272–1283. The remaining incidence comparisons are
formalization obligations, not new counterexamples. Progress is recorded
in PI-013, retaining its earlier evidence.

## Validation

All eleven new modules are included in the regenerated CILint imports and
have 47–133 lines. Full local `nice -n 10 lake build` passed (35,409 jobs)
without new warnings. Full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each final command. All 75 public declaration
kernel audits report only `propext`, `Classical.choice` and `Quot.sound`,
without `sorryAx`. Diff checks passed; active paper-issue IDs are unique.
Final validation ran sequentially with prepared shared packages and within
the prescribed resource limits. Build artifacts are removed after pushing.
