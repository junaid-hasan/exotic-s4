# C3 circle cuts and sewn boundary subdivision

Worker p58-c3-sewn-output-invariance continues
[#2097](https://github.com/kim-em/exotic-s4/pull/2097), merged while this work
was in progress. This branch integrates main at `6503eeca3`. The work is
partial progress on task (1), not an open associator. Evaluation, saddle
relations and radicals remain with p57 (#2099). Main.lean and PLAN.md are
unchanged. No GitHub comments are posted.

## Whole-circle reconciliation

`CommonWholeCircleSelection` constructs the actual disjoint union of two
independently selected whole-circle families on one original boundary.
It retains both original label types and proves the exact range formula.
Each independently marked interval family restricts to the same resulting
regular-component domain. The additional hypothesis is precisely that its
intervals avoid the other whole-circle family. Original endpoints and
cyclic separation are proved to survive, using actual original markings;
the two original marking counts are never identified. Disjointness of the
two whole-circle families is required, as appropriate for two disjoint
prescribed sewings. This does not yet identify both iterated sewn outputs.

## Actual first-side circle cut changes

`MarkedCircleCutShift` rotates the initial piece on each unselected original
regular circle by an independently specified number of oriented steps.
It fixes all original corner and edge positions, commutes with the actual
boundary successor, preserves regularity and every full original endpoint
label, and retains actual cut-facet attachments. The counts stay fixed.

`MarkedCircleCutSewing` constructs the actual re-cut first-side sewing.
Closed-interval disjointness, including last-to-first continuation, follows
from the original separation and the successor conjugacy. It preserves
actual connected facet classes and the componentwise Euler characteristic.
`PartialSewingRelabeling` proves the actual exchange and sewing successor
naturality used in that conjugacy.

`MarkedCircleCutSurfaces` constructs the actual bijections of all sewn
boundary circles and all cut boundaries, retaining every ordered circular
binding side. The boundary attachment theorem identifies every segment's
actual sewn facet. It proves boundary-count invariance and then equality
of the independently constructed genera by the Euler formula. It gives an
explicit TauCeti `NilPreFoam.Iso` after the proved boundary transport, and
preserves the full original dot sum on every sewn blue facet. No proposed
boundary bijection, boundary count or genus comparison is an input.

`MarkedWebCircleCuts` constructs full re-cut `MarkedWebSewing` instances
for both colors, preserving common vertices, all cyclic flags, regular
ports and ordered blue-side compatibility. It retains the entire original
binding continuation, with every original binding interval's class.
This is first-side re-cutting: a general second-side re-cut surface
comparison is not supplied here.

## Extra input subdivision and the sewn boundary permutation

`SewingSubdivision` proves the exact equality of two explicitly constructed
boundary permutations: first insert extra marks and then exchange the
selected sewing occurrences, or first sew and then subdivide. The count
hypothesis requires zero extra interior marks on selected occurrences.
Extra counts on the other occurrences are arbitrary. This is the
subdivision relevant to the selected-interior suppression in #2097.
An explicit circle bijection sends each new piece to the circle of its
original segment.

`MarkedSewingSubdivision` applies this to the actual two original marked
boundaries and the actual selected interval embeddings. It proves the
successor equality and the boundary-circle bijection, retaining the actual
sewn connected-facet attachment at every new piece. The comparison uses
finite positions on each old segment occurrence; it has not been flattened
into the single new marking on each original regular edge or circle.

## Precise remaining work

1. Flatten the nested finite positions of `MarkedSewingSubdivision` into
   the actual original-component markings of `commonRemarkLeft` and
   `commonRemarkRight`. Handle suppression through a common refinement,
   retain the order of the selected interval labels, and supply the
   corresponding second-side and whole-circle comparisons.
2. Transport the actual maximal regular intervals and circles, cyclic
   trivalent flags, continued ordered binding sides and all boundary
   attachments under these subdivision comparisons. Assemble the full
   `WebPrefoam.Iso` under arbitrary independent re-marking. The cut-surface
   isomorphism proved here alone is not that isomorphism.
3. Apply the result to both orders of the same prescribed pair of open
   sewings, then construct the open associator. The direct rounded-Hom
   adapter, units, categorical coherence and planar interchange follow
   in the requested order and are not proved in this PR.

No new sorry, axiom, native_decide, external admission, structure field or
unused mathematical obligation is added. `exists_derivedGluingTheory` and
its inherited admission remain unchanged.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, l.597–620 and (2.19), l.616–620, or the F l.1213–1219,
1272–1283 passages cited by the preceding C3 work. The remaining items
above are formalization obligations. The progress is recorded in PI-013.

## Validation

Regenerated `ExoticS4/CILint.lean` immediately before the final full local
`nice -n 10 lake build` (35,351 jobs), which passed without new warnings,
and again immediately before the full local `nice -n 10 lake lint`, which
passed for `ExoticS4.CILint`. All eight new modules are imported and have
50–156 lines. All 63 public declaration kernel audits report only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`, without
`sorryAx`. `git diff --check` passed; active paper-issue IDs are unique.
Only one lake process ran at a time, with the prescribed disk, memory and
load checks and the prepared shared package tree. Build output is removed
after pushing.
