# C3 endpoint refinements and recovery of suppressed marks

Worker p69-c3-refinement-invariance-assoc continues merged
[#2107](https://github.com/kim-em/exotic-s4/pull/2107) in
[#2111](https://github.com/kim-em/exotic-s4/pull/2111), targeting main.
This is partial progress on task (1). Arbitrary independent common-refinement
invariance and the open-web associator are not asserted. Evaluation,
saddle relations and radicals remain with p67.

## Computed endpoint subdivisions

`FiniteRefinementSubdivision` constructs the extra marks of an original
piece as the difference of its two refined endpoint indices minus one.
Strict monotonicity proves that every endpoint gap is positive. The gap
sum telescopes to each actual included endpoint index. Consequently the
flattened count equals the independently specified refined count, and
every concatenated position equals the included initial endpoint index
plus its inner position. A selected interval receives zero extra marks
exactly when its refined endpoints remain consecutive.

`EndpointRefinementSubdivision` applies this construction to actual
finite endpoint-set inclusions with shared extremes. It preserves every
endpoint value, computes both extreme indices, and identifies the
included initial index of every surviving closed piece with its exact
target piece index. No equality of independent original counts is assumed.

`MarkedEndpointSubdivision` applies these counts on every actual regular
edge and unselected circle of a prefoam boundary. `flattenMarks_endpointExtra`
proves equality of the computed flattened marking and the prescribed
marking. The first new piece has the exact included endpoint index.
`MarkedRefinementPositions` transports the proved count equality and
proves that every surviving selected interval is exactly its target
occurrence, with both endpoint values and its original component.

## Recovering marks suppressed by another selection

For source endpoint sets `s`, `t` and selected families `ι`, `κ`, let `u`
be `commonSuppressed ι κ`. Define the two intermediate endpoint sets as
`s ∪ u` and `t ∪ u`. `ProtectedCommonRefinement` proves that each contains
both the relevant original endpoint set and `u`. The first is exactly
`suppress (s ∪ t) ι`, and the second exactly `suppress (s ∪ t) κ`.
Thus each comparison restores precisely the original marks removed by the
other selected family, while keeping its own selected closed intervals
single pieces. Both original extremes are retained. These statements
require no assertion that the jointly suppressed marking refines either
original marking.

`EndpointRefinementData` records the actual original and refined finite
endpoint locations, their common extremes and endpoint inclusion. All
extra counts, target counts and selected target occurrences are computed.
Every field is consumed by these constructions and their comparisons.
`CommonEndpointRefinementData` constructs the four refinements from `s`,
`t` and `u` to their respective intermediate endpoint sets. The two
comparisons through each intermediate have exactly the same target
counts and selected target occurrences, including each original label.
No subdivision counts or proposed selected-occurrence map are assumed.

`CommonMarkedEndpointRefinement` instantiates those constructions with
the actual component selections of `MarkedSewing`. It supplies
`originalLeftRefinement` and `commonLeftRefinement` for the original
sewing and the actual `commonRemarkLeft`, and the analogous right-input
constructions for `commonRemarkRight`. Every actual selected interval
survives its constructed refinement. The two comparisons have identical
target counts. `commonLeftRefinement_targetPiece` and
`commonRightRefinement_targetPiece` prove equality of the actual selected
target occurrence for each original interval label. Thus the endpoint,
count and selected-label obstruction identified in #2107 is resolved,
including inverse comparisons for the suppressed interior marks.

## Full output prefoam comparison and remaining assembly

`MarkedWebEndpointRefinement.endpointRefine` constructs the actual common
open-web sewing after specified endpoint refinements on both input
boundaries and in both colors. Its source selected intervals must survive
as actual closed target pieces; this mathematical condition is consumed
to prove the zero-extra-mark requirement of flattening. The target counts
and selected target occurrences are proved equal to the prescribed ones.
`endpointRefineWebPrefoamIso` uses #2107 to construct a full actual
`WebPrefoam.Iso`, preserving oriented flags, all cyclic slots, colors,
ordered binding sides, every cut-facet attachment, the independently
computed genera and blue dots. No output-web or prefoam comparison is an
input.

Still needed: assemble the two per-color common re-markings as full
`MarkedWebSewing` presentations and identify their two computed refinements
after transporting the count equalities. The exact selected-occurrence
equalities above supply the interval comparison, while existing
`remarkLeft`/`remarkRight` retain the common vertices, cyclic slots,
regular ports and binding data. Compose the two full prefoam isomorphisms
through this identified presentation. This final full common-web
comparison has not been proved here. Independent circle cut shifts still
need their full output-web incidence comparison, extending the existing
cut-surface comparison; whole-circle reconciliation must then be combined
with it. Hence arbitrary independent re-marking invariance remains open.

After that, compare the two orders of the same prescribed open sewings.
The open associator, direct rounded-Hom adapter, units, coherence and
planar interchange remain open in the requested order. None is replaced
by an existence hypothesis or admission. The inherited
`exists_derivedGluingTheory` admission remains unchanged. No new sorry,
axiom, native_decide or external admission is added. Main.lean, PLAN.md,
ExoticS4.lean and dependencies are unchanged. No GitHub comments were posted.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, composition and rounded Hom at l.597–620, or
F l.1213–1219 and 1272–1283. The remaining comparisons are formalization
obligations. PI-013 records this progress without changing its severity.

## Validation

The final full local `nice -n 10 lake build` passed all 35,489 jobs without
warnings, and the final full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each command and includes all nine new
modules. They contain 84–278 lines each. Kernel dependency audits of all
85 new public named declarations report no `sorryAx` and only `propext`,
`Classical.choice` and `Quot.sound` where axioms occur. Diff checks passed;
active paper-issue IDs are unique after merging main. Shared prepared
packages, one lake process and the prescribed disk, memory and load
limits were used. Worktree build output is removed after the final push.
