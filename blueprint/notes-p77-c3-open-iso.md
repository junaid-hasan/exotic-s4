# C3 ordered binding chains and the full original boundary expansion

Worker p77-c3-open-iso continues route (b) from merged
[#2116](https://github.com/kim-em/exotic-s4/pull/2116) in
[#2119](https://github.com/kim-em/exotic-s4/pull/2119), targeting main.
The common original markings remain fixed. No independent circle-cut
invariance or closed common web is assumed.

## Proved binding comparison

`MarkedBindingChains` defines a directed binding step by the actual
`remainingNext` between two retained original binding-side occurrences.
No regular piece is traversed. Local ordered blue compatibility proves
that every such step preserves the continued binding and its ordered
side. Conversely every common trivalent vertex joins its original
ordered sides by an actual directed step in the appropriate direction.
`bindingChainEquiv` therefore identifies the quotient by these actual
steps with `ContinuedBinding × FacetSide`, including newly closed
bindings. It is not a quotient defined by proposed output labels.

`RegularIntervalReachability` proves that connectedness to an initial
interface implies directed reachability along that particular maximal
interval. The predecessor of a reachable piece belongs to the same
interval, since a finite injective path cannot enter through its initial
interface. `MarkedBindingChainEndpoints` applies this result to original
binding pieces. Incoming and outgoing external sides give bijections
with actual initial and terminal binding-chain pieces.
`bindingInterval_endpoints` proves that actual finite continuation reaches
the other interface of the same ordered continued side.
`bindingInterval_path` includes every original occurrence on that side,
not only the two interfaces. An occurrence belongs to a maximal interval
exactly when its continued binding has two external endpoints.

`MarkedBindingChainCircles` proves that the remaining original binding
pieces lie on closed chains exactly when their continued bindings have
zero external endpoints. `bindingCircleEquiv` identifies the actual closed
chain circles with `ClosedContinuedBinding × FacetSide`. Injectivity uses
actual boundary-cycle equality, through the quotient of directed binding
steps; facet attachment equality alone is not substituted for it.

`MarkedBindingChainSubdivision.bindingSubdivision` includes every
original binding occurrence exactly once at an oriented finite position
on an open or newly closed ordered side. Internal successor steps, both
open interfaces and the circular last-to-first step are preserved. All
positions retain the actual sewn facet of the continued ordered side.

## Full original boundary expansion

`MarkedBoundaryExpansion.boundaryExpansion` combines the proved binding
subdivision with the existing regular subdivision. Its domain expands the
actual alternating output binding sides and regular intervals, the actual
regular circles and the newly closed ordered binding sides. Its codomain
is the entire actual `RemainingSegment` set. Thus it includes original
binding occurrences omitted by `retainedSubdivision` alone.

`boundaryExpansion_next` proves full successor conjugacy. The open
binding-chain terminal piece is the actual side immediately before its
outgoing regular interval; the incoming binding-chain initial piece is
the actual side immediately after its incoming regular interval. These
interface identities discharge both binding/regular transitions. Internal
steps and both kinds of closed circle are also compared. The induced
`expansionCircleEquiv` retains every actual cut-boundary circle.

`MarkedBoundaryExpansionOutput.expansionOutputBase_next` identifies the
expanded component successor with the actual output corner successor,
with the actual regular circles and newly closed ordered binding sides
kept separately. `boundaryExpansion_outputFacet` proves that every
original remaining occurrence has exactly the sewn cut-facet attachment
of its constructed actual output boundary circle. Original circular
bindings are separate from `RemainingSegment` and retain their existing
unchanged attachments. No original binding-side occurrence is discarded.

## Exact remaining associator construction

This proves the full original-piece expansion for each actual marked
open composite, and hence also for each induced residual sewing. It does
not yet prove the full open `WebPrefoam.Iso` between the two bracketings.

1. Construct the other actual first sewing from the simultaneous original
   selections. The original middle circles selected only by the first
   family must be restored to its marking before the other family is
   removed. Construct the corresponding left-input residual sewing on
   that actual output; the current `ResidualRightOpenWebSewing` constructs
   only the first bracketing from these original data.
2. Transport the second actual sewing through `boundaryExpansion`,
   retaining its selected regular occurrences while expanding the
   intermediate ordered binding sides. Prove that this operation agrees
   with the simultaneous original sewing and successive suppression.
   The conjugacy proved here concerns the input boundary of that next
   sewing; it is not yet a comparison of its actual sewn output. In
   particular one must preserve newly closed binding circles as separate
   cut-boundary components through that second operation.
3. Use that comparison for both actual bracketings. Combine the existing
   simultaneous regular-edge endpoints and circle maps, external cyclic
   flags, full binding quotient normalization and mixed-sewn facet,
   boundary-count, genus and dot associators into `WebPrefoam.Iso`.
4. Then construct the rounded-Hom adapter, units and coherence consumed
   by #2033, followed by planar interchange. F l.245–250 requires coherent
   placement compatible with ordinary composition; no theorem in this
   continuation discharges those later requirements.

Evaluation, saddle relations and radicals remain with p72 and are
unchanged. No new sorry, axiom, native_decide, admission, structure field
or unused mathematical hypothesis is added. The inherited derived gluing
existence admission remains. Main.lean, PLAN.md, dependency files and
upstream Lean/Lake are unchanged. No GitHub comments were posted.

Paper check: BHPW Figure 1, l.478–487, stacking and rounded Hom at
l.597–620, ordered closed bindings at l.728–740, and F l.245–250,
1213–1219, 1272–1283 introduce no new discrepancy in this work. The
remaining comparisons above are formalization obligations. PI-013
records the exact scope without retracting its existing qualifications.

## Validation

The final full local `nice -n 10 lake build` passed all 35,557 jobs,
without warnings. Full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each final command and includes all seven
new Lean modules. Their lengths are 52–217 lines. Kernel dependency audits
of all 80 new public named declarations report no `sorryAx`; the only
reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
`git diff --check` passed. PI-013 preserves its prior evidence, claim,
severity and open status, and active issue IDs are unique. The lint run
caught one redundant simp annotation on an initial-position identity;
it was removed before the final full build, lint and kernel audit.
Prepared shared packages and one lake process at a time were used within
the prescribed resource limits. Worktree build output is removed after
the final push. Nothing has merged at the time this note is written;
#2119 will be marked ready and squash auto-merge requested.
