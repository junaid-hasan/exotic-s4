# C3 open-web composition after regular continuation

Worker p31-c3-open-web-interface continues merged
[#2068](https://github.com/kim-em/exotic-s4/pull/2068) in
[#2071](https://github.com/kim-em/exotic-s4/pull/2071).
The exhaustive external-interface bijections, full binding and corner
comparison, and output `WebPrefoam` are constructed. Associativity up to
prefoam isomorphism is not proved. Evaluation compatibility belongs to
p27 and is excluded.

## Exhaustive external incidence

`MarkedBindingInterface` identifies all retained nonregular pieces with
original ordered binding sides. A marked regular piece reaching an
original trivalent endpoint is selected exactly when that vertex is
common. This strengthens the endpoint exclusion of #2068 to an if and
only if statement on actual selected pieces.

`MarkedExternalInterface` proves that a retained binding side has a
regular successor precisely when its outgoing endpoint is external,
and a regular predecessor precisely when its incoming endpoint is
external. At a common trivalent endpoint, the actual selected interval
continues to another binding side after suppression. It cannot be an
unrecorded end of a regular interval. `RegularInterface` then supplies
the exhaustive bijections `regularInitialEquiv` and
`regularTerminalEquiv`, without an assumed interface condition.

After the incoming/outgoing correction in
[the p38 note](notes-p38-c3-composition-orientation.md), the initial bijection
uses `(i,!red)` and `(j,!red)` on the two original inputs. The terminal
bijection uses `(i,red)` and `(j,red)`. Common induced endpoint directions
are opposite, and both external orientations are retained.
`regularExternalEndpoints` joins these actual external interfaces through
the directed maximal regular paths. Its path and sewn facet are proved.
`bindingNext_regularExternalEndpoints` proves that contraction of that
regular path joins exactly its two actual original binding-side pieces.

## Continued bindings and corner circles

`MarkedBindingContinuation` proves the actual common-vertex successor
formulas on retained ordered binding sides, after suppressing selected
regular symbols and contracting regular paths. The red side uses the
distinguished red flag. Positive and negative blue sides consume precisely
`MarkedWebSewing.Compatible`, the same local common-flag condition used
in #2066. `continuedCycle` descends the original binding quotient to its
actual contracted cut-boundary cycle.

`MarkedExternalSides` identifies actual external sides with ordered sides
of the open continued bindings. `regularSideEndpoints` is the induced
permutation obtained by following the actual maximal regular intervals.
`MarkedBindingCycles.bindingCycleEquiv` proves that every contracted
cut-boundary circle meeting bindings is exactly a newly closed ordered
binding side or an external corner cycle. The proof constructs contraction
and expansion and proves both inverse identities. It does not assume
injectivity, exhaustiveness, or a proposed corner comparison.

`MarkedExternalEnds` retains the actual original external flags, including
their colors, directions, and cyclic positions. `MarkedOutputWeb.outputWeb`
has those external vertices, actual regular intervals as edges, and actual
closed regular cycles as vertex-free circles. Its endpoint bijection
preserves both original inputs' external directions and all flag positions
after the incoming/outgoing correction recorded in the p38 note. `outputIntervals` uses #2066's actual oriented continued binding
endpoint bijection. `outputCorners` alternates those continued ordered
sides with their actual adjacent regular intervals.

`AlternatingBoundaryCycles` compares alternating boundary circles with the
cycles traversed two steps at a time on ordered sides.
`MarkedOutputBoundary.outputBoundaryEquiv` assembles the full comparison
with #2068's actual regular-contracted sewn boundary, including all old
circular bindings, newly closed bindings, and regular circles.
`outputSurface` reindexes the actual sewn surfaces along that proved
bijection, preserving each connected facet, nonnegative genus,
componentwise boundary count, and exact Euler characteristic.

## Output prefoam

`MarkedWebPrefoam.webPrefoam` assembles the output web, continued interval
bindings, old and newly closed circular bindings, output corner cycles,
actual sewn surfaces and summed blue dots. Its only additional hypothesis
is the existing local ordered blue-side compatibility. No output web,
output surface, genus condition, interface bijection, cycle equivalence,
or associator is supplied as a hypothesis.

The old and newly closed ordered binding attachments, regular-circle
attachments, and attachments of both output binding and regular-edge
corner segments are proved. Each regular output edge retains the facet
of its actual initial regular piece. The output Euler theorem uses the
original facet Euler characteristics, subtracts one for each selected
regular interval, and subtracts zero for common whole circles. Dots are
the existing sum on the same actual sewn blue facets; their total is
preserved.

## Remaining associativity and geometric adapter

The binary output does not yet induce the common marked selections on
each intermediate output in a triple sewing. The next construction must
start with compatible common-web selections on the three original
prefoams, transport the still-unsewn intervals and circles through the
first regular and binding contractions, and construct the two resulting
`MarkedWebSewing` instances. Their common regular boundary points must be
tracked explicitly; supplying an isomorphism of the proposed outputs
would assume the desired comparison.

For those two actually constructed iterated outputs, one must prove an
isomorphism preserving external flags and incidence, open and circular
bindings, all ordered sides, connected facets, genera and blue dots.
The existing `BindingContinuation.trace_trace` proves successive versus
simultaneous continuation of external endpoints only. It does not
construct those induced marked selections or supply the full prefoam
associator. No associativity theorem for the output prefoams is claimed
here.

The direct rounded-Hom adapter from `TauCeti.WebWithBoundary` is also
still unconstructed. The existing `exists_derivedGluingTheory` admission
and the full C3 prerequisite for the signed spatial disk action remain.
This PR completes the binary combinatorial output on the actual marked
common-web data, not the embedded foam bicategory or evaluation
compatibility.

## Paper check and validation

No discrepancy was established in BHPW l.458–487, 597–627, 728–740 or
F l.1213–1219, 1272–1283. Associativity and the rounded-Hom adapter are
remaining formalization obligations; no new paper-issues row is warranted.
No new `sorry`, axiom, `native_decide`, standard topology admission or
unused hypothesis is added. Main.lean and PLAN.md are unchanged. Each new
Lean file is below 500 lines.

The final full local `nice -n 10 lake build` passed without warnings
(35,111 jobs), and the final full local `nice -n 10 lake lint` passed for
`ExoticS4.CILint`. The generated import list was regenerated immediately
before each command. Kernel audits of both exhaustive interfaces, regular
paths and contraction, ordered common-vertex continuation, the binding
and corner cycle equivalences, output web and prefoam, actual binding and
regular-edge/circle facet attachments, Euler formula and dot sum report
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed. Active paper-issue IDs have no duplicates.
Only prepared shared packages and cached artifacts were used, with one
lake process at a time and resource checks before builds.
