# C3 external corner contraction and output prefoam

Worker p20-c3-corner-contraction continues merged
[#2054](https://github.com/kim-em/exotic-s4/pull/2054).
Evaluation compatibility is excluded and belongs to p19.

## Corner-contraction comparison

For two possibly distinct prefoams `F`, `G`, closed-web embeddings `ι`, `κ`,
and their existing local blue compatibility `h`, the construction proves

```lean
externalCorners F G ι κ red :
  FacetCorners (externalWeb ι κ) (externalIntervals F G ι κ) red

externalCornerCycleEquiv F G ι κ h red :
  (externalCorners F G ι κ red).Circle ≃
    ExternalBoundaryCycle F G ι κ red
```

The latter is the subtype of the **actual sewn boundary cycles** containing
an unselected original regular edge. No corner equivalence or proposed
output is supplied as a hypothesis. The corner constructor itself does not
need compatibility; compatibility is consumed by the cycle comparison.

`ExternalCorners` restricts the original corner bijections to unselected
edges. The oriented external endpoint of each open continued binding
identifies its ordered sides with exactly one original external side at
either endpoint. The initial and terminal side-to-edge bijections give the
external successor. `externalEdgeEquiv_vertex` proves the junction equation,
including the reversed orientation on the second prefoam.

`ExternalCornerCycles.bindingSide_label_next` proves that a function on
continued ordered sides descends to sewn cycles when it identifies the two
ends of every external edge. At common vertices the existing compatibility
and the concrete two-step equations preserve the continued binding and
ordered side. At external edges the two local bijections give exactly the
two steps of the output corner permutation.

The function `continuedSideCycle` takes values in newly closed ordered
binding sides plus actual external corner cycles. `contractBindingCycle`
descends it to the reduced sewn cycles. Conversely `externalCornerToSewn`
inserts the original binding subdivisions and external regular edges.
`contractBindingCycle_externalCornerToSewn` proves that contraction after
expansion returns the same corner cycle, proving injectivity. Every sewn
cycle containing an external edge meets an open binding by #2054, so it is
in the image. This proves the displayed equivalence without selecting
initial points for cycles or identifying different open bindings on one
external cycle.

## Output prefoam

`PartialWebPrefoam.compositeBoundaryEquiv` combines the corner equivalence
with #2054's closed-side partition, the retained old circular binding sides,
and the retained regular circles:

```lean
(externalCorners F G ι κ red).Boundary
  (CompositeBindingCircle F G ι κ) ≃ BindingBoundary F G ι κ red
```

`PartialComposition.webPrefoam F G ι κ h` reindexes the unconditional sewn
cut surfaces along this equivalence. It has the actual external web,
continued interval bindings, old and newly closed circular bindings,
constructed corners, all sewn facet genera, and summed blue dots.
`webPrefoam_eulerChar` proves the full componentwise Euler equation.
The boundary attachment theorems retain old circular bindings on each side,
each ordered side of every newly closed binding, each external continued
side, each unsewn regular edge, and each external vertex-free regular circle.
Thus this completes the output for the current closed-web embedding domain.

## Remaining boundary-point adapter and associativity

The next requested construction is not completed. The current domain is
`BicoloredWeb.Embedding`, preserving all three edge ends at each vertex.
`edge_mem_range_iff` and `incident_mem_range_iff` show that a selected edge
has both endpoints selected and that every edge at a selected vertex is
selected. Its image is therefore a union of whole graph components. The
new corner construction removes subdivisions of **binding intervals**;
it does not introduce or suppress marked subdivisions of regular edges.

For BHPW (2.19), l.616–620, the rounded boundary of a morphism between two
webs with nonempty boundary points contains regular edges passing through
the marked points. The common web to be stacked occupies parts of those
rounded regular edges. It cannot be represented by a full-incidence closed
web embedding in the present constructor. `TauCeti.WebWithBoundary` has
actual boundary ports and finite-trace edge composition, but no comparison
from its marked regular-edge subdivisions to this partial cut-surface
sewing is constructed here. In particular its trace can create regular
circles with no trivalent vertices; these circles and their facet
attachments must be retained in a valid adapter.

A precise next construction is a cut-boundary presentation retaining the
regular-edge subdivisions at every boundary port, with an equivalence from
its cycles to the rounded Hom-boundary cycles. Sewing the common pieces
must then commute with suppressing the remaining regular subdivisions,
preserve ordered binding attachments and produce the actual regular
circles of `WebWithBoundary.comp`. This needs a genuine extension of the
boundary presentation, rather than another supplied compatibility field.
No such adapter is assumed or claimed as proved.

Following the requested order, associativity up to isomorphism of output
prefoams has not been attempted past this obstruction. The existing
`BindingContinuation.trace_trace` and `FacetIdentifications` compare only
endpoint traces and facet quotients. They do not yet identify the two
assembled output prefoams, their closed bindings, corner cycles, genera,
and dots. The existing `exists_derivedGluingTheory` admission and the C3
prerequisites for the signed spatial disk action/C9 remain.

## Paper check

No discrepancy is established in BHPW l.458–487, 597–627, 728–740 or
F l.1213–1219, 1272–1283. The boundary-point issue is a limitation of the
current formal representation, not an error in BHPW's rounded boundary.
No paper-issues row is added. No new `sorry`, axiom, `native_decide`, genus
assumption or candidate-output hypothesis is introduced. Main.lean and
PLAN.md are unchanged. No GitHub comments were posted.

## Validation

After merging main including #2056, the full local `nice -n 10 lake build`
(34,997 jobs) and `nice -n 10 lake lint` passed. The import list was regenerated
with `python3 scripts/generate-lint-imports.py` immediately before each.
Kernel dependency audits of the local bijections, corner constructor,
cycle comparison, full boundary equivalence, output prefoam, Euler formula
and all attachment theorems report only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. `git diff --check` passed. The active
paper-issue IDs were checked after merging main; no duplicates were found.
