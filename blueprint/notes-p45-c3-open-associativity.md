# C3 open marked subdivision transport

Worker p45-c3-open-associativity, PR #2087, starts from main at
`9b64e5bd7` with merged #2081, and integrates #2085 at `28331eb5b`.
This implements the oriented subdivision bijection requested in
`notes-p38-c3-induced-sewings.md`. It is partial progress toward the
requested open associativity and coherence, not a prefoam associator.

For any finite boundary permutation `p` and regular predicate `R`,
`RegularPathSubdivision` defines the length of a maximal regular interval
as its first exit time. It proves positivity, coverage, unique initial
piece and position, internal successor compatibility, and agreement of
the last position with the actual terminal piece. Every label constant
on the boundary successor is preserved at every position.

`RegularPiecePartition` proves that the complement of all interval pieces
is precisely the actual closed regular part of `RegularContinuation`.
Its successor is a permutation by finite injectivity; its periodicity
supplies membership in the existing closed regular part. No termination,
exhaustion, intermediate marking or subdivision equivalence is assumed.
`BoundaryCycleSubdivision` chooses an origin on each actual circle and
uses its minimal period to enumerate its pieces exactly once, retaining
the last-to-first successor. The origin uses `Quotient.out`; no canonical
choice or equivariance under changes of origin is asserted.

`RegularSubdivisionTransport.subdivision` combines these constructions:

```
((a : RegularInitial) × Fin (edgeMarks a + 1)) ⊕
((c : RegularCircle) × Fin (circleMarks c + 1)) ≃ retained regular pieces.
```

Every old or newly closed regular circle is included. The inverse has
exactly the direction requested in #2081's note. Initial and terminal
interfaces, internal interval successors, all cyclic successors, and all
constant original facet labels are preserved.

`MarkedSubdivisionPositions` identifies the existing marked regular
pieces with their regular component and finite position.
`MarkedOutputSubdivision.retainedSubdivision` applies the constructed
counts to the **actual** output web and `webPrefoam`, with every output
regular circle retained. Its facet theorem identifies each marked output
piece's actual cut-surface attachment with the attachment of its retained
original piece. Its initial and terminal theorems use the actual
`outputEdgeEquiv` and `regularEndpoints`, not a proposed incidence map.
`MarkedSubdivisionAdjacency.retainedSubdivision_adjacency` identifies the
existing output marked-boundary adjacency with actual retained adjacency.
It proves separation and disjointness for transported retained selections.

`MarkedResidualIntervals` includes disjoint regular interval selections
from either original input, in that input's existing subdivision. Their
original separation suffices after the first sewing: an immediate crossing
of a sewing interval exits on the other input and cannot create another
same-input adjacency. `transportedLeftSelection_separated` and
`transportedRightSelection_separated` give separated embeddings into the
actual marked output boundary. Their hypotheses are exactly original
interval disjointness and original separation; neither asks for an
intermediate sewing or separation after sewing.

The stopping point is construction of the **full induced marked web**.
The proved output marking retains all regular circles. An induced sewing
with whole-circle selections still needs to identify untouched original
circles among the output circles and restrict the marking after removing
those circles. The two original middle-boundary presentations also need
a common subdivision carrying both selections; this PR transports
selections already expressed in the first sewing's subdivision. Finally,
one must identify the transported common trivalent flags and regular ports,
assemble both `MarkedWebSewing` instances, and derive their ordered-side
compatibility. These constructions are not added as hypotheses.

Consequently the full open-web associator, the direct
`TauCeti.WebWithBoundary` rounded-Hom adapter, units and coherence, and
planar interchange remain unproved. The existing closed-common-web
associator is unchanged. No evaluation, saddle relation or radical result
is added; no assembly of `exists_derivedGluingTheory` is claimed.
`Main.lean` and `PLAN.md` are unchanged.

Paper check: no new discrepancy in BHPW (2.19), l.616–620, or
F l.1213–1219, 1272–1283 was found. The subdivision and remaining induced
marked-web constructions are formalization obligations. PI-013 records
this progress without adding a paper-error claim.

Validation: regenerated `ExoticS4/CILint.lean` immediately before the final
full local `nice -n 10 lake build` (35,193 jobs), and again immediately
before the final full local `nice -n 10 lake lint`; both passed. The
generated imports include all eight new modules. Sixteen kernel dependency
audits of the subdivision, actual output attachments, endpoints, adjacency,
disjointness and original-input selection transport report only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx`. No new `sorry`,
`axiom`, `native_decide` or external admission is added. All eight new
Lean files have fewer than 220 lines. `git diff --check` passed.
