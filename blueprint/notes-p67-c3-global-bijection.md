# C3 global complementary sewn boundaries and genera

Worker `p67-c3-global-bijection` continues merged
[#2106](https://github.com/kim-em/exotic-s4/pull/2106) in
[#2109](https://github.com/kim-em/exotic-s4/pull/2109).
The branch started from main at `1c5c0ede2` and incorporates merged
#2107 and #2111. This completes the global piece comparison and the
componentwise sewn boundary-count and genus comparisons in task (1).
Full input-web recovery and the closed evaluation equality remain open.

## Complete original and actual piece bijection

`MarkedCoarsenedPieceFamilies` partitions the entire original contracted
boundary into ordered binding sides, all original edge pieces, and all
partially selected original circles. Injectivity and coverage are proved,
including every untouched original unit piece and every selected maximal
interval. No component-disjointness or surjectivity hypothesis is supplied.

`MarkedGlobalCoarsening.globalCoarseningEquiv` constructs exactly

```lean
ContractedSegment (next F red circle n) R ⊕ C ≃
  Segment F red selected
    (coarsenedMarks F red circle n R hR selected hwhole)
```

The old whole-circle summand `C` is essential and restored with one piece
per original circle. `MarkedCoarsenedSuccessors` proves the full successor
conjugacy, with identity on `C`. This includes both binding transitions,
all retained pieces and circle wraparound. It induces the complete
boundary-circle bijection. `MarkedGlobalCoarseningSelections` identifies
every selected interval with the existing actual coarsened selection.
`MarkedGlobalCoarseningFacets` proves every original facet attachment.

`RegularContractionReverse` reflects the entire contracted permutation,
exchanges initial and terminal occurrences, and conjugates its inverse
successor to the contraction of the inverse original successor.
`RegularContractionEquiv` transports the complete contraction along an
actual successor conjugacy preserving support. Its hypotheses are all
consumed. `MarkedComplementaryGlobalComparison` composes these with the
actual reflection. Both exterior and arbitrary closing global bijections
retain successor and exactly the interval selections used in the actual
complementary marked sewing.

## Sewn boundary circles, attachments and genera

`PartialSewingFixedCircles` proves that restoring untouched whole circles
to the first input adds precisely their fixed circles to the sewn
permutation. `ComplementaryGlobalSewnBoundary.complementarySewnGlobalEquiv`
conjugates the original contracted sewn permutation plus identity on the
old exterior circle family to the actual complementary marked sewn
permutation. `complementarySewnCycleEquiv` retains every original sewn
boundary representative and every restored whole circle.

`complementaryFullBoundaryEquiv` is the complete boundary-circle bijection
from `complementaryCutSurface` to `complementaryMarkedSewing.sewnSurface`,
including old ordered circular-binding sides. Its attachment comparison
in `ComplementaryGlobalBoundaryFacets` uses the existing
`complementaryMarkedFacetEquiv`. Restricting this bijection to each actual
connected facet proves `complementaryMarkedSewing_boundaryCount`.
Together with the previously proved componentwise Euler equality, it gives
`complementaryMarkedSewing_genus`. The actual complementary output prefoam
also has these contracted genera.

`complementaryCutSurfaceIso` packages the full comparison as an actual
`TauCeti.NilPreFoam.Iso`, after the constructed boundary reindexing.
`complementaryCutSurfaceIso_dots` retains all blue dots with the same
component map. This is an isomorphism of cut surfaces. It does not
identify the entire complementary output web with the original input web,
or compare the closed prefoams used by evaluation.

## Precise remaining construction

Let `E := D.complementaryMarkedWebSewing h H`. For each color, construct
bijections from `(E.sewing red).RegularInitial` to the original color-`red`
edges of `W`, and from `(E.sewing red).RegularCircle` to `W.CircleOf red`.
These must use the actual two successive sewings, not only equality of
cut-boundary circles. They must preserve both regular interval endpoints
and the original cyclic slots under the already constructed
`complementaryOutputVertexEquiv`. The restored old whole circles belong
to this comparison, as do original circles containing selected intervals.
The global cut-boundary conjugacy and its facet attachments do not by
themselves give these regular-component identifications.

A concrete route is to classify the second sewing's retained regular
pieces. On its exterior, the untouched original pieces are precisely the
first sewing's selected interval occurrences; old whole sewing circles
are the separately restored pieces. On its closing side, outside the
complementary support, use `regularFillingEquiv` and the first
`retainedSubdivision` to recover the original first-input residual pieces.
Construct the bijection to all original first-input regular pieces,
prove both directions of actual regular adjacency through suppressed
sewing symbols, and then apply `initialEquiv`, `terminalEquiv` and
`componentCircleEquiv`. This full piece classification and adjacency
comparison have not been constructed here. Neither the first-sewing
flattening isomorphism of #2107 nor the endpoint refinement constructions
of #2111 assert this inverse-sewing recovery.

After full web recovery, transport `complementarySewnPrefoam` to the
original input web, retain ordered blue corners, and prove independence
from the first filling. Construct the full closed-prefoam isomorphism
with ordered bindings, attachments, genera and dots, then apply evaluation
invariance. No closed evaluation equality is claimed by this PR.

Following the requested order, general open saddle insertion for both
signs of BHPW (2.10), l.774, preservation of both evaluation radicals,
linear partial composition and quotient descent remain unproved.
`exists_derivedGluingTheory` retains its inherited admission. The other
C3 inputs recorded in the p41 and p64 notes remain. Associativity and
coherence are outside this worker's task.

## Paper check

No new discrepancy is established in BHPW Figure 1, l.478–487,
(2.19)–(2.20), l.597–627, or evaluation at l.728–779.
BHPW l.774 leaves (2.10) as an exercise; general open insertion is still
unverified. F l.1213–1219 remains the application. The remaining input-web
recovery and evaluation comparison are formalization obligations.
PI-013 records the proved scope without asserting a new paper issue.

## Validation

Full local `nice -n 10 lake build` passed (35,515 jobs), without warnings.
Full local `nice -n 10 lake lint` passed. The generated CILint imports were
regenerated immediately before each full command and include all thirteen
new modules (54–243 lines). All 109 public named declarations pass kernel
dependency audits using only `propext`, `Classical.choice` and `Quot.sound`
or no axioms; none uses `sorryAx`. `git diff --check` passes and active
paper-issue IDs are unique. Shared prepared packages and cached artifacts
only, one lake process at a time, prescribed resource checks. No new sorry,
axiom, native_decide or external admission. Main.lean, PLAN.md,
ExoticS4.lean and dependencies are unchanged. No GitHub comments.
