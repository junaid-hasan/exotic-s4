# C3 complete coarsened complementary interval selections

Worker `p57-c3-adapter-completion` continues merged
[#2096](https://github.com/kim-em/exotic-s4/pull/2096) in
[#2099](https://github.com/kim-em/exotic-s4/pull/2099), targeting main.
The branch starts at `b39aee6e5` and integrates `6503eeca3`, including
[#2097](https://github.com/kim-em/exotic-s4/pull/2097). Main.lean and PLAN.md
are unchanged. Associativity and coherence remain outside this work.

## Proved constructions

`MarkedCircleCuts` proves the converse of whole-circle support: an original
vertex-free circle belongs to the whole complementary selection exactly
when every original marked position belongs to the complementary support.
Consequently every other original circle has an actual unselected piece,
which supplies its cut. No proposed cut is a hypothesis.

`MarkedCircleCutPositions` rotates that piece to zero. The embedding retains
every original marked piece and preserves actual successor and predecessor,
including wraparound. `circleIntervalEquiv` identifies all local maximal
intervals with the actual maximal intervals on that original circle.
`circleInterval_endpoints` identifies their actual terminal pieces. Thus
rotation does not divide a maximal interval or select a different path.

`CutCircleIntervals` proves that selected paths cannot cross the unselected
cut and contain every finite position between their endpoints. Maximality
implies strict disjointness of the closed endpoint intervals.
`CutCircleContraction` suppresses their internal marks and constructs each
maximal interval as one actual marked piece. The cut piece is retained and
unselected, proving actual separation also at the last-to-first step.
`MarkedCircleIntervalContraction` applies this to the actual original circle
intervals and preserves their original circle attachments and regular ports.

`MarkedBoundaryCoarsening` combines the existing edge coarsening with these
circle coarsenings in one actual marking. Old whole-circle sewing components
return with zero inserted marks, as fixed regular pieces retaining their
original facet attachments. Its whole-circle range comparison is consumed
and is proved for both actual boundaries in
`MarkedComplementaryWholeCircleSupport`; no such comparison is assumed in
the actual complementary constructions.

`MarkedIntervalComponents` partitions the entire actual maximal-interval
family by its unique original edge or circle. `MarkedCoarsenedSelections`
combines these families into one embedding, proving injectivity and actual
separation across different components as well as within each component.
`MarkedComplementarySelections` supplies both actual embeddings indexed by
exactly `ComplementaryInterval`. This includes the case where an original
exterior-edge interval lies on a closing circle, and the converse. Every
original complementary interval appears once on each side.

`IntervalEndpointPositions`, `MarkedEdgeCoarsenedEndpoints`, and
`MarkedCoarsenedEndpoints` identify both actual original endpoints of every
coarsened interval. Original trivalent edge ends retain their edge and
orientation, and regular ports remain regular. Both ends of a circle
interval remain regular ports. `MarkedComplementaryEndpoints` applies these
results to the full reflected exterior and arbitrary closing selections.

`MarkedCoarsenedAttachments` and `MarkedComplementaryCoarsenedSurfaces`
prove that every selected interval and whole-circle facet attachment
agrees with the contracted complementary cut surfaces of #2093. All
original facet genera remain unchanged before sewing, as do the ordered
circular-binding attachments of the actual marked surfaces.

`MarkedComplementarySewing` constructs an actual `MarkedSewing G.reverse H red`
for each color, using both complete selections and all proved separation
conditions. `complementaryMarkedFacetEquiv` identifies the actual connected
facet quotient with the contracted complementary cut surface, preserving
every original exterior and closing facet class. Every additive original
facet contribution, the number of sewn maximal intervals on each component,
the componentwise Euler characteristic, and the blue-dot sum agree. No
boundary-count or genus equality after sewing is inferred from Euler
characteristic alone.

## Exact stopping point and continuation

Task (1), coarsening partially selected original circles, is complete.
Task (2) has complete per-color actual marked sewings, a shared complete
interval family, both actual endpoints, selected attachments, connected
facets, Euler characteristics and dots. It does **not** yet have the full
complementary `MarkedWebSewing` or `WebPrefoam`, or the closed evaluation
comparison. No new theorem or data definition uses a sorry or an admission.

1. Identify the actual coarsened boundary permutations, up to regular
   subdivision, with #2093's contracted presentations, including retained
   noncomplementary pieces, every boundary circle and restored old whole
   circles. The selected-attachment and connected-facet comparisons here
   do not give this full permutation identification. In particular compare
   the remaining boundary counts to obtain the sewn genera.
2. Construct the common trivalent vertices and their three cyclically
   ordered flags across both colors. Derive both port conditions and
   ordered blue-side compatibility from the actual compatible closing
   prefoam. The endpoint theorems above retain the actual data needed, but
   the common-vertex matching itself is not supplied. #2097's re-marking
   transports existing common flags; it does not construct these new
   complementary common vertices.
3. Recover the entire original input web, construct the complementary
   `WebPrefoam`, and prove independence from the first filling. Compare
   both closed prefoams on bindings, ordered attachments, connected
   facets, boundary counts, genera and dots, then prove equality of their
   closed evaluations. The per-color `MarkedSewing` and Euler comparison
   here do not establish closed evaluation equality.
4. Use the arbitrary-closing signed equations of #2082 and this comparison
   for both signs of general open saddle insertion at BHPW l.774. Next
   construct linear partial composition, prove preservation of evaluation
   radicals in both arguments, and descend to the quotients.
5. Assemble the available local data toward `exists_derivedGluingTheory`.
   Its inherited sorry remains. The embedded comparison, rounded and
   graded Hom, identification with the undeformed geometric matching disk
   category, dg disk turn and signed bends, all-input spatial ball
   presentations including nullary inputs and Koszul reindexing, and
   ordinary lasagna marking against the same evaluator remain as recorded
   in [the p41 note](notes-p41-c3-signed-saddle.md). No new hypothesis or
   structure field replaces any missing construction. Associativity and
   coherence belong to p55.

## Paper check

No new discrepancy is established at BHPW l.430–432, 478–487, 597–627,
728–774 or F l.1213–1219. The remaining comparisons are formalization
obligations. PI-013 is updated with the exact scope. Active issue IDs
were checked after integrating main and are unique.

## Validation

Regenerated `ExoticS4/CILint.lean` immediately before the final full local
`nice -n 10 lake build` (35,371 jobs), which passed without new warnings,
and again immediately before the final full local `nice -n 10 lake lint`,
which passed for `ExoticS4.CILint`. All eighteen new modules are included;
each has 70–203 lines. The first full build detected a declaration-name
collision with #2097's independently developed endpoint lemmas; the
specialized numerical-position lemmas were renamed before the final
successful build and lint.

All 138 kernel dependency audits of the new definitions, equivalences
and theorems report only `propext`, `Classical.choice` and `Quot.sound`,
without `sorryAx`. No new declaration inherits an admission.
`git diff --check` passes; there are no added sorry, axiom or native_decide
lines, no long lines in the new Lean modules, and active paper-issue IDs
are unique. Main.lean, PLAN.md, ExoticS4.lean and dependency files are
unchanged. One lake process at a time; prepared shared packages and cached
artifacts only, with the prescribed disk, available-memory and load checks.
No GitHub comments were posted. Worktree build output is removed after
pushing.
