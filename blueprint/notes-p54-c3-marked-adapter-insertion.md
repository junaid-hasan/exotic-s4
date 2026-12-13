# C3 actual complementary markings and edge interval contraction

Worker `p54-c3-marked-adapter-insertion` continues
[#2093](https://github.com/kim-em/exotic-s4/pull/2093) at `a080d9050`, in
[#2096](https://github.com/kim-em/exotic-s4/pull/2096). The branch integrates
main at `ed126f768`, including merged #2093 and
[#2094](https://github.com/kim-em/exotic-s4/pull/2094). This is partial
progress on the first requested task. It does **not** construct the full
complementary marked prefoam or prove the closed evaluation comparison.
General marked saddle insertion, radical descent and derived gluing
assembly are not claimed. Associativity and coherence belong to p52.

## Actual reflection and whole complementary circles

`RegularSubdivisionReverse` reverses every finite position on an
original segment and proves that the actual successor becomes the
predecessor, including transitions between original segments.
`MarkedBoundaryReverse` applies this to the actual marking of a
`WebPrefoam.reverse`. It preserves regularity and every original facet
attachment. Its endpoint formula preserves the original edge, reverses
its orientation, and retains `none` exactly for regular marked points.
Both ordered circular-binding sides and selected whole circles retain
their attachments.

`RegularComponentReverse` reflects actual maximal regular paths and
whole regular components with their complete original support. Its
endpoint identity reverses the actual continuation, rather than choosing
an interval with the same cardinality. `MarkedComplementaryReverse`
constructs this transport into the actual marked boundary of
`G.reverse`, retaining the first sewing's old whole-circle selection.
It proves actual reflected adjacency, maximal continuation, endpoint
incidence and facet attachments. These maps concern actual pieces and
components before contraction of internal marks.

`MarkedRegularCircles` proves that every closed component of a support
consisting of regular marked pieces occupies a unique original
vertex-free web circle. The hypothesis that the support is regular is
used to exclude binding sides. A closed component cannot lie on an
original edge: its original boundary circle also contains the binding
side following that edge, contradicting regularity. The resulting
whole-circle embedding is injective, retains **every** original marked
position on its selected circle, and has the original facet attachment.
It supplies actual whole-circle selections without any proposed circle
embedding or equality of filling matchings.

`MarkedComplementaryCircles` applies this to the original exterior and
to the arbitrary actual closing test from #2093. It constructs
`complementaryExteriorCircle` and `complementaryClosingCircle`, proves
disjointness from the first sewing's selected exterior whole circles,
and identifies their actual prefoam attachments with those in
`complementaryLeftSurface` and `complementaryRightSurface`.

`MarkedCircleReplacement` replaces a whole-circle selection in an
actual marking. Old selected circles disjoint from the new selection
return as unselected regular circles with zero inserted marks. Each is
one fixed regular piece, has no original trivalent endpoint, and keeps
its actual facet attachment. Other remaining circles and all edges
retain their original marking counts. `MarkedComplementaryBoundary`
uses these definitions on the actual reflected exterior and actual
closing test. Its surfaces keep all original genera and match the
already constructed complementary cut surfaces on selected whole-circle
attachments. The markings at this stage still contain internal
complementary marks.

## Actual contraction on original edges

`MarkedRegularPathPositions` proves that a regular path beginning on an
original edge stays on that edge, advances through consecutive actual
positions, and contains every position between its two ends.
`MarkedEdgeIntervalContraction` uses actual maximal continuation to
construct both ordered endpoints of each maximal regular interval
beginning on a specified original edge. The terminal boundary point is
one position after its terminal original piece. Distinct maximal
intervals have strictly disjoint **closed** endpoint intervals: otherwise
the initial piece of the later interval has a regular predecessor.
No endpoint disjointness or separation condition is supplied.

The module then applies #2094's `suppress` to the original finite
endpoint set. It retains both original edge endpoints, derives the
actual marking count, and selects every original maximal interval as a
single piece of the coarsened endpoint subdivision.
`edgeMarkedSelectionOn` realizes those pieces in any actual target
marking with that constructed count, allowing a different whole-circle
selection and binding matching. `edgeMarkedSelectionOn_separated`
proves separation for the target's actual successor.

`MarkedComplementaryEdgeSelections` constructs these actual coarsened
marking counts and selections on both the reflected exterior and the
arbitrary closing test, using their actual complementary supports. It
derives separation within each original-edge family. It does not yet
identify the exterior and closing edge-indexed families as one common
family: a complementary interval on an original edge can lie on an
output circle, or conversely. Circles retain the markings from
`MarkedComplementaryBoundary` pending their interval contraction.

## Exact continuation

1. For each partially selected original vertex-free circle, choose a
   cut in the noncomplementary support. Whole complementary circles have
   already been selected separately. Prove that the cut does not divide
   a maximal complementary interval; contract its ordered endpoint
   intervals and identify cyclic wraparound with actual marked
   successor. Retain the first sewing's original whole circles as
   unselected regular circles. No circle-cut condition should become a
   new mathematical hypothesis.
2. Combine the original-edge and partially selected-circle interval
   families. Identify their complete actual selections on both prefoam
   boundaries with #2093's `ComplementaryInterval` family, respecting
   reflection. Prove cross-component separation, both original
   trivalent endpoints and regular ports, and all facet attachments.
   Identify the resulting marked permutations and boundary circles with
   the contracted presentations used by `complementaryCutSurface`.
   The per-edge separation proved here is not this global adapter.
3. Construct the shared three cyclically ordered flags at every
   complementary trivalent vertex, derive ordered blue-side
   compatibility from actual closing compatibility, and recover the
   entire original input web. The generic ordered-flag transport from
   #2094 is available, but has not been applied to these new markings.
4. Construct the full complementary `WebPrefoam`, prove independence
   from the first filling, and compare both actual closed prefoams:
   bindings, ordered blue and red attachments, connected facets,
   boundary counts, Euler characteristics, genera and dots. The
   cut-surface Euler formula is not equality of closed evaluations.
5. Use that comparison with #2082's arbitrary-closure signed equations
   to prove both signs of general marked saddle insertion at BHPW
   l.774. Then construct linear partial composition and prove radical
   preservation in both arguments before quotient descent.

`exists_derivedGluingTheory` retains its inherited `sorry`. Even after
these evaluation tasks, the embedded comparison, rounded and graded
Hom, identification with the undeformed geometric matching disk
category, dg disk turn and signed bends, all-input spatial ball
presentations including nullary inputs and Koszul reindexing, and
ordinary lasagna marking against the same evaluator remain. See
[the p41 note](notes-p41-c3-signed-saddle.md). No assumption or structure
field is supplied in place of a missing construction. Main.lean, PLAN.md
and dependencies are unchanged.

## Paper check

No new discrepancy is established at BHPW l.430–432, 478–487, 597–627,
728–774 or F l.1213–1219. The remaining interval, flag and evaluation
comparisons are formalization obligations, not a newly asserted paper
error. PI-013 records exactly the new scope. Its duplicate inherited
from merging main was consolidated, preserving the newer main evidence,
including #2090, #2091, #2093 and #2094.

## Validation

Regenerated `ExoticS4/CILint.lean` immediately before the final full
local `nice -n 10 lake build` (35,315 jobs), which passed without new
warnings, and again immediately before the final full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. Generated
imports include all eleven new modules; they have 76–228 lines each.
Thirty kernel dependency audits report only `propext`, `Classical.choice`
and `Quot.sound`, without `sorryAx`. `git diff --check` passed. No new
sorry, axiom, native_decide or external admission is added. One lake
process at a time; prepared shared packages and cached artifacts only,
with the prescribed disk, available-memory and load checks. No GitHub
comments were posted. Worktree build output is removed after pushing.
