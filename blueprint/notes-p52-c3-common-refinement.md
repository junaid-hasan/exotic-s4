# C3 common refinement and induced open sewings

Worker p52-c3-common-refinement continues merged
[#2091](https://github.com/kim-em/exotic-s4/pull/2091) from main at
`74e3e7fca`, integrating #2093 at `e9ba5b6ad`. This is partial progress on task (1). It constructs compatible
induced open sewings when the original selections are expressed in a common
subdivision. It does not yet derive that presentation globally from arbitrary
independent `MarkedWebSewing` counts, or prove open associativity.

## Ordered endpoint refinement

`IntervalCommonRefinement` records closed pieces by their actual consecutive
ordered endpoint locations. The union of two finite endpoint sets is a
common refinement. An original selected interval remains a single piece
if and only if the other endpoint set has no mark strictly inside it.
The endpoint inclusions preserve the full order and actual endpoint values.
`piecePosition` gives an injective finite index, and `position_succ` and
`piecePosition_succ_iff` compare adjacency with the actual ordered endpoints.
This does not identify independent counts by taking their maximum.

`ProtectedIntervalRefinement` suppresses precisely the marks strictly inside
the selected intervals. For pairwise disjoint nondegenerate original closed
intervals, both endpoints of every selection survive, as do all original
marks outside the selected interiors. `commonSelection` constructs both
original families simultaneously as single closed pieces of the resulting
subdivision. The result refines the original presentations after suppression
of those redundant interior marks; it need not be a strict refinement of
every original unselected piece.

`MarkedIntervalRefinement` embeds these pieces into the actual
`WebPrefoam.MarkedBoundary.RegularPiece` type on a specified original regular
component. The number of marked positions is its endpoint count minus one.
`commonMarkedSelection_separated` derives separation for the actual boundary
successor from original closed-endpoint disjointness. At a circle it consumes
the condition that the initial piece at the chosen cut is unselected;
the proof explicitly checks last-to-first continuation. No separation of a
candidate output selection is assumed.

## Exact ordered external flags

`MarkedFlagPieces` identifies the unique marked piece at each oriented
original edge end, independently of interior marks. `MarkedExternalSubdivision`
compares all four actual external interfaces with their original residual
pieces: incoming and outgoing, from either input.

`MarkedOrderedFlagTransport` proves that each transported residual trivalent
endpoint is the actual output flag at the same original vertex and cyclic
position `k`. `MarkedOutputSelectionFlags` retains this equality after
simultaneously transporting whole-circle selections and restricting the
output marking. These equalities are stronger than regular-port detection.

`MarkedOrderedBlueTransport` identifies the actual output incoming and
outgoing corner bijections, the regular interval at every external ordered
side, and the blue flag at each original external vertex. The theorem
`blueEdgeAt_left_flag`, and its right-input counterpart, retain the exact
cyclic position of the original blue side. Thus compatibility can be derived
from original ordered blue-side compatibility, rather than imposed on an
intermediate output.

## Constructed induced open sewings

`ResidualOpenSewing` and `ResidualRightOpenSewing` specify an additional sewing
on either original input and a third prefoam. Their data consist solely of
original intervals in the first sewing's original subdivision, target
markings and intervals, untouched original whole circles, and original
interval/circle disjointness and separation. Every field is consumed by the
actual induced `MarkedSewing` construction.

`ResidualOpenWebSewing` and `ResidualRightOpenWebSewing` add only the original
common trivalent vertices, cyclic flags and regular ports. Disjoint source
intervals imply that every second common vertex is external to the first
sewing. Their `induced` definitions construct full actual `MarkedWebSewing`
instances, including whole circles, both markings, both interval embeddings,
separation, ordered trivalent incidence and regular-port incidence.
`induced_compatible` derives their ordered blue-side compatibility from the
original source and target condition. `iteratedPrefoam` therefore constructs
the next actual prefoam; neither an intermediate sewing nor intermediate
compatibility is an input hypothesis.

These structures are original common-subdivision sewing data, not arbitrary
independent `MarkedWebSewing` instances. Their existence from an arbitrary
pair of independent markings is not asserted. The two source-input versions
also have not been identified as the two bracketings of one prescribed
triple. No general open associator is claimed.

## Precise continuation

1. Assemble the componentwise endpoint refinements globally on a common
   middle boundary, including compatible choices of circle cuts, and
   identify the resulting original sewing data with both independently
   marked input sewings. Prove that suppression of extra interior marks
   retains the original sewing result, not just its selected intervals.
2. Apply the induced constructions to both orders of the same two
   sewings, with the required opposite common-end orientations. Compare
   their simultaneous retained boundary permutation, maximal regular
   intervals and circles, continued bindings, original cyclic flags,
   ordered attachments, connected facets, Euler characteristics, genera
   and dots. This is the still missing open `WebPrefoamIso` associator.
3. Construct the direct `TauCeti.WebWithBoundary` rounded-Hom adapter for
   BHPW (2.19), then units, associator coherence and planar interchange.

The componentwise refinement and induced constructions are not substituted
for these missing global comparisons. Evaluation, saddle relations and
radicals remain outside this worker's task. `exists_derivedGluingTheory`
remains unchanged and admitted. Main.lean and PLAN.md are unchanged. No new
sorry, axiom, native_decide, external admission or unused obligation is added.

Paper check: no new discrepancy is established in BHPW (2.19), l.616–620,
or F l.1213–1219 and 1272–1283. The missing constructions above concern
formalization, not a newly identified error in those passages. PI-013's two
pre-existing active rows were consolidated, preserving the complementary
closure evidence from #2090, selection transport from #2091, and the
complementary cut-surface construction from #2093,
and recording this PR's precise scope. No GitHub comments were posted.

## Validation

After integrating main at `e9ba5b6ad`, regenerated `ExoticS4/CILint.lean`
immediately before the full local `nice -n 10 lake build` (35,293 jobs),
which passed without new warnings, and again immediately before the full
local `nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All twelve
new modules are included and have 42–201 lines. Eighteen kernel audits of
the common selections, actual separation, ordered flags, ordered blue sides,
both induced sewings, inherited compatibility and both iterated prefoams
report only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed; active paper-issue IDs are unique. One lake
process at a time, prepared shared packages and cached artifacts only,
with the prescribed disk, memory and load checks. Worktree build output is
removed after pushing.
