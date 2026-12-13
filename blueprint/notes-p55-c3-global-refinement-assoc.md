# C3 global marked refinements

Worker p55-c3-global-refinement-assoc continues merged
[#2094](https://github.com/kim-em/exotic-s4/pull/2094), initially from
`ed126f768`, integrating current main at `b39aee6e5` after #2096.
This is partial progress on task (1). It constructs common
marked selections on the entire regular boundary from two independent
markings, with specified ordered endpoint locations and a fixed
whole-circle selection. It also constructs the corresponding actual
one-sided re-marked sewings. The full invariance of the sewn prefoam,
global refinement of arbitrary independent whole-circle presentations and
the open associator are not proved.

## Ordered pieces and original labels

`OrderedIntervalPieces` proves that the consecutive closed pieces of any
finite ordered endpoint set are bijective with all its finite marked
positions. `pieceAt` constructs the inverse; its initial and terminal
positions are characterized by the two extreme endpoint values.
`IntervalRefinementExtremes` proves that taking the union and suppressing
selected-interior marks retains both original extremes. Every resulting
component has at least two endpoints, including components with no
selected intervals, so its marked count is constructed as cardinality
minus two.

`MarkedComponentSubdivision` assembles all componentwise pieces into the
actual regular marked boundary. It proves that successive regular pieces
lie on the same original regular component. The global separation theorem
uses original closed-endpoint disjointness and a precise cyclic condition:
a selected terminal piece cannot be followed by a selected initial piece.
The initial piece itself need not be unselected. This checks the actual
last-to-first successor on every original vertex-free circle.

`GlobalMarkedRefinement` constructs the common counts and global selection
on every edge and unselected circle at once. `MarkedEndpointPresentations`
expresses any existing marked selection componentwise using endpoint sets
of its own original cardinalities. Its label equivalence recovers every
original selected occurrence exactly. Independent counts are never
identified. `IndependentMarkedRefinement` combines two such presentations
in one actual marked selection, retains both original label families,
derives actual separation, and proves preservation of each original
regular component and both full original endpoint incidences.

`MarkedEndpointTransport` proves endpoint incidence from actual endpoint
values and the original extremes. It retains the original edge label and
induced direction, not just regular-port detection. It also identifies
every marked piece's actual original cut-facet attachment.

## Actual re-marked sewings and connected facets

`CommonMarkedSewing` constructs `commonRemarkLeft` and `commonRemarkRight`
from independent original markings and their specified disjoint closed
intervals. They keep all original interval labels, both whole-circle
embeddings and the other original marking. Separation, original regular
component and both endpoint incidences are derived. The right-side
endpoint theorem uses the opposite induced direction, as required by
BHPW l.601–603.

`MarkedRemarking` assembles full `MarkedWebSewing` instances from the
re-marked interval embeddings and their endpoint comparisons. It retains
all original common vertices, their cyclic slots, both regular-port
conditions and ordered blue-side compatibility, on either input. This is
a construction of the incidence data; it is not an isomorphism of the
sewn output prefoams.

`MarkedRemarkingFacets` constructs the actual connected cut-facet
bijection for first-side re-marking that retains every original regular
component. It preserves every original facet class, all additive facet
contributions (including blue dots), the number of sewn intervals in
each component and the componentwise Euler characteristic. The actual
common-subdivision sewing satisfies the component condition by construction:
`commonRemarkLeftFacetEquiv` and `commonRemarkLeft_eulerChar` require no
proposed quotient or Euler comparison as input. No genus equality is
inferred from Euler characteristic without comparing the remaining
boundary circles.

## Precise continuation

1. Reconcile independently selected whole-circle families and their
   interval markings, rather than starting with a fixed whole-circle
   selection. Compare independently chosen oriented circle cuts with the
   shared endpoint presentation. Ordered endpoint locations describe the
   relative placement of the closed intervals; bare independent counts
   alone do not specify that placement.
2. Prove invariance of the actual sewn output under suppression of extra
   interior marks. The missing comparison includes the retained boundary
   permutation up to regular subdivision, all maximal regular intervals
   and circles, continued bindings, ordered attachments, output boundary
   counts and genera. The proved connected-facet and Euler comparisons
   are only part of this isomorphism. Retaining a regular component alone
   does not assert preservation of the order of its interval labels.
3. Apply this to both orders of the same prescribed pair of sewings,
   retaining the opposite common-end directions. Construct the open
   `WebPrefoam.Iso` associator and then the direct
   `TauCeti.WebWithBoundary` rounded-Hom adapter, units, associator
   coherence and planar interchange, in that order.

No new structure field, sorry, axiom, native_decide or external admission
is added. Evaluation, saddle relations and radicals remain outside this
work. `exists_derivedGluingTheory` and its inherited admission are unchanged;
Main.lean and PLAN.md are unchanged. No GitHub comments were posted.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, or (2.19), l.616–620, or F l.1213–1219 and 1272–1283.
The missing comparisons above are formalization obligations. PI-013
records the progress without claiming that the general C3 action exists.

## Validation

After integrating main at `b39aee6e5`, regenerated `ExoticS4/CILint.lean`
immediately before the full local `nice -n 10 lake build` (35,335 jobs),
which passed without new warnings, and again immediately before the full
local `nice -n 10 lake lint`, which passed for `ExoticS4.CILint`.
All ten new modules are imported and contain 66–183 lines each. All 28
kernel audits of the endpoint equivalences, global and independent
selections, exact endpoint and component transport, both actual re-marked
sewings, full marked-web re-marking and compatibility, and the connected
facet, additive contribution, interval-count and Euler comparisons report
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed and active paper-issue IDs are unique. One lake
process at a time, prepared shared packages and cached artifacts only,
with the prescribed disk, memory and load checks. Worktree build output
is removed after pushing.
