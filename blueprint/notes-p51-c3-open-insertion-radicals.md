# C3 maximal complementary intervals and cut-surface sewing

Worker `p51-c3-open-insertion-radicals` continues
[#2090](https://github.com/kim-em/exotic-s4/pull/2090), initially at
`9ace2bf90`, in [#2093](https://github.com/kim-em/exotic-s4/pull/2093).
The branch includes main at `74e3e7fca`; #2090 and
[#2091](https://github.com/kim-em/exotic-s4/pull/2091) have merged.
This is partial progress on the first requested task, the complementary
marked sewing. General marked saddle insertion, radical preservation
and derived gluing assembly are not proved. Associativity and coherence
are outside this work.

## Actual maximal components and suppression of internal marks

For `D : MarkedWebSewing F G` and `h : D.Compatible`, the complementary
regular support consists of every unselected regular marked piece of
`G`. Binding sides and the first sewing's selected intervals are
excluded. Adjacent unselected pieces are allowed. In particular,
`MarkedResidualIntervals`'s separated-selection transport cannot simply
be applied to the entire complementary support.

`RegularComponentTransport` proves that a bijection preserving and
reflecting regular adjacency carries actual maximal intervals to actual
maximal intervals, commutes with their endpoint continuation and
preserves their numbers of pieces. It constructs the bijection on every
closed regular component, with complete support. All of these general
results are applied by `MarkedComplementaryComponents` to the actual
marked output prefoam. Its piece transport preserves the actual sewn
facet attachment.

`RegularIntervalContraction` replaces each nonempty maximal regular
interval by one selectable interval after its actual initial interface.
The selected interval ends before the actual terminal interface.
Separation is proved on both the original and reflected orientations.
Its cut-circle bijection retains all regular circles in a separate
summand, including when a component has no retained interface. This
suppresses internal marks rather than assuming that consecutive residual
pieces form a separated selection. It is currently a construction on
cut-boundary permutations, not yet a `MarkedBoundary` presentation on
the original web.

`ContractedCutSurface` applies this proved cut-circle bijection to actual
facet surfaces, with both original and reflected orientations. It
retains each original connected facet, genus, boundary count, Euler
characteristic and interval or whole-circle attachment.

## Arbitrary actual closing tests and actual cut-surface sewing

`MarkedRegularFillingTransport` proves that regular marked adjacency and
original web endpoint incidence are independent of a filling's binding
interval matching. `MarkedComplementaryTests` consequently transports
all complementary components to **any** `H : WebPrefoam D.outputWeb`.
The test can have different bindings, corner cycles, facet genera, dots
and attachments. No evaluation, genus condition or same-matching
hypothesis is supplied. Compatibility with a particular whole-boundary
closure is not needed for this per-color construction and is not added
as an unused hypothesis.

`MarkedComplementaryCutSurfaces` constructs `complementaryLeftSurface`
by reflecting the original exterior's contracted cut surface. Original
whole circles selected by `D` remain in its retained boundary. It
constructs `complementaryRightSurface` from the arbitrary actual closing
test, reindexing its complementary whole circles by the proved
`complementaryTestCircleEquiv`. Both sides select exactly the same
maximal complementary intervals. Both selections are proved separated.

`complementaryCutSurface` actually sews those surfaces. The facet
quotient and nonnegative integral genera come from `PartialSewing.sew`;
no candidate surface or genus hypothesis is assumed. The interval and
whole-circle attachment theorems refer to the original actual exterior
and test cut facets. `complementaryCutSurface_eulerChar` proves, on each
actual sewn component, the sum of original exterior and test Euler
characteristics minus one per maximal complementary interval. Whole
circles contribute zero. `complementaryCutDots` sums the original blue
dots and `complementaryCutDots_sum` retains their entire total, including
facets disjoint from the complementary sewing.

## Exact remaining construction

These per-color cut surfaces do **not** yet define the complementary
`WebPrefoam` needed to invoke #2082's signed saddle closure equation.
The next steps are:

1. Identify the contracted permutations with actual marked boundary
   presentations of `G.reverse` and `H`. Retain selected original whole
   circles as unsewn regular boundary circles; they currently appear in
   `ComplementaryLeftRetained`. Prove the subdivision/reindexing maps
   from these actual presentations to the constructed contracted data.
2. Assemble the two colors into the common trivalent vertices with all
   three cyclic slots, classify their regular ports, and prove the
   ordered blue-side compatibility from the given actual closing
   compatibility. Recover the entire original input web, including all
   oriented flags and vertex-free circles. #2091's regular-port transport
   can be used, but does not establish these new contracted markings.
3. Construct the complementary prefoam on that recovered web and prove
   that it is independent of the first input filling. Compare both
   actual closed prefoams: bindings, both ordered blue sides, red sides,
   every cut-facet attachment, componentwise Euler characteristic,
   genus and dots. The per-color Euler theorem here is not that closed
   comparison. General marked open insertion at BHPW l.774 then follows
   from #2082's arbitrary-closure signed equation and the comparison.
4. Following the requested order, construct the linear partial
   composition map and prove preservation of evaluation radicals in both
   arguments. Even with #2090's closed-common-web generator equality,
   this requires the compatible generator maps and complementary
   functional comparisons; no such descent is claimed here.

`exists_derivedGluingTheory` in `ExoticS4/Lib/Gluing/Theory.lean` retains
its inherited `sorry`. The missing marked adapter and radical descent
prevent assembling these results into it. Its further requirements
remain exactly those in [the p41 note](notes-p41-c3-signed-saddle.md):
embedded foam comparison; rounded and graded Hom; identification with
the undeformed geometric matching disk category; the dg disk turn and
its signed bend comparisons; all-input spatial ball presentations,
including nullary inputs and Koszul reindexing; and ordinary lasagna
marking against the same signed evaluator. Associativity, units,
coherence and interchange remain separate work. No assumption or new
structure field has been added in place of any missing construction.
Main.lean, PLAN.md and dependency files are unchanged.

## Paper check and validation

No new false assertion or unjustified paper step is established at BHPW
l.597–627, 728–774 or F l.1213–1219. BHPW l.774 explicitly leaves
preservation of (2.10) as an exercise. The remaining marked-prefoam
adapter and closed comparison are formalization obligations. PI-013
records the exact scope. Its two inherited rows were consolidated after
merging main, retaining both #2090's complementary evaluation evidence
and #2091's whole-circle and regular-port transport.

Regenerated `ExoticS4/CILint.lean` immediately before the complete local
`nice -n 10 lake build` (35,269 jobs), which passed, and again immediately
before the complete local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. Generated imports include all seven new modules.
Twenty kernel dependency audits of component transport, contraction,
reflection, arbitrary filling transport, actual complementary sewing,
interval and circle attachments, Euler characteristic and dots report
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed and active paper-issue IDs are unique. No sorry,
axiom, native_decide or external admission is added. All seven new Lean
modules have at most 268 lines. One lake process at a time; only prepared
shared dependencies and cached artifacts were used, with the prescribed
disk, memory and load checks. No GitHub comments were posted. Worktree
build output is removed after pushing.
