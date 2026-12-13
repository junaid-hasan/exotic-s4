# C3 output prefoam invariance under extra regular subdivision

Worker p65-c3-output-incidence-assoc continues merged
[#2104](https://github.com/kim-em/exotic-s4/pull/2104) in
[#2107](https://github.com/kim-em/exotic-s4/pull/2107), targeting main.
The earlier prerequisite [#2100](https://github.com/kim-em/exotic-s4/pull/2100)
is also merged. This is partial progress on task (1). Arbitrary independent
common-refinement invariance and open-web associativity are not asserted.
Evaluation, saddle relations and radicals remain with p64.

## Actual regular components and their incidence

`RegularRefinement` constructs the initial- and terminal-interface
bijections for the subdivision of an arbitrary finite permutation with a
regular support. An initial regular piece must have position zero; a
terminal regular piece must have the final position. Projecting an added
internal successor gives a constant step, while crossing the final
position gives an original oriented regular step. Every regular path
therefore projects to an original regular path. Uniqueness of the actual
terminal interface proves `endpoints_refinement`.

`RegularCircleSupport` characterizes the actual closed regular components
as cut-boundary circles containing no nonregular piece. The proof uses the
exhaustive existing contraction into boundary circles meeting nonregular
pieces and closed regular components. A boundary-circle comparison that
retains every nonregular piece consequently restricts to a bijection of
the actual regular circles; no maximal-component comparison is assumed.

`MarkedFlattenRegularCircles` applies this to the actual marked sewing
after the selected occurrences have been suppressed. Every nonregular
remaining piece is an original ordered binding side, fixed by flattening.
This constructs `flattenRegularCircleEquiv` and proves preservation of
its actual sewn-facet attachment, including newly closed regular components.

`SubdivisionSelection` proves that a piece over a selected occurrence is
the unique selected piece there, using zero extra marks on selected
interval interiors. `MarkedFlattenRemaining` constructs the bijection
between the subdivision of all original remaining pieces and the actual
flattened remaining pieces. It preserves and reflects regularity.
Its successor proof treats both immediate exit and passage through one
selected occurrence. Original separation proves that the latter exits to
an unselected occurrence. Thus `flattenRemainingSegment_next` conjugates
the actual remaining successors, including the steps across common ports.

`MarkedFlattenIntervals` combines this conjugacy with `RegularRefinement`.
It constructs the actual maximal regular interval and terminal-interface
bijections, gives their initial and final subdivision positions, and proves
`flatten_regularEndpoints`. No termination or endpoint-comparison
hypothesis is supplied.

`MarkedWebFlattenIncidence` identifies both interfaces with their original
external ordered binding sides and proves equality of the actual external
endpoint permutation. `MarkedFlattenOutputWeb` retains each oriented
external end and every cyclic flag slot; together with the actual regular
circle comparison it gives `flattenOutputWebIso`, preserving both colors.
`MarkedFlattenOutputCorners` retains the outgoing and incoming edge at
each ordered continued side. It proves conjugacy of the entire actual
corner successor and constructs `flattenOutputIncidenceIso`.

## Full prefoam isomorphism

`MarkedFlattenPrefoam.flattenWebPrefoamIso` extends that incidence
isomorphism to every actual sewn facet. Old circular binding sides and
newly closed continued sides retain their ordered attachments. The regular
circle attachment comparison uses the constructed maximal-component map.
Every corner cycle meets an ordered open binding side, so its attachment
is covered by the ordered-side comparison. The independently computed
genera and blue dots agree by #2104's component comparisons.

All the maps concern the actual constructed output prefoams. There is no
proposed output-web map, genus equality, boundary-count equality or
surface isomorphism supplied as an input. The zero-extra-mark condition on
selected intervals is consumed in the selected-occurrence and successor
proofs; it states that each prescribed closed sewing interval remains a
single selectable piece. Extra counts elsewhere are arbitrary.

## Precise remaining work

The present construction does not identify `flattenMarks` with the
markings constructed independently by `commonRemarkLeft` and
`commonRemarkRight`. Their common finite endpoint sets suppress interior
marks of every selected interval in the joint family. In particular,
original marks inside another selected interval can disappear. A direct
assertion that the common marking is always an extra subdivision of the
original marking would be unjustified.

Construct the endpoint-index embeddings and actual nonnegative counts on
each retained piece. Compare the original and common markings through
suitable extra subdivisions outside the sewing's selected intervals,
including inverse comparisons for the marks suppressed by other joint
selections. Prove equality of their concatenated positions and selected
interval labels, rather than assuming equality of independent marking
counts. Then handle independently chosen cuts on partially selected
circles and reconciliation of whole-circle selections, and assemble
arbitrary re-marking invariance as full prefoam isomorphisms.

After that, compare the two orders of the same prescribed open sewings to
construct the open-web associator. The direct rounded-Hom adapter, units,
coherence and planar interchange remain open in the requested order.

No new sorry, axiom, native_decide, external admission or unused
mathematical hypothesis is added. The inherited
`exists_derivedGluingTheory` admission remains unchanged. Main.lean,
PLAN.md, ExoticS4.lean and dependencies are unchanged. No GitHub comments
were posted.

Paper check: no new discrepancy is established in BHPW Figure 1,
l.478–487, composition and rounded Hom at l.597–620, or
F l.1213–1219 and 1272–1283. The missing independent-refinement comparison
is a remaining formalization obligation. PI-013 records the proved scope
and preserves all earlier evidence.

## Validation

The full local `nice -n 10 lake build` passed (35,471 jobs), including
CILint, without warnings. The full local `nice -n 10 lake lint` passed.
CILint was regenerated immediately before each full command. All ten
new Lean modules have 47–169 lines. Prepared shared packages and one lake
process were used within the prescribed disk, available-memory and load
limits. All 82 public named declarations were audited: only `propext`,
`Classical.choice` and `Quot.sound` occur, with no `sorryAx`. Diff checks
passed; active paper-issue IDs are unique. Build output is removed after
pushing.
