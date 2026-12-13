# Direct C3 associativity in a simultaneous original marking

Worker p71-c3-assoc-assembly continues merged
[#2111](https://github.com/kim-em/exotic-s4/pull/2111) in
[#2113](https://github.com/kim-em/exotic-s4/pull/2113), targeting main.
The route is (b): fix one simultaneous original middle-boundary marking
and compare the two prescribed sewing orders directly. Arbitrary
independent circle-cut invariance is not a prerequisite for these proofs.
This PR proves interval cut-surface associativity and part of the assembly
for open webs. It does not yet prove a full open `WebPrefoam.Iso`.

## Actual interval-sewn cut surfaces

`PartialSewingAssociativity` takes original boundary permutations `p`, `q`,
`r`, the two selected occurrences `i`, `j` of the first interval family,
and `k`, `l` of the second. Disjointness of `j` and `k` on the original
middle boundary is consumed in the successor proof. The actual successive
sewing permutations are conjugate by reassociation of the original three
segment sets. Their actual oriented cut-boundary cycles therefore agree,
with each original occurrence mapped to its own reassociated cycle.
Neither the intervals nor their ends must be whole rounded edges or
trivalent vertices. No closed-web embedding is assumed.

`IntervalSewingSurface` specializes the existing unconditional partial
sewing construction to interval sewing. Whole boundary circles not being
sewn are arbitrary and retained. The empty index of selected whole circles
is removed from the facet quotient. Original connected facets, actual
boundary attachments, independently constructed nonnegative genera and
the exact componentwise Euler formula are retained. This is a construction
of surfaces, not a proposed surface-isomorphism hypothesis.

`IntervalSurfaceAssociator` identifies the actual two iterated facet
quotients with `FacetGraph.assoc`. It preserves each of the three original
facet classes, including isolated facets, every original external circle,
and every actual sewn cut-boundary attachment. The explicit boundary map
proves equality of the actual boundary counts. Arbitrary additive
component decorations have the same sums in both orders, including blue
dots.

`IntervalSurfaceEulerAssociativity` proves separately that each original
interval family contributes exactly once to the same final component.
The first family's correction is counted before or after the second
sewing, and conversely for the second family. The exact Euler formulas
then agree component by component. The proved boundary counts force
equality of the independently computed nonnegative genera.
`IntervalSewing.surfaceAssociator` is an actual TauCeti `NilPreFoam.Iso`
for the two constructed surfaces after the proved boundary reindexing.
No genus, boundary-count, or output-isomorphism hypothesis is supplied.

## Suppression and regular continuation

`BoundarySuppressionTransport` proves first-return conjugacy from an
original segment conjugacy and preserved retained support. The finite
stopped paths themselves are transported with their actual endpoints.
It also proves `trace_precompose_retained` and `next_retainedExchange`:
an additional exchange supported on retained occurrences commutes with
suppression of the earlier sewing symbols. The retained exchange is
extended by fixing the suppressed occurrences, rather than supplied as
an assumed compatible permutation on the full boundary.

`SimultaneousSewingBoundary` explicitly retains precisely the original
occurrences outside the two interval families on the three inputs. It
proves conjugacy of the actual first-return successors after simultaneous
suppression. The resulting regular-piece bijection preserves and reflects
oriented adjacency. It gives the actual maximal regular interval and
terminal-interface bijections, equality of their endpoint continuation,
and a bijection of closed regular components, including vertex-free
circles. Original regularity predicates are arbitrary; no output regular
component or endpoint comparison is assumed. The reduced cycle comparison
concerns cycles meeting retained pieces; it does not assert that arbitrary
unseparated selected families have no cycles supported entirely on their
suppressed symbols.

## Binding curves of the actual iterated open composite

`MarkedBindingQuotient` applies to the existing actual `MarkedWebSewing`
and `ResidualRightOpenWebSewing`. The complete output binding set, circular
or with boundary, is identified with the quotient of the original binding
sets at exactly the common trivalent vertices. Original circles remain
isolated, regular ports impose no binding identifications, and newly
closed continued bindings are retained. Every actual external vertex has
its original binding class in this quotient.

For the second actual induced sewing, its selected binding has exactly
its original middle-input class. Thus `leftBindingNormalization` identifies
the actual iterated composite's entire binding set with the left successive
quotient on the three original binding sets. `reassociateBindingQuotient`
composes this with the canonical facet-graph associator, giving the right
successive original binding quotient. This is not yet an isomorphism to a
second actual prefoam.

## Exact continuation

1. Identify the marked boundary of the actual first residual composite
   with the retained simultaneous original segments, including its
   continued ordered binding sides. Apply `next_retainedExchange` to the
   second original selection, and `BindingContinuation.trace_trace` to
   compare successive suppression with simultaneous suppression. Prove
   that the jointly separated closed intervals force all sewn symbols to
   exit, so no cut-boundary cycle is lost.
2. Construct both actual residual marked composites from the same
   simultaneous original markings. Use the first-return conjugacy and
   `SimultaneousSewing.endpoints_assoc` to identify actual regular edges,
   circles and every external cyclic flag. Extend the actual binding
   normalization to the other order and retain its circular/interval
   classification and ordered side attachments.
3. Extend the interval cut-surface proof to prescribed whole-circle
   sewings, including their removal from the original boundary indices.
   They have Euler correction zero and still identify their actual facet
   classes. Then assemble the actual full open `WebPrefoam.Iso`, with
   corner successor, both colors, genera and blue dots.
4. Supply the direct rounded-Hom adapter, units, coherence and planar
   interchange in that order. No higher coherence or unit theorem for
   prefoam composition is claimed by the present boundary identities.

The common-marking constructions from #2111 can be used to prepare the
original simultaneous markings. General independent circle cuts need not
be proved invariant before this route, but the comparison with the two
actual residual composites must still be carried out. Evaluation, saddle
relations and radicals remain with p67 and are not changed here.

No new sorry, axiom, native_decide, or external admission is added. The
inherited derived gluing existence admission remains unchanged. Main.lean,
PLAN.md, dependencies and upstream Lean/Lake are unchanged. The installed Codex skill catalog omitted the Lean skill; it was found
at `/home/kim/.claude/skills/lean/SKILL.md` and read before the final lint
and kernel audit. The pinned toolchain and repository instructions were used. No GitHub comments were posted.

Paper check: no new discrepancy is established in BHPW l.478–487,
597–620 or F l.1213–1219, 1272–1283. These remaining comparisons are
formalization obligations. PI-013 records the exact proved scope and
preserves all prior evidence, including #2111 and #2109. The duplicate
PI-013 introduced by the union merge was consolidated into the row
containing both updates.

## Validation

The final full local `nice -n 10 lake build` passed all 35,529 jobs
without warnings. Full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each final command and includes all seven
new Lean modules. Each has 95–184 lines. Kernel dependency audits of all
84 new public named definitions and theorems report no `sorryAx` and only
`propext`, `Classical.choice` and `Quot.sound` where axioms occur. Diff
checks passed; active issue IDs are unique. Prepared shared packages and
one lake process at a time were used within the prescribed resource
limits. Worktree build output is removed after the final push.
