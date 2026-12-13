# C3 marked regular boundaries and cut-surface sewing

Worker p22-c3-adapter-associativity continues
[#2057](https://github.com/kim-em/exotic-s4/pull/2057).
This proves a portion of the boundary-point adapter. It does **not** yet
construct the output `WebPrefoam` for arbitrary webs with boundary points,
and it does not prove associativity of output prefoams. Evaluation
compatibility is excluded; the separate work in
[#2058](https://github.com/kim-em/exotic-s4/pull/2058) is unchanged.

## The generality consumed by the signed disk action

BHPW l.597–627 defines stacking between webs with a fixed common set
`Σ` of oriented colored boundary points, with vertical boundary
`Σ × [0,1]`. Its rounded Hom boundary (2.19), l.616–620,
suppresses regular subdivisions at the corners. The middle web being
stacked therefore occupies portions of rounded regular edges or circles;
it need not be a union of components of the rounded closed boundary.
The common middle web may have trivalent vertices, boundary points,
and vertex-free regular circles. The external webs and all remaining
boundary must be retained.

[#2033](https://github.com/kim-em/exotic-s4/pull/2033) needs this composition,
its units and associativity up to the canonical identifications of the
**prefoams**, with connected facets, nonnegative genera, blue dots,
ordered binding sides and external web incidence retained. It subsequently
needs interchange with planar placement and compatibility with evaluation
for every complementary closing foam. The latter belongs to the separate
evaluation work. Endpoint trace associativity and additive facet sums
alone do not give the required prefoam isomorphism.

## Proved constructions

[BoundaryTrace.lean](../ExoticS4/Lib/Gl2/Blanchet/BoundaryTrace.lean)
constructs, for a finite boundary permutation `p` on `A ⊕ U`,

```lean
BoundaryTrace.circleEquiv p :
  BoundaryCycles p ≃ BoundaryCycles p.trace ⊕ p.TraceCycle
```

The first summand consists of actual cycles meeting retained segments;
the second consists of actual cycles entirely in the suppressed set.
The proof classifies each segment by its unique exit or its closed
suppressed cycle. Expanding and suppressing are proved inverse.
`attachment_circleEquiv`, `attachment_inl` and `attachment_loop` preserve
actual invariant facet attachments, including on regular circles with no
retained segment. The special case where every suppressed segment exits
immediately has no closed suppressed cycles; `circleEquivOfExiting`
then identifies all circles with the first-return cycles.

[RegularSubdivision.lean](../ExoticS4/Lib/Gl2/Blanchet/RegularSubdivision.lean)
replaces every segment `a` by `Fin (n a + 1)`, for arbitrary `n : A → ℕ`.
The successor traverses those pieces in order, then moves to the first
piece of the original successor. Its actual boundary circles are proved
bijective with the original circles. This also applies to fixed-point
permutations representing regular circles.

[MarkedCutSurface.lean](../ExoticS4/Lib/Gl2/Blanchet/MarkedCutSurface.lean)
applies this construction to each cut surface of an actual `WebPrefoam`.
Whole regular sewing circles are separated by injective selections.
Unselected regular circles are represented by fixed segments, so they too
can carry arbitrary marked points. Regular edge segments and those circles
are subdivided; ordered binding sides receive no new marked points.
`boundaryEquiv` is constructed from the proved cycle equivalence and the
partition of circles, rather than supplied as a condition.
`surface` reindexes the original cut surface by that equivalence.
The genus, boundary count, Euler characteristic, ordered circular-binding
attachments, common regular-circle attachments, corner-segment attachments,
and marked regular-circle attachments are retained.

[MarkedSewing.lean](../ExoticS4/Lib/Gl2/Blanchet/MarkedSewing.lean)
selects regular pieces of those two marked presentations. Binding sides
cannot be selected. Selected closed intervals are disjoint on each input
boundary: no selected piece immediately follows another. Both separation
conditions are consumed by `next_selected_not_selected`, which proves that
each sewn symbol is followed by an actual unsewn segment. Whole-circle
sewing is represented separately. `sewnSurface` uses the existing
unconditional genus construction on the actual quotient facet components.
`sewnSurface_eulerChar` uses the original facet Euler characteristics,
subtracts exactly the selected intervals, and subtracts zero for whole
regular circles. `dots` sums the original blue dots over actual quotient
components, and `sum_dots` retains the total number of dots.

[MarkedSewingSuppression.lean](../ExoticS4/Lib/Gl2/Blanchet/MarkedSewingSuppression.lean)
partitions the actual sewn symbols into unsewn segments and selected
interval occurrences. The first-return permutation suppresses exactly the
latter. Disjointness proves that this discards no boundary circle.
`remainingCircleEquiv` is a proved bijection, and `remainingSurface`
reindexes the constructed sewn surface by it. Actual components, genera,
boundary counts, Euler characteristics, all unsewn segment attachments,
and old ordered circular-binding attachments are retained. The blue dot
function is the same `MarkedSewing.dots` on these unchanged component types.

## Remaining adapter and associativity

The new domain is specified **per-color cut-surface sewing**. It is not a
presentation of a common open web: the red and blue selected pieces do not
yet have a common trivalent incidence map or marked endpoint map. In
particular two independent `MarkedSewing` records do not specify which
input binding endpoints should be continued through a common trivalent
vertex. No output prefoam, external web identification, cycle comparison,
genus formula or associativity law is assumed to bypass this step.

The next construction must start with actual common open-web incidence,
produce these marked selections for both colors, construct the continued
bindings and regular edges, and identify the remaining boundary cycles
with the rounded output Hom-boundary cycles. It must compare pure regular
cycles with the actual vertex-free circles after regular-edge continuation,
including those created through boundary ports, and preserve their facet
attachments. `BoundaryTrace.circleEquiv` supplies the general cycle
partition, but the comparison with the regular edge continuation of
`TauCeti.WebWithBoundary.comp` is not constructed here. The existing
closed-web `PartialComposition.webPrefoam` is unchanged.

After that adapter, associativity still requires an isomorphism of the two
output prefoams preserving the external web, interval and circular bindings,
ordered attachments, connected facets, genera and dots. Following the
requested order, this work does not claim that second step. The existing
`exists_derivedGluingTheory` admission and the C3 prerequisite of the signed
spatial disk action/C9 remain.

## Paper check

No discrepancy is established in BHPW l.458–487, 597–627, 728–740 or
F l.1213–1219, 1272–1283. The remaining comparison is missing formal
incidence data and proofs, not a counterexample to the paper.
No new paper-issues row is warranted. No new `sorry`, axiom,
`native_decide`, proposed-output condition or unused hypothesis is added.
Main.lean and PLAN.md are unchanged. No GitHub comments were posted.

## Validation

After merging current main including #2058 and #2061, the full local
`nice -n 10 lake build` passed (35,053 jobs) without warnings, and the full
local `nice -n 10 lake lint` passed for `ExoticS4.CILint`. The import list
was regenerated with `python3 scripts/generate-lint-imports.py` immediately
before each command. Kernel audits of the cycle equivalences, marked
surfaces, actual sewing, Euler formula, dot sum, suppression and attachment
theorems report only `propext`, `Classical.choice` and `Quot.sound`, without
`sorryAx`. All five Lean files are under 300 lines. `git diff --check` passed.
Active paper-issue IDs were checked after the merge: no duplicates.
