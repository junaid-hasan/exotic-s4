# C3 common open-web incidence and continued bindings

Worker p26-c3-open-web-output continues merged
[#2060](https://github.com/kim-em/exotic-s4/pull/2060).
This is a partial completion. It constructs common open-web incidence and
continued bindings, including their ordered attachments to actual sewn
facets. It does not yet construct the output `WebPrefoam` or its
associator. Evaluation compatibility is separate; merged
[#2063](https://github.com/kim-em/exotic-s4/pull/2063) is unchanged.

## Step 0: the signed disk action requires boundary points

The prerequisite in [#2033](https://github.com/kim-em/exotic-s4/pull/2033),
`notes-p5-signed-spatial-disk-action.md`, item 3, is the open foam bicategory
of F l.1191–1195, 1213–1219, 1272–1283. Its common web can have boundary
points. BHPW (2.19), l.616–620, rounds the vertical boundary at those
points. Closed-web composition in #2057 and evaluation compatibility do
not suffice: the common web is generally a proper part of a rounded
regular edge or circle. The open-web adapter cannot be skipped.

## Common incidence

`MarkedWebIncidence.lean` defines `MarkedWebSewing F G`. It selects actual
regular pieces and whole regular circles in both marked rounded
boundaries, using the existing `MarkedSewing` for both colors. The colors
share a finite set of trivalent vertices and an injection of their three
cyclically ordered flags into the selected interval endpoints. Each flag
has its original incidence on both input webs. The remaining endpoints
are regular marked points on both sides.

`endpointLeft_ne_none_iff` and `endpointRight_ne_none_iff` prove that
original trivalent incidence occurs exactly at the common trivalent
flags. Thus no common regular boundary point is an unrecorded trivalent
vertex. `flagEquiv` partitions all endpoints into trivalent flags and
regular boundary points. `card_ports` proves that three times the number
of common vertices plus the number of regular boundary points is twice
the number of selected regular intervals. Whole circles have no flags.
The distinguished flag is red, the other two are blue, and the original
orientations match on both inputs before reflection.

`WebPrefoam.MarkedBoundary.endpoint_facet` proves that a selected piece
meeting an original web end retains the actual cut-facet attachment of
that original regular edge. This is used to continue binding sides; it
is not a supplied output attachment or boundary-cycle equivalence.

## Continued bindings and their ordered attachments

`BindingGluing.lean` and `BindingGluingOrientation.lean` generalize the
closed-web arguments from `PartialBindings` and
`PartialBindingOrientation` to arbitrary finite injective common-vertex
matchings. They require no common closed web and no selected regular-edge
map. The original closed-web theorems now use these general proofs;
the public closed-web statements and their downstream constructors are
retained. This avoids separate proofs of the same interval/circle
classification for open and closed common webs.

For each continued binding, the number of external endpoints is zero or
two. The proof counts both endpoints of each original interval, removes
the paired common occurrences, and uses connectedness of the actual
identification graph. Finite trace gives the external pairing. If the
matching preserves original endpoint orientations, then after reflecting
the second input every continued interval has exactly one initial and one
terminal external endpoint. The resulting equivalence identifies all
external vertices with pairs consisting of an actual open continued
binding and its endpoint orientation. Newly closed bindings are quotient
components, not directed endpoint cycles counted twice.

`MarkedWebBindings.lean` applies these constructions to the actual common
vertices of `MarkedWebSewing`. `continuedBindingPartition` separates newly
closed circles and remaining intervals. `bindingPartition` includes both
sets of old circular bindings as well. `facetClass_at` identifies the
actual sewn facets incident at a common flag. Red binding sides therefore
agree without an extra assumption. Local `Compatible` requires the same
cyclic flag for each of the positive and negative blue sides on the two
inputs; it is consumed by `blueSide_at` and `continuedAttachment`.
Consequently every ordered continued side has a well-defined attachment
to the actual sewn cut-facet quotient, with the attachment of each
original interval retained. The cut surfaces, genera, Euler formula and
summed blue dots remain those already constructed by `MarkedSewing`.

## Exact remaining construction

There is still no output regular-edge continuation through the regular
boundary points. The old `PartialComposition.externalWeb` keeps unselected
whole original edges; it cannot represent several residual pieces of one
original rounded edge, or new vertex-free regular circles formed through
boundary points. The marked cut-boundary permutation alone is not that
regular-edge incidence: its cycles also contain binding sides.

One must construct the oriented regular continuation on the unselected
marked pieces, retain its closed regular components, and prove its
endpoint bijection with the external trivalent flags. Then one must
identify its rounded output corner cycles, newly closed binding sides and
regular circles with the actual sewn cut-boundary cycles. `BoundaryTrace`
provides the general retained/closed cycle partition, but the comparison
between these two particular permutations remains unproved. A direct
adapter from `TauCeti.WebWithBoundary` and its rounded Hom boundaries is
also not supplied here. No candidate output web, prefoam, genus condition
or cycle equivalence is assumed to bypass these constructions.

Following the requested order, full associativity up to prefoam
isomorphism remains open: it must preserve external web incidence,
interval and circular bindings, ordered sides, connected facets, genera
and dots. The existing endpoint trace associativity is not such an
isomorphism. The existing `exists_derivedGluingTheory` admission and the
C3 prerequisite of the signed spatial disk action remain.

## Paper check and validation

No discrepancy is established in BHPW l.458–487, 597–627, 728–740 or
F l.1213–1219, 1272–1283. The unproved regular-incidence comparison is a
formalization gap, not an error in the papers; no new paper-issues row is
warranted. No new `sorry`, axiom, `native_decide`, admission or unused
hypothesis is added. Main.lean and PLAN.md are unchanged. No GitHub
comments were posted. All Lean files are under 1,000 lines.

After merging current main including #2063, the final full local
`nice -n 10 lake build` passed (35,067 jobs), and the final full local
`nice -n 10 lake lint` passed for `ExoticS4.CILint`. The lint import list
was regenerated immediately before each command and includes all four new
modules. Kernel audits of the incidence classification, flag equivalence,
endpoint count, oriented binding endpoints, red and blue side agreement,
continued attachments and full binding partition use only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx`. `git diff --check`
passed, and the active paper-issue IDs have no duplicates.
