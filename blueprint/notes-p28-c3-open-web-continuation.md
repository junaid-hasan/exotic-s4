# C3 regular continuation through common boundary points

Worker p28-c3-open-web-continuation continues merged
[#2066](https://github.com/kim-em/exotic-s4/pull/2066) in
[#2068](https://github.com/kim-em/exotic-s4/pull/2068).
The open-web composition and its associator are not completed.
Evaluation compatibility belongs to p27 and is excluded.

## Proved regular continuation

`RegularContinuation.lean` constructs maximal oriented regular intervals
inside any finite cut-boundary permutation. An initial piece follows a
nonregular binding-side piece; a terminal piece precedes one. A bijection
separates initial pieces from interior pieces and advances each piece to
its regular successor or terminal endpoint. Finite trace gives the actual
initial-to-terminal bijection without an assumed termination condition.
`endpoints_path` proves that the endpoints are connected by a directed
path consisting entirely of regular pieces. Boundary-invariant labels,
in particular actual sewn facet attachments, agree at its endpoints.

Regular circles are the actual closed cycles of the same boundary
permutation which contain only regular pieces. They are not all sewn
cut-boundary cycles, and they are not oriented endpoint cycles counted
twice. `boundaryEquiv` partitions the actual boundary circles into cycles
on the retained original binding-side pieces and vertex-free regular
circles. Its formulas on binding-side pieces and closed regular pieces
retain their actual occurrences.

`RegularContraction.lean` proves `bindingNext_before`: suppressing regular
pieces in the actual boundary sends the binding side before an interval
to the binding side after its continued terminal piece. This identifies
the endpoint construction with the cut-boundary contraction rather than
supplying their agreement as an input.

`MarkedRegularContinuation.lean` specializes these constructions to the
actual unselected marked pieces of each `MarkedSewing`, with the second
boundary already reflected. It constructs `regularEndpoints`,
`RegularCircle`, `regularBoundaryEquiv`, and `regularSurface`.
`regularEndpoints_path` and `regularEndpoints_bindingNext` give the path
and contraction comparison. Reindexing retains the actual sewn facet
components, genera, componentwise boundary counts and Euler
characteristics. Attachments of old ordered circular bindings, retained
binding-side pieces and closed regular circles are proved individually.
The blue dot function is the existing sum on those same sewn facets.

`MarkedRegularAdjacency.lean` proves that the successor of an original
marked regular piece is regular exactly when its terminal endpoint is
not an original trivalent endpoint. The inverse statement holds at its
initial endpoint. Both statements include marked vertex-free circles.

`MarkedPortContinuation.lean` proves the exact crossing formula
`remainingNext_port`: suppression of the selected sewing occurrence joins
its actual unselected predecessor to its actual unselected successor.
`port_regular` proves that these pieces are regular whenever the common
endpoint is regular on both inputs. Applied to every actual
`MarkedWebSewing.Port`, this constructs its regular predecessor and
successor, proves their directed regular continuation, and retains their
actual sewn facet. Common boundary points introduce no trivalent vertex.

`MarkedRegularEndpoints.lean` proves uniqueness of a marked piece reaching
an original oriented web end. Every marked regular piece at any common
trivalent flag is consequently selected. Therefore every original
trivalent endpoint reached by an unselected regular piece is external,
on both inputs.

## Precise remaining incidence comparison

The constructed regular intervals are not yet assembled into a bicolored
web. The next required bijection identifies `RegularInitial` for each
color with the following actual ordered external sides:

* first-side `(i,s)` with `F.intervals.endpoint (i,!red)` outside the
  common vertex image;
* second-side `(j,s)` with `G.intervals.endpoint (j,red)` outside the
  common vertex image, using reflection.

The terminal version uses first-side `(i,red)` and second-side
`(j,!red)`. These must be constructed from the original marked corner
adjacencies and proved exhaustive; neither bijection is assumed. The
endpoint exclusion theorem above establishes that residual original
trivalent endpoints are external, but does not itself establish the full
interface bijection after suppression.

After these bijections, one must identify contraction of the remaining
original binding sides with #2066's actual continued intervals and
circles, respecting the positive and negative blue sides. Together with
the proved regular contraction, this must identify the full output
corner cycles with the actual sewn boundary cycles. The existing local
`MarkedWebSewing.Compatible` condition supplies the blue side order.
There is no supplied output web or boundary-cycle equivalence in this PR.

Without that comparison, the output `WebPrefoam` and associativity up to
an isomorphism preserving external web incidence, interval and circular
bindings, ordered sides, sewn facets, genera and dots remain unproved.
The existing `exists_derivedGluingTheory` admission and the C3 prerequisite
of the signed spatial disk action remain. The direct rounded-Hom adapter
from `TauCeti.WebWithBoundary` also remains unconstructed, as in #2066.

## Paper check

No discrepancy was established in BHPW l.458–487, 597–627, 728–740 or
F l.1213–1219, 1272–1283. The remaining external-incidence comparison is
a formalization gap, not a new paper issue; no new paper-issues row is
warranted. No new `sorry`, axiom, `native_decide`, standard topology
admission or candidate-output hypothesis is added. Main.lean and PLAN.md
are unchanged. All six new Lean files are below 300 lines.

## Validation

The final full local `nice -n 10 lake build` passed without warnings
(35,079 jobs), and the final full local `nice -n 10 lake lint` passed for
`ExoticS4.CILint`. The generated import list was regenerated immediately
before each command. Kernel audits of endpoints, regular paths, boundary
partition and contraction, the sewn Euler formula, regular-circle
attachment, actual common-point crossing and facet preservation, and
external endpoint exclusion report only `propext`, `Classical.choice`
and `Quot.sound`, without `sorryAx`. `git diff --check` passed and active
paper-issue IDs have no duplicates. Only prepared shared packages and
cached artifacts were used, with one lake process at a time.
