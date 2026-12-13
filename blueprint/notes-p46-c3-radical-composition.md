# Complementary closures and evaluation radicals for C3

Worker `p46-c3-radical-composition` starts from
[#2085](https://github.com/kim-em/exotic-s4/pull/2085), including merged
[#2081](https://github.com/kim-em/exotic-s4/pull/2081), and targets main in
[#2088](https://github.com/kim-em/exotic-s4/pull/2088). #2085 has now merged.
This is partial progress on the first requested step. The complementary
prefoam and its ordered boundary compatibility are constructed; the
complementary-closure evaluation comparison is not proved.
Associativity, units, coherence and interchange remain p45's work.

## The actual complementary prefoam

Write `C = PartialComposition.webPrefoam F G ι κ h`, where
`ι : W.Embedding V` and `κ : W.reverse.Embedding U` preserve full
closed-web incidence. Its remaining boundary is
`E = ι.complementWeb.sum κ.complementWeb`. Let `H : WebPrefoam E`
be any closing test with `C.BlueCornersCompatible H`.

`ComplementaryWeb.selection κ` includes the reversed unselected
boundary of `G` into `U.reverse`. `closingSelection ι κ` includes the
same boundary into the second summand of `E`, accounting explicitly for
the double orientation reversal. The remaining boundary of this sewing
is canonically isomorphic to `V`: the first summand recovers the selected
copy of `W`, and the second retains the unselected part of `V`.
`ComplementaryWeb.iso`, `red_edge` and `red_circle` prove preservation
of all oriented flags, cyclic slots and colors. Empty selections, loops,
multiple edges and vertex-free circles are allowed.

`WebPrefoam.Transport` carries an arbitrary prefoam along an oriented
web isomorphism preserving colors. It constructs the transported binding
endpoints, conjugated corner permutations, full cut-boundary equivalences
and surface attachments, and an actual `WebPrefoam.Iso` preserving every
genus and blue dot. `IncidenceIso.blueEdgeAt` proves preservation of the
two ordered blue boundary sides, using both adjacent corners.

`ComplementaryPrefoam.compatible` derives the needed sewing compatibility
from the given actual closing compatibility. `sewn` glues `G.reverse`
to `H` along the unselected boundary of `G`. `prefoam` transports that
actual output to `V`; call it `K`. Every original binding and facet is
retained through the existing partial-sewing construction. Its genera
and dots are those of that construction, with no supplied genus or
candidate surface. `blueCornersCompatible` proves `F.BlueCornersCompatible K`,
including both selected and unselected vertices.

`prefoam_eq` proves that `K` is independent of the input filling used
to certify compatibility: changing its interval matching, internal bindings,
facets, genera or dots leaves the complementary prefoam equal, whenever
the same exterior and closing test have the required boundary compatibility.
The input enters its construction only through a proof of sewing
compatibility; proof irrelevance supplies this equality.

`closingTest` is therefore an actual compatible closing generator for
`F`'s universal construction. `functional` closes arbitrary finite linear
combinations against it; `functional_single` identifies its value with
the actual reflected closed evaluation. `functional_eq_zero` proves that
every input evaluation-radical element vanishes against this complement.
It does not assert that partial composition maps that radical to another
radical.

## Exact remaining comparison and subsequent work

The following scalar equality remains **unproved**, for all the data above
and every commutative base ring `R`:

```text
(C.closedWebComposite H hH).eval R =
  (F.closedWebComposite K (ComplementaryPrefoam.blueCornersCompatible ...)).eval R.
```

Neither side is a hypothetical evaluator: `C`, `H`, `K` and both actual
closed prefoams are constructed. The missing proof must compare the
complete closed binding and facet incidences, Euler characteristics,
genera, dots and ordered seam contractions after this recutting. The
boundary isomorphism constructed here is only the external boundary
identification of `K`, not an isomorphism of those two closed prefoams.
There is no new structure field or hypothesis supplying this missing
comparison. The existing associator for disjoint closed interfaces does
not by itself identify whole-boundary closure with this recutting:
the external closing interface meets both original pieces, and the
reflected and transported complementary sewing must also be compared.

After this equality, specialize the input to the two saddle prefoams of
BHPW (2.10), l.514–523. The constructed complement is independent of the
input matching, and #2082's arbitrary-closure equation then supplies the
signed evaluation identity. This still requires proving that both output
prefoams use the same compatible remaining boundary test. Full general
open insertion at BHPW l.774 also requires the marked open-web interfaces;
the present construction sews full-incidence closed common subwebs only.

For radical descent the comparison must hold generatorwise with the same
complement for every compatible input, then extend linearly. The
constructed complementary functional already annihilates the input
radical, but it has not been identified with the closed evaluation of
partial composition. The corresponding construction and comparison for
the second input are also still required. Neither radical-preservation
statement nor general open saddle insertion is proved in this PR.

No assembly of `exists_derivedGluingTheory` is claimed. Its inherited
`sorry` remains. Beyond the comparisons just described, the marked open
adapter, rounded Hom, units/coherence, planar interchange, embedded foam
relations, undeformed graded matching disk category, signed disk turn,
all-input spatial ball operations and ordinary signed ball marking remain
as in [the p41 note](notes-p41-c3-signed-saddle.md), with closed-common-web
associativity now supplied by #2081. Main.lean and PLAN.md are unchanged.

## Paper check and validation

No new false assertion or unjustified step in the paper was established.
BHPW l.597–627, 728–774 and F l.1213–1219 are consistent with this
complementary construction. The recutting evaluation comparison remains a
formalization obligation. PI-013 records the exact scope; its two inherited
rows from #2085's merge of main are combined, preserving #2081's evidence.

Regenerated `ExoticS4/CILint.lean` immediately before the final full local
`nice -n 10 lake build` (35,183 jobs), which passed, and again immediately
before the full local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. Its generated imports include all three new modules.
Thirteen kernel dependency audits of transport, the boundary isomorphism
and colors, complementary compatibility/construction/isomorphism, ordered
blue compatibility, input independence, generator evaluation and radical
annihilation report only `propext`, `Classical.choice` and `Quot.sound`,
without `sorryAx`. `git diff --check` passed and active paper-issue IDs
are unique. The new Lean files have 132, 201 and 131 lines. Only prepared
shared dependencies and cached artifacts were used, with one lake process
at a time and the prescribed disk, memory and load checks.
No new `sorry`, axiom, `native_decide`, external admission or unconsumed
obligation is added. No GitHub comments were posted.
