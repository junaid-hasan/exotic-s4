# C3 complementary-closure evaluation

Worker `p48-c3-complementary-closure` continues
[#2088](https://github.com/kim-em/exotic-s4/pull/2088), initially at
`775eedf67`, in [#2090](https://github.com/kim-em/exotic-s4/pull/2090).
Both #2088 and [#2087](https://github.com/kim-em/exotic-s4/pull/2087)
have merged, and this branch includes main at `0e3a7087d`.
The exact first obligation from the p46 note is now proved. Both signed
saddle equations also survive insertion along closed common webs.
General marked open insertion remains unproved. Associativity, units,
coherence and interchange remain outside this work.

## The proved equality

Write `C = PartialComposition.webPrefoam F G ι κ h`, and let `H` be any
actual compatible closing prefoam for its entire remaining boundary.
Let `K = ComplementaryPrefoam.prefoam F G ι κ h H hH`, exactly as in
#2088. `ComplementaryPrefoam.eval_eq` proves, over every commutative
base ring `R`,

```text
(C.closedWebComposite H hH).eval R =
  (F.closedWebComposite K (ComplementaryPrefoam.blueCornersCompatible ...)).eval R.
```

No comparison of evaluations, candidate surface, genus bound or genus-zero
condition is assumed. The original pieces may have arbitrary internal
circular bindings, interval matchings, facet genera and blue dots. Binding
intervals may connect selected and retained boundary vertices. Empty
selections, loops, multiple edges and vertex-free circles are allowed.
Selections remain full-incidence embeddings of closed common webs.

`FacetGraphRecutting` compares the component quotients for three pieces
with all three pairwise interfaces present. `ComplementaryFacetIncidence`
identifies the actual regular attachments in the reflected and transported
complement. `ComplementaryClosedFacets` constructs the closed cut-facet
bijections and proves their formulas on every original facet of `F`, `G`
and `H`. `ComplementaryClosedDecorations` proves equality of the blue dots
on corresponding actual closed facets.

`ComplementaryBindingIncidence` and `ComplementaryClosedBindings`
construct the actual binding-circle bijection using the quotient of all
original circular and interval bindings. This retains components that
close during either intermediate sewing. `ClosedBindingRepresentatives`
and `ComplementaryClosedAttachments` prove preservation of each of the
two ordered blue sides and the red side through original binding
representatives. No permutation of the two blue sides is allowed.

`ComplementaryEulerSums` counts each interval in all three pairwise
interfaces once. `ComplementaryClosedEuler` proves the componentwise
Euler equality for the actual closed cut surfaces, retaining every
original genus and both stages of interval correction. The full ordered
boundary bijection determines equal boundary counts and hence equal
genera. `ComplementaryClosureEvaluation` applies the existing closed
evaluation-invariance theorem to these constructed bijections.

## Saddle insertion and exact stopping point

`PartialSewingBoundaryCompatibility` proves that replacing an input by
another filling with the same ordered boundary sides preserves sewing
compatibility and every output blue side. Consequently both saddle
outputs close against the same actual arbitrary remaining-boundary test.
`SignedSaddlePartialInsertion.partial_eval_signed` then combines the
proved complementary-closure equality, the complement's independence
from the input filling, and #2082's signed saddle equation. It proves
both signs of BHPW (2.10), l.514–523, after partial insertion along
full-incidence closed common webs, with arbitrary exterior genera,
dots and internal bindings. This strictly includes nonempty remaining
boundary and changes of the input interval matching.

This does **not** prove general marked open saddle insertion at BHPW
l.774. A `MarkedWebSewing` may select an interval ending at a regular
point inside an original edge or circle. Its remaining output edges and
circles are maximal continued regular components, rather than the
unselected original components used by `ComplementaryWeb.selection`.
An actual complementary **marked** sewing must therefore identify and
subdivide the reflected exterior and the closing test along those
components, match the whole-circle selections and common trivalent/port
incidence, and recover the original input boundary. Its closed binding,
facet, Euler and ordered-attachment comparisons must then be proved.
#2087 supplies positions and transport for retained regular pieces and
separated interval selections; it does not construct this complementary
marked sewing. The current `prefoam` and `eval_eq` cannot be applied to
`MarkedWebSewing.webPrefoam` by a type conversion. No hypothesis or
structure field substitutes for the missing construction.

Task (2) stops at that construction. In the requested order, preservation
of evaluation radicals by partial composition in both arguments and
assembly of `exists_derivedGluingTheory` remain unproved. The first-input
complementary functional from #2088 still annihilates the input radical;
its generator comparison is now supplied by `eval_eq`. A compatible
linear partial-composition map and its radical-preservation proof still
need to be assembled, and the second argument needs its corresponding
complementary construction. No radical-preservation theorem is claimed.

`exists_derivedGluingTheory` in `ExoticS4/Lib/Gluing/Theory.lean` retains
its inherited `sorry`. The marked open adapter, rounded Hom, units and
coherence, planar interchange, embedded foam relations, undeformed
graded matching disk category, signed disk turn, all-input spatial ball
operations and ordinary signed ball marking remain as in the p41 note,
with the later closed-common-web associator and #2087's subdivision
transport available. `Main.lean` and `PLAN.md` are unchanged.

## Paper check and validation

No new false assertion or unjustified step was found at BHPW l.597–627,
728–774 or F l.1213–1219. BHPW l.774 explicitly leaves the signed
saddle equation as an exercise. The remaining marked complementary
construction is a formalization obligation, not a newly established
paper discrepancy. PI-013 records the precise proved scope. Its two
rows inherited from merging main are combined, retaining both #2087's
subdivision evidence and #2088's complementary construction.

Regenerated `ExoticS4/CILint.lean` immediately before the full local
`nice -n 10 lake build` (35,227 jobs), which passed, and again immediately
before the full local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. Generated imports include all fourteen new modules.
Nine kernel dependency audits of the scalar equality, genera, ordered
attachments, Euler characteristic, dots, both closed bijections, signed
partial insertion and output corner compatibility report only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx`. No new `sorry`,
axiom, `native_decide`, external admission or unused obligation is added.
All fourteen new Lean files have at most 181 lines. `git diff --check`
passed and active paper-issue IDs are unique. One lake process at a time;
only prepared shared dependencies and cached artifacts were used, with
the prescribed disk, memory and load checks. No GitHub comments were
posted. Worktree build output is removed after pushing.
