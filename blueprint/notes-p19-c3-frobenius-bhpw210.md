# C3 Frobenius contraction on disconnected sewing graphs

Worker p19-c3-frobenius-bhpw210 continues merged
[#2053](https://github.com/kim-em/exotic-s4/pull/2053).
The verified result is partial: arbitrary red sewing is proved, and arbitrary
blue sewing is reduced to the contraction of each connected sewing graph.
Binding intervals, embedded BHPW (2.10) at lines 514–520, and its preservation
exercise at line 774 are not proved here. The output-prefoam construction
and composition associativity are outside this worker's scope.

## Proved comparisons

[`DisconnectedCircleSewing`](../ExoticS4/Lib/Gl2/Blanchet/DisconnectedCircleSewing.lean)
proves `FacetSurface.redState_sew` on the existing `FacetSurface.sew`, with no
restriction on the finite sewing multigraph. The formula is

```text
redState (S.sew T) = (-1)^(card E) * redState S * redState T.
```

It includes arbitrary original genera, disconnected and isolated facets,
parallel sewing circles and the empty sewing family. Its proof counts every
vertex and circle in the actual quotient component fibers and uses the
constructed nonnegative genus. No additional parity, normalization or
evaluation assumption is used. `OpenPrefoam.sewCircles_redState` applies the
formula to the red factor of the actual sewn prefoam, retaining all old
bindings and external boundaries. The coefficient ring is the full
equivariant ring over every commutative base ring.

[`CircleGraphContraction`](../ExoticS4/Lib/Gl2/Blanchet/CircleGraphContraction.lean)
defines the independent blue contraction using the actual incidence maps:
one Frobenius pairing per sewing circle and one trace per original facet.
The multiplicative decoration at each vertex is arbitrary; for an actual
surface it contains its handle powers, dots and every retained boundary dual
vector. `FacetGraph.blueContraction_eq_prod_components` factors this finite
sum over the actual quotient connected components, rather than a chosen
partition. `FacetSurface.sewBlueCircles_eq_prod_components` applies the
factorization directly to the original blue surface states and retains all
external indices. In particular disconnectedness itself causes no further
interaction between components. A component with no sewing circle retains
its original vertex trace.

## Remaining connected blue formula

Let `K` be a component of the actual sewing graph, `v_K` its number of
original facets and `e_K` its number of sewing circles. What remains is

```text
blueComponentContraction K =
  blueTrace ((product of the original vertex decorations in K) *
    blueHandle^(e_K + 1 - v_K)).
```

The existing `FacetGraph.card_vertex_le_card_circle_add_one` proves the
exponent is nonnegative. The case of two original facets and any positive
number of parallel circles is proved in `ParallelCircleSewing`; a connected
component with more than two original facets still needs a proof by
contracting a spanning tree and then its remaining circles. The new component
factorization does not supply that proof. No unproved instance of this
identity is made a Lean hypothesis or structure field. Consequently there
is no general blue-state theorem identifying the independent contraction
with `FacetSurface.sew` yet, and no claim of full closed-foam sewing
compatibility.

## Binding intervals and BHPW (2.10)

Merged [#2054](https://github.com/kim-em/exotic-s4/pull/2054) classifies newly
closed binding sides and actual external boundary cycles. Its remaining
construction is the external `FacetCorners` and its attachment-preserving
cycle equivalence; the output `WebPrefoam`, boundary-point adapter and
associativity are still open. This worker does not duplicate that work.
An independently defined state on webs with binding intervals and its sewing
comparison are also needed. The regular-circle state factorization here
does not provide those interval identities.

BHPW (2.10) is the two signed red-facet saddle detachments, not the cup-basis
Theorem 2.10. Its displayed diagrams and the exercise at BHPW line 774 have
not been identified with actual embedded closures or evaluated by this PR.
`exists_derivedGluingTheory` remains `sorry`; the signed disk algebra and ball
marking at F lines 1272–1302 remain further C3 obligations.

## Paper check and validation

No contradiction or new missing paper argument was established in BHPW
lines 458–487, 514–520, 597–627, 710–714, 728–774 or F lines 1213–1220,
1272–1283. BHPW explicitly leaves preservation of (2.10) as an exercise at
line 774. The outstanding comparisons above are formalization obligations.
PI-013 records the proved scope and the remaining comparisons.

The principal red-state, actual prefoam red-state, graph factorization and
surface-state factorization theorems have kernel dependencies only
`propext`, `Classical.choice` and `Quot.sound`. No new `sorry`, axiom,
`native_decide` or upstream patch is added. Main.lean and PLAN.md are
unchanged. Full build and lint results are recorded in the PR body.
