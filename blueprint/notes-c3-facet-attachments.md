# C3: cut-facet attachments under whole-boundary gluing

Worker: p3-c3-facet-genera-associativity. This work follows merged PR #2030 on main.
References: BHPW l.458–487, 597–627, 728–740; F l.1213–1219, 1272–1283.

`WebPrefoam.GluedFacet` constructs the connected cut-facet components as the quotient
of the disjoint union of the original components by the actual regular edge and
circle identifications. `facetClass_eq_iff` gives the generated-equivalence-relation
criterion. Binding curves do not identify cut facets. Closed original facets remain
in the quotient even if no boundary identification meets them. `facetStages` proves
that identifying intervals and then circles gives the same component set as imposing
both sets of identifications at once. This is a component calculation, not yet the
associativity of composition of complete foams.

`gluedRedBoundary` constructs all red attachments, including both sets of old circular
bindings and the newly closed interval circles from #2030. `gluedRedBoundary_interval`
recovers the original red facet at every interval. The attachment is independent of
which original prefoam supplies the starting intervals (`gluedRedBoundary_swap`).

For blue sides the local corner order matters. `FacetCorners` stores a boundary
permutation satisfying the vertex junction condition, but does not require that its
positive and negative side labels coincide with the common web's cyclic order at
both endpoints. Consequently equality of those labels across two arbitrary records
is not an available theorem. This is a limitation of the current Lean model, not a
discrepancy in BHPW: BHPW explicitly specifies the cyclic order at l.478–487.
`blueEdgeAt` constructs the actual adjacent regular edge from the original boundary
permutation and endpoint orientation. `blueEdgeAt_incident` checks the endpoint.
`BlueCornersCompatible` says that the two actual edges agree for every vertex and
ordered blue side. This is a local condition on the input corner permutations, not
an assumed gluing map, genus or composite surface. It is consumed in the construction
of `gluedBlueBoundary`, hence in the two-color `gluedBoundary`. The latter preserves
the original facet at every interval and commutes with exchange of the prefoams.
For doubles the condition is reflexive: `doubleBoundary` constructs both colors of
attachments without any additional hypothesis.

`gluedDots` sums the dots over each quotient component, and `sum_gluedDots` proves
total additivity. `gluedEulerChar K` is the Euler integer prescribed by cellular
gluing: the sum of the original cut-facet Euler characteristics in K, minus the
number of glued regular intervals in K. Regular circle gluing contributes zero.
`sum_gluedEulerChar` proves the corresponding total identity. These integers have
not yet been identified with the Euler characteristics of constructed glued surface
types. `gluedBoundaryCount` counts the constructed binding-side attachments on K;
its total and the exact total for a double are proved.

The next statement is to realize each component by an orientable cut surface with
these boundary attachments and Euler characteristic. `existsUnique_gluedGenus_iff`
reduces existence and uniqueness of its natural-number genus to the two explicit
conditions

```
gluedEulerChar K + gluedBoundaryCount K ≤ 2
Even (gluedEulerChar K + gluedBoundaryCount K).
```

The criterion is proved; the two conditions are not assumed or proved for arbitrary
compatible inputs in this PR. A proof should use the connectedness of the quotient
and the remaining boundary cycles. The common cyclic-order rule should also be
constructed for the geometric prefoams used in C3, so that compatibility need not be
an extra input. Full gluing along part of a boundary, associative foam composition,
comparison with `ClosedPrefoam.eval`, BHPW (2.10) and its exercise at l.774, and the
original `exists_derivedGluingTheory` remain open. No new sorry, axiom, construction
field or unused hypothesis is introduced. `Main.lean` and `PLAN.md` are unchanged.

Paper check: no new discrepancy in the cited passages. The missing constructions
above are formalization tasks, so no paper-issues row is added.
