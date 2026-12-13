# C3 closed binding sides and external boundary cycles

Worker p18-c3-closing-bijection continues merged [#2051](https://github.com/kim-em/exotic-s4/pull/2051).
The output `WebPrefoam`, boundary-point adapter and associative composition remain open.
Closed evaluation belongs to p17 and is excluded here.

## Precise proved bijection

For every pair of prefoams `F`, `G`, closed-web embeddings `ι`, `κ`, and their
existing local blue compatibility `h`,

```lean
reducedExternalCyclePartition F G ι κ h red :
  (ClosedContinuedBinding F G ι κ × FacetSide red) ⊕
    ExternalBoundaryCycle F G ι κ red ≃
  BoundaryCycles (bindingNext F G ι κ red)
```

Here `ExternalBoundaryCycle` is the subtype of actual sewn boundary cycles
containing an **unselected regular edge** of either original web. This is a
geometric incidence condition, independent of `h`, rather than the complement
of the image of the closed-side map. The second summand has not yet been
identified with the corner cycles of `externalIntervals`.

The first map is exactly `bindingCycleEquiv (continuedCycle h red s c.val)`;
the second is exactly `bindingCycleEquiv c.val`. Both preserve actual facet
attachments. In particular the positive and negative blue sides of every
newly closed binding are different boundary circles, even when they attach
to the same connected facet. Distinct newly closed bindings also contribute
distinct circles. An external cycle may contain sides of several open
continued bindings: no injectivity of all continued sides is asserted.

## Proof

[`ClosedBindingCycles`](../ExoticS4/Lib/Gl2/Blanchet/ClosedBindingCycles.lean)
first proves that every original endpoint of a newly closed binding is
selected. At each such endpoint, two steps of the actual sewn boundary
permutation cross to the other prefoam on the same ordered side. Thus the
reduced successor preserves the pair (continued binding component, ordered
side) on every closed component. The same holds along its whole cycle.

`continuedCycle_eq_closed` proves that if a closed side has the same actual
cycle as any continued side, both its binding component and its ordered side
agree. It yields `closedContinuedCycle_injective` and
`closedContinuedCycle_ne_open`. The existing surjectivity of `continuedCycle`
then proves `bindingCyclePartition`: newly closed sides and cycles meeting
open bindings are disjoint and exhaustive.

[`ExternalBindingCycles`](../ExoticS4/Lib/Gl2/Blanchet/ExternalBindingCycles.lean)
proves `openBindingCycle_iff_external`. In one direction, use the terminal
external endpoint in the reflected composite orientation: the following
regular edge is unselected and belongs to the same actual circle. Conversely,
an unselected edge has an external vertex; the adjacent original binding
therefore belongs to an open continued component on the same circle.
`externalCyclePartition` combines these results, and
`reducedExternalCyclePartition` applies #2051's subdivision equivalence.
The two `bindingSurface_reducedExternalCyclePartition_*` theorems retain the
actual facet attachments on each summand.

## Remaining construction

The remaining comparison is narrower than #2051's obstruction: construct

```lean
C red : FacetCorners (externalWeb ι κ) (externalIntervals F G ι κ) red
(C red).Circle ≃ ExternalBoundaryCycle F G ι κ red
```

with the actual ordered side and facet attachments. The classification above
discharges the closed-side injectivity and separation from the external part.
It does not construct the successor and junction equations for `C` after
contracting chains of original intervals. One must use the original local
corners at the oriented external endpoints, prove these define bijections
between open continued sides and unselected edges, and compare the resulting
cycles with the sewn cycles. No such corner equivalence is assumed here.

Retaining old binding circles and regular external circles would then give

```lean
(C red).Boundary (CompositeBindingCircle F G ι κ) ≃ BindingBoundary F G ι κ red
```

and allow the unconditional cut surfaces to supply the output `WebPrefoam`.
That construction is not completed. The nonempty-boundary-point adapter still
requires the subdivisions and rounded Hom-boundary comparison described in
[#2051](https://github.com/kim-em/exotic-s4/pull/2051). Associativity up to
prefoam isomorphism remains unproved. In particular the existing
`exists_derivedGluingTheory` admission and the C3 prerequisites for the signed
spatial disk action and C9 remain. The local `Compatible` condition is the
existing condition on input corners and is used in the actual cycle proof;
no candidate output, new genus condition or unused obligation is assumed.

## Paper check

No discrepancy was found in BHPW l.458–487, 597–627, 728–740 or F
l.1213–1219, 1272–1283. The remaining corner contraction and boundary-point
comparison are formalization obligations, not an established error or gap in
the papers. No paper-issues row is added.

## Validation

The final full local `nice -n 10 lake build` (34,987 jobs, after merging main including #2052 and #2053) and
`nice -n 10 lake lint` passed, regenerating `ExoticS4/CILint.lean` immediately
before each. Kernel dependency checks of the closed-side separation,
classification, external-edge characterization and both attachment theorems
report only `propext`, `Classical.choice` and `Quot.sound`. `git diff --check`
passed.
No `sorry`, axiom or `native_decide` is added. Main.lean and PLAN.md are
unchanged. No GitHub comments were posted.
