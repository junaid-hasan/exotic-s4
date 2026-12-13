# C3 output prefoam and boundary normalization

Worker p16-c3-output-webprefoam continues merged PR #2050. The requested order was output prefoam, boundary-point adapter, then associativity up to prefoam isomorphism. This work stops at the remaining boundary identification below. Closed evaluation is excluded.

## Obstruction and representation

The obstruction is an incidence-preserving equivalence, not equality of a chosen cyclic normal form. `FacetCorners.Circle` is already the quotient by the same-cycle relation of a finite permutation; it does not choose an initial point of a cycle. `PartialComposition.next` retains selected regular-edge symbols as subdivisions and retains every original binding interval. The output must instead have one segment for each continued interval side and one for each external regular edge. A continued binding closing into a circle contributes two ordered blue boundary circles or one red boundary circle. Equality of boundary counts alone does not identify these circles or their facet attachments.

The decision is to retain `WebPrefoam` and use explicit boundary equivalences, rather than weakening its incidence requirements. `BoundarySubdivision.circleEquiv` implements this decision for alternating subdivisions. A replacement representation retaining a subdivided binding graph would avoid immediate suppression, but its comparison with `WebPrefoam`, its cut-surface boundary counts and its boundary-point gluing would still require the remaining incidence theorem. No such comparison is assumed here.

## Proved

`PartialBoundaryCycles.segmentCycle_blue_common` proves, using the existing local `Compatible` hypothesis, that corresponding ordered blue sides at a common vertex lie on the same actual sewn boundary circle. `segmentCycle_red_common` proves the red analogue without that hypothesis. The proof follows two concrete boundary-permutation steps through the selected regular edge; it retains positive and negative sides separately.

`continuedCycle` descends these actual circles to continued binding components. `boundary_continuedCycle` proves agreement with their already constructed facet attachments. `continuedCycle_surjective` proves that every new cut-boundary circle contains a continued binding side. This applies to arbitrary distinct prefoams, selected closed subwebs, external boundaries, genera and dots accepted by the existing model.

`BoundarySubdivision.circleEquiv` gives an explicit equivalence between cycles of any finite alternating permutation and its two-step permutation restricted to marked segments. `attachment_circleEquiv` preserves every invariant attachment. Applied with binding sides marked, `bindingCycleEquiv` removes **all regular-segment symbols**, including the sewn subdivisions, bijectively. `bindingBoundaryEquiv` retains untouched old binding circles and regular circles as well. `bindingSurface` transports the unconditional cut surfaces across that complete equivalence. Its boundary counts, componentwise Euler formula and the actual facet attachments of continued binding sides are proved unchanged. Original genera, component types and dot coordinates are retained definitionally. Every reduced circle still contains a continued binding side.

## Exact remaining comparison

Write `J := externalIntervals F G ι κ` and `K := F.BindingCircle ⊕ (G.BindingCircle ⊕ ClosedContinuedBinding F G ι κ)`. The missing data are actual corners `C red : FacetCorners (externalWeb ι κ) J red`, followed by an equivalence

```
(C red).Boundary K ≃ BindingBoundary F G ι κ red
```

that commutes with facet attachments and preserves the ordered binding sides. Here `BindingBoundary` is the proved reduced boundary, whose permutation still acts on **original** interval sides. The common-vertex cycle equalities prove that each continued side maps to it, but the map from all continued sides is only surjective: an external regular edge can join sides of different continued bindings on one corner cycle. Therefore inverting `continuedCycle` is invalid. One must identify its fibers with precisely the external corner cycles and prove that each newly closed binding contributes its separate circular sides. This injectivity/classification step is not proved. No candidate output, normalization equivalence or genus condition is supplied as a hypothesis.

The boundary-point adapter has a separate domain issue. `BicoloredWeb.Embedding` preserves full trivalent incidence; `Embedding.edge_mem_range_iff` shows that it selects whole graph components. Thus the construction cannot represent a selected web ending at a nonempty set of boundary points by treating it as another such embedding. BHPW (2.19), l.616–620 rounds the source and target along the common marked points. Matching that rounded boundary to the partial sewing requires regular-segment subdivisions at the marked points and a comparison with `TauCeti.WebWithBoundary`; the closed-web inclusion is not that adapter.

The full output `WebPrefoam`, that adapter and associativity of its composition remain unproved. In particular `exists_derivedGluingTheory` and the C3 prerequisites for the signed spatial disk action and C9 are not discharged. No new `sorry`, axiom, candidate-composite hypothesis or unused obligation is introduced. Main.lean and PLAN.md are unchanged.

## Paper check

BHPW l.458–487, 597–627, 728–740 and F l.1213–1219, 1272–1283 are not contradicted. The failures above concern the current formal representation and the missing comparison proof, not an identified gap in the papers. No paper-issues row is added.

## Validation

The final full local `nice -n 10 lake build` (34,945 jobs) and `nice -n 10 lake lint` passed, regenerating `ExoticS4/CILint.lean` immediately before each command. Kernel audits of both cycle comparisons, `continuedCycle`, the subdivision equivalence and the transported surfaces and their attachment, Euler and boundary-count theorems report only `propext`, `Classical.choice` and `Quot.sound`. `git diff --check` passed.
