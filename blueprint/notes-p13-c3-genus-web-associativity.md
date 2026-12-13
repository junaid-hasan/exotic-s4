# General partial-boundary foam composition

Worker p13-c3-genus-web-associativity continues #2038 at C3. The targets, in order, are unconditional genus existence, the external web prefoam including webs with boundary points, associativity and closed Blanchet evaluation under composition, BHPW (2.10), and the exercise at l.774 (BHPW l.458–487, 597–627, 728–740, 759–774; F l.1213–1219, 1272–1283).

## Proved: general genus integrality

`PartialSewing.even_eulerChar_add_boundaryCount` proves that the computed Euler characteristic plus computed boundary count is even on every actual facet, for arbitrary original genera, selected intervals, selected circles, unsewn circles and untouched facets. No candidate composite or genus condition is assumed. This is not an additional special case of sewing.

`BoundaryCycles.fiberEquiv` identifies boundary cycles attached to a fixed facet with cycles of the boundary permutation restricted to that facet. `IntervalExchange` computes the selected-interval exchange cycle count and sign, proves its cycle-count Euler bound and parity, and identifies its restriction to a facet with the exchange of exactly the intervals attached there.

`PartialGenusParity` retains each original boundary attachment and proves the componentwise count and Euler identities. Write v for the number of original facets in a sewn facet, g for the sum of their genera, c for its selected regular circles, e for its selected intervals, and b₀ and b₁ for its original and new corner-boundary cycles. Then

χ + b = 2v − 2g − 2c − e + b₁ − b₀.

The permutation sign calculation gives even b₀ + b₁ − e. The displayed equality proves the asserted genus integrality, with no genus discarded and no assumptions on the bindings.

`PartialComposition.even_eulerChar_add_boundaryCount` applies this to both colors of the actual partial foam composition. `genusConditions_iff_euler_bound` and `nonempty_cutComposite_iff_euler_bound` consume it: these numerical criteria express existence using only χ(K) + b(K) ≤ 2 on each actual facet. The upper bound is proved below. Parity never needs to be supplied independently.

## Proved: general genus upper bound and cut surfaces

`PartialSewing.eulerChar_add_boundaryCount_le_two` now proves the general upper bound. `PartialGenusBound.Incidence` constructs the bipartite incidence graph with vertices the original facets, the connected components of original boundary circles joined by selected intervals, and the selected regular circles. Edges are the original corner cycles and both occurrences of each selected circle. Every selected identification connects the incident original facets in this graph. The original sewn-facet graph is connected, each sewn boundary component has a segment representative, and every circle is incident to its two original facets. Thus the incidence graph has a single component.

Its vertex-edge inequality gives v + r ≤ b₀ + c + 1. The permutation Euler inequality gives b₀ + b₁ − e ≤ 2r. Combining them with the exact Euler expression and g ≥ 0 proves χ + b ≤ 2. This treats arbitrary genera, distinct surfaces, partial boundary selection, all regular circles and untouched facets uniformly.

`PartialSewing.genusConditions` proves both conditions, and `PartialSewing.sew` is unconditional. `PartialComposition.genusConditions`, `compose`, `nonempty_cutComposite`, `surface` and `surface_eulerChar` provide the unconditional actual cut composite for both colors. The earlier conditional constructors in `PartialComposition` are renamed `composeOfGenusConditions` and `surfaceOfGenusConditions`; their precise numerical existence criterion is retained. No external module previously called these conditional constructors. The constructors retain the exact original dot and Euler formulas.

## Proved: oriented external bindings and external web

`PartialBindingOrientation` constructs the actual continuation equivalence on external vertices as a finite trace. A step exchanges common-vertex occurrences and follows the next original binding interval. It preserves the continued binding component. With the second prefoam reflected, the trace reverses the initial/terminal orientation. Each open component has exactly two external endpoints by #2038. Their orientation map to `Bool` is therefore bijective. The resulting `intervalEndpoints : OpenContinuedBinding × Bool ≃ ExternalVertex` parametrizes every actual external vertex, including bindings joining the two different external boundaries. The trace exchanges these two endpoints and is involutive.

`ExternalWeb` proves that an included closed web is a union of graph components: an edge is selected if and only if its incident vertex is selected. It constructs the complementary bicolored web by restricting the full end-incidence equivalence, retaining all unselected vertices, edges, circles, orientations and cyclic orders. The actual external boundary is the first complement together with the orientation reversal of the second. `externalIntervals` uses the proved endpoint equivalence to give its actual oriented interval bindings, without a supplied pairing or orientation hypothesis.

## Remaining: cut-boundary normalization and full output prefoam

The full output `WebPrefoam` has not been constructed. The unresolved comparison is a cycle-by-cycle equivalence between the partially sewn boundary permutation and the disjoint union of newly closed binding sides and the corner cycles on the external web. The sewn regular-edge symbols are subdivisions, and every continued interval side must be represented once after suppressing those subdivisions. This equivalence must retain each ordered blue side and red side and commute with the existing facet attachments. Endpoint classification, the oriented endpoint equivalence, and genus existence alone do not prove this normalization.

The next concrete statements are: construct the external corner permutation from the original corners at the two uniquely oriented external endpoints; prove that every newly closed binding side is exactly one computed cut-boundary circle; identify the remaining cycles with the external corner cycles; and transport the unconditional cut surfaces along this boundary equivalence. The local blue compatibility must be consumed by the cycle comparison. No normalization equivalence or proposed output prefoam is added as a hypothesis.

The existing native `BicoloredWeb.Embedding` includes a closed web with its full trivalent incidence. This is the domain of the construction above. For the requested webs with nonempty boundary point sets, `TauCeti.KnotTheory.Foam.WebWithBoundary` provides the native web data and finite-trace edge composition, but the regular-segment subdivisions and their adapter to the partial cut-surface construction are still absent. This is not replaced by a claim about closed webs.

Associativity, compatibility of all complementary closing evaluations, BHPW relation (2.10), and the exercise at BHPW l.774 remain open, after the full output prefoam and the boundary-point adapter. The existing `exists_derivedGluingTheory` admission and the C3 prerequisites for the signed spatial disk action and C9 are not discharged. Main.lean and PLAN.md are unchanged.

PR #2042 is not incorporated or used: these proofs precede evaluation. The independent evaluation-isomorphism work in #2047 was inspected for scope but is not incorporated or used. No discrepancy is established in the cited paper passages. The unresolved boundary normalization and boundary-point adapter are formalization obligations, not claimed paper errors.
