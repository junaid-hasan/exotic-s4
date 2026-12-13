# General partial-boundary foam composition

Worker p13-c3-genus-web-associativity continues #2038 at C3. The targets, in order, are unconditional genus existence, the external web prefoam including webs with boundary points, associativity and closed Blanchet evaluation under composition, BHPW (2.10), and the exercise at l.774 (BHPW l.458–487, 597–627, 728–740, 759–774; F l.1213–1219, 1272–1283).

## Proved: general genus integrality

`PartialSewing.even_eulerChar_add_boundaryCount` proves that the computed Euler characteristic plus computed boundary count is even on every actual facet, for arbitrary original genera, selected intervals, selected circles, unsewn circles and untouched facets. No candidate composite or genus condition is assumed. This is not an additional special case of sewing.

`BoundaryCycles.fiberEquiv` identifies boundary cycles attached to a fixed facet with cycles of the boundary permutation restricted to that facet. `IntervalExchange` computes the selected-interval exchange cycle count and sign, proves its cycle-count Euler bound and parity, and identifies its restriction to a facet with the exchange of exactly the intervals attached there.

`PartialGenusParity` retains each original boundary attachment and proves the componentwise count and Euler identities. Write v for the number of original facets in a sewn facet, g for the sum of their genera, c for its selected regular circles, e for its selected intervals, and b₀ and b₁ for its original and new corner-boundary cycles. Then

χ + b = 2v − 2g − 2c − e + b₁ − b₀.

The permutation sign calculation gives even b₀ + b₁ − e. The displayed equality proves the asserted genus integrality, with no genus discarded and no assumptions on the bindings.

`PartialComposition.even_eulerChar_add_boundaryCount` applies this to both colors of the actual partial foam composition. `genusConditions_iff_euler_bound` and `nonempty_cutComposite_iff_euler_bound` consume it: the remaining existence condition is precisely χ(K) + b(K) ≤ 2 on each actual facet. Parity no longer needs to be supplied independently.

## Remaining: upper bound and subsequent composition

The general upper bound is still open. `IntervalExchange.cycle_bound` proves b₀ + b₁ − e ≤ 2r, where r counts the connected components of original boundary circles joined by the selected intervals. To finish the upper bound, prove v + r ≤ b₀ + c + 1 on each actual sewn facet. One possible proof uses the connected bipartite incidence graph with vertices the original facets, those r boundary components, and the c selected circles, and edges the b₀ original corner cycles plus two occurrences of each selected circle. The existing `FacetGraph` connected-graph cardinal inequality is applicable after constructing and proving connectedness of this incidence graph. This comparison, not an assumed nonnegative genus, is the next obligation.

The output web prefoam, its adapter for nonempty boundary point sets, associativity, evaluation compatibility, relation (2.10), and the exercise at BHPW l.774 remain open. The existing `exists_derivedGluingTheory` admission and the C3 prerequisites for the signed spatial disk action and C9 are not discharged. Main.lean and PLAN.md are unchanged.

PR #2042 is not incorporated or used: the present proof concerns genus integrality before evaluation. No discrepancy is established in the cited paper passages. The unfinished combinatorial estimate is a formalization obligation, not a claimed paper error.
