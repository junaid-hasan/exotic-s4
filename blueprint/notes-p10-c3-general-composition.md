# C3: general partial-boundary composition

Worker: p10-c3-general-composition. The branch starts from main after
[#2037](https://github.com/kim-em/exotic-s4/pull/2037), and targets main.
References are BHPW l.458–487, 597–627, 728–740, 759–774 and
F l.1213–1219, 1272–1283 in the shared pdftotext transcriptions.

## General composition and the genus conditions

`PartialSewing` takes two distinct cut surfaces with finite boundary
segment permutations `p` and `q`, embeddings of the regular intervals to
be sewn, and the common regular circles. The second surface is reflected.
If `t` exchanges the two occurrences of each selected regular interval,
the new boundary permutation is `(p ⊕ q⁻¹) ∘ t`. Unselected segments
stay in the permutation. The selected edge symbols remain as subdivisions;
only selected regular circles disappear from the list of circles.
This construction does not require equal prefoams, equal corner cycles,
vertex-free common boundaries, or gluing the entire boundary.

The actual connected facets are the quotient of the original facets by
identifications along the selected regular intervals and circles.
Every step of the new boundary permutation preserves this quotient
component, giving its boundary attachment. Original facets disjoint from
the common web remain separate. The Euler characteristic on a component
is the sum of its original cut-facet Euler characteristics minus its
number of sewn regular intervals. Regular circles contribute zero.
The total Euler formula and preservation of all additive facet decorations
are proved.

`WebEmbedding` selects a common bicolored web with its oriented incidence,
cyclic orders and colors in each full boundary. The two full boundary webs
may differ. `PartialComposition` applies the general sewing construction
to `F : WebPrefoam V`, `G : WebPrefoam U`, and inclusions `ι : W.Embedding V`,
`κ : W.Embedding U`. In particular the selection may come from disjoint
boundary unions using `BicoloredWeb.sum`, `inl`, and `inr`. The current
native adapter uses the existing **closed** `BicoloredWeb` representation;
common webs bounded by a nonempty set of points still require boundary
subdivisions and an adapter for that representation. The general
`PartialSewing` permutation construction itself permits arbitrary finite
boundary segment sets. No theorem completing composition with corners
for all `Foam(Σ)` is claimed.

For each color and each actual partial-composite facet `K`, write `χ(K)`
for its computed Euler characteristic and `b(K)` for its computed number
of remaining cut-boundary circles. The precise genus conditions are:

```lean
χ(K) + b(K) ≤ 2
Even (χ(K) + b(K))
```

`PartialComposition.GenusConditions` states these conditions simultaneously
on all computed facets, without a proposed composite as input.
`CutComposite` specifies their nonnegative integral genera with
`χ(K) = 2 - 2g(K) - b(K)`; all its other cut-surface incidences and dots
are the already computed ones. `nonempty_cutComposite_iff` proves that
such data exist exactly when `GenusConditions` holds. `compose` constructs
them conditional on those conditions, `CutComposite.genus_unique` proves
uniqueness, and `surface_eulerChar` proves the prescribed Euler formula.
The numeric genus criterion previously private to `BlueFacetAttachments`
is moved to `FacetSurface.existsUnique_genus_iff` and reused.

The conditions are **not proved for arbitrary compatible inputs** here.
Consequently this is not an unconditional construction of `G ∘ F` as a
`WebPrefoam`, and it cannot yet discharge C3 or the prerequisite in
[#2033](https://github.com/kim-em/exotic-s4/pull/2033).

## Unconditional progress on general bindings and attachments

`Compatible` is the local agreement of the actual selected blue regular
edge at each positive or negative binding side of every common vertex.
This condition is consumed when constructing the ordered binding
attachments. The red comparison follows from the distinguished red edge.
`bindingAttachment` constructs both blue sides and the red side of all
old and continued bindings. `boundary_interval_left` and
`boundary_interval_right` identify these with their actual computed
cut-boundary-cycle attachments. No interval is required to have both
endpoints in the common web. Dot counts add over each computed blue facet,
and `sum_dots` proves total dot additivity.

`cycle_has_binding` proves that every new corner-boundary cycle contains
a retained binding side. Thus no cycle consists solely of sewn regular
edge symbols. `wholeFacetEquiv` identifies the general facet definition
with the existing whole-boundary `GluedFacet`, on every original facet;
`compatible_whole_iff` identifies the compatibility conditions. These are
comparisons of the general definitions with the earlier definitions,
not another special-case construction.

`PartialBindings` constructs connected continued bindings as the quotient
of original intervals by the common-vertex identifications. For every
component `c`, let `n(c)` be its number of original intervals, `m(c)` its
number of common vertices, and `e(c)` its number of external endpoints.
It proves the exact componentwise equality

```
e(c) + 2 m(c) = 2 n(c)
```

The connected incidence multigraph gives `n(c) ≤ m(c) + 1`. Therefore
`externalEndpointCount_eq_zero_or_two` proves `e(c) = 0 ∨ e(c) = 2` for
arbitrary distinct input prefoams. No genus or corner-compatibility
hypothesis is needed for that endpoint classification.
`continuedBindingPartition` and `bindingPartition` separate the actual
new circular bindings from intervals, retaining the old circular bindings.
This includes bindings joining the two different external boundaries.

## Remaining statements

The next genus theorem must prove `GenusConditions F G ι κ` on every
actual partial-composite facet, retaining arbitrary original genera,
multiple boundary circles on an original facet, old circular bindings,
selected regular circles, and original facets disjoint from the common
web. No equality of the two original corner permutations may be assumed.

Next, the computed continued interval components need their oriented
external-endpoint parametrizations, and the retained boundary segments
need to be normalized into the cut-boundary cycles of the output web.
One must identify every new closed binding side with exactly its actual
boundary circle, compatibly with all attachments. Together with the
proved genus equations this must construct an output `WebPrefoam` on
the retained oriented boundary. For common webs with boundary points,
the regular-segment subdivision and its compatibility with this
construction remain necessary.

For three composable prefoams, the required canonical isomorphism between
`(H ∘ G) ∘ F` and `H ∘ (G ∘ F)` must preserve external boundary incidence,
ordered binding attachments, dots and each actual facet genus. Units and
interchange with planar placement are also required by #2033.
For every complementary closing foam, closing composites after these
identifications must give the same `closedEval` over every commutative
coefficient ring. This is an equality of the closed Blanchet contractions
for the actual closures, not a product of evaluations of open prefoams.
It is needed before composition descends to the evaluation radicals.
BHPW relation (2.10) and its exercise at l.774 remain unverified in that
generality. The existing `exists_derivedGluingTheory` admission remains.
No new sorry, axiom or native decision procedure is introduced.
`ExoticS4/Main.lean` and `PLAN.md` are unchanged.

## Paper check

No new discrepancy is established in BHPW l.458–487, 597–627,
728–740, 759–774 or F l.1213–1219, 1272–1283. The exercise at
BHPW l.774 remains unverified. The remaining genus and representation
constructions above are formalization obligations, not new paper errors,
so no new paper-issues row is added.

## Validation

After incorporating #2036 and #2040 from main, the full local
`nice -n 10 lake build` passed (34,905 jobs).
`python3 scripts/generate-lint-imports.py` was run immediately before
that build and again before full local `nice -n 10 lake lint`, which
passed for `ExoticS4.CILint`. `git diff --check` passed.
The kernel dependency audit of the boundary-cycle and binding attachments,
endpoint classification, binding partition, genus constructor and existence
criterion, dot and Euler formulas, and whole-boundary definition comparisons
reports only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
Only shared prepared packages and cached dependency artifacts were used.
No duplicate active paper-issue IDs were found after merging main.
