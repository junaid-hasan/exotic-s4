# C3 incoming and outgoing boundary convention

Worker p38-c3-composition-orientation corrects the existing composition from
main at `3fe503e0a`, following #2057, #2060, #2066, #2068 and #2071.
BHPW l.601–603 places the negative source below the positive target and
composes by stacking. Its reflection, which also reverses facet orientations,
is the separate contravariant operation in (2.20), l.621–627. The earlier
partial-boundary operation had instead inverted the second cut-boundary
permutation and reversed its external flags. That operation is appropriate
for a reflected pairing, but does not give iterated stacking with the
original external flags. This is a convention error in the formalization;
no false assertion in BHPW or F is established. The held obstruction in
#2076 is not used or included.

`PartialSewing.next` now crosses the selected interval and then traverses
the original permutation on either input. For closed common webs the
second embedding has type `W.reverse.Embedding U`. For marked common webs,
`MarkedSewing.endpointRight e b` is the second original endpoint `!b`.
Thus `ends_orientation` and `terminalAt_common` equate each first induced
direction with the negative of its second occurrence. Binding continuation
retains the original external orientation on both inputs. The corresponding
closed and marked output prefoams retain the original external flags and
cyclic orders. All ordered binding attachments, connected cut facets,
nonnegative genera, componentwise Euler formulas and dot sums are adapted
to these same definitions; there is no parallel composition operation.

`WebPrefoam.reverse` constructs reflection separately: each binding endpoint
is reversed, each corner permutation is inverted, and the cut surfaces are
reindexed by the induced bijection on boundary circles. Ordered sides,
genera and dots are retained. Its blue-side incidence comparison is proved.
`closedWebComposite` explicitly reflects the second prefoam before applying
the corrected composition. The whole-web state and elementary matrix
factorization theorems use the resulting actual reflected boundary labels.
These are adaptations of the existing evaluation comparisons, with no new
saddle relation or BHPW (2.10) result. That work remains with p35 in #2075.

The orientation correction alone does not construct induced marked
sewings or a prefoam associator. For a triple composition, disjoint
remaining selections in the middle foam must first be carried through the
initial sewing. With closed common webs they lie in the original boundary
complements. With open common webs they must be reindexed through the
actual maximal regular paths and closed regular cycles: choose subdivision
counts and an oriented position for every retained original piece, and
prove the resulting bijection respects adjacency, common vertices, ports,
whole circles and ordered binding sides. Then construct the two intermediate
`MarkedWebSewing` instances and their compatibility. `trace_trace` compares
external endpoint continuation; it does not supply these intermediate
markings or the complete prefoam isomorphism.

For #2033, C3 still requires that induced construction, the general
associator preserving external flags, all bindings, ordered sides, cut
facets, genera and dots, its coherence and units, and interchange with
planar placement. The direct adapter from `TauCeti.WebWithBoundary` to the
rounded Hom of BHPW (2.19), l.616–620, is also outstanding. The boundary-point
selection data are constructed, but their identification with that rounded
Hom is not. After these combinatorial results, the signed saddle change
and gluing compatibility belong to p35; one must also compare with embedded
foam representatives and relations, prove compatibility with every
complementary closing foam, and descend composition through evaluation
radicals. The whole-web bilinear evaluation theorem does not itself prove
this open-composition descent. The signed open comparison with the disk
coefficient model, coherent planar motion, spatial recovery and full-bar
self-gluing remain the downstream requirements stated in #2033.
`exists_derivedGluingTheory` remains unchanged and admitted.

Validation of the orientation correction: regenerated `ExoticS4/CILint.lean`
immediately before full local `nice -n 10 lake build` (35,127 jobs), and again
immediately before full local `nice -n 10 lake lint`; both passed. Kernel
audits of reflection, blue-side reflection incidence, both output prefoams,
their Euler formulas, marked dot addition, opposite common orientations,
retained second-input external directions and the existing whole-web
boundary-state evaluation comparison use only `propext`, `Classical.choice`
and `Quot.sound`. No new admission is introduced. `Main.lean` and `PLAN.md`
are unchanged. The new reflection module has 112 lines.
