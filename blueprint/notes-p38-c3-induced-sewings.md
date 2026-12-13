# C3 induced sewings after the orientation correction

This continuation depends on the incoming/outgoing correction in #2078.
For disjoint closed common webs in the middle prefoam, the remaining common
web is constructed as an oriented subweb of each actual intermediate
output. Disjointness records only the vertex and vertex-free circle ranges;
disjoint regular edge ranges follow from full trivalent incidence. Both
induced embeddings retain the original directed flags (BHPW l.601–603).

The ordered blue edge at each retained original vertex is proved to be its
actual image in the output web. The proof uses the constructed continued
binding endpoints and external corner bijections, including their ordering.
Consequently both induced sewings satisfy ordered blue-side compatibility,
derived from the two original sewings. `leftAssociated` and `rightAssociated`
construct the two actual iterated output prefoams. No intermediate
compatibility, candidate output or associator is assumed.

`ClosedCompositionBoundary` constructs the canonical external-web
isomorphism, preserving all original flags, orientations and colors.
`InducedClosedFacets` identifies the actual intermediate facet incidence
maps with the original selected facets and constructs the equivalence of
the two actual iterated connected-facet quotients. Its three original-facet
formulas are proved. `FacetSumAssociativity` then proves componentwise
preservation of blue dots on those actual outputs, by summing over the
successive fibers. None of these comparisons assumes a prefoam associator.

`BindingComponentAssociativity` and `BindingCurveAssociativity` construct
the full connected binding equivalence, preserving original bindings,
circles versus intervals, and both oriented interval endpoints. This
includes bindings that close during either intermediate sewing.
`CornerAssociativity` proves that the canonical segment equivalence
commutes with the actual corner permutations and constructs the full
cut-boundary equivalence. `BindingAttachmentAssociativity` and
`ClosedBoundaryAttachments` prove preservation of every ordered binding
attachment, regular component attachment and actual cut-boundary circle
attachment. `ClosedCompositionEuler` proves componentwise equality of
Euler characteristics, counting both sets of sewing intervals, and then
proves genus preservation with no genus-zero assumption.

`WebPrefoamIso` defines an isomorphism of the actual oriented incidence
data, cut facets, genera and dots, and derives TauCeti isomorphisms of both
cut surfaces with transported boundaries. `ClosedCompositionAssociator`
constructs `closedAssociator` between the two actual iterated outputs.
This proves general associativity for disjoint closed common webs, with
arbitrary external boundaries, bindings, input genera and blue dots.

The open-web case still needs an oriented reindexing of all residual
original regular pieces through the first maximal regular paths and
cycles. One must construct the intermediate marked sewings, retain common
trivalent flags and regular ports, and prove the full prefoam isomorphism.
Concretely, for the first marked sewing of either color, let `R` be its
retained regular-piece type. Its output edges are `RegularInitial`, and
its output circles are `RegularCircle`. The missing construction must
produce finite subdivision counts and an oriented bijection

```
R ≃ (Σ a : RegularInitial, Fin (nEdge a + 1)) ⊕
    (Σ c : RegularCircle, Fin (nCircle c + 1)).
```

It must commute with every internal regular successor, preserve the
actual initial and terminal interfaces, and preserve all original facet
labels. The two original selections in the middle boundary must first
be expressed in a common subdivision, with both interval selections and
whole-circle selections disjoint. Their retained occurrences then need
to be transported through this bijection to the intermediate marked
boundaries, with separation and common trivalent/port incidence proved.
The current endpoint trace theorem does not construct this bijection or
the induced marked sewings. This is the unresolved step in this worker's
open-web associativity construction; no replacement hypothesis or assumed
intermediate marking is introduced.

For #2033 the exact remaining combinatorial requirements are the general
open marked induced sewings and prefoam associator, the adapter from
`TauCeti.WebWithBoundary` to BHPW’s rounded Hom (2.19), l.616–620, unit
prefoams and their laws, associator coherence, and interchange with planar
placement. In particular closed common webs do not cover the disk action's general open marked interfaces.

After these, C3 still needs the comparison with embedded representatives
and foam relations, compatibility with every complementary closing foam,
and descent through evaluation radicals. The signed local saddle and
closure comparisons are p35’s work, now advanced on main in #2079 and
#2082 with radical descent continuing in #2085. The signed open disk
coefficient comparison, coherent planar motion and pasting, spatial
recovery and full-bar self-gluing remain the downstream #2033 requirements.
`exists_derivedGluingTheory` is unchanged and still admitted.

No discrepancy in BHPW l.601–603 or F l.1213–1219 is established. This is
explicit formalization work. The held obstruction in #2076 is not used.
No evaluation or BHPW (2.10) work is included. Main.lean and PLAN.md remain
unchanged; no sorry, axiom, native_decide or unused obligation is added.

Final validation after integrating main at `bf7db5601`: regenerated
`ExoticS4/CILint.lean` immediately before full local `nice -n 10 lake build`
(35,171 jobs) and again immediately before full local `nice -n 10 lake lint`;
both passed. Kernel audits of the actual associator, binding equivalences,
endpoints, corner permutations, all cut-boundary attachments, Euler
characteristics, genera and induced TauCeti cut-surface isomorphisms report
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
Paper-issue IDs are unique after consolidation; `git diff --check` passed.
All 14 new Lean modules are below 250 lines. Main.lean and PLAN.md match
main. No GitHub comments were posted.
