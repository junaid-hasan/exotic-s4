# C3 coarsened boundary comparisons

Worker `p64-c3-adapter-comparisons` continues merged
[#2103](https://github.com/kim-em/exotic-s4/pull/2103) in
[#2106](https://github.com/kim-em/exotic-s4/pull/2106).
The branch started from main at `29c2b4eb4` and includes main at
`9b9de5021`, with merged #2100 and #2104. This is partial progress on
task (1). The global comparison and the closed evaluation equality are
not proved. Associativity and coherence remain outside this work.

## Proved comparisons

`MarkedRetainedEdgeSupport` proves that every selected original edge
piece belongs to an actual maximal regular interval. Its finite position
belongs to precisely the union of the actual closed endpoint intervals.
Thus `EdgeRetainedPosition` is identified with the complement of the
actual regular support, retaining the original position. Selected paths
retain their original component, and any piece reached from an initial
piece can continue to the actual terminal piece.

`CutCircleRetainedSupport` proves the corresponding support classification
for a circle cut at an unselected piece. The cut prevents a selected
interval from crossing position zero. `MarkedRetainedCircleSupport`
identifies the retained labels with the original positions after applying
the actual chosen cut rotation.

`ContractedBoundaryPieces` classifies every symbol of `contractedNext` as
one actual maximal interval or one unselected original piece. Its full
successor criterion is equality of the original successor of the first
piece's terminal occurrence with the second piece's initial occurrence.
It retains every original interface, including binding-side pieces.

`OrderedCyclicPieces` proves actual cyclic adjacency of ordered closed
pieces, including the last-to-first step. `CutCircleBoundaryComparison`
constructs a conjugacy between the complete contracted circle permutation
and the actual finite coarsened cyclic permutation. It induces a boundary
circle bijection and equality of their numbers. This includes every
untouched unit piece; neither a cut hypothesis nor a successor comparison
is assumed beyond the already proved unselected cut.

`RegularContractionEmbedding` constructs the inclusion after contraction
of an actual invariant part of a boundary permutation and proves that it
commutes with the full contracted successor. The support and original
successor equalities are consumed in its constructions and proofs.
`MarkedCircleContractedComparison` applies it to the actual original
circle with its chosen cut. The inclusion in the full original contraction
and the inclusion in the actual coarsened circle both preserve successor.
The latter covers every actual circle position. Both retain exactly the
previously constructed selected interval and untouched-piece embeddings.

`MarkedEdgePieceComparison` and `MarkedEdgeContractedComparison` compare
all actual coarsened edge pieces with the full original contraction using
the same original selected and unselected labels. They retain both
original endpoint positions, trivalent ends and regular ports, and prove
the complete adjacency equivalence on an edge. They identify the existing
selected and retained embeddings exactly.

`MarkedBindingContractedComparison` uses the existing `bindingPiece` from
`MarkedBindingInterface`. It compares both transitions at every original
edge: its preceding ordered binding side to its first piece, and its
last piece to its following ordered binding side. The full original
contraction and the actual coarsening have exactly the same transitions
on every selected or unselected edge label. No binding matching or corner
permutation is changed or supplied as a hypothesis.

`ComplementaryCoarsenedBoundaryCounts` proves equality of the complete
boundary counts on every original exterior and closing facet before
complementary sewing, including retained original binding circles and
restored old whole circles. The counts agree with the contracted exterior
and closing presentations. This uses equality of the original genera
and Euler characteristics. It does not infer a sewn genus equality:
the boundary counts after sewing still need comparison.

## Exact continuation

For a marked prefoam `F`, original whole-circle selection `circle : C ↪ …`,
regular support `R`, and the already constructed selection `selected` of
whole regular components, assemble an equivalence

```lean
ContractedSegment (next F red circle n) R ⊕ C ≃
  Segment F red selected (coarsenedMarks F red circle n R hR selected hwhole)
```

The original whole-circle summand `C` is essential: those circles are
restored as single unselected actual pieces, whereas `contractedNext`
contains none of them. On that summand the successor is the identity.
On the other summand it is the full original `contractedNext`.
The new edge, circle and binding comparisons give the actual local
successor equalities. Still assemble the complete bijection, prove its
disjointness and surjectivity across all component families, and prove
the resulting full successor conjugacy. The exterior also requires the
existing reflection and inverse-permutation identifications.

Use that global conjugacy to construct the remaining sewn boundary-circle
bijections with their facet attachments, compare the boundary counts on
each sewn facet, and deduce sewn genus equality from the already proved
componentwise Euler equality. The pre-sewing boundary counts above do
not supply those sewn counts.

Then recover every original maximal input regular interval and vertex-free
circle, not just the input vertices recovered in #2103. Transport the
complementary prefoam to that complete original input web, compare its
ordered blue corners, and prove independence from the first filling.
Construct the full closed-prefoam isomorphism retaining bindings, ordered
attachments, facets, genera and dots, and apply closed evaluation
invariance. The new local permutation comparisons do not yet establish
this equality.

Only after that equality, prove both signs of general open saddle insertion
at BHPW l.774, using the arbitrary-closing signed equations already on main.
Then prove preservation of both evaluation radicals by linear partial
composition and descend to the quotients. Those constructions and assembly
of `exists_derivedGluingTheory` remain unproved; its inherited sorry is
unchanged. The other C3 inputs recorded in the p41 note remain: the embedded
comparison, rounded and graded Hom with its undeformed geometric
matching-disk identification, signed dg disk turn and bends, all-input
spatial ball presentations including nullary inputs and Koszul reindexing,
and ordinary lasagna marking against the same evaluator.

The merged #2100 and #2104 supply circle-cut, subdivision and flattening
comparisons. Their own notes leave the full regular-output incidence
comparison open; they do not provide the remaining complementary global
bijection or the closed evaluation equality. Associativity, units and
coherence remain with p61.

## Paper check

No new discrepancy is established in BHPW Figure 1, l.478–487,
(2.19)–(2.20), l.597–627, or the evaluation and (2.10) exercise at
l.728–779, particularly l.774; F l.1213–1219 remains the application.
The unresolved global assembly is a formalization obligation. PI-013
records this scope. Its three duplicated rows from the main merges were
combined, retaining the #2100, #2103 and #2104 evidence.

No new sorry, axiom, native_decide, external admission, structure field or
unused mathematical hypothesis. Main.lean, PLAN.md, ExoticS4.lean and
dependencies are unchanged. No GitHub comments were posted.

## Validation

Final full local `nice -n 10 lake build` passed (35,451 jobs), without
warnings. Full local `nice -n 10 lake lint` passed for `ExoticS4.CILint`.
The generated CILint imports were regenerated immediately before each
command and include all twelve new modules (56–188 lines each).

All 99 public declaration kernel audits report only `propext`,
`Classical.choice` and `Quot.sound`, or no axioms, with no `sorryAx`.
`git diff --check` passes; all new Lean lines are at most 100 columns;
active paper-issue IDs are unique. Shared prepared packages and cached
artifacts only, one lake process at a time, with the prescribed disk,
available-memory and load checks. Build output is removed after pushing.
