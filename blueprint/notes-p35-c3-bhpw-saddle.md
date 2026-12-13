# Local prefoams for the signed saddle replacement

Worker `p35-c3-bhpw-saddle` continues
[#2070](https://github.com/kim-em/exotic-s4/pull/2070) in
[#2075](https://github.com/kim-em/exotic-s4/pull/2075), starting at its
four-local-prefoam construction for BHPW (2.10), l.514–520. This is
partial progress: the signed evaluation equations and their preservation
under gluing at l.774 are **not proved**. Partial-boundary composition and
associativity are assigned to p31 and excluded.

## Constructed prefoams

`SignedSaddleBoundary.lean` constructs `SignedSaddle.web` with vertices
`Bool × Bool`, edges `Fin 3 × Bool` and no vertex-free circles. Slot zero
is red. Each red edge is parallel to one blue edge; the remaining blue
edges join the two rows. Together the four blue edges form a circle.
All edge orientations, interval endpoints and corner junctions are
checked, retaining the positive and negative blue sides.

`intervals false` pairs vertices within their rows; `intervals true`
exchanges the rows at the terminal endpoints. `foam saddle centralPositive`
uses the actual cycles of the specified blue and red corner permutations
as the boundary circles of undotted disk facets. It has no circular
bindings. The flag `centralPositive` specifies whether the middle blue
disk of the **straight** diagram is on the positive side of both bindings.
The four local prefoams to use in the next comparison are:

| BHPW diagram | Definition |
| --- | --- |
| Straight, middle blue disk positive | `foam false true` |
| Saddle, corresponding ordered sides | `foam true true` |
| Straight, middle blue disk negative | `foam false false` |
| Saddle, corresponding ordered sides | `foam true false` |

The opposite orientation version is expressed in the same abstract
incidence coordinates by interchanging the two ordered blue sides. For
the boundary identification after reversing the facet orientations,
exchange the source and target labels at each vertex and the row labels
of the crossing blue edges. No equivalence with embedded isotopy classes
is asserted; the construction is in `WebPrefoam`'s abstract cut-surface
model, as in #2070.

`blueCircleEquiv` and `redCircleEquiv` give explicit bijections from the
actual permutation-cycle quotients. Both local diagrams have three blue
cut disks; the red cut disks change from two to one. `boundaryEquiv`
accounts for the complete cut boundary, and `card_blueComponent` and
`card_redComponent` give the actual facet-component counts. Every facet
has genus zero and one cut-boundary circle by the disk construction.
These counts are derived from cycles, not supplied as fields.

`foam_blueEdgeAt` computes the adjacent regular blue edge at every vertex
and ordered side. It is independent of `saddle`.
`foam_blueCornersCompatible` and `compatible_iff` therefore prove that
**every** closing prefoam is compatible with the straight diagram exactly
when it is compatible with its replacement. No compatibility of
evaluations is assumed.

## Arbitrary closing matchings and states

`SignedSaddleBindings.lean` proves `closedNext_saddle`: for every closing
matching `J`, the two actual interval-return permutations differ by the
transposition of the local intervals. `card_gluedCircle_saddle` proves
that the cardinalities of their alternating-circle quotients sum to
three: one replacement gives one newly closed binding and the other gives
two. This concerns the actual interval quotients from `ClosedBindings`,
not a claimed identification with every output type of partial composition.

`closingIntervalEquiv` is an explicit bijection from `Bool` to the
intervals of an arbitrary `J`. `closingIntervalEquiv_endpoint` proves the
full endpoint equation with one of the two canonical matchings, including
both source and target. It imposes no restriction on the interval type.
Transport of the entire sewn facet surface and evaluation under this
bijection remains to be proved.

`SignedSaddleClosureTests.lean` proves that each constructed local prefoam
is exactly an elementary undotted disk prefoam and that its independently
assigned boundary state is `Finsupp.single (fun _ => 0) 1`.
`foam_eval_sum_elementary` proves, over every commutative base ring,

```text
eval(foam s c glued to G)
  = sum_b boundaryState(G)(b) * eval(foam s c glued to C.elementary b),
C = (WebCutBoundary.ofPrefoam G).external.
```

The compatibility of each elementary closure is inherited from the actual
corner compatibility. The coefficients retain all original genera, dots,
facet attachments and internal circular-binding contractions of `G`.
This uses #2070's proved general boundary-state theorem, not an assumed
saddle equation.

## Precise remaining comparison

For every `G : WebPrefoam SignedSaddle.web` and each compatible pair of
closures, the required equations are still

```text
eval(foam false true glued to G) = eval(foam true true glued to G),
eval(foam false false glued to G) = -eval(foam true false glued to G).
```

These equations are **not** Lean hypotheses, fields or admitted theorems.
The new expansion reduces them to the corresponding elementary closure
evaluations. The interval classification alone does not transport the
cut-facet component quotient, attachments, Euler characteristic, genus
and decoration sums. Those are the unresolved comparisons. One cannot
apply `ClosedPrefoam.eval_congr` with a binding bijection: the proved
binding count shows that the two closures have different numbers of new
bindings. The additional binding contraction and the red surface state
must be evaluated algebraically, retaining both ordered blue sides.
Neither equality of the separate local basis vectors nor equality of
component counts proves equality of their different sewing matrices.

After these whole-boundary equations, their compatibility with inserting
the local replacement into arbitrary exterior foams must still be
established to discharge BHPW l.774 and descend composition through the
closed-evaluation radicals. No part of p31's partial-boundary composition
or associativity is duplicated here.

`exists_derivedGluingTheory` in `Lib/Gluing/Theory.lean` retains its existing
admission. Besides the unfinished saddle comparison and p31's work, the
abstract prefoams still need comparison with embedded foam representatives
and the foam-relation quotient. The signed spatial disk action and the
ordinary ball marking of F l.1272–1302 remain. The latter must supply the
actual signed link evaluator, its bend and disk-turn comparisons,
homological gradings, cylinder maps and all-input ball-substitution
marking, including nullary balls and Koszul reindexing. The present result
does not construct those data or assert that saddle preservation alone
would produce `DerivedGluingTheory`.

## Paper check

The actual diagrams on BHPW PDF page 11 were inspected. No discrepancy
was established at BHPW l.458–487, 514–523, 710–747 or 774, or F
l.1213–1219, 1272–1302. BHPW explicitly leaves preservation of (2.10) as
an exercise at l.774. The unresolved comparisons above are formalization
obligations. The existing PI-013 is updated; no new paper-error claim
is made.

## Validation

After merging main at `3fe503e0a` (including merged #2070 and #2071), the
final full local `nice -n 10 lake build` passed (35,125 jobs), and the
final full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was
regenerated immediately before each command and includes all three new
modules. Kernel audits of the cycle equivalences, facet counts, ordered
blue compatibility, general return permutation and circle count, full
endpoint classification, independent local state and closure expansion
report only `propext`, `Classical.choice` and `Quot.sound`, without
`sorryAx`. The three Lean files have 328, 135 and 73 lines. There is no
new sorry, axiom, `native_decide`, admission, obligation field or unused
hypothesis. The duplicate PI-013 produced by the union merge was
consolidated without losing evidence; paper-issue IDs are unique.
`git diff --check` passed. `Main.lean` and `PLAN.md` match main. No GitHub
comments were posted.
