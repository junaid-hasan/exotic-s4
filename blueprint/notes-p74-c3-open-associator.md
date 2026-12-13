# C3 mixed cut-surface associativity and interval suppression

Worker p74-c3-open-associator continues route (b) from merged
[#2113](https://github.com/kim-em/exotic-s4/pull/2113) in
[#2116](https://github.com/kim-em/exotic-s4/pull/2116), targeting main.
The two common interval families use one simultaneous original marking.
Arbitrary independent circle-cut invariance is not assumed.

## Proved cut-surface associators

`MixedSewingSurface` constructs the actual unconditional sewing along a
prescribed interval family and a prescribed whole-circle family. The
circle indices are removed from the actual remaining boundary; their
incident facets are identified in the same quotient as the intervals.
Original isolated facets remain. The componentwise Euler characteristic
is the sum of the original Euler characteristics minus the number of
intervals on that component. Whole circles contribute zero. All genera
are independently computed nonnegative integers.

`MixedSurfaceAssociator` compares the two actual iterated constructions
with two prescribed circle families and two disjoint interval families.
The original middle boundary indexes both circle families separately;
explicit reindexings expose the family for each sewing. Both families
are removed, all other original boundary circles remain, and actual sewn
cut-boundary cycles use the proved oriented successor conjugacy. The
facet associator retains every original facet and every actual boundary
attachment. This proves boundary-count equality and equality of arbitrary
additive decorations, including blue dots.

`MixedSurfaceEulerAssociativity` proves that each original interval
family is counted once on its actual final component, regardless of the
whole-circle identifications. The exact Euler formulas agree. The proved
boundary counts imply equality of the independently computed genera.
`MixedSewing.surfaceAssociator` is an actual `TauCeti.NilPreFoam.Iso` after
the constructed boundary reindexing. No candidate surface isomorphism,
genus equality, boundary-count equality or Euler formula is assumed.

## Suppression and successive sewing

`BoundarySuppressionExiting` constructs the actual full boundary-circle
bijection whenever each suppressed original occurrence is followed by a
retained occurrence. Every original cycle has a retained representative.

`SimultaneousSewingSeparation` derives that exit property from joint
separation of the selected closed intervals in the original boundaries.
On the middle boundary the successors of both families must avoid both
families. This original separation is explicit and consumed in the exit
proof; it is stronger than disjointness of the selected symbols alone.
No claim is made that disjoint symbols without joint separation have no
entirely suppressed cycle. Both suppression maps commute with the actual
sewing associator, as do their inverses.

`MixedSurfaceSuppressionAssociator` uses those proved bijections to
reindex the actual two mixed-sewn surfaces by all their remaining
boundary circles after the sewing symbols are suppressed.
`MixedSewing.reducedSurfaceAssociator` is an actual cut-surface
isomorphism retaining every attachment and genus. The same component
map preserves arbitrary additive decorations, including blue dots.

`BoundarySuppressionComposition` identifies two actual successive first
returns with simultaneous suppression of the intersection of the two
original retained supports. It constructs the original-segment subtype
bijection and the actual boundary-cycle bijection. It also treats a second
exchange supported on the first retained pieces, using the proved
retained-exchange identity. No intermediate successor comparison is
assumed. This applies without an exit hypothesis; it compares the final
retained cycles, rather than asserting all original cycles meet them.

## Exact remaining construction

These are cut-surface and original marked-boundary theorems. They do not
supply the full open `WebPrefoam.Iso` requested by #2033.

1. Construct both actual residual marked composites from the simultaneous
   original circle and interval selections. For the other first sewing,
   the original circles selected only by the first family must be
   restored to the middle marking and later removed as whole circles.
   `MarkedCircleRestriction` supplies the forward restriction but does
   not construct this simultaneous pair of actual sewings.
2. Compare the actual intermediate output marking with the original
   remaining boundary. `retainedSubdivision` already identifies regular
   pieces. It does not identify every binding-side piece: the actual
   prefoam contracts chains of original binding sides into continued
   ordered sides and separates newly closed bindings. Transport those
   chains through the second sewing, retain their side order, and prove
   the circular/interval classification using external endpoints.
3. Apply the proved successive-suppression and retained-exchange
   theorems to this actual comparison. Then use the simultaneous maximal
   regular interval/circle maps, endpoints and all external cyclic flags.
   Assemble the ordered corner successor, both colors, the normalized
   binding and facet quotients, attachments, genera and dots into the
   actual `WebPrefoam.Iso` between the two bracketings. The cut-surface
   results above discharge its mixed-sewing genus and dot calculations
   once these incidence identifications have been established.
4. Only after that, construct the rounded-Hom adapter, units and coherent
   composition used by #2033, and interchange with planar placement.
   No result about those later operations is asserted here.

Evaluation, saddle relations and radicals remain with p72 and are not
changed. There is no new sorry, axiom, native_decide, differential-topology
admission or unused mathematical hypothesis. The inherited derived gluing
existence admission remains. Main.lean, PLAN.md, dependencies and upstream
Lean/Lake are unchanged. No GitHub comments were posted. The Lean skill
was read at `/home/kim/.claude/skills/lean/SKILL.md`.

Paper check: no new discrepancy is established in BHPW l.478–487,
597–620 or F l.1213–1219, 1272–1283. The remaining comparisons are Lean
formalization obligations. PI-013 records this scope without retracting
its earlier evidence.

## Validation

Final full local `nice -n 10 lake build` passed all 35,543 jobs
without warnings. Full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each full command and includes all seven
new Lean modules. They have 59–203 lines. Kernel dependency audits of
all 78 new named declarations report no `sorryAx`; the only axioms
reported are `propext`, `Classical.choice` and `Quot.sound`. Diff checks
passed; active paper-issue IDs are unique. Main at `4f7b0f32b` was merged
into this branch before final validation. Prepared shared packages, one
lake process and the prescribed disk, memory and load limits were used.
The worktree's build output is removed after the final push.
