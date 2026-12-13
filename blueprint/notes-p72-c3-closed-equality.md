# C3 complementary input-web recovery and closing prefoam

Worker `p72-c3-closed-equality` continues merged
[#2109](https://github.com/kim-em/exotic-s4/pull/2109) in
[#2114](https://github.com/kim-em/exotic-s4/pull/2114).
This completes recovery of the entire original input web and constructs
an actual compatible complementary closing prefoam. It does not yet prove
first-filling independence or the closed evaluation equality.

## Actual regular pieces and their continuation

For each color, `complementaryInputPieceEquiv` identifies all actual
second-sewing regular pieces with all original first-input regular
pieces plus the original whole sewing circles. Its exterior summand is
the first sewing's selected intervals and restored whole circles; its
closing summand is precisely the original first-input residual pieces.
The latter identification uses the actual first output subdivision,
regular filling and coarsening. Coverage and injectivity are proved.

`complementaryInputPiece_adjacency` compares actual remaining regular
adjacency in both directions. This includes crossings of both kinds of
regular port, the interior of every selected maximal interval and all
untouched residual pieces. Each restored whole circle is fixed by the
actual remaining successor. `completedMarks` restores those original
whole circles to one-piece regular circles without adding a selected
interval. `complementaryCompletedPieceEquiv` then compares the full
actual regular continuation with this complete original marking.

The resulting `complementaryOutputEdgeEquiv` and
`complementaryOutputCircleEquiv` recover every original edge and every
original circle of each color. No original component is discarded,
including circles with selected intervals, untouched circles and circles
selected in their entirety. The initial and terminal flags correspond
to the two ends of the same original edge.

## Full oriented web and ordered blue corners

`MarkedExternalFlagPieces` identifies the first and last regular pieces
of every actual external flag. `ComplementaryCommonFlags` handles the
original common trivalent vertices through the reflected exterior.
`ComplementaryInputFlags` handles all retained first-input vertices
through the actual first output, arbitrary closing test and coarsening.
`complementaryFlag_exists` covers every original flag of either color,
and `complementaryFlag_regularEnd` retains its actual endpoint.

`complementaryOutputEnds` proves preservation of both ends and each of
the three cyclic slots. Thus `complementaryInputWebIso` is a genuine
`TauCeti.ClosedWeb.Iso` from the original input to the second output,
with full vertex, edge and circle bijections. Its inverse
`complementaryOutputWebIso` retains colors and uses the previously
constructed original vertex bijection.

`complementaryPrefoam` transports the complete actual sewn prefoam to
the original input web. `complementaryPrefoamIso` preserves every binding,
ordered corner attachment, facet, genus and dot of that prefoam. At
original common vertices, ordered blue-side compatibility follows from
the original sewing compatibility; at retained first-input vertices it
follows from the actual closing test compatibility. This proves
`complementaryInput_blueEdgeAt` and hence
`complementaryPrefoam_blueCornersCompatible`. No extra ordered-side
matching assumption is supplied.

These constructions are needed to state the desired second closure as
an actual closure on the original input web. They are not unrelated
input-web reconstruction, and no unused hypothesis replaces an unproved
comparison (decision 06).

## Precise obstruction and remaining work

For `D`, compatible `h`, arbitrary actual closing test `H` and its
compatibility `hH`, the next target is equality of the evaluations of

```lean
(D.webPrefoam h).closedWebComposite H hH
```

and

```lean
F.closedWebComposite (D.complementaryPrefoam h H hH)
  (D.complementaryPrefoam_blueCornersCompatible h H hH)
```

The cut-surface isomorphism of #2109 compares the contracted and actual
complementary sewing. It does not compare these two closed prefoams.
`ClosedPrefoam.eval_congr` additionally requires a bijection of their
complete closed bindings preserving the two ordered blue sides,
bijections of their connected closed facets, all binding attachments,
closed genera and blue dots. Those data have not been constructed for
arbitrary marked regular ports. The full-incidence embedding theorem
`ComplementaryClosureEvaluation.eval_eq` cannot be applied to a general
marked sewing merely from its cut-surface isomorphism.

A direct continuation is to express both closed binding sets as the
same quotient of the original bindings of `F`, `G` and `H`. The actual
first-sewing all-binding normalization is available in
`MarkedBindingQuotient`; it includes newly closed circles. The two closed
quotients still need comparison, along with their ordered facet-side
attachments. Similarly, compare the two closed facet quotients on the
three original facet families. Componentwise Euler corrections must be
compared, including every original selected interval, maximal
complementary interval and closed regular edge. Equality of the global
numbers alone does not give the required componentwise genera. After
matching the remaining binding boundary circles, use boundary counts and
Euler characteristic to prove closed genus equality and apply
`ClosedPrefoam.eval_congr` with the blue-dot comparison.

First-filling independence is also still open: the current actual
complementary construction is indexed by `D : MarkedWebSewing F G` and
by a closing test on its output. Its boundary identifications do not by
themselves prove invariance when replacing `F`. Radical descent needs a
comparison with a closing test independent of the varied first filling;
no such independence is assumed here.

Accordingly general open saddle insertion for both signs of BHPW
(2.10), l.774, preservation of both evaluation radicals, quotient descent
and assembly of `exists_derivedGluingTheory` remain open. The inherited
`sorry` in that existence theorem is unchanged. Associativity and
coherence are outside this PR. The merged interval and mixed cut-surface
associators in #2113 and #2116 do not supply the missing full closed
binding and attachment comparison. The later merged #2119 constructs
ordered binding chains and their full original boundary expansion;
transporting the next actual sewing through that expansion and comparing
its closed result remain necessary. This PR incorporates #2119 without
claiming its new boundary expansion already proves the closed equality.

## Paper check

No new false paper assertion has been established. BHPW l.774 explicitly
leaves (2.10) as an exercise; the general open insertion and its use for
C3 evaluation and radical descent are still unverified in this
formalization. BHPW l.478–487, 597–627, 728–779 and F l.1213–1219 are the
relevant passages. PI-013 is updated with the proved scope and the
remaining comparison, without claiming a new discrepancy.

## Validation

Full local `nice -n 10 lake build` passed (35,601 jobs), with no warnings.
The generated CILint imports were regenerated immediately beforehand.
Full local `nice -n 10 lake lint` also passed, regenerating CILint
immediately beforehand. All 130 new public named declarations passed a
kernel dependency audit: they use only `propext`, `Classical.choice` and
`Quot.sound`, or no axioms; none depends on `sorryAx`. `git diff --check`
passes and the active paper-issue IDs are unique. All 22 new Lean modules are 43–195 lines. No new sorry,
axiom, native_decide or external admission; Main.lean, PLAN.md,
ExoticS4.lean and dependencies are unchanged. Shared prepared packages
only, one lake process at a time and the prescribed resource checks.
No GitHub comments.
