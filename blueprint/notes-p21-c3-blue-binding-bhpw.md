# Connected blue sewing and binding evaluation

Worker `p21-c3-blue-binding-bhpw` claims the connected blue contraction
formula following merged [#2056](https://github.com/kim-em/exotic-s4/pull/2056),
then binding-interval evaluation and BHPW (2.10), lines 514–520 and 774.
The output prefoam and composition associativity belong to p20 in
[#2057](https://github.com/kim-em/exotic-s4/pull/2057) and are excluded.

The first comparison is the independently defined finite Frobenius
contraction on each actual connected component, with arbitrary vertex
decorations and exponent `card circles + 1 - card vertices` for the handle
element. General graph contraction requires both separating and
nonseparating contractions, including loops created by identifying facets.
No evaluation identity will be supplied as a hypothesis.


## Proved connected formula

`BlueGraphContraction.lean` defines the independent Frobenius contraction
on finite multigraphs with loops. `contraction_fuse` proves that contracting
one circle between distinct facets identifies those facets and multiplies
their decorations. It retains every other incidence: parallel circles
become loops. `contraction_unique` evaluates all loops on the last facet
by the handle element. Both equalities are proved from the existing
separating and nonseparating blue sewing identities.

`BlueGraphConnected.lean` proves `contraction_connected` by strong induction
on the actual number of facets. A connected graph with more than one facet
has a circle between distinct facets. Removing that circle and identifying
its endpoints preserves connectedness. Both the facet count and circle
count decrease by one, preserving `card circles + 1 - card facets`. The
product of all original decorations is preserved. This proves the formula
for every finite connected multigraph, over the full equivariant ring of
an arbitrary commutative base ring, without a characteristic assumption.

`ConnectedCircleSewing.lean` identifies that contraction with the existing
`FacetGraph.blueComponentContraction` on each actual quotient component.
`blueComponentContraction_eq_trace` is the exact connected formula requested
in the report of #2056, including an isolated facet. The result also gives
`blueContraction_eq_prod_traces` for every disconnected sewing graph and
`FacetSurface.sewBlueCircles_eq_prod_traces` with all original genera,
dots and external dual basis vectors retained in the decorations. No
connected-graph evaluation formula is assumed.

## Remaining binding comparison

P20's output-prefoam construction is now merged in
[#2057](https://github.com/kim-em/exotic-s4/pull/2057). It constructs actual
cut surfaces and the resulting web prefoam. It does not supply an
independent state on a web with vertices or a sewing pairing on those
states. The regular-circle state has one index per whole cut-boundary
circle. A corner-boundary circle may contain several binding intervals
and regular edges; sewing a regular edge does not sew that whole circle.
Consequently replacing those edges with the circle indices in this PR
would change the surface and its handle factors. No such replacement or
unproved interval compatibility is made here.

The binding-interval state, its agreement with closed evaluation after
sewing, and the two actual signed saddle detachments in BHPW (2.10),
lines 514–520, remain unproved. The preservation exercise at line 774
also remains. This is a precise formalization gap, not a newly found
paper discrepancy. In particular the circle formula is not reported as
full C3 evaluation compatibility. `exists_derivedGluingTheory` in
`ExoticS4/Lib/Gluing/Theory.lean` remains `sorry`; signed disk actions and
the ball marking from F 1272–1302 remain further requirements.

## Paper check

No discrepancy was established in BHPW 458–487, 514–520, 597–627,
710–714, 728–774 or F 1213–1220, 1272–1283. BHPW explicitly leaves
preservation of (2.10) as an exercise at line 774. PI-013 is updated
with the connected formula and the remaining scope. Validation and
kernel dependency results are recorded in the PR body.

The alternative of defining coordinates using cup closures also needs an
actual cup-foam construction on the boundary web and its nondegenerate
closure pairing. `BicoloredWeb` retains cyclic incidence and orientations,
but deliberately has no planar embedding. The planar cup-basis theorem
cannot simply be invoked on every abstract web in that type. No planar
realization, cup basis or interval sewing identity is introduced as an
assumption in this PR.

The final full local `nice -n 10 lake build` (35,003 jobs) and
`nice -n 10 lake lint` passed after merging #2057. The import list was
regenerated immediately before each. Kernel dependency checks of the
edge-fusion theorem, connected formula, actual component formula,
disconnected formula and surface-state corollary report only `propext`,
`Classical.choice` and `Quot.sound`. No new `sorry`, axiom or `native_decide`
is added. The new Lean files have 254, 143 and 187 lines. Main.lean and
PLAN.md are unchanged. No GitHub comments were posted.
