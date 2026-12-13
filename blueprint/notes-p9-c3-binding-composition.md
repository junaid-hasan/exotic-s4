# C3: genera for doubles with binding intervals

Worker: p9-c3-binding-genus-composition.

This branch started from [#2035](https://github.com/kim-em/exotic-s4/pull/2035)
while that prerequisite was open. It targets main; #2035 merged during this
work and main was merged into this branch before validation. References use
BHPW l.458–487, 597–627, 728–740, 759–774 and F l.1213–1219, 1272–1283.

## Proved

[`CornerCycles`](../ExoticS4/Lib/Gl2/Blanchet/CornerCycles.lean) constructs the
bijections from binding sides to their preceding and following regular
edges. Two corner steps induce a permutation `regularNext` on the regular
edges. `circleEquivRegular` identifies its cycles with the original
alternating cut-boundary circles. No boundary circle or facet is supplied
as new input, and no vertex-free assumption is made.

[`DoubleGluing`](../ExoticS4/Lib/Gl2/Blanchet/DoubleGluing.lean) applies that
identification to the **double of any** `F : WebPrefoam W`, allowing web
vertices, interval bindings, old circular bindings, arbitrary genera and
dots, loops, multiple edges, and facets disjoint from the common web.
It proves the actual componentwise genus upper bound and parity, then
existence and uniqueness of the nonnegative integral genus. It constructs
`doubleSurface` and `closedDouble` with the existing `GluedFacet` components,
ordered binding attachments, both Euler gluing formulas, and twice the
original total dot count. No genus inequality or proposed composite is
assumed. All intermediate definitions are used by this construction.

The proof uses an auxiliary circle sewing of two copies of the cut surface,
sewing every regular circle and every compressed corner-boundary circle.
Its connected components are exactly the actual double facets. On each
component, the actual binding-side count equals the remaining auxiliary
boundary-circle count plus the number of regular intervals. The binding
sides are in bijection with regular edges, through their actual corners;
this proves the equality componentwise. Thus adding those boundary circles
to the auxiliary surface gives exactly the interval Euler correction.
The auxiliary circle-sewing genus realizes the required Euler formula,
so the genus conditions follow without truncating an unjustified integer.

On vertex-free webs `closedDouble` equals #2035's `closedCircleComposite F F`.
Consequently their Blanchet evaluations agree over every commutative
coefficient ring. This is consistency of these two constructions of the
same double; it is not a theorem about arbitrary complementary closures.

## Next statement and limits

For arbitrary distinct `F G : WebPrefoam W`, with the existing local
`h : F.BlueCornersCompatible G`, prove for every `red` and
`K : F.GluedFacet G red`:

```
F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K ≤ 2
Even (F.gluedEulerChar G red K + F.gluedBoundaryCount G h red K).
```

The present double proof cannot simply replace its second copy by `G`:
the compressed corner-boundary cycles can differ. A proof for distinct
prefoams must identify the cycles of the product of their regular-edge
permutations with the newly closed binding sides, preserving attachments
on each actual glued facet, then establish the componentwise Euler bound.
Several original boundary cycles may attach to one original facet, and
regular circles and untouched components must also be retained. The
permutation genus theorem alone does not identify these components.
The existing upper bound and parity criterion remains open in that
full generality; the current result is the double case of task 1.

General partial-boundary composition with vertices, associativity, units,
planar interchange, compatibility with every complementary Blanchet closing
evaluation, BHPW (2.10), and the exercise at BHPW l.774 remain unproved.
The abstract double does not assert embedded realization. In particular
`exists_derivedGluingTheory` remains sorry, and the signed spatial disk
action and C9 still need their original C3 prerequisites. No new sorry,
axiom, native decision procedure, or unused hypothesis is added.
`ExoticS4/Main.lean` and `PLAN.md` are unchanged.

## Paper check

No new discrepancy was found in BHPW l.458–487, 597–627, 728–740,
759–774 or F l.1213–1219, 1272–1283. The exercise at BHPW l.774 remains
unverified. The remaining constructions above are formalization obligations,
not evidence of a new paper error, so no paper-issues row is added.

## Validation

Full local `nice -n 10 lake build` passed (34,887 jobs).
`python3 scripts/generate-lint-imports.py` was run immediately before
that build and again before `nice -n 10 lake lint`, which passed for the
complete `ExoticS4.CILint` environment. `git diff --check` passed.
The kernel axiom audit of boundary compression, the componentwise count,
the genus conditions and uniqueness, the closed-double constructor,
both Euler formulas, dot additivity and the evaluation comparison reports
only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
The two Lean files have 163 and 277 lines. Only shared prepared packages
and cached dependency artifacts were used. No duplicate paper-issue IDs
were present after merging main.
