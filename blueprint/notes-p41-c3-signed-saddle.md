# Signed saddle equations and preservation in closed gluing

Worker `p41-c3-signed-saddle` continues merged
[#2079](https://github.com/kim-em/exotic-s4/pull/2079) in
[#2082](https://github.com/kim-em/exotic-s4/pull/2082), starting from main
at `33dca67db`. The precise finite contraction in the p39 handoff is now
proved, followed by both signed equations against every compatible
closing prefoam. Associativity belongs to p38 and is not changed here.

## Proved equations

`SignedSaddleEquations.closureModel_eval_signed` computes the full
ordered binding contraction of `closureModel`, including both local
orientations and both closing matchings. For every commutative base
ring, every `t : Bool` and every `d : Fin 3 → Fin 2`, it proves

```text
eval(closureModel false t true d) = eval(closureModel true t true d),
eval(closureModel false t false d) = -eval(closureModel true t false d).
```

These include all 32 finite basis tests in the full equivariant
coefficient ring. The proof expands each blue surface coefficient over
its actual incident binding sides, retains the red surface coefficient,
and sums the ordered binding evaluations. The final polynomial identity
uses the rank-two circle algebra without specializing either parameter,
inverting two, or restricting characteristic. In particular, it does not
infer the saddle sign solely from the red annulus.

`foam_eval_signed`, with `foam_eval_positive` and `foam_eval_negative`,
applies #2079's arbitrary-closure expansion. For every
`G : WebPrefoam SignedSaddle.web` with the required ordered boundary,

```text
eval(foam false true glued to G) = eval(foam true true glued to G),
eval(foam false false glued to G) = -eval(foam true false glued to G).
```

Every closing genus, decoration and original circular-binding
contraction remains in `boundaryState R G`; the decoration transport
and coefficients are independent of the local saddle flag. Compatibility
of the second local diagram is derived from that of the first. There is
no additional saddle, evaluation or topological hypothesis.

`SignedSaddleGluing.closingEvaluation` extends actual
`closedWebComposite` evaluation to finite linear combinations of all
compatible exterior prefoams. `closingEvaluation_signed` proves equality
of these linear maps with the prescribed sign. Thus the local equations
are preserved in arbitrary **closed whole-boundary gluings**, including
linear exteriors, as needed for the closed-evaluation calculation in
BHPW Theorem 2.13, l.774. The exterior may have disconnected facets,
arbitrary genera, dots, binding intervals and internal circular bindings.
The reflected closing convention is exactly #2078's `closedWebComposite`.
No assertion of associativity of that reflected pairing is used.

## Exact limitation of the gluing result

This proves the closed calculation at l.774 for the abstract prefoams
already constructed. It does not construct an embedded local replacement
or its complement, or identify a closure of an iterated partial-boundary
composition with the whole-boundary closure above. In particular, the
operation of first inserting the saddle into an arbitrary **open**
exterior and then closing the remaining boundary has not been compared
in Lean with first assembling that exterior and closing test. Such a
comparison needs the actual induced sewings, reflection conventions and
facet/binding isomorphisms. No associator, compatibility of intermediate
markings or preservation of that operation is assumed as a new field.
Consequently general descent of partial-boundary composition through
closed-evaluation radicals is still unproved. This is the remaining
stronger interpretation of the gluing-preservation task; it must not be
inferred from the proved scalar equations alone.

## What C3 still needs after these equations and associativity

`exists_derivedGluingTheory` in `ExoticS4/Lib/Gluing/Theory.lean:600`
retains its original `sorry`. The following constructions remain even
if p38 supplies the general prefoam associator:

1. Units and coherence, compatibility with planar placement, and the
   direct adapter from `TauCeti.WebWithBoundary` to the rounded Hom of
   BHPW (2.19), l.616–620. Associativity by itself supplies none of the
   rounded boundary identification or graded Hom comparisons.
2. An embedded foam-to-prefoam comparison retaining ordered sides,
   genera, dots, boundary markings and the local embedded relations.
   For (2.10), this includes representing every actual local insertion
   and its entire complementary closing foam by the constructed gluing.
   The corresponding comparisons for every complementary closing
   pairing, including open-boundary sewing, must prove preservation of
   evaluation radicals so that composition descends. The scalar
   whole-boundary theorem in this PR supplies the local signed numerical
   input, not this geometric comparison or quotient descent.
3. Identification of that geometric disk category with the existing
   undeformed algebraic matching category, including the homological
   concentration, finite graded Hom ranks, quantum shifts and matching
   generators required by `Gl2DiskTheory`. Existing algebraic disk models
   do not identify themselves with the signed geometric movie theory.
4. The disk turn as a dg functor with quasi-full faithfulness, and its
   signed open and rounded-Hom comparisons. In `DiskTurnBallReadings`,
   the actual rounded framed links and their shifts must give `bend`,
   `turnedBend`, `bend_grade`, `turn_eq`, the prescribed round unknot and
   framing, and the one-arc degree decomposition. These must refer to
   the same `FunctorialGl2Theory` as `disks_eq`.
5. The actual all-input spatial ball operation: chosen disjoint inner
   balls and their input order, tensor state equivalences, exterior
   spherical cobordisms and their presentation equations, including
   nullary inputs. Its unary cylinder equation and Koszul reindexing
   equation must agree with the same signed evaluator. Finally construct
   the ordinary `LasagnaTheory` and `SignedBallMarking.label`, its grade
   compatibility and `ball_eq` for every labelled ball.

No new hypothesis or structure field is added to `DerivedGluingTheory`.
No work on associativity or full-bar self-gluing is included. Main.lean
and PLAN.md are unchanged.

## Paper check

No false assertion or new gap in the papers was found. The full ordered
contraction agrees with both signs in BHPW (2.10), l.514–523. The closed
calculation left as an exercise at l.774 holds for all the constructed
abstract exterior prefoams. The stronger embedded/open insertion
comparison above is an unfinished formalization obligation. PI-013 is
updated with exactly this scope rather than adding a new paper issue.

## Validation

Regenerated `ExoticS4/CILint.lean` immediately before the full local
`nice -n 10 lake build` (35,143 jobs), which passed, and again immediately
before full local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. The generated imports include both new modules.
Kernel audits of the finite signed equation, arbitrary-closure equation,
both sign corollaries and the linear closed-gluing theorem report only
`propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed, active paper-issue IDs are unique, and Main.lean
and PLAN.md match main. The new Lean files have 122 and 44 lines.
Only prepared shared packages and cached artifacts were used, with one
lake process at a time and the required resource checks. No new sorry,
axiom, native_decide, standard topology admission or unused hypothesis
is added. No GitHub comments were posted.
