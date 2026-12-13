# Sewn facets and ordered bindings for the signed saddle equations

Worker `p39-c3-saddle-equations` continues the precise elementary closure
comparison left by merged [#2075](https://github.com/kim-em/exotic-s4/pull/2075)
in [#2079](https://github.com/kim-em/exotic-s4/pull/2079). The sewn facet,
genus and decoration comparison and the transport of ordered bindings are
proved. The two signed equations of BHPW (2.10), l.514–523, and their
preservation under gluing at l.774 are **not proved**. No associativity is
claimed. `exists_derivedGluingTheory` retains its existing admission.

The branch starts with #2075's construction and has been rebased onto
[#2078](https://github.com/kim-em/exotic-s4/pull/2078) at `0d42e1cca`.
That PR is a prerequisite for merging this one. All sewn surfaces below
use its corrected incoming/outgoing composition: the closing prefoam is
explicitly reflected, and then stacked along the opposite induced web
orientations. This is the whole-boundary pairing, not an assertion that
the reflected pairing is associative. Main.lean and PLAN.md are unchanged.

## Actual facets and genera

`FacetGraphRelabeling.lean` constructs the quotient-component bijection
induced by bijections of the original facets and sewing intervals. It
retains each original quotient class and the fibers of original facets
and sewing intervals. Its additive-sum comparison retains Euler
contributions and decorations. Reflection preserves each original cut
facet's Euler characteristic.

`SignedSaddleFacets.lean` enumerates the actual elementary sewn facet
quotient for both local matchings and both ordered-blue-side choices.
The enumeration is proved by finite paths in the sewing graph, not
assumed component counts. `sewnEulerChar_eq` counts the original disks
and subtracts precisely the regular sewing intervals on each component.
`sewnBoundaryCount_pos` constructs a remaining boundary circle from an
actual binding side. Together these prove `sewnGenus_zero`, including
facets with Euler characteristic zero: they have boundary and cannot be
closed tori.

| Local and closing matchings | Blue cut facets | Red cut facets | New bindings |
| --- | --- | --- | --- |
| Both straight | One annulus and two disks | Two disks | Two |
| Different | Two disks | One disk | One |
| Both saddles | One annulus and two disks | One annulus | Two |

`SignedSaddleClosureSurfaces.lean` retains all three independent blue
basis decorations in the canonical closure. Equal matchings retain the
corresponding one closing disk on each component; unequal matchings
combine the two outer closing disks on one component and retain the
middle closing disk on the other. `closed_decorated_redState` proves that
the red coefficient is `-1` exactly for the saddle–saddle closure, whose
red facet is an annulus. The other red sewn facets are disks and
contribute `1`. These are coefficients of the cut red surface, before
the ordered binding contraction.

## Arbitrary elementary closures and actual evaluations

`SignedSaddleClosingCorners.lean` strengthens #2075's arbitrary-interval
classification to an identification of the complete actual corner
permutations. It preserves every regular edge and the positive,
negative and red sides. `closingCircleEquiv` identifies the actual
cut-boundary cycles, including their regular-edge representatives.

`SignedSaddleElementaryFacets.lean` applies this identification to every
external elementary closure of every compatible prefoam, without a
restriction on its interval type. `elementarySewnFacetEquiv`,
`elementarySewnEulerChar_eq`, `elementarySewnBoundaryCount_pos`,
`elementarySewnGenus_zero` and `elementarySewnDots_eq` transport the
actual quotient, Euler characteristics, remaining boundaries, genera
and decoration sums to the finite incidence model. The arbitrary
original closing prefoam's genera and internal circular bindings remain
in its independently assigned boundary-state coefficients; it is only
the elementary terms whose sewn genera are proved zero.

`SignedSaddleClosureModel.lean` constructs the actual continued-binding
quotient and identifies it with `Fin 2` for equal matchings and `Fin 1`
otherwise. `elementary_closed_blue_attachment` and
`elementary_closed_red_attachment` prove the attachments to every sewn
facet, preserving both ordered blue sides. The resulting closed
prefoam `closureModel s t c d` has exactly these finite bindings,
attachments, genus-zero facets and summed dots. No evaluation relation
is part of its definition.

`elementary_closed_eval_model` applies `ClosedPrefoam.eval_congr` to
these proved bijections and numerical comparisons. `foam_eval_sum_model`
then proves, over every commutative base ring,

```text
eval(foam s c glued to G)
  = sum_b boundaryState(G)(b) *
      eval(closureModel s (closingSaddle G) c (closingDecoration c G h b)).
```

Thus all original closing prefoam data and signs are retained in the
coefficients, and all remaining local calculations occur on explicit
finite closed prefoams. No saddle relation, evaluation compatibility or
new obligation is assumed.

## Exact remaining calculation

For arbitrary `t : Bool`, `d : Fin 3 → Fin 2` and a commutative base ring,
the two unproved identities are exactly

```text
eval(closureModel false t true d) = eval(closureModel true t true d),
eval(closureModel false t false d) = -eval(closureModel true t false d).
```

These are 32 finite basis tests, with polynomial coefficients in the
full equivariant ring. The general equations follow from these tests
by `foam_eval_sum_model`, since the closing matching, decoration
transport and coefficients are independent of the local saddle flag.
The red annulus coefficient alone does not prove either equation: one
must still perform the full ordered binding contraction on the blue
surface states. An attempted direct expansion did not close this
identity and is not included as a theorem, hypothesis or admission.

After the finite contraction, preservation under insertion into an
arbitrary exterior prefoam at BHPW l.774 remains. This needs comparison
with incoming/outgoing stacking, not associativity of the reflected
pairing. No preservation statement is asserted here, and no part of
p38's associativity work is duplicated. The embedded foam/relations
comparison, all complementary closing pairings and descent through
closed-evaluation radicals, rounded-Hom adapter, signed spatial disk
action and all-input ball marking remain separate C3 requirements.

## Paper check

No false paper assertion or new paper gap is established. The facet
counts, annuli, red signs and ordered-side incidence are consistent with
BHPW l.458–487, 514–523 and 710–747. Preservation of (2.10) is explicitly
left as an exercise at l.774. The unresolved finite contraction and
gluing comparison are formalization obligations. PI-013 records the
proved scope; no new paper-issue row is introduced.

## Validation

After rebasing onto #2078 and adapting every actual sewn surface to its
incoming/outgoing convention, regenerated `ExoticS4/CILint.lean`
immediately before the final full local `nice -n 10 lake build`
(35,139 jobs), which passed, and again immediately before the final full
local `nice -n 10 lake lint`, which passed. CILint imports all six new
modules. Kernel audits of the quotient and fiber bijections, both genus
comparisons, corner-circle transport, decoration sums, red coefficient,
actual ordered-binding attachments, elementary evaluation comparison and
arbitrary-closure model expansion report only `propext`,
`Classical.choice` and `Quot.sound`, without `sorryAx`.

All six new Lean files are below 1,000 lines. `git diff --check` passed;
active paper-issue IDs have no duplicates. No new sorry, axiom,
`native_decide`, admission, unused hypothesis or obligation field is
introduced. Main.lean and PLAN.md match main. No GitHub comments were
posted. Only prepared shared packages and cached artifacts were used,
with one lake process at a time and the required resource checks.
