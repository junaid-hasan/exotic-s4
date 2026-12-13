# Open cut-state sewing and quotient saddle equations for C3

Worker `p43-c3-open-insertion-descent` continues merged
[#2082](https://github.com/kim-em/exotic-s4/pull/2082), starting at main
`bf7db5601`, in [#2085](https://github.com/kim-em/exotic-s4/pull/2085).
This is partial progress on the requested general open insertion and
radical descent. Associativity remains p38's work and is untouched.

## Actual partial-boundary cut-state formula

`PartialWebSewingStates.lean` proves the independent cut-state formula
for the actual `PartialComposition.webPrefoam F G ι κ h`, for arbitrary
prefoams and full-incidence closed common-web embeddings. Neither input
need be closed after sewing. Binding intervals may join selected and
external vertices. Original and newly formed circular bindings remain
in the output cut state, with their ordered sides; they have not yet
been contracted to a boundary state.

`sewnBoundaryEquiv` identifies every actual output cut-boundary circle
with its interval-sewn boundary circle. The blue and red surface formulas
retain the original genera and dots. `cutCoefficientPairing` is the
bilinear interval-collar contraction on the independently assigned input
cut states. Its coefficients depend on the selected boundary incidence,
not on original facet genera or dots. The theorem

```text
cutState R (webPrefoam F G ι κ h) k =
  cutCoefficientPairing F G ι κ R h k (cutState R F) (cutState R G)
```

is `webPrefoam_cutState`. `webPrefoam_cutState_eq_sum` expands both inputs
in their finite tensor bases, keeping every remaining output index `k`.
The formula evaluates the actual constructed open output, rather than
assuming preservation of evaluation or a candidate output surface.

This does not compare the two local saddle matchings inside arbitrary
open sewings. The cut-boundary index types change with the binding
matching. The closed signed equation from #2082 cannot simply be applied
to one coefficient of this open contraction.

## Universal states for webs with vertices

`WebUniversalConstruction.lean` fixes a reference prefoam `P` solely to
specify the ordered blue sides at every vertex. `CompatiblePrefoam P`
contains every prefoam on that web with those same sides. Its binding
matching, circular bindings, facet components, genera and dots are
unrestricted.

`webClosurePairing` extends the actual reflected `closedWebComposite`
evaluation to finite linear combinations in both arguments.
`webRadical` and `webClosingRadical` are its left and right kernels.
`webStatePairing` descends this pairing through both radicals. No symmetry
or identification of the two kernels is assumed. It separates left
quotient states, and `webState_eq_smul_iff` characterizes scalar relations
by all actual compatible closing prefoams. These are universal states
of abstract prefoams, not a presentation of embedded foams by local
relations and not the graded matching disk category.

`SignedSaddleStates.lean` uses #2082's equations against all compatible
closing prefoams to prove, over every commutative base ring,

```text
[foam false true] = [foam true true],
[foam false false] = -[foam true false].
```

`webState_signed` proves both signs uniformly, and
`signedDifference_mem_webRadical` puts each explicit signed difference
in the actual left evaluation radical. No restriction on characteristic,
parameter specialization or division by two is used.

## What remains, in the requested order

1. General open insertion of the saddle relations is **not proved**.
   For a local saddle inserted into an open exterior and an arbitrary
   closing test on the remaining boundary, construct the entire
   complementary closing prefoam. Compare the closure of the actual
   open composite with closing the local saddle against this complement,
   retaining ordered binding sides, all facets, genera and dots and the
   incoming/outgoing versus reflected boundary conventions. #2082's
   theorem then supplies the signed numerical equation. This comparison
   is not supplied as a hypothesis or structure field here.
2. Preservation of the evaluation radicals by partial composition is
   **not proved**. The same complementary-closure comparison must apply
   to every input combination in the radical, and to both composition
   arguments. The proved descent of the whole-boundary scalar pairing
   and the local quotient saddle equations do not establish this.
3. Consequently no assembly of `exists_derivedGluingTheory` is claimed.
   That theorem retains its existing `sorry`. In addition to the preceding
   comparisons, p38's general prefoam associativity, units/coherence,
   planar interchange, the rounded-Hom adapter, embedded foam relations,
   comparison with the undeformed graded matching disk category, signed
   disk turn, all-input spatial ball operations and ordinary signed ball
   marking remain as specified in the p41 note. In particular, local
   universal-state equations alone do not construct a `Gl2DiskTheory`,
   `CoherentDiskAlgebra`, `LasagnaTheory` or `SignedBallMarking`.

The p38 continuation [#2081](https://github.com/kim-em/exotic-s4/pull/2081)
currently constructs induced closed-common-web sewings, both iterated
outputs, their external-web isomorphism, facet equivalence and dot sums.
Its binding and cut-boundary attachments, Euler characteristics and genera
remain under construction. This PR does not import that open branch,
assume its unfinished comparison or duplicate its associativity work.
The open marked-web comparison is also still needed. The present work
stops at this mathematical comparison, with independent open cut-state
and local radical results proved.

## Paper check

No new false statement or unjustified paper step is established. BHPW
(2.10), l.514–523, agrees with the signed equations in universal states.
The stronger open-insertion comparison for the exercise at l.774 and
F l.1213–1219 is an unfinished formalization obligation. PI-013 records
the precise new scope and remaining comparison; no new issue is added.

## Validation

The three new Lean modules have 173, 130 and 64 lines. No new `sorry`,
axiom, `native_decide`, admission, structure field or unused hypothesis
is added. Main.lean and PLAN.md remain unchanged. Regenerated `ExoticS4/CILint.lean` immediately before the full local
`nice -n 10 lake build` (35,149 jobs), which passed, and again immediately
before full local `nice -n 10 lake lint`, which passed for
`ExoticS4.CILint`. Its generated imports include all three new modules.
Twelve kernel dependency audits of the actual open boundary bijection,
blue/red states, independent bilinear contraction, actual cut-state
formula and finite expansion, quotient pairing and separation, scalar
relation criterion, signed saddle equation and radical membership report
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
`git diff --check` passed and active paper-issue IDs are unique. Only the
prepared shared packages and cached artifacts were used, with one lake
process at a time and the required disk, memory and load checks. No GitHub comments were posted.
