# Binding-interval cut states and sewing

Worker `p24-c3-binding-intervals-bhpw` continues merged
[#2058](https://github.com/kim-em/exotic-s4/pull/2058) in
[#2063](https://github.com/kim-em/exotic-s4/pull/2063). The marked-subdivision prerequisite from p22 in merged #2060 is included
through main. The remaining boundary-port adapter and associativity are
excluded from this work.

## Constructed and proved

`WholeWebGluing.lean` constructs `closedWebComposite` for distinct prefoams
with the same whole boundary web and compatible ordered blue corners.
It uses the unconditional general partial-boundary construction, retaining
all newly closed bindings and their ordered sides. The blue and red
componentwise interval Euler formulas and the actual sum of blue dots
are proved. There is no vertex-free restriction and no assumed genus
or evaluation identity.

`BindingIntervalStates.lean` defines `WebCutBoundary`: the oriented
interval matching, original circular bindings and actual corner cycles.
The independent state is the product of the red Frobenius state and the
blue tensor coefficient, indexed by **whole cut-boundary circles**. Its
coefficients do not use a closing prefoam or a closed evaluation.

The sewing matrix is defined independently on elementary disk prefoams:
one disk for every cut-boundary circle, decorated by the circle basis
`1,x` on blue disks, with no original facet component or genus retained.
The entry is the actual closed evaluation of their interval sewing.
The finite bilinear extension defines the sewing pairing. Ordered corner
compatibility is a condition on the retained boundary incidence alone.

The disk coefficient calculation proves that every elementary prefoam
has exactly its tensor basis vector as state. Every original cut state
is its explicit finite linear combination of these elementary states.
Their pairing is the explicit finite contraction of the two independent
states with the elementary sewing matrix. For elementary pairs it equals
the actual interval-gluing evaluation.

`BindingIntervalBoundaryState.lean` then contracts every original
internal circular binding by the ordered pairing. This is a linear map
on cut states that uses no closing prefoam. Its output `boundaryState`
retains only external blue circles and corner cycles as indices; neither
its state space nor the elementary matrix in `boundaryStatePairing`
retains the original circular bindings. Their signs are in the state
coefficients. Elementary disk prefoams without internal circular bindings
again have their exact tensor basis states, and the boundary pairing
recovers their actual interval-gluing evaluation.

These are separate state spaces for the different interval matchings and
corner permutations. They are not a presentation of `Foam(W)`, and no
cup-basis or planar realization theorem is assumed for the abstract type
`BicoloredWeb`.

## First unproved comparison

The exact next statement, in namespace `WebPrefoam`, is

```lean
(R : Type*) [CommRing R] {W : BicoloredWeb}
(F G : WebPrefoam W) (h : F.BlueCornersCompatible G) :
  (F.closedWebComposite G h).eval R =
    boundaryStatePairing R F G h (boundaryState R F) (boundaryState R G)
```

The corresponding statement for `cutState` and `WebCutBoundary.pairing`
before contracting the internal circular bindings is also unproved.
Neither is declared with a placeholder or supplied as a hypothesis.
The finite expansion of the **state** does not prove replacement of the
actual **surface** in an arbitrary interval closure. In particular, an
annular facet may have several regular intervals on either boundary;
replacing it by its two-boundary disk expansion changes the sewn facet
quotient. A proof must identify the resulting component quotient and
compare its genus, not apply circle sewing to each regular edge.

One possible proof constructs a collar with one circular input for each
original cut-boundary circle, by removing a disk from every elementary
facet before sewing its regular intervals. After the interval sewing,
sewing those circular inputs to the original surfaces should recover the
actual cut surfaces. The required component equivalence and genus formula
are not formalized here. Componentwise, if `v` original facets and `w`
elementary sewn facets are joined along `e` cut-boundary circles, their
connected graph would contribute `e + 1 - v - w` handles in addition to
both sums of genera. Establishing this for the actual quotient is the
missing step, not a new evaluation assumption.

Consequently general partial-web sewing compatibility, the two actual
signed saddle detachments BHPW (2.10), l.514–520, and the preservation
exercise at l.774 remain unproved. The derived gluing theory
existence theorem in `ExoticS4/Lib/Gluing/Theory.lean` remains unchanged
with its existing `sorry`. This PR does not complete C3.

## Paper check

No discrepancy was established in BHPW l.458–487, 514–520, 597–627,
710–714, 728–774 or F l.1213–1220, 1272–1283. BHPW explicitly leaves
preservation of (2.10) as an exercise at l.774. PI-013 records the new
independent cut states, elementary compatibility and remaining surface
replacement comparison. The missing proof is a formalization gap.

## Validation

After merging main through #2060, the final full local
`nice -n 10 lake build` passed (35,059 jobs), and the final full local
`nice -n 10 lake lint` passed. `python3 scripts/generate-lint-imports.py`
was run immediately before each. Kernel audits of whole-web closure,
both Euler formulas, tensor basis reconstruction, finite state expansion,
the independent matrix contraction, boundary basis reconstruction and
elementary interval evaluation report only `propext`, `Classical.choice`
and `Quot.sound`. The three new Lean files have 146, 255 and 139 lines.
No new `sorry`, axiom or `native_decide` is added. Main.lean and PLAN.md
are unchanged. Active PI IDs are unique after merging main, and
`git diff --check` passed. No GitHub comments were posted.
