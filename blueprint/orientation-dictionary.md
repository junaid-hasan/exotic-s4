# Orientation dictionary: proved normal and phase constraints

**Status: partial; no oriented event functor is constructed.** This note is the
shared mmA/mmB/mmC/k7 contract for R10. The implementation is
[`SweepAround/OrientationDictionary.lean`](../ExoticS4/Lib/Gl2/Tangle/SweepAround/OrientationDictionary.lean).
It derives local geometric normal comparisons and actual shaded matrix identities.
It does not identify an oriented Carter–Saito clip with those matrices.

## Reference and domain

Fix an oriented projection plane and a marked white region. Each *resolved*
underlying blue curve has its blue-only checkerboard shading. Its reference
orientation is the boundary orientation of white: white lies to its left
(BHPW Remark 3.2, local `k7-bhpw.txt` **805–824**). This is distinct from the
independent oriented blue facets of a completed red/blue web. The original
unresolved strand arrow is insufficient to orient all resolved blue pieces.

`PlanarNormalChart` contains an actual positive tangent `t : ℝ²` and a vector
`w : ℝ²` into the reference white side, with `det(t,w) ≠ 0`. Its normal comparison
is ordinary for `det(t,w)>0`, dual for `det(t,w)<0`. In an actual foam dictionary,
one must construct the comparison from that oriented blue facet to the reference
facet and prove that it acts on its marked dot by this convention. **That
red-foam realization is still missing.** Merely attaching these charts as
extra fields to `FramedDiagram` would not prove it.

[`BoundaryDotComparison.lean`](../ExoticS4/Lib/Gl2/Tangle/Movie/BoundaryDotComparison.lean)
proves a constraint on this construction: every matrix supported on the existing
shaded webs which preserves a marked pigment and intertwines its dot with the
negative target dot is zero. At incoming and outgoing boundary ends, pigment
preservation follows from support. Thus no shaded isomorphism with fixed boundary
pigments reverses a boundary dot over a nonzero pigment ring. This holds with
zero divisors and requires no injectivity of ground coefficients. It uses the unit
eigenvalues in the pigment ring; it does not assert the same statement for
arbitrary matrices after specialization to `T = 0`. A red/blue comparison must
retain the boundary convention and distinguish the oriented dot from the shaded
dot. The theorem neither excludes such comparisons nor constructs them. It also
does not apply to the existing closed-circle membrane comparison, which has no
marked boundary end.

The dot translation is `X ↦ X` for ordinary and `X ↦ h-X` for dual; at the
project's `h=0`, dual means `-X`. This is BHPW (2.12), **532–536**. Existing
`DotDictionary.lean` identifies dual-dot evaluation with pigment complementation.
The new `dualValue_involutive` checks the general `h-X` involution.

Framing remains the actual normal framing with protected endpoint collars, plus
the already recorded blackboard/correction ledger. It is not a normal-comparison
bit or a free choice of event sign. No theorem here changes a framing, realizes
a curl correction, or equates a grading shift with geometric framing transport.

## Recut and symmetry rules

`PlaneChange.normalArea_map` computes `det(At,Aw)=det(A)det(t,w)`. Consequently
`convention_map_pos` proves invariance under every orientation-preserving affine
chart change, and `convention_map_neg` proves toggling under every
orientation-reversing one. Reversing the blue tangent with the shading held fixed
also toggles the convention. These are statements about actual vectors.
Their use along a smooth planar isotopy requires the geometric path, its local
charts and the derivative comparison, as well as the collar/framing witness.
There is no universal smooth-isotopy or chart-cover theorem in this contribution.

For mmB's finite `WebRecut` generators (PR
[312](https://github.com/kim-em/exotic-s4/pull/312)), the marked-dot squares are
`conventionDotMat_relabel`, `conventionDotMat_subdivide`,
`conventionDotMat_subdivide_new`, and `conventionDotMat_unsubdivide`.
The inserted arc has the **same** convention as the subdivided arc. The general
`Supported.conventionDotMat_of_eq` transports any preserved convention through
any supported matrix with the proved marked-pigment correspondence. These
squares compose. Cube-resolution permutations still require mmB's signed edge
squares. None of these statements certifies a planar realization of a permutation.
If the red completion changes during a recut, its dot replacements and scalar
signs must also be evaluated; a blue-only subdivision cylinder does not supply them.

A spatial mirror is covariant in movie time and toggles the normal comparison.
`conventionDotMat_mirror` therefore negates the dot. By contrast,
`conventionDotMat_transpose` proves that PR
[274](https://github.com/kim-em/exotic-s4/pull/274)'s algebraic time duality
preserves its diagonal matrix. A mirror/dual chain comparison must supply this
additional identification and its event squares. Transpose alone cannot do so.

## Morse phases and the k7 test

[`Blanchet/SeamEvaluation.lean`](../ExoticS4/Lib/Gl2/Blanchet/SeamEvaluation.lean)
now implements the local contraction of BHPW (2.23), **702–777**, on TauCeti's
full equivariant rank-two circle algebra. The positive blue state `a`, negative
blue state `b` and red state `c` contract to `c ε(a conjugate(b))`. In circle
coordinates this is `c (a₁ b₀ - a₀ b₁)`. The matrix in `(1,x)` is
`[[0,-1],[1,0]]`, with determinant one over every commutative base ring.
It gives the theta evaluations `0,+1,-1`, including Example 2.12's negative
dotted cup, and proves dot-moving with `x` replaced by `h-x`. Two cup tests
reconstruct an arbitrary blue state. Here `h=e₁` and `t=-e₂`, before any
specialization. This is the local algebra of the binding. The finite cut
surface contraction below uses it, but the embedded foam-relation quotient
and the comparison foams `Iω` remain unconstructed. Thus the general event
phases of F **1272–1283** remain open.

[`Blanchet/ClosedTheta.lean`](../ExoticS4/Lib/Gl2/Blanchet/ClosedTheta.lean)
evaluates the closed theta foam directly from the state sum in BHPW (2.23),
**730–747**. With `p` dots on the positive blue disk and `n` on the negative
one, its value `T(p,n)` is `ε(x^p conjugate(x^n))`. In particular,
`T(p+1,n) + T(p,n+1) = e₁ T(p,n)` by (2.8), **499–501, 762–767**.
Equal dot counts give zero. A single dot gives `+1` on the positive disk
and `-1` on the negative disk (Example 2.12, **749–761**).

[`Blanchet/CircleMembrane.lean`](../ExoticS4/Lib/Gl2/Blanchet/CircleMembrane.lean)
contracts the red disk with the blue coevaluation in TauCeti's trace-dual
basis `(x-e₁,1)`. With the incoming blue state on the negative facet and the
positive test first in the binding contraction, the resulting operator is
exactly conjugation. It is involutive, fixes the cup, negates the cap,
preserves multiplication and negates comultiplication when all circle states
are conjugated. These are the local Morse phases `+1,-1,+1,-1`, including
the equivariant correction in the coproduct. Gluing any positive test gives
the original binding contraction. This computes the local circle membrane
of BHPW Example 4.4, **1172–1192**, in the specified convention. It does not
construct `Iω` for general completed webs or identify arbitrary oriented
Morse or Reidemeister placements, recuts, or geometric framing transport
with the reference comparisons of F **1272–1283**.

[`Blanchet/ClosedPrefoam.lean`](../ExoticS4/Lib/Gl2/Blanchet/ClosedPrefoam.lean)
defines the general finite cut-surface contraction of BHPW (2.23), **730–747**.
An abstract closed prefoam records the genus and boundary attachment of every
oriented facet, blue dots, and the positive/negative blue boundary at each
binding. The cut surfaces map to TauCeti's `NilPreFoam` with the correct Euler
characteristic. The blue handle element is computed from the actual Frobenius
coproduct. Closed blue/red genus formulas, sphere values `0,1,-1`, the
one-binding coefficient expansion, and boundary-index reordering are proved.

[`Blanchet/BindingOrder.lean`](../ExoticS4/Lib/Gl2/Blanchet/BindingOrder.lean)
proves that interchanging the two blue sides at `n` binding circles multiplies
the closed evaluation by `(-1)^n` (BHPW Figure 1, **465–487**, and (2.23),
**730–747**). If a single binding meets the same connected blue facet twice,
the evaluation vanishes. Swapping its two basis indices pairs terms of
opposite sign, and each fixed term has a zero determinant. This argument
also works in characteristic two. Both results concern abstract cut surfaces.
Invariance under the embedded red-facet relations and the identification
of geometric movie moves in F **1272–1283** remain open.

[`Blanchet/FacetSewing.lean`](../ExoticS4/Lib/Gl2/Blanchet/FacetSewing.lean)
proves separating and nonseparating sewing for both facet colors. Regular
blue circle sewing uses `ε(ab)`; regular red circle sewing uses `-ab`.
These pairings differ from the alternating ordered-binding pairing. Blue
nonseparating sewing inserts `2x-e₁`; red nonseparating sewing raises the
genus with the negative red pairing. The genus formulas hold with arbitrary
remaining boundary factors, without specializing the equivariant parameters.
[`Blanchet/OpenPrefoam.lean`](../ExoticS4/Lib/Gl2/Blanchet/OpenPrefoam.lean)
defines the cut-surface state with external regular blue and red circles,
and the corresponding circle contractions. Sewing connected blue facets adds
the genera and dots and retains all remaining boundary circles. Connected
red coefficients satisfy the analogous sewing law. These are calculations
on regular facet circles, not gluing along web vertices: binding intervals
and their corners are still absent, and no embedded-relation quotient is
asserted. The source is BHPW §2.5, **702–740**; its use in the foam category
is F **1213–1219**, before the movie functor in F **1272–1283**.

[`Blanchet/RedDetachment.lean`](../ExoticS4/Lib/Gl2/Blanchet/RedDetachment.lean)
contracts a decorated inner blue disk and the outer blue annulus at their
ordered circular binding, multiplied by the red annulus state `-1`. Its
equality with contraction of the actual blue coproduct is proved. When the
inner disk is positive this gives `conjugate(u) a`; when negative it gives
`-conjugate(u) a`. At `u=1` these are the two signs of the local tube
detachment in BHPW (2.9), **504–523**, including dot transport for (2.8).
The identities remain true under every linear closure test on the remaining
blue boundary, as needed for ETW's universal construction (2-7), **610–623**.
Sewing two ordered binding contractions gives the ordinary blue pairing;
reversing one binding order changes its sign. This does not identify a
geometric recut. BHPW (2.10), **514–520**, has binding intervals and web
vertices, absent from these data. Its embedded invariance and the resulting
comparison foams are still open. F invokes the foam relations at
**1189–1190, 1213–1219** and the movie functor at **1272–1283**; ETW
Theorem 4.5, **1826–1835**, and Remark 4.21, **2399–2403**, supply the cited
functoriality result, not a formalized identification with our boundary model.

The abstract boundary incidence now includes intervals and vertices:
[`WebBoundary`](../ExoticS4/Lib/Gl2/Blanchet/WebBoundary.lean) restricts TauCeti's
oriented trivalent graphs to blue/red labels and pairs every boundary vertex
with an oriented binding endpoint.
[`FacetCorners`](../ExoticS4/Lib/Gl2/Blanchet/FacetCorners.lean) records cyclic
cut-boundary walks and proves that binding sides and regular web edges alternate.
[`WebPrefoam`](../ExoticS4/Lib/Gl2/Blanchet/WebPrefoam.lean) attaches oriented
facet surfaces to these cycles, retains genera and blue dots, and embeds the old
closed-prefoam data with exactly the same closed evaluation.
[`ThetaPrefoam`](../ExoticS4/Lib/Gl2/Blanchet/ThetaPrefoam.lean) supplies a concrete
interval binding with disk facets bounded by the theta web. These are abstract
incidence data; planar realizability, compatibility of the cyclic orders with
an embedding, and gluing of facet components and genera are still needed before
asserting embedded relation (2.10) or a category of embedded foams. The sources
are BHPW **393–403, 458–487, 514–520, 730–747** and F **1213–1219**.

[`BindingContinuation`](../ExoticS4/Lib/Gl2/Blanchet/BindingContinuation.lean)
now proves that each interval pairs distinct endpoints of opposite merge/split
orientation, and that successive finite continuation through two sets of
identified vertices has the same external endpoints as continuation through
their union. The proof compares actual finite paths and TauCeti’s first-return
trace. It does not identify the new closed binding circles, the glued facet
components or their genera; these are still required for full associative
prefoam gluing and compatibility of its closed evaluation.


BHPW §4.2, **1136–1196**, chooses comparison foams `Iω`. For an event `S`, its
shaded sign is specified by the equality

```
S I_source = sign(S) I_target E(S_blue).
```

BHPW computes it by gluing a detecting cup and taking the ratio of two nonzero
closed-foam evaluations (**1150–1161**). General `Iω` and invariance under
red-facet detachments are not constructed in the current model. The finite
closed-prefoam contraction above does not supply those categorical comparisons.
The sign cannot be defined by an arbitrary field while claiming it is derived.
Bicolored isotopy itself only gives agreement *up to sign and dualizing dots*
(BHPW Lemma 3.6, **926–953**). Example 4.4 (**1172–1189**) already shows the
Morse-sign issue for a reversed circle. This is an implementation gap, not a
contradiction in BHPW or MWW.

`phase_sphere` derives the constraint on the existing shaded birth, death and
dot matrices. With cup phase `b`, cap phase `d`, and dual-circle bit `c`, the
dotted sphere is `(-1)^(b xor d xor c) identity`. `dual_sphere_ne` proves that
changing only the circle dot genuinely gives the wrong sphere map, over every
nontrivial allowed coefficient ring. `dual_sphere_two_gauges` proves that either
the cup or the cap may absorb the compensating minus. Thus this local test fixes
a phase **product**, not a unique coherent set of event phases.

For k7, `normal_r1_tests` proves both the actual saddle kernel and +identity
sphere test if the resolved strand normal has negative determinant and the
circle normal positive determinant. The translated decoration is then `Y-X`.
This reduces k7's geometric obligation to these *resolved-facet* comparisons,
their red realization and the undotted Morse phases. It does not prove that
MWW's drawn resolution has those comparisons. The opposite mirror conventions
also require the corresponding phase adjustment. The original ordinary/ordinary
interpretation still fails the saddle test (MWW **505–533**).

## MM13 and remaining event work

mmC should use `R10.down_eq` and `down_exchange` with the actual curl/saddle arc
correspondence at each endpoint. `testPhase_opposite` proves that opposite
phases reconcile the exchanged downward placements; `testPhase_same_ne` proves
that equal phases cannot, using the nonzero pigment test. `testPhase` is only a
diagnostic, **not an evaluator or a geometric sign assignment**. To obtain an
oriented +1, supply the realized placement, its red-comparison reduction and
its normal/framing endpoint comparisons. Do not choose a phase from the desired
answer. The upward undotted map remains +identity and is not the decorated
adjoint.

| Family | Available | Still required for a geometric dictionary |
| --- | --- | --- |
| R1 | Actual standard maps; dot kernel and sphere constraints | Resolved red/blue comparison, placed chart and cup/cap phases |
| R2 | Actual parallel and antiparallel maps and contractions | Oriented red-facet reductions and their sign comparisons |
| R3 | Cubes, cancellations and partial cross-word work | Normalized event maps and all oriented/mirrored comparisons |
| Morse | Actual shaded birth/death/saddle | Oriented normal/framing extension and red-foam phase calculation |
| Recut | Explicit finite cylinders and marked-dot squares | Actual planar path, blue/red comparisons and full framing transport |

No ETW signed functor is assumed. No all-oriented MM13 comparison or explicit
oriented counterexample has been established. R10 therefore remains **REPAIR**,
with signed geometric functoriality TRL **5 unchanged** from the risk register.
A PASS or a FAIL with a geometric clip would assert more than these proofs show.
