# C8 vacuum sewing and page refinement

Worker: i-c8-sewing. Sources are the shared line-numbered extracts of X and F.

The geometric restriction of a supported polygon filling is independent of the sewing
comparison. `DetectionPageGeometry.lean` proves transversality on any cut whose face
misses the closed polygon cap, equality of the entire restricted surface data with the
empty surface, emptiness of the pulled-back collapse tube, constancy of the integral
Thom path, and equality of the lifted cut tangle with the vacuum (X 8164–8169;
F 220–228, 692–701). This applies to every multiplicity and every `CapLift`, not only
the particular lift constructed in `DetectionCapLift.lean`. Actual clearance of a given
page face from the cap must still be verified from its placement. The four former
fields `transverse`, `page_tube`, `page_path`, and `cap_vac` of `DetectionPageSewing`
were unconsumed; removing them adds no hypothesis to the detection theorem. Its
`refineMarked` field remains the required comparison with the supported filling.

The remaining page-sewing inputs have three distinct mathematical roles. The
`sweeps`, `words`, `cuffTail`, and `cuff_word` fields identify the signed sweep
coefficients on the marked pages (X 1991–2004). The ordinary tuple category, its
placing functors, its map to the specified localized category, the ordinary coefficient
classes, and the source and target `PageFractionMap` structures specify F:5.3
(F 3151–3179). Their composition equations `target_frac` and `source_frac` must be
retained: an abstract module-fraction structure alone does not identify an action
with composition in a dg category. The two ordinary cap modules, their maps and
base-change quasi-isomorphisms, and the marked refinement square specify the
comparison of the actual four-face sewing with the original filling evaluation
(X 2023–2028, 8164–8170). These constructions remain open. The endomorphism
telescope fractions in PR #1892 concern the algebraic telescope calculation; they
must be compared with these specified geometric Homs and caps before use here.

`VacuumSewing` still requires the chosen `ClosedEvaluation`, the marked sweep and
width-zero sewing, signed tests on the positive-width quotient strings, the rooted
and neutral sewings, the vacuum seam and slot categories with both cap modules,
and the vertical and cleaved comparisons (X 1984–2028, 2223–2245, 3388–3420,
3447–3530, 3735–3774). In particular, the cap equations are equations of maps on
**every** local coefficient, not merely equality on the empty filling. No inference
from preservation of the vacuum to preservation of all torus insertions is used
(PI-054). The existence of these compatible geometric data is not proved by the
present reduction, and `exists_detectionSetup` still admits joint existence.

Paper check: Proposition 9.2 constructs its filtration as a presheaf before
exterior evaluation, so its endomorphism action must be retained (X 5810–5838).
The splitting over the ground field in Lemma 9.1 is only a splitting of an
individual coefficient complex (X 5782–5795); it does not provide a natural
splitting of all geometric Homs. Proposition 9.3 asserts relative bound **zero**
for the cable unit cofiber, with the other diagonal blocks explaining why the
length-zero estimate is zero (X 5993–6010). It supplies no bound-one strictness
claim. The outstanding enhanced realization, filtration and boundary-action
comparisons are recorded in `sec8-9.md` and PI-083–PI-085. The independence
sentence at X 5518–5522 retains the scope qualification of PI-fable-charts:
for a product bar at 03, two of the three page traces coincide. Nonvanishing
of the chart polynomials on the prescribed coordinate diagonal is sufficient.
This check finds no additional counterexample to the numbered sewing statements.

The truncation objection PI-078 is retracted. At X 5583–5584 the classical
ring S is explicitly discrete. Represent a nonnegative test T by a complex
in degrees at least zero. Its good upper truncation τ≤n T has ker(d) in
degree n and zero above n; the maps τ≤n T → τ≤n+1 T are inclusions, and
their degreewise filtered colimit is T. Thus this is a direct system.
Its finite Postnikov layers are H^q(T)[−q], with 0 ≤ q ≤ n. If ordinary
tests have lower bound d after derived tensor with the fixed coefficient,
the q-th layer has lower bound d+q, hence at least d. Finite extensions
preserve that bound. Derived tensor preserves the homotopy colimit, and
exactness of filtered colimits of S-modules preserves the same vanishing.
This establishes the passage to all nonnegative tests. It does not construct
the geometric filtrations or their exterior actions.

Continuation m-c8-marked-sewing (#1954). The ordinary empty tuple is sent by
`loc` to the specified localized empty tuple: this follows by injectivity of
`initialSewing.presentation` and `loc_obj`. The length-zero bar pushforward
then evaluates the two specified endpoint chain maps. Combining this identity
with `refineMarked` proves `DetectionPageSewing.marked_pair` from the ordinary
refinement itself (F 275–280, X 8164–8169). This proof does not use
`VacuumSewing.cap_initial` or `VacuumSewing.torus_width_zero`. It retains both
endpoint maps on arbitrary cap chains, rather than identifying them only on
vacuum classes. Construction of the refinement and its marking remains open.

The unresolved inputs cannot be inferred from the types of the existing dg
categories and modules. `DerivedGluingTheory` contains local disks, the lasagna
theory and their signed ball marking, but no integration functor on the four
cut faces. `MarkedInitialSewing.localized` is supplied as a dg category, with
no construction identifying it with the completed Verdier quotient at the
specified denominators. Accordingly the next required constructions are:

* For the actual four-face decomposition, construct the ordinary tensor
  category, its geometric tuple generators, both complementary cap modules
  and the marked refinement of the original filling evaluation
  (X 1991–1997, 2023–2028; F 267–286, 692–713).
* On each positive-width quotient, realize the same signed collar coefficient
  and its shifted inverse in the common coefficient ring of every surviving
  derived string. Verify the four sets of exterior and page equations and
  their pin reading. `SignedStringAt.regular` and the quotient-bar vanishing
  then prove Theorem 5.A (X 2039–2042, 2205–2219, 2223–2245;
  F 2954–2976, 3001–3041). An arbitrary choice of additive coefficient maps
  is insufficient for these equations and the inverse action.
* Identify the localized Hom complexes and both cap modules with the
  specified geometric telescopes and Kan extensions. Ordinary fractions
  alone do not construct this identification or its endpoint actions
  (F 3151–3179).
* Prove exterior locality through the common and middle comparisons on every
  polygon-cap coefficient, and through the cleaved positive module. Inverses
  of quasi-isomorphisms construct the auxiliary cohomology maps; they do not
  prove their exterior locality (X 3388–3420, 3447–3472, 3751–3774,
  8168–8171; PI-054).

Sections 8–9 do not supply the missing geometric comparisons: the relative
handle bounds require the central and boundary actions on the same marked
models (X 5549–5573, 5587–5716); Proposition 9.2 constructs a presheaf before
evaluation and retains the full endomorphism action (X 5810–5838). The cable
unit-cofiber bound in Proposition 9.3 remains zero (X 5993–6010). These are
requirements on the existing construction, not additional hypotheses asserted
to exist here. No further error in the paper is claimed.

The support constructor now has the same reduction as `VacuumSewing` (#1962).
`C8SewingBaseData` no longer asks for `capToMid`, `capToCommon`,
`capCommonNeutral` or `capCommonForward`. `C8SewingSupportPackage.capCleave`
is stated after the middle-localization witness and uses the two canonical
inverse comparisons on every polygon-cap coefficient. The constructor uses
this equation directly. The round-trip theorem
`toClv_eq_of_replaced_c8_witnesses` still holds by reflexivity. This removes
four inputs without replacing geometric locality by vacuum preservation
(X 3390–3420, 3447–3472, 3751–3774; PI-054).

The former oversized `PositiveWidthMiddleAssembly.lean` remains the import
entry point. Its declarations are split between `WidthMiddleLocalization.lean`
and `C8SupportAssembly.lean`, both under 1,000 lines. Their mathematical names
and the geometric hypotheses of the width and Hom comparisons are unchanged.
