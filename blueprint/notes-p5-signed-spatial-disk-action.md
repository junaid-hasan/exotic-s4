# Signed spatial disk action: the next construction

This records the p5-signed-disk-action investigation on main at `22b509b55`,
after [#2032](https://github.com/kim-em/exotic-s4/pull/2032). The choice is
**(b): construct the spatial action extending the existing disk theory**.
The construction stops at the open foam composition prerequisite below,
as requested while [#2031](https://github.com/kim-em/exotic-s4/pull/2031)
constructs glued facet components and attachments. No Lean definition,
theorem, or downstream input is changed by this note.

Line references are to the shared `pdftotext` transcription of F,
`~/spc4-work/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt`,
from the PDF in `~/openai-math/preprints/`.

## Why this choice

F 245–250 asserts coherent exact multilinear placement functors and the
compatible action on ordinary cylinder fillings. The band is an algebroid
enriched in perfect categories, with composition and quasi-units from
product collars (374–376, 1113–1115). Lemma 2.1 recovers the spatial action
from coherent planar data **and the geometric tangle assignment**
(1026–1047). Its proof uses composition bars, all simplicial faces,
substitution, and augmentation (1116–1156). A disk-turn functor alone
does not provide these data.

| Option | What the current implementation supplies | Decision |
| --- | --- | --- |
| (a) Strictify bands | `SignedBandUnits` supplies tensor products and weak unit isomorphisms on finite reduced foam complexes in the evaluator's coefficient model. The foam associator and pentagon are in `CutCoherence` and `CutPentagon`. | This can address presentations of composition, but still requires the signed open geometric marking and its compatibility with stacking. Strictification alone cannot supply the asserted spatial action. |
| (b) Construct spatial action | F first constructs the open foam bicategory and marking (1191–1195, 1272–1306), lifts planar motions and pasting (1313–1394), and then applies Lemma 2.1. | Follow this construction; stop at the missing open foam composition and evaluation comparison. |
| (c) Use weak bands directly | `SignedCutOperations` has only `unit`, `closed_unit`, and `stack`; it takes no `DGBicat` argument and imposes no associativity law. The available construction of the self-gluing category uses `Strict.DGBicat`. | There is no strict-input field to delete from `SignedCutOperations`. Replacing the strict trace implementation requires a weak trace construction with associators and coherent module actions, as well as the same geometric marking. Weak unit isomorphisms alone do not establish that replacement. |

The distinction in the last row matters: the strict requirement belongs to
the **available construction**, not to the definition of the operations.
`IdentityBandCut` uses strict unit equalities to identify the coefficient
`Hom(1_p a, b 1_q)` with the diagonal bimodule. `TraceCategory` uses
`mul_assoc` and the module action laws in composition. In a weak model,
these identifications must instead be made using the unitors and
associators, with their naturality and coherence proved.

## Precise C3 prerequisite

The first missing construction needed here is **composition of oriented
red/blue foams with prescribed web boundary, retaining cut-facet genera,
and compatibility of closed evaluation with this composition**
(F 1188–1195, 1213–1219, 1272–1302; BHPW 458–487, 597–627, 728–740).
The following specifies mathematical statements to construct, rather than
adding an assumed Lean interface.

1. For `F G : WebPrefoam W`, construct their whole-boundary gluing with
   the second prefoam reflected, as a `WebPrefoam WebPrefoam.emptyWeb`.
   Its binding set must identify with `F.GluedBinding G` from
   `ClosedBindings`. For each color its connected facet components must
   be the quotient of the two original component sets by the actual
   regular edge and circle identifications. The attachments of the old
   bindings and the ordered sides of every new binding circle must be
   specified in this quotient. Merely classifying interval cycles does
   not specify those surfaces.
2. For every resulting connected cut facet `K`, prove the Euler
   characteristic formula

   ```text
   2 - 2 g(K) - b(K)
     = sum_{C mapping to K} (2 - 2 g(C) - b(C)) - e(K).
   ```

   Here `b` counts all remaining cut-facet boundary circles, and `e(K)`
   counts pairs of regular web-edge intervals glued into `K`. Gluing
   regular circles contributes zero to this subtraction. The blue dot
   count is the sum on the original components mapping to `K`.
   Construct a nonnegative integral genus satisfying this formula; it
   cannot be replaced by a freely chosen genus or by boundary counts.
   Even gluing two genus-zero facets along several circles can create
   a handle, as the existing `blue_self_sew_genus` distinguishes.
3. Extend from whole-boundary doubles to gluing along a specified common
   incoming/outgoing web, retaining the other boundary. Prove associativity
   and unit laws up to the canonical identifications of bindings and
   facet components, preserving their attachments, genera, dots and
   ordered blue sides. Prove interchange with disjoint planar placement.
   Whole-boundary gluing alone is not a composition operation on open
   morphisms, and does not suffice for the bicategory of F 1191–1195.
4. Prove invariance of `WebPrefoam.closedEval` under these identifications
   and compatibility with closing a composite. In particular, for three
   composable foams and **every** complementary closing foam, evaluation
   of the two parenthesizations must agree, including the reflected
   binding signs. The resulting closed evaluation pairings must allow
   composition and planar placement to descend through their radicals.
   Relate embedded foam representatives and the local relations to this
   evaluation, rather than presuming arbitrary abstract incidence data
   describe embedded foams.

Main already has closed binding circles (#2030), regular-circle sewing
(`FacetSewing`, `OpenPrefoam`), and the reduction of the closed model with
corners to `ClosedPrefoam.eval`. None constructs the operation in item 1
with the genera in item 2. The draft #2031 claims facet components and
attachments; its stated scope explicitly leaves complete facet genera,
associative foam composition, and compatibility with closed evaluation
open. Its announced result therefore does not yet discharge this prerequisite.
No work on those constructions is duplicated here.

## Closed evaluation under the identifications in item 4

[`ClosedEvalCongr.lean`](../ExoticS4/Lib/Gl2/Blanchet/ClosedEvalCongr.lean)
proves `ClosedPrefoam.eval_congr` over every commutative base ring.
Bijections on binding circles and connected facets that preserve the ordered
attachments, genera and dots give equal state sums (BHPW (2.23), 730–747).
The proof transports the two blue basis indices at each binding together.

For whole-boundary gluing, `gluedFacetSwap` preserves the dot count and
Euler characteristic of each facet. With compatible blue corners it also
preserves the boundary count, so the two Euler formulas force equal genera
even for webs with vertices. For vertex-free webs,
`closedCircleComposite_eval_swap` gives equal evaluations in both orders
of gluing. Comparing parenthesizations still requires constructing the
identifications for every complementary closure, including any changes
of binding order. `CircleUniversalConstruction.lean` now proves descent through
the evaluation radical for regular-circle boundaries. This is a quotient
construction; identification with Frobenius tensor contraction or the
embedded local-relation quotient remains open.

## What follows this prerequisite

One must still compare the open foam category with the **same** signed
coefficient model used by `G.marking.evaluator.signed`, preserving the
cup, cap, dot, planar substitution, reflected boundaries and all gradings.
This includes the locally fully faithful geometric marking of
F 1287–1306, not just its closed-link specialization. The existing
`BoundaryDotComparison` forbids a dot-reversing isomorphism that fixes
boundary pigments, so the boundary transport must be specified correctly.
Foam composition by itself does not prove this comparison.

Next come the planar motion equivalence (2.1), its pasting equation and
geometric identification (F 1323–1394), the assignment on tangle spaces,
and spatial recovery (1045–1180). Those are constructions, not extra
unused fields to append to `CoherentDiskAlgebra`.

Finally, the self-gluing comparison must identify the normalized disk
bars with annular Homs at all bar lengths (F 263–266, 427–438). In C9,
`SignedPowerExcision.toPowerHom_stack_words` tests arbitrary words, and
`MarkedExcision.sew_insert` tests the independently specified exteriors.
`SignedDiskReduction` compares ordinary and signed operations on labelled
balls through flat local Homs; its `Fiber.read` is on link homology and
does not supply these chain maps on positive bar lengths. Consequently
neither this specialization nor `AdmitsSignedDiskComparison` removes the
open marking, spatial action, or self-gluing comparison inputs.

No new discrepancy in F is established by this investigation. The
signed open comparison and the transport of conventions remain the
existing qualifications PI-013 and PI-015. Missing constructions in the
formalization are not by themselves counterexamples to the paper.
