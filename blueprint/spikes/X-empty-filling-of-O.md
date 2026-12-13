# The empty filling of `O` and the test by `S¹_C × [u³, p]`

Spike `fable-empty-filling` (informal run). Sources: X 448–907 (construction), X 3858–4300
(Section 7), X 5723–6010 (Section 9), X 6036–6066 (localizations), X 6700–6870 (Section 11
through Lemma 11.2), X 7954–8183 (Section 13 and the proof of Theorem 1.2). Earlier notes:
[X-product-bar-sections-7-12](X-product-bar-sections-7-12.md), Sections 4 and 7.
Lean: `ExoticS4/Spikes/SeamFiveCorner.lean`,
`ExoticS4/Lib/Homological/DGCat/RegularModule.lean`,
`ExoticS4/Paper/PageEstimate/RegularModule.lean`.

## Verdict

**The test is passed, inside the paper's framework, and it has no force against Theorem
X:11.1.** Three separate statements.

1. *The class is nonzero.* Granting the lower bounds of Section 7 (Propositions X:7.2 and
   X:7.3), Lemma X:9.1, Proposition X:9.2 and the two coend formulas X (11.1), (11.2), the
   class of the empty filling of `O` in `H^{0,0}(K_O(e)_o)` is nonzero, and `H_δ^0(R'_o)` acts
   freely on it. This is the case of Theorem X:11.1 in which the test module is the regular
   module, and in that case the relative estimate of Sections 11.2 to 11.6 is not used: only
   the absolute lower bound `δ ≥ 0` of the cells and the exactness of the ordinary
   localization (Section 2 below). So the regular-module test cannot fail unless the heart of
   Section 7 or the gluing formulas fail.
2. *The loop `[u³, p]` gives no relation.* The reduction of the earlier note (Section 7
   there) is a correct equivalence, but the expectation behind it, that a torus pair over a
   loop which is null-homotopic in `O` should be `4` times the empty filling, has no
   support. By Theorem X:8.5(2) the class of the pair `S¹_C × γ₀` is a polynomial in the three
   slot classes of seam 5 and its seam class (`SeamFiveTrace.seamFiveDefect`), so the test is
   the statement that a unit of the bidegree `(0, 0)` ring of `R'_o` does not kill `k_O`. The
   null-homotopy of `γ₀` leaves every part of `O` in which `S¹_C` is a product direction
   (`seamFive_not_commute_overC`), and a compressing disk, if one exists, turns the pair into
   a pair of dotted spheres that are not known to bound balls, not into a scalar (Section 1
   below).
3. *The puzzle about `X_prod` is not resolved in either direction.* `O`, `Y` and the algebra
   `R'` are the same for every member of the twisted unknot family, including the members
   diffeomorphic to `S⁴`. A statement about `O` and a generic point of the slot traces cannot
   separate standard from exotic members. What is left as the bar-independent content that
   carries weight is listed in Section 4.

`hreg` (the regular module of `R'_o` has no cohomology in negative `δ`) holds in the paper's
framework for the same formal reason, and the proof of Theorem X:1.2 does not use it
(Section 3 below).

Nothing in this note checks that Propositions X:7.2 and X:7.3 hold for the Khovanov surface
categories. The verdict is conditional on them.

## 1. Audit of the reduction

The earlier note states: after the ordinary localization, the pair of tori `S¹_C × γ₀`,
`γ₀ = [u³, p]`, equals `4` times the empty filling of `O` if and only if the empty filling
vanishes. As an implication between two statements this is right
(`emptyFilling_primitive_of_unit`). What needs auditing is whether either side has an
independent reason to hold.

**(a) The class of the pair is determined inside the seam.** In the collar `S¹_C × (F_stat ×
I)` the surface `S¹_C × K`, for a knot `K ⊂ F_stat × I`, is the trace class of the identity of
`K` in the horizontal trace of the link category of `F_stat × I`. The trace class of the
identity of a cone is the difference of the classes of its two ends, and an internal shift
changes it by the sign of the homological shift. A crossing change therefore multiplies the
class of one torus by `−1` (the two resolutions exchange homological positions), and fixes
the class of an oppositely oriented pair. So the class of the pair depends only on the free
homotopy class of `K` in `F_stat × I`, and is computed by the Kauffman relations at `A² = −1`
with loop value `2`. This is the identification with `tr² ρ(γ)` used in the earlier note, and
it agrees with Theorem X:8.5(2), where the classical algebra of a pants seam is finite étale
over the ring of the three cuff classes. Consequence: `τ = tr² ρ(γ₀) − 4` is the polynomial
`seamFiveDefect` in the classes of the slots `0|5`, `5|7`, `2|5` and the seam class
`b₅ = x y z` (it is a polynomial in `x², y², z², x y z`). The loop `γ₀` adds nothing
to the statement "no unit of the bidegree `(0, 0)` ring of `R'_o` kills `k_O`".

**(b) The null-homotopy of `γ₀` is not adapted to the torus.** The relation `[u³, p] = 1`
uses `q⁶` central in `⟨p, q, y⟩`, which uses conjugation by `b`, the monodromy at `B`
(X 767–774). The largest piece of `O` in which `S¹_C` is the suspension direction is `W_C`,
the mapping torus of the full twist with its corner filling, with group
`⟨p, q, y | [q², y], [q³y, p]⟩`. There `[u³, p] ≠ 1`:

> `seamFive_not_commute_overC` (Lean): the relations X (2.5) alone do not imply that
> `(q y)³` commutes with `p`. Witness in `S₄`: `q = (0 1 2 3)`, `y = (1 3)`, `p = (1 2)`.

So no null-homotopy of `γ₀` is invariant along `S¹_C`, and the torus is not `S¹ × K` with
`K` null-homotopic in a three-manifold factor. (When it is, as in `S¹ × N³` with `γ` trivial
in `π₁ N`, part (a) applied to `N` does give `4`.)

**(c) A compressing disk would not give a scalar.** Suppose `{θ₀} × K` bounds an embedded
disk `D ⊂ O` whose interior misses `T = S¹_C × K` and whose normal framing extends the
`S¹_C` direction along `∂D`. Existence is a separate four-dimensional question: the
longitude of `K` with the framing forced by homology must die in `π₁(O ∖ T)`, and the
relative Euler number of `D` must vanish. Granting it, neck cutting gives `T = 2 S^•`, with
`S` the sphere made of two parallel copies of `D` and the annulus `K × (S¹_C ∖ arc)`, carrying
one dot. `S` is the difference of `D` and its translate once around `S¹_C`. A dotted sphere
is the scalar `1` when the sphere bounds a ball, and nothing here makes `S` bound one. (The
group `π₂(O)` appears to vanish: `O` is an aspherical bundle with one round handle attached
along the corner torus, and the centralizer of the filling slope `x₇ + 2x₀` in the bundle
group is the group of that torus. If so `S` is null-homotopic, which still does not give an
isotopy to a standard sphere. Not checked further.) So even the most favourable geometry
gives "pair `= 4 ·` (two dotted spheres)", and (∗∗) of the earlier note becomes the statement
that the product of those two dotted spheres is not `1`.

**(d) The slot tori have no compressing disks at all.** `slot_independent` (Lean): at each of
the eleven slots the two adjacent regular fibres are linearly independent in the lattice of
Table 1, so every slot torus is `H₁`-injective in `O`. The only tori in `O` that visibly
bound solid tori are the corner torus at `q` and the tori around the two exceptional fibres.
Their pairs are `4` times the vacuum, and they are already trivial in the seam algebras:
after the filling the corner torus is `S¹_{x₀} × ∂(disk)` in seam 0 and a torus around the
cone point in seam 7. No relation on `k_O` comes from them.

Conclusion of the audit: the dichotomy of the earlier note stands, but its second branch
("skein classes of tori `S¹ × γ` in `O` are not determined by the free homotopy class of
`γ` in `O`") is what one expects for any four-manifold that is not a product with the
circle, and the first branch has no evidence.

## 2. The computation at the regular module

**The complex.** With `P = C(W_B)`, `Q = C(−W_C)`, `D = C(F × I)` for the four-holed page and
`L` the product of the three winding-zero collar categories at `p, y, z` (X 6796–6812):

```
R'       =  ∫^{a ∈ L^c}  hom_P(e_P, a e_P) ⊗ hom_Q(a e_Q, e_Q)          (X (11.1) at the vacuum pair)
K_O(e)   =  ∫^{z ∈ D^c}  hom_P(e_P, i z) ⊗ hom_Q(j z, e_Q)              (X (11.2))
```

The counit resolution of `1_D` for the placement functor `f : U → D` from the blocks
(X 5741–5761) filters `K_O(e)`. Its length-zero term is the sum over the blocks of `U`; the
regular block (all three legs even, nothing else) is `R'`, mapped by the empty filling
(X 6852–6866). The class in question is the image of `1 ∈ H^{0,0}(R'_o)`.

**The relevant localization.** The ordinary localization inverts the polynomials in the
order-zero squared traces `t₀` of the slots that are nonzero at the pin (X 6043–6045). These
denominators have bidegree `(0, 0)`, are central on cohomology up to locally nilpotent
commutators, and give ordinary fractions on the cohomology of `R'` and of its modules
(X 6052–6064). So `H(M_o) = H(M)_o` for the modules below, and localization is exact.

**The argument for the regular module.** Let `C` be the cofibre of `R' → K_O(e)`. Lemma
X:11.2 builds `C` from the other length-zero blocks and the layers `f dⁿ r [n]`, `n ≥ 1`,
and identifies the cells with nonnegative shifts of
`V(g_B, g_C) = hom_{C(−Y')}(e, g_B ∪ g_C)` for pairs of pure page labels. Each such Hom has
cohomology in `δ ≥ 0` before any localization, by the following chain, which uses only the
heart of Section 7:

- pure labels and stacks of planar generators lie in the heart (Proposition X:7.3), so
  every Hom complex between them is in `δ ≥ 0` (Proposition X:7.2);
- a normalized trace or coend over simple labels has `n` reduced morphism complexes in
  length `n`, each in `δ ≥ 1`, against the shift `−n` (the argument of Lemma X:9.1,
  X 5782–5795, and of X 5906–5919 for the trace of a mapping torus);
- `hom_P(e_P, i g)` and `hom_Q(j g, e_Q)` are such traces, and `V(g_B, g_C)` is their coend
  over `L` by X (11.1).

This chain is assembled here from the paper's tools. The paper states an absolute bound of
this kind only for the cable space (Proposition X:9.3, last paragraph of the proof) and
treats labels that cross the nodes inside the relative induction of Sections 11.5 and 11.6,
where the lifts on `W_B`, `W_C` are also handled (Lemma X:11.3(2)). I have not rechecked the
trace formula with lifts beyond the pattern of Proposition X:9.3.

Hence `H_δ^{<0}(C) = 0`, in particular `H_δ^{-1}(C) = 0`, and the exact triangle
`R' → K_O(e) → C` gives an injection `H_δ^0(R') → H_δ^0(K_O(e))`. Localize: the injection
`H_δ^0(R'_o) → H_δ^0(K_O(e)_o)` persists. This is (∗) of the earlier note, and at the unit it
says that `k_O ≠ 0` in `H^{0,0}(K_O(e)_o)` as soon as `H^{0,0}(R'_o) ≠ 0`.

**`H^{0,0}(R'_o) ≠ 0`.** In `R'` the page labels are peripheral, so every Hom is between
planar generators and Proposition X:7.2(1) puts it in `h ≤ 0` with `q = 0` on `δ = 0`. The
argument of Lemma X:10.5 (X 6313–6340) then applies seam by seam: the bidegree `(0, 0)` ring
of a pants seam is generated by its three cuff classes `t_e` and the class `b_i` with
`b_i² = ∏ t_e`, that of a cable seam by `t_L, t_R, b` with `b² = t_L t_R`, and `R'` is their
tensor product over the slot rings (X 6784–6792). `seam_cover_omit_three` (Lean): no nonempty
set of the seven seams other than seam 3 meets every slot an even number of times. So the
seven `b_i` are independent square roots over the polynomial ring of the eleven slot classes
and the ring is a domain in which the pin, with any choice of the seven signs, is a point.
Its localization there is not zero. (`seam_cover`: with all eight seams the only dependency
is the product of all of them, the numerator of `u` in X (10.1). This is the square root
adjoined in Section 13.1.)

**Why the test has no force.** The relative estimate of Theorem X:11.1 says that `C_o`
stays in `δ ≥ 0` after derived tensor over `R'_o` with an arbitrary nonnegative right module
`N`. For `N = R'_o` the tensor is `C_o` itself, and the statement is the absolute bound
above. Sections 11.2 to 11.6 (the upper bound in `h`, the sweep product `s`, the induction on
node intersections) are needed only for modules that are not flat over `R'_o`. The test by
`τ = tr² ρ(γ₀) − 4` is a test on the regular module. It can fail only if the heart of
Section 7 fails, and in that case much more of the paper fails with it.

**What the regular module does not see.** In the proof of Theorem X:13.1 the estimate is
applied to `N = T ⊗_{F'} R^{b3}` with `T = M ⊗_{F'} D^{⊗ n}`, `M = N_f^χ` the polygon module
and `D` the cofibre of `F' → R^χ` (X 8139–8152). These are not flat. A test of the hard
part of Theorem X:11.1 on `O` alone needs such a module. The simplest is a residue field.
`R'_o` has a model in `h ≤ 0` (X 6879–6880), so it maps to `H^{h=0}`, which is graded by
`q ≥ 0`, and then to its part of bidegree `(0, 0)` and to the residue field `κ` of any closed
point of that ring, for instance the pin itself (jets `t_l`, `l ≥ 1`, acting by zero). Theorem
X:11.1 for `N = κ` says:

> (T-res) `κ ⊗^L_{R'_o} K_O(e)_o` has no cohomology in `δ < 0`, and the empty filling is
> nonzero in its `H_δ^0`. In words: the derived fibre of the module of `O` at an honest
> character of the seven seams with generic matched slot traces is nonzero, although the
> character does not extend over `O`.

This is stronger than (∗) (a module can be torsion-free with zero fibre) and it does use the
page estimate. It is the right bar-independent target for the next informal run.

## 3. The hypothesis `hreg`

`PageEstimate.regularFreeness` needs `hreg : (R'_o regular module).CohGE 0` because it derives
(∗) from the relative bound, which only speaks about nonnegative test modules.

- *Is it true in the paper's setting?* Yes, by the same formal argument as in Section 2:
  `R'` is the coend X (11.1) of Hom complexes between planar generators, all in `δ ≥ 0`, with
  reduced entries in `δ ≥ 1`, and the localization is exact. The paper does not state it for
  `R'_o`. It can also be read off Section 13: `F' → R^{b3}` is strict (X 8013–8016), so
  `R^{b3} = F' ⊗_{F'} R^{b3}` is nonnegative as soon as `F' = B ⊗_{C_b} S_H` is, by the layer
  argument of Theorem X:10.6 (X 6420–6446).
- *Does the proof of Theorem X:11.1 use it?* No. The theorem quantifies over nonnegative
  `N` and the proof never tests the regular module.
- *Does Theorem X:1.2 depend on it?* No. Theorem X:13.1 applies the page estimate to
  `T ⊗_{F'} R^{b3}` for nonnegative `T` over `F'`, and the bound on that module comes from
  strictness. The nonvanishing of `k_O` also does not need it:
  `PageEstimate.emptyFilling_ne_zero_of_test` (Lean) shows that under Theorem X:11.1 the
  empty filling is not a coboundary as soon as some nonnegative right `R'_o`-module has a
  nonzero class of `H_δ^0` at the base object. The polygon module with its vacuum is one
  (Theorem X:10.6). The lemma behind it is
  `barPairWith_mapH_eq_zero_of_primitive`: pairing with a coboundary is zero on cohomology.
- *Where does it matter?* Only for building test modules out of `R'_o` itself, such as the
  residue fields in (T-res), and there the form needed is the `h ≤ 0` model together with
  `q ≥ 0` at `h = 0`.

Ledger: the remark in PI-fable-x111 that the nonnegativity of `R'_o` "is not stated" stays as
an IMPLICIT item, with this repair.

## 4. What this means for `X_prod`

- `O`, `Y`, `R'` and `K_O(e)` do not depend on the bars. They are the same for the knot
  spheres, for `X_prod`, and for the members of the twisted family that are diffeomorphic
  to `S⁴` (for instance `X(w, 0, ±1)`, PI-fable-twist). Theorem X:11.1 depends on the pin only
  as the point at which the slot traces are localized, and its proof uses that point only
  through finitely many nonvanishing conditions. So a correct or incorrect Theorem X:11.1 is
  correct or incorrect for all of them at once, and the standard members are consistent
  with it: for them the collapse happens on the polygon side, where the pin is not generic
  (PI-fable-twist: `y ≡ 2` on polygon 1).
- Therefore no computation on `O` alone at a generic point can show that `X_prod` is
  standard or that it is exotic. The test by `[u³, p]` was the sharpest such computation
  proposed, and it reduces to the formal case.
- If `X_prod` is standard, the false step must be one that uses a hypothesis satisfied by
  the product-bar pin. After this run the candidates are, in order of how much they carry:
  (i) the relative page estimate for non-flat test modules (Sections 11.2 to 11.6, used in
  Theorem X:13.1 through `M ⊗ D^{⊗ n}`); (ii) the heart of Section 7 (Propositions X:7.2,
  X:7.3: irreducibly labelled multicurves on the four-holed sphere are the simples of a
  heart, with stacking exact), on which every lower bound rests; (iii) the reduction to
  vacuum sewing of Sections 5 and 6, which is where rigidity of the pin is used; (iv) the
  polygon side, Theorem X:10.6. Items (i) and (ii) do not mention the bars.

## 5. Formalization targets

1. Done in the informal run: `LeftModule.not_primitive_of_cofiber_bound`,
   `barPairWith_mapH_eq_zero_of_primitive`, `PageEstimate.emptyFilling_ne_zero_of_test`,
   `seamFive_not_commute_overC`, `slot_independent`, `seam_cover`, `seam_cover_omit_three`.
2. Done (run fable-f1h). The absolute form of Lemma X:11.2:
   `CellResolution.cohGE_obj`, `PageEstimate.regularFreeness_of_cells`,
   `cohGE_of_cells`, `emptyFilling_ne_zero_of_cells`
   (`ExoticS4/Paper/PageEstimate/RegularModule.lean`). From the absolute bound `δ ≥ 0` on the
   Homs (11.3) at the base object, `H_δ^0(R'_o)` acts freely on `k_O`, with neither `hreg` nor
   `test_hasRelativeBound`. The field `CellResolution.filtration` now asks for the filtration
   after tensoring with every right module, not only the nonnegative ones: the paper's
   filtration is one of modules (X 6845–6847), and the regular module is where the absolute
   form tests it.
3. Done (run fable-f1h). (T-res) as a Lean statement:
   `ExoticS4/Paper/PageEstimate/ResidueModule.lean` and `ResidueTest.lean`. See Section 6.
4. Done (run fable-f1h). The bidegree `(0, 0)` ring: `ExoticS4/Spikes/SeamRing.lean`. The
   presented ring `SeamRing R inc` on slot classes and seam classes with
   `b_i² = ∏ t_e` embeds in the polynomial ring on square roots of the slot classes when no
   nonempty set of seams meets every slot evenly (`toSlotsQ_injective`), so it is a domain
   (`sevenSeam_isDomain` for `Y'`, from `seam_cover_omit_three`); values of the slots and
   square roots of the seam products are points (`point`). With all eight seams
   `(B − T)(B + T) = 0` for the seam volume `B` and slot volume `T`, and neither factor is
   zero (`eightSeam_sectors`, `eightSeam_not_isDomain`).
5. Open. The group of `W_C` as a presented group and the statement that seam 5 injects into it
   (an amalgam), strengthening `seamFive_not_commute_overC`.

## 6. (T-res) in Lean, and what a Tor computation can decide

**The test module.** An augmentation is a dg functor `ε : R'_o → κ` to an algebra in bidegree
`(0, 0)`; `ε.residueModule` is `κ` at every object (`DGFunctor.residueModule`). It is an
admissible test module (`residueModule_cohGE`) with a nonzero unit class. Augmentations come
from the two bounds of X 6877–6881: over a dg category with no chains in `h > 0` and with
`H^{0,q} = 0` for `q < 0`, a character of the bidegree `(0, 0)` cohomology category
(`HCharacter`; for an algebra, a ring map `H^{0,0} → κ`) gives one
(`HCharacter.toFunctor`). A chain goes to the character of the class of its component of
bidegree `(0, 0)`. Multiplicativity uses both bounds: a product of chains of bidegrees
`(0, q)` and `(0, −q)` is a coboundary because the factor of negative quantum degree is one.
For `R'_o` itself the chain condition holds on the good truncation `τ_{≤0}`
(`nonpositiveModel`), and `nonpositiveModel_Hdeg_eq_bot` supplies the second bound from
`δ ≥ 0`.

**The statements.** `PageEstimate.ResidueTest P ε l` is "`κ ⊗^L_{R'_o} V(l)` has no cohomology
in `δ < 0`" for a pair `l` of page labels.

- `residueTest`: Theorem X:11.1 asserts it for all `ε`, `l`.
- `residue_cone_cohGE`, `residue_cap_cohGE`, `residue_emptyFilling_ne_zero`: Lemma X:11.2 run on
  the single module `κ` (`CellResolution.cohGE_tensor`,
  `LeftModule.pair_injective_of_cofiber_cohGE`). If `ResidueTest` holds at all labels then
  `1 ⊗ k_O ≠ 0` in the fibre of the cap. No other test module enters.
- `exists_not_residueTest`: if `1 ⊗ k_O = 0` in the fibre at one augmentation, `ResidueTest`
  fails at some label, hence Theorem X:11.1 fails, for all bars.
- `modelResidueTest`, `model_emptyFilling_ne_zero`, `character_emptyFilling_ne_zero`: the same
  over `τ_{≤0} R'_o`, with `κ` given by a character; hypotheses `H(Hom)` in `h ≤ 0` and in
  `δ ≥ 0`.

**Tor₁ is the obstruction only under an upper bound on `h`.** The bar filtration of
`κ ⊗^L_R V` has first page `E¹_{p,n} = κ ⊗ H(R)^{⊗ p} ⊗ H(V)` in internal degree `n ≥ 0` and
total degree `δ = n − p`, second page `Tor_p^{H(R)}(κ, H(V))_n`, and `d_r` goes from `(p, n)`
to `(p − r, n − r + 1)`. The term `(1, 0)`, which is `Tor_1` of `H_δ^0 V` over `H_δ^0 R`, is
not the source of a differential, but it is the target of `d_r` from `(1 + r, r − 1)` for
every `r ≥ 2`: triple and higher Massey operations with entries of positive `δ`. So in general
a nonzero `Tor_1^{H⁰_δ R}(κ, H⁰_δ V)` does **not** by itself contradict (T-res). It does when
the bigrading excludes those sources. The differentials preserve `q`. `H(R)` is in `h ≤ 0`,
`δ ≥ 0`, hence in `q ≥ 0`. If `H(V)` is also in `h ≤ 0` (true for a Hom between planar
generators by Proposition X:7.2(1), and for traces of such), every entry has `q ≥ 0`, a source
of total `q = 0` has all entries of bidegree `(0, 0)`, and its internal degree is `0`, not
`r − 1`. Then

> `Tor_1^{A}(κ, H^{0,0} V)` is a subquotient of `H^{−1,0}(κ ⊗^L_R V)`, with `A = H^{0,0}(R)`,

and a nonzero `Tor_1` refutes (T-res). Without the bound one needs
`H^{h,q}(V) = 0` for `h ≥ 1`, `−h ≤ q ≤ 0`. Section 11.2 of the paper gives an upper bound on
`h` for a fixed link, uniform over lifts, but not the bound `0`.

In Lean (`ExoticS4/Paper/PageEstimate/ResidueEdge.lean`): the second page of the bar-length
filtration is `barPageTwo M L n`, and `ResidueTorOne ε L` says that it vanishes at length one
in bidegree `(−1, 0)` for `M` the residue module. `barPageTwoClass_one_eq_zero` is the edge
argument for any `M`, `L` and bidegree, under the hypothesis that the layers of length at
least three have no chains one step below. `residueTorOne_of_nonpositive`: if `R` and `V`
have no chains in `h > 0`, then (T-res) in bidegree `(−1, 0)` implies `ResidueTorOne`. So
over nonpositive models of both, a nonzero first Tor group refutes the test.

## 7. Next hardest step

Decide (T-res) at bidegree `(−1, 0)` by a finite computation, in two parts.

1. For the simplest nonperipheral label `z` (one curve of slope neither `u` nor the node of
   `B`), check that `H V(z, z^∨)` is in `h ≤ 0`, or list its classes with `h ≥ 1` and
   `−h ≤ q ≤ 0`. This is what makes the next item decisive.
2. Compute the module `M = H^{0,0} V(z, z^∨)_o` over the local ring of
   `A = H^{0,0}(R'_o)` at the pin (`SeamRing`, a domain) and `Tor_1^A(κ, M)`. The fibre at the
   pin of the block of `z` is governed by the multiplicities
   `Hom^{δ=0}(w, z ⊗ σ(w))` for `σ` the half twist and the full twist, that is by the lowest
   quantum layers of products in the skein algebra of the four-holed sphere in the basis of
   irreducibly labelled multicurves (Lemma X:11.4 describes one such layer).

Update (run fable-f1h-tres, [X-page-trace-support](X-page-trace-support.md)): part 1 has a
negative answer (classes of `δ = 0` sit in bidegree `(j, −j)` for the cube height `j` of the
state that carries them, with `j = ± 4` at the first label where one exists), the module to
compute is `⊕_j H^{j,−j} V` and it is given by socles of stacks, and at every label crossing
the node of `B` it vanishes after the ordinary localization. So the first Tor group gives no
obstruction there. The question moves to `Tor_2` of `H¹_δ V_o`.

Update (run fable-f1h-ext1, [X-page-first-extensions](X-page-first-extensions.md)): the
vanishing at labels crossing a node was proved only for the classes of bar length zero of
the trace. Chains of positive bar length made of arrows of `δ = 1` also have `δ = 0`, so the
row `δ = 0` is open again. At `μ = γ_(1,1)` and `γ_(2,1)` no such class is found on the
first page with arrows of bidegree `(0, 1)`. The part of bidegree `(−1, 2)` is not computed.

Update (runs fable-f1h-hand through d-residue-test,
[X-page-pants-capping](X-page-pants-capping.md), [X-page-WC-filling](X-page-WC-filling.md)):
for the weight-one passes on `W_B` and on the filled piece `W_C` (meridian `x₇ + 2 q`),
bar-length-one chains with `(-1, 2)` jets are excluded for all `μ` (`TraceSupport.lean`), and
the bar-length-zero `(0, 1)` pants-class modules are supported on codimension-two loci
contained in the seam denominators of Lemma X:4.1 and Theorem X:5.B (making `p₃ ≠ 4`
independently sharp on `W_C`). Nothing contradicts Theorem X:11.1 at admissible pins
(including the product-bar pin).

With part 1, a nonzero `Tor_1` contradicts Theorem X:11.1 for every choice of bars. Vanishing
for the first few labels is evidence for the estimate that does not pass through Sections 11.2
to 11.6.
