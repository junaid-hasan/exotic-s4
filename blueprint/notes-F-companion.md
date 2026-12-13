# Notes on companion paper [F]: "Gluing, sweep operators and skein width in dimension four"

Source: `/tmp/spc4/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt` (4495 lines, read in full).
Line numbers "l.N" refer to that file. "X:l.N" refers to the main paper
`/tmp/spc4/Exotic-four-spheres-detected-by-Khovanov-homology.txt`.
"Critical path" means: one color, characteristic zero, up to "X_i # S is not diffeomorphic to S^4".
Sizes: S < 200 lines Lean, M 200-1000, L 1000-5000, XL more or needs a new theory.

## 0. Headline findings

1. Everything in [F] rests on the existence of a homotopy-coherent "disk algebra": an algebra over the
   (infinity-)operad of 3-balls with exterior framed tangles, valued in perfect dg categories, whose
   nullary operations are Khovanov tangle complexes. Theorem F:1.1 is proved in Section 1 only
   "conditional on the disk data constructed next" (l.997). Section 2 (l.1001-1575) claims to construct
   that data. No external source is cited for chain-level or coherent functoriality. The only functoriality
   input is the homotopy-category-level movie functor of Ehrig-Tubbenhauer-Wedrich (l.1272-1275:
   "It takes values in the homotopy category of complexes of foams"). Coherence is manufactured in-house
   by a rigidity argument: Hom complexes between planar web generators are concentrated in h = 0, so
   spaces of natural transformations are discrete, and equations are checked in the Lee fiber T = 1.
   The argument is a dense sketch (about 14 pages for l.1001-1575). It is not a proof at a level where
   one could formalize without reconstructing a full theory. This is the top risk.
2. V(X) is claimed to be a diffeomorphism invariant only in the weak form "some equivalence exists
   that intertwines the maps from ordinary fillings" (Theorem 1.1(4), l.281-287: "We do not claim
   independence of the sequence"). That is enough for the main paper.
3. For a closed manifold the derived evaluation is NOT the vacuum line even for S^4: by Lemma 6.7 the
   algebra B = End_{C(S^3)}(e) has a class b in H^{-1,-2}, so V(S^4) = k (x)^L_B k has a nonzero class
   in bidegree (-2,-2) (the bar word [b]; this is what Prop 6.8 uses). The "one-dimensional for S^4"
   statement concerns the PUNCTURE complex P(S^4) = K_{B^4}(e) = k. The main paper correctly compares
   punctures (X:l.281-293).
4. The conclusion "X_i (or X_i # S) is not diffeomorphic to S^4" does not need Theorem F:6.9,
   Theorem F:6.1, Lemma F:1.2, or diffeomorphism invariance of V, if one uses known facts about the
   ordinary module (see Section D.4). It needs only: for ONE fixed decomposition of X_i, a well-defined
   linear map S_0^2(X_i; Q) -> H^*V(X_i) (first paragraph of Theorem 1.1(4)), plus Theorem 1.2 of the
   main paper. Theorem F:6.9 is needed only for the stronger "every handle decomposition has
   1-handles and 3-handles" statement.
5. The proof chain of Theorem 6.1/6.9 is internally consistent as far as I can check (degree counts,
   matrix identities, Hopf-algebra and Tor computations all verify; see D.3). Its weak points are
   geometric sketches (Lemma 6.3, Lemma 6.4) and total dependence on Theorem 1.1 including the
   change-of-decomposition part.

---

## A. Numbered results and main unnumbered constructions

### Section 1 (l.196-999): integration from operations on balls

**Conventions (l.197-219).** Field k of char 0 initially. Framed oriented gl2 lasagna fillings of MWW
[6]. Bidegree (h,q); differential (1,0); delta = h+q. Sheet contributes (0,-chi), dot (0,2), cylinder
between tangles with m endpoints adds m/2 to q. Koszul sign (-1)^{hh'}. Categories are k-linear,
stable, idempotent complete ("perfect"); tensor products and coends derived; bar constructions
realized by direct sums with shift -r in simplicial degree r. On critical path. Size: the ambient
framework (enriched infinity-categories, perfect dg categories, Ind-completion) is XL and absent
from Mathlib.

**Lifts (l.220-236, Section 1.5 l.922-996).** For a codimension-2 submanifold take a Thom cocycle
c : M -> K(Z,2). A lift is a path from 0 to c, prescribed on collared faces. C(M;p) = enhanced
tangle category of 3-manifold M with signed framed endpoint configuration p (plus lift of p in the
lifted theory). A(S) = band bicategory of a surface S: objects configurations, Hom(p,p') =
C(S x I; p,p'). On critical path (the main paper uses "integral lifts", X:l.266) though for homotopy
spheres Lemma 6.6 shows lifted = unlifted on punctures.

**Theorem 1.1 (Signed integration with lifts), l.237-283.** Over a field of char 0, with or without
lifts:
(1) Actual tangles generate C(M;p). A ball with admissible ends (signed count zero) has the perfect
Khovanov disk category. Spaces of placements act coherently by exact multilinear functors. Ordinary
cylinder fillings between actual tangles give classes in H^*hom compatible with composition,
placement, isotopy, reflection (contravariant).
(2) Band object z : p -> p' has right adjoint zbar{-d} and left adjoint zbar{d}, d = (|p|-|p'|)/2.
(3) Excision: for M = M1 cup_S M2, C(M) is the relative tensor product over A(S), with
hom((x,y),(x',y')) = coend over a in A(S)(p,p') of hom(xa,x') (x) hom(y,ay') (formula (1.1));
self-gluing version with integrand hom(ma,an). A transverse ordinary arrow sits at bar length zero.
(4) Product cap M x I evaluates on the doubled boundary at (y, xbar) to hom_{C(M;p)}(x,y){-|p|/2}.
Pasting two evaluations along a common 3-face N: coend over n in C(N;p) of
E1(L cup n) (x) E2(nbar cup L') {|p|/2} (formula (1.2)). For each fixed decomposition the evaluation
is a functor on the boundary category ("cap"), with a linear map from ordinary fillings to its
cohomology, natural for boundary cylinders; a transverse filling maps to the length-zero pairing at
its cut tangle; forgetting lifts intertwines. "Any two decompositions by product caps and pasting
give equivalent boundary functors, by an equivalence intertwining the two maps on ordinary
fillings. This also holds under oriented diffeomorphism" (l.281-283). Existence only (l.284-287).
Deps: all of Sections 1.2-1.5 and 2; Lemma 1.2; Lemma 2.1; Lemma 2.2; externals [21-27], [28,29],
[30,31,32,19,33], [6], [8], [3], [34].
Critical: YES (parts (1), (3), (4) first paragraph are indispensable; (4) second paragraph is needed
for the derived S^4 comparison but avoidable, see D.4).
Size: XL (new theory). Proof sketch: define C(M;p) as a coend of exterior modules against a disk
algebra D (l.354-376); prove excision by resolving exteriors by transverse levels and a
microfibration argument (l.378-438); disk descent for bands (l.440-530); adjunctions and Hom
formula by co-Yoneda (l.532-576); marking by slicing fillings into movies (l.578-605); caps as
kernels, pasting, reassociation (l.606-713); change of decomposition via Cerf theory and Lemma 1.2
(l.862-921); lifts (l.922-996); then Section 2 constructs D.

**Unnumbered: operad of balls with exterior tangles, units (l.313-352).** Colors: oriented 3-balls
with framed signed boundary configurations; operations: disjoint parametrized input balls plus a
framed oriented tangle in the complement. Segal operad; units adjoined via quasi-units (Harpaz [26]).
Critical: yes. XL.

**Unnumbered: definition of C(M;p) (l.354-376).**
C(M;p) = coend over lists b of colors of E_{M,p}(b) (.) tensor_{b in b} D(b), where E_{M,p} is the
right module of exteriors in M. Claim: actual tangles generate. Critical: yes. XL.

**Unnumbered: Excision (l.378-438), Open resolutions (l.405-420), Disk descent on bands
(l.440-530), Bends and the Hom formula (l.532-576), Ordinary geometric classes (l.578-605).**
All critical. Each L-XL. Proofs are sketches using general position, microfibration lemma of
Galatius-Randal-Williams [27, Section 2.2, Prop 2.8], co-Yoneda.

**Section 1.3 Pasting evaluations (l.606-713).** Cap = exact functor from boundary category to
complexes with a vacuum class. Caps as kernels: F(u,wbar) = hom_W(w,P(u)){-s_p} for a colimit
preserving module-linear P : Ind U -> Ind W. Composition, reassociation at a surface where three
caps meet (l.664-690), marking (l.692-713). Critical: yes. L given the framework.

**Lemma 1.2 (Gluing two product caps), l.726-860.** For Q a properly embedded two-sided surface in
M = M_- cup_Q M_+, the paste of E_{M_-} and E_{M_+} along Q x I is equivalent to E_M as a pointed
evaluation on the rounded boundary of M x I, compatibly with maps of data, given "compatibility of
disk turns" (l.714-725). Deps: excision, disk descent, adjunctions, co-Yoneda; disk turns verified
at l.1539-1546. Critical: needed for change of decomposition (Theorem 1.1(4) second paragraph),
hence for the derived comparison with S^4 and for Theorem 6.9; also cited by the main paper at
X:l.1997 for its own cut conventions. Not needed for the ordinary-module route (D.4) unless the
main paper's proof of Theorem 1.2 changes decompositions (the lead should check X:l.1990-1997,
X:l.6818-6830). Size XL. Proof: same coend (1.3) at fixed ends; moving the cut past a boundary disk
via co-Yoneda and the disk turn; compatibility with refinement by descent over carriers and levels.

**Unnumbered: Four-dimensional comparison (l.862-921).** Handle presentations compared along a
generic path of Morse functions: exchanges, births/deaths. Births of index (j,j+1), j <= 2, are
interval thickenings of 3D cancelling pairs and are handled by Lemma 1.2; index (3,4) by
reassociation of three caps at a 2-sphere (l.888-908). Chart changes use Diff^+(S^3) connected
[28,29] (l.870-871). Arbitrary pastes reduced to handle presentations by induction (l.909-915).
Critical: only for decomposition/diffeomorphism invariance. XL.

**Section 1.5 Integral lifts (l.922-996).** Lift spaces: on balls extension exists iff signed count
zero, contractible choices. Orbit decomposition (l.964-993): if every component of M has nonempty
boundary, hom_unlifted(x,y) = direct sum over xi in H^1(M,dM;Z) of hom_lifted(x~, y~+xi). On closed
pieces loops of lifts measured by H^0(M;Z) must be retained (l.995). Critical: yes if the lifted
theory is used (the main paper does). L.

### Section 2 (l.1001-1575): constructing spatial disk operations

**Lemma 2.1 (Recovery of spatial operations), l.1045-1180.** Planar data (band algebroids on
surface disks with tangent-framed embeddings acting, plus a coherent tangle assignment from
spaces of band tangles to cores of Hom categories) extend to tangent-framed spatial (3-ball)
operations; extension and restriction are mutually inverse. Deps: disk descent, open resolution,
Ayala-Francis [15] for computing Kan extensions on a basis (l.1062). Critical: yes. XL. Proof:
grids of rows in the time direction, bar resolution of inputs, diagonal realization; a
Dunn-additivity-type statement for an operad with exterior tangles, proved by sketch.

**Unnumbered: web bicategory B (l.1181-1200).** Objects: words of signed points of label 1 (blue)
and 2 (red). Hom categories: perfect closure of gl2 webs and foams in a disk. k = Q; B_A over
A = k[T], deg_q T = 4, with blue dot X^2 = T; fibers T = 0 (Khovanov) and T = 1 (Lee [3]).
Uses "gl2 foam relations [30, 31] and functoriality for framed web movies [32, 19]" (l.1189-1190).
Critical: yes. L-XL (foam category with Robert-Wagner evaluation is itself a large project).

**Lemma 2.2 (Matching generators and their morphisms), l.1201-1247.** For boundary of total signed
label zero and each noncrossing matching a of the 2m bare blue points there is a web z_a with no
closed blue circles; the z_a split-generate the perfect disk category;
Hom(z_a,z_b) = q^{m-c(a,b)} (A[X]/(X^2-T))^{tensor c(a,b)} as graded A-modules. At T = 0 no negative
quantum degrees and degree zero consists of scalar identities. A web with matching a and j bare
circles is a direct sum of copies of z_a with multiplicity (q+q^{-1})^j. Deps: [33, Prop 3.4,
Thm 2.11] (shading, cup foams), [30,31] (foam/MOY evaluation). Critical: YES (used everywhere,
including X:l.1761, X:l.4528). Size: M-L given a foam or arc-algebra model; the formula is the
standard Khovanov arc algebra H^m with coefficients. Proof: cup foam basis, unit determinant of
cup-cap pairing by degree count at zero parameters, Frobenius duality for split generation.

**Unnumbered: adjoints (l.1248-1255), geometric generators and Lee specialization (l.1257-1270),
grading and the map on ordinary fillings (l.1272-1306).** The marking i : L(D) -> H B_b, "locally
fully faithful", from the bicategory of tangles and ordinary cylinder fillings to the cohomology
bicategory, defined by the ETW movie functor on mirrored diagrams with the MWW framed shift; full
faithfulness by bending to the 4-ball evaluation of [6]; Lee version via [8, Section 2]. Critical:
YES. This is where the ordinary lasagna module enters. M-L given [6],[31].

**Section 2.3 Planar action (l.1307-1454).** Constructs an action of the framed little disks operad
(modelled by parenthesized ribbon braids) on B_b lifting geometric transport: slide equivalences
(2.1) F(-)beta_Q = beta_P G(-); naturality over A detected at T = 1; pasting of slides checked on
web generators; assembly into an operad map (l.1395-1411); lift of configuration spaces and of the
space of tangles via flags of subdivisions into "elementary rows" (l.1413-1447). Critical: yes. XL.

**Section 2.4 Orientation and reflection (l.1455-1546).** Contractibility of the space of marked
automorphisms (unipotence argument), homotopy fixed points for rotations (dendroidal Segal spaces
[34]), reflection and both adjunctions, disk turns for Lemma 1.2. "This completes the proof of
Theorem 1.1" (l.1546). Critical: yes. XL.

**Section 2.5 Integral coefficients (l.1547-1575).** Integral form over Lambda = Z[1/b0], b0 even,
obtained by inverting denominators of finitely many local ETW models. Not on the char 0 critical
path (needed for Prop 6.8 and the prime part of Theorem 6.9, and for residue characteristic work
in the main paper).

### Section 3 (l.1579-2211): separation and collision of weights

**Affine disk calculation (l.1589-1613).** S_I = Lambda[w_i], |w_i| = (2,-2); port algebra
Lambda[X_e]/(X_e^2); potential W = sum_e eps_e w_{i(e)} X_e (3.1); objects are curved complexes with
d^2 = W; beads change color with entries X and w_j - w_i.

**Proposition 3.1 (Disk category at finite weights), l.1614-1724.** These curved disk categories
admit oriented placement, both adjunctions, coherent assignment of uniformly colored wires;
respect permutation/inclusion of colors and translation w_i -> w_i + a; identifying weights and
colors is an equivalence at fixed ends; adapters between identified colors are invertible; for one
color it is the ordinary disk category extended by the weight variable. Deps: Section 2 machinery,
Lemma 2.1, Lemma 2.2; inspiration Batson-Seed [35], Gujral-Levine [36]. Critical: YES even in "one
color", because every sweep (Theorem 4.4, Lemma 6.2) uses an auxiliary second color. XL as a whole;
the crossing matrix computation (l.1641-1661) is S. Proof: deform ordinary differentials order by
order in J = (w_i); obstruction groups vanish because the j-th layer of Hom has cohomology only in
h = 2j.

**Lemma 3.2 (Ordered passage of two colors), l.1734-1780.** With z = w_i - w_j invertible, wires of
the two colors pass through each other by c = diag((az)^{-1}, 1); compatible with homotopies of
paths rel ends; writhe-increasing passage regular, writhe-decreasing regular after multiplying by
z; at z = 0 the regular maps factor as projection onto / inclusion of complementary resolutions.
Deps: Prop 3.1, [31] unframed movie maps. Critical: YES (X:l.2421, X:l.4775; and Lemma 6.2/6.3).
Size: matrix part S; homotopy invariance L.

**Lemma 3.3 (Separated disk comparison), l.1793-1955.** An R[r]-linear "lattice" model of the
affine theory with w_i = a_i/r whose fiber at r = 0 is the tensor product of independent one-color
theories. Critical: NO for one color (serves multi-color and [M]). XL.

**Lemma 3.4 (Thickening the disk comparison), l.1981-2049.** Extension to B_N = R[r,t]/t^{N+1} with
shades. Critical: NO for one color, except that Theorem 4.4 "Separated weights" uses it. XL.

**Proposition 3.5 (Gluing at separated and coincident weights), l.2055-2086.** The affine,
separated and thickened disk systems integrate to evaluations with vacuum; changes of
decomposition can be made simultaneously, compatibly with color maps, lift maps, scalar extension;
split fiber gives tensor products. Deps: Thm 1.1, Prop 3.1, Lemmas 3.3, 3.4. Critical: the affine
part YES (needed to integrate the two-color theory used by sweeps; cited X:l.405); separated part
no. L given the rest.

**Proposition 3.6 (Collision expansion), l.2103-2171.** For a surjection f : I -> J a homomorphism
e_{I,J} : HV_I -> (HV_J)[[t_i]][(t_i - t_{i'})^{-1}], semilinear for z_i -> y_{f(i)} + t_i,
compatible with composition of surjections. Critical: needed in the proof of Theorem 4.4 only for
coincidence of several primary colors (l.2544); for one primary color only the coalescence of the
auxiliary with the primary (l.2524-2535) is used, which is Prop 3.1 + 3.5. The main paper cites
3.6 at X:l.2924, 3636, 4363, 7604, 8413: the lead must decide whether those are on the one-color
path. M-L given 3.5.

**Lemma 3.7 (Horizontal collision), l.2172-2203.** Char 0. Coefficients nabla_i of t_i in e_{I,I}
are commuting covariant derivatives; for a translation-invariant horizontal class a, e_{I,J}(a) is
constant in the increments. Critical: NO for one color by the main paper's own account
(X:l.359-363), but cited at X:l.3193, 8522, 8550. Algebraic core is S-M.

### Section 4 (l.2213-2977): sweeps

**Section 4.1 centered degrees (l.2230-2244).** w(D) = lk(D,D^+);
(h,q)_cent = (h,q) + (w/2, -w/2). Used by the main paper (X:l.1855, 6993).

**Lemma 4.1 (Substitution in mixed diagrams), l.2245-2370.** Mixed blue/red ribbon diagrams with
blue ends present objects of the integrated category; local web calculations (including exact
triangles) can be substituted in disks; centered shift rules: blue crossing terms (-1/2,1/2),
(1/2,-1/2); positive blue curl (1/2,-3/2), negative (-1/2,3/2); red crossings and red twists no
shift. Deps: Lemma 2.2, marked disk action, [33,31]. Critical: YES (X:l.3930, 4511; Lemma 6.3).
L. Proof: red strand as a summand of two blue strands via digon idempotents; uniqueness of
comparisons by restriction to blue words; scalar rigidity via cup basis.

**Lemma 4.2 (Changing orientations on a bare link), l.2371-2392.** If H_1(M;Z) has no 2-torsion, a
closed framed bare link of zero mod 2 class admits any orientations after adding oriented red
curves; all presentations are isomorphic in centered degrees. Deps: Lemma 4.1. Critical: YES
(X:l.1750, 2432, 7179). M.

**Lemma 4.3 (Total residue and finite principal parts), l.2418-2442.** For f = F/D^a in L_D(M),
Res_D(f du) = [u^{a|I|-1}] rem(F, D^a) is independent of a, commutes with specialization, equals
the sum of residues when differences are inverted; n = a|I| moments determine f mod M^_D. Critical:
YES (used by Theorem 4.4 and Section 5.3). S-M. Purely algebraic.

**Theorem 4.4 (Simultaneous sweeps), l.2456-2499; proof l.2500-2787 and 2797-2977.** Over bases
with 2 invertible, on a page S^1 x Q:
- Trace identities: for dQ nonempty each free homotopy class g gives T_g(l;u) in L_D(H^*End(l)) of
  bidegree zero; coefficients of all sweeps commute; T_1 = 2 and
  T_g T_h T_j - T_g T_{hj} - T_h T_{jg} - T_j T_{gh} + T_{ghj} + T_{gjh} = 0; at the vacuum the series
  is regular with value at u = z_i the insertion of S^1 x (knot representing g) in color i.
- Lifts and residues: P_g = T_g T_{g^{-1}} preserves lifts, defined also for closed Q; total residues
  R_{g,j}(l) of bidegree (2,-2)(1 + sum j_i); left and right actions on Hom cohomology of any
  polynomial in residues differ by a locally nilpotent operator.
- Transport and width: for simple g, P_g is supported in a collar of the torus; insertions at either
  end of a geometric tangle agree in cohomology; reflection carries it to its mate; at width zero
  P_g is regular with value the paired torus insertion. For plain wires at separated weights with
  balanced configuration: pole order of P_g at center i at most m_i, and for m_i > 0 the coefficient
  of (u - z_i)^{-m_i}, of bidegree (2m_i, -2m_i), is an isomorphism up to shift in the Verdier quotient
  by tangles factoring through smaller color-i width.
- Separated weights: extends over the lattice.
Deps: Thm 1.1, Prop 3.1, Lemma 3.2, (3.3, 3.4 for the lattice part), Prop 3.5, 3.6, Lemmas 4.1, 4.2,
4.3. Critical: YES (X:l.1690, 1847, 2003, 2050, 2235, 3282, 6934, 6939). XL. Proof: cyclic insertion
of an auxiliary link of weight u, clearing poles by D^a; recovery of coefficients in the original
category via equivalences over R[u]/D^b; cyclic balance; trace identities from Hochschild class
additivity and Temperley-Lieb relations; independence of torus coordinates via Morse graph movies;
end comparison by moving the auxiliary across the collar and the bar length filtration; leading
coefficient by rewriting the sweep as a stacking trace, with consecutive smoothings isomorphic
modulo lower width and one smoothing invertible.

### Section 5 (l.2979-3560): support, localization, eigenvalue ratios

**Lemma 5.1 (Compatible primes along a bar), l.3001-3048.** Over a field: if p in Spec S is in the
support of the cohomology of a two-sided derived tensor product, some bar string a_0..a_n carries
a prime q of S (x) S_{a_0} (x) ... (x) S_{a_n} with q cap S contained in p whose restrictions lie in
the supports of the factors. Critical: YES (X:l.2062, 2239, 3473). M-L; mostly homological algebra
(two bar constructions, Kunneth, length filtration).

**Lemma 5.2 (Transport and compression of sweeps), l.3052-3079.** Differences of paired sweep
coefficients (1) at two boundary tori joined by T^2 x I in the cap, (2) for words freely homotopic
after compression along a belt, act locally nilpotently on cap cohomology. Deps: Thm 4.4, Thm 1.1.
Critical: YES (X:l.2077, 2083). M given 4.4.

**Section 5.2 (l.3088-3112), unnumbered claim.** Values of paired sweep coefficients at a support
prime are tr^2/det of a projective representation of pi_1(Q), via the universal determinant-one
trace algebra and the pseudocharacter theorem [37,38]. Critical: probably YES (character-variety
arguments in the main paper); external dependency on Rouquier/Chenevier. L.

**Section 5.3 total-residue localization (l.3113-3154) and Lemma 5.3 (Fractions on page morphisms
and cap modules), l.3155-3179.** Localized category = idempotent completion of Verdier quotient by
cones of denominators f_a; its Hom cohomology is ordinary fractions with target (or source)
actions; Kan extension of cap modules takes fractions. Deps: Thm 4.4 end comparison. Critical: YES
(X:l.2015, 2024, 2469, 5545, 5938, 6060, 6420). M-L.

**Lemma 5.4 (Adjoining roots to the band category), l.3235-3398.** For a stable linear monoidal G
with units D_j in H^*End(1) whose left/right actions differ nilpotently on every object, there is
an exact strong monoidal i : G -> G^o with roots d_j^2 = i(D_j);
H^*Hom(i x, i y) = direct sum over J of d_J H^*Hom(x,y); universal property; discrete choices.
Critical: YES per main paper (X:l.2317) "in characteristic zero". L-XL in full; algebraic core M.

**Remark 5.5 (Root tests on graded morphisms), l.3399-3417.** Graded-category version: extend Homs
by S = A[d_j]/(d_j^2 - D_j); invariants recover old Homs; invariant sums of projectors and
factorizations of identities descend. Critical: YES (X:l.2390, 2560). S-M, purely algebraic.

**Unnumbered: changing colors at a rooted band (l.3419-3459); cutting a seam and Lemma 5.6 (Sign
invariants after cutting a seam), l.3469-3513; one choice of roots for a polygon (l.3514-3560).**
Lemma 5.6: Hom_C(a,b) = Hom_{C^o}(a^o,b^o)^{(Z/2)^n}; persists under localization and sewing.
Critical: likely yes (Section F:5.4 cited at X:l.2323, 3058). M-L.

### Section 6 (l.3562-4267): determinant formula and handles

**Theorem 6.1 (Determinant formula), l.3571-3579.** W = framed surgery on r loops in #^r(S^1 x S^3),
A the integral winding matrix, det A != 0. Then, unlifted over C, H^h K_{W^o}(e) = C^{|det A|} for
h = 0 and 0 otherwise, all in quantum degree 0, one line per class in H_2(W;Z), represented by
products of dotted meridian spheres. Deps: Thm 1.1 (incl. (1.2), excision, change of decomposition),
Lemmas 6.2-6.5, Lemma 3.2, Lemma 4.1, Lemma 2.2. Critical: NO for "not diffeomorphic to S^4";
YES for the one-handle statement. L-XL. Proof chain in D.3.

**Section 6.1 (l.3602-3679).** Cut W^o = V cup_{Y^o} Z, V = exterior of a graph neighborhood in S^4,
Z = union of generator pieces M_j x I (M_j = S^3 minus one ball per passage) and meridian caps
S_i^2 x D^2 with D^2 a polygon whose sides alternate "matches" (sewn to tubes) and "slots" (exposed
in Y). K_{W^o}(e) = K_V (x)^L_{C(Y^o)} K_Z (6.1). Action map (6.2):
hom(e,L) (x)^L_R K_Z(e) -> K_Z(L), R = End_{C(Y^o)}(e). Signed counts force Ac = 0 hence c = 0.

**Lemma 6.2 (Sphere insertions and tubing), l.3686-3729.** For a sphere S transverse to l with zero
signed intersection and m = |S cap l|: undotted U_S and dotted D_S lie in H^*End(l)((w)), bidegrees
(0,-2), (0,0), pole orders <= m/2, invariant under isotopy of S across l;
D_{S#T} = D_S D_T, U_{S#T} = U_S D_T + D_S U_T; D_{-S} = D_S^{-1}, U_{-S}D_{-S}^{-1} = -U_S D_S^{-1}.
Deps: Lemma 3.2, Prop 3.1/3.5 and the "recovering coefficients" argument of Thm 4.4 (implicit), Morse
graph movie argument of Section 4. M-L.

**Lemma 6.3 (Leading pole at a sphere), l.3730-3776.** For a balanced configuration d of m > 0
points on S^2, v = [w^{-m/2}]U on 1_d, of bidegree (m,-m-2), is invertible up to shift modulo the
thick subcategory of factorizations through fewer than m points. Deps: Lemma 3.2, Lemma 4.1,
Figure 3 argument of Section 4.3. L.

**Lemma 6.4 (Reduction to the empty link), l.3778-3852.** For det A != 0 the action map (6.2) is an
equivalence at every L. Deps: 6.2, 6.3, Thm 1.1, Lemma 2.2 (ball computation). L.

**Unnumbered: the exterior module (l.3854-3884).** V = M x I with M = S^3 minus g+1 balls;
K_V(e) = R as a right R-module; hence K_{W^o}(e) = K_Z(e). M-L.

**Lemma 6.5 (Meridian sphere algebra), l.3895-4008.** E = H^*End_{C(S^2 x I)}(e) is a graded
commutative cocommutative Hopf algebra, E = k[t,t^{-1}] (x) H with t the once-dotted sphere of
bidegree (0,0) and H the charge-zero part; H^{h,q} = 0 for h > 0 or (h = 0, q > 0), H^{0,0} = k; for
each d > 0 the d-th power map is an automorphism of H. Deps: Thm 1.1, orbit decomposition (1.5),
Lemma 4.1 (mixed ends), Lemma 2.2, Lemma 6.2. Char 0 essential (binomial series). L; the Hopf
algebra part is M and purely algebraic.

**Section 6.4 completion (l.4009-4076).** Polygon module O(G^r) via u^*, generator module O(ker f);
Tor page = Tor^{E^{(x)r}}((E^{(x)r})_{[A]^*}, k); Smith normal form; convergence; identification of
H_2(W) = coker(A^T).

**Lemma 6.6 (Forgetting the lift on a puncture), l.4091-4131.** For the coordinate puncture P of an
integral homology 4-sphere, forgetting lifts is an equivalence from the lifted to the unlifted
evaluation at e, compatibly with boundary actions; holds over Lambda. Deps: Section 1.5. Critical:
needed to pass between lifted P (main paper) and unlifted K (Theorem 6.1). M.

**Lemma 6.7 (Boundary class of the empty link), l.4137-4204.** The empty link with constant lift
generates C(S^3). B = End_{C(S^3)}(e) (lifted) has H^{h,*}(B) = 0 for h > 0, H^{0,*}(B) = k in q = 0,
and a class b spanning H^{-1,-2}(B), defined over Lambda. Deps: Lemma 6.5 and its proof, Lemma 2.2.
Critical: NO (serves Prop 6.8). M-L.

**Proposition 6.8 (Filling-ball operation), l.4205-4229.** There is beta in Ext^{2,2}_B(k,k) acting
on the filling-ball module; if z in H^{h,q}K_P(e) has zb = 0 then its image in the filled evaluation
is beta x with x of bidegree (h-2,q-2); so a (0,0) class with zb = 0 dies in any beta-compatible
closed evaluation with no cohomology in delta = -4. Deps: Lemma 6.7, Thm 1.1. Critical: cited at
X:l.3032 (Prop 5.4 of the main paper, compatibility of a projection with beta). Whether that
citation is on the char 0 one-color path the lead must decide; the statement "puncture vs filled"
suggests it is used to pass between P and V. M (A-infinity minimal models needed).

**Theorem 6.9 (Homotopy spheres without one-handles), l.4234-4267.** If a smooth homotopy 4-sphere
has a handle decomposition without 1-handles and P_* is its puncture, then over C, with or without
lifts, H^*K_{P_*}(e) is the vacuum line in bidegree (0,0). Moreover vac b = 0 over any field over
Lambda with characteristic outside a finite set. Deps: Thm 6.1, Lemma 6.6, Thm 1.1(4) (both
paragraphs), Lemma 6.7. Critical: NO for "not diffeomorphic to S^4"; YES for "every handle
decomposition of X_i # S has a 1-handle and a 3-handle" (X:l.297-300). S-M given 6.1.

### Section 7 (l.4269-4422): off the critical path

**Theorem 7.1 (Dimension and area bounds), l.4284-4369** and **Corollary 7.2 (Packing), l.4370-4419.**
log(1 + D_W(n)) <= C n^2 log(2+n); area bounds width. Not used by the main paper's critical path.
M-L (combinatorial counting plus a coarea argument).

---

## B. External results used as black boxes

### B(i) Functoriality of Khovanov homology / gl2 foams

- l.1189-1190: "We use the gl2 foam relations [30, 31] and functoriality for framed web movies
  [32, 19]." [30] Robert-Wagner closed foam evaluation; [31] Ehrig-Tubbenhauer-Wedrich (ETW),
  Proc. LMS 2018; [32] Queffelec, arXiv:2209.08794 (preprint); [19]
  Ren-Sullivan-Wedrich-Willis-Zhang, arXiv:2510.05273 (2025 preprint). The exact statements taken
  from [32] and [19] are not specified. FLAG: reliance on preprints, unspecified form.
- l.1272-1275: "Apply the signed equivariant tangle movie functor [31, Theorem 4.5 and Remark 4.21]
  to the mirrored diagrams and movies as in [6, Equation (2.3)]. It takes values in the homotopy
  category of complexes of foams and commutes with planar substitution and specialization."
  So: ETW, for tangle diagrams in a disk (links/tangles in R^3, not S^3), homology/homotopy-category
  level, sign-coherent (no +-1 ambiguity), equivariant version specialized to X^2 = T over A = Q[T].
  Ring: k = Q (l.1195). My knowledge: ETW prove functoriality of (colored) gl_N link and tangle
  invariants under cobordisms up to homotopy with no sign ambiguity; I am not certain of the exact
  numbering (Theorem 4.5, Remark 4.21), nor of the coefficient ring in ETW (the [F] text treats the
  ETW maps as rational matrices whose denominators must be inverted, l.1552-1556).
- l.1213-1218: Beliakova-Hogancamp-Putyra-Wehrli [33, Proposition 3.4 and Theorem 2.11]: shading
  construction extends every matching to a web; cup foams whose blue sheets are disks. [33] is about
  sl2 tangle homology via gl2 webs; numbering not verified by me.
- l.1215-1216: state space of a closed web with c bare circles is graded-free of rank 2^c "by the
  equivariant foam and MOY evaluations [30, 31]".
- Bar-Natan [4], Khovanov [1,2] cited only in the introduction (l.173-174) as origins. Blanchet is
  not cited (gl2 foams of [30,31] play that role). Morrison-Walker-Wedrich [6] is used for: the
  lasagna filling conventions (l.199), the mirror convention [6, Eq. (2.3)] (l.1274), the framed
  grading "of [6, 8]" (l.1275), and "The bent map is the ball evaluation of [6]" (l.1300).
- S^3 versus R^3 (sweep-around move): never mentioned explicitly. It enters in two places.
  (a) Homology level: l.1295-1302 identify the Hom between two tangles, after bending, with the
  lasagna evaluation of a 4-ball with a link in its boundary S^3 "of [6]"; well-definedness of that
  evaluation is MWW's S^3 functoriality (sweep-around). So MWW [6] S^3 functoriality is used at
  homology level, over a field of char 0, through the marking.
  (b) Coherent level: isotopies of tangles in a 3-ball whose ends move on the boundary sphere, and
  rotations of charts, are handled by Section 2.1 (reduction to cylinders D x I, l.1014-1025), Lemma
  2.1 and "Descent along rotations" (l.1499-1513), which obtains SO(3)-homotopy-fixed-point structure
  from contractibility of the marked component. No external source.
- Lee theory: [3], and l.1302-1303 "The same test applies to the unfiltered Lee theory by
  [8, Section 2]" (Ren-Willis). Used to get local full faithfulness of the marking at T = 1 and
  hence all the T = 1 detection arguments. FLAG: it is asserted, not shown, that Ren-Willis Section 2
  gives exactly "Lee homology of the boundary link = Lee lasagna module of the 4-ball with
  functoriality in S^3" in the signed gl2 convention used here.
- Sign conventions: Koszul (-1)^{hh'} (l.205, 1283); positive braid crossing has oriented smoothing at
  h = 0 and the other at h = -1 (l.1280-1281); framed shift = minus writhe (l.1276); positive
  framing curl shifts by q^{-1} (l.1282).

**FLAG (most important): chain-level / homotopy-coherent functoriality.** Derived gluing needs
Khovanov tangle complexes to form an algebra over an operad of balls with exterior tangles,
coherently in isotopies (an E_3-type or "disk-like 3-category" structure with all higher
homotopies). To my knowledge no cited source proves this; the literature I know establishes
functoriality in the homotopy category (Jacobsson, Bar-Natan, Khovanov up to sign; Clark-Morrison-
Walker, Caprau, Blanchet, ETW, BHPW, Sano with signs; MWW for S^3), and coherent braided (E_2)
structures in related settings (for example Liu-Mazel-Gee-Reutter-Stroppel-Wedrich for Soergel
bimodules, not cited in [F]). [F] cites Morrison-Walker blob homology [5] and Ayala-Francis [15] only
as inspiration (l.166: "Our construction draws on the blob complex and factorization homology
[5, 15]") and Hogancamp-Rose-Wedrich [17] only as "related constructions" (l.167). I am not aware of
a published E_3 or fully coherent structure for Khovanov homology; mark as "not established in the
literature as far as I know".
How [F] claims to get it (all in Section 2, in-house):
1. l.1006-1013: "Actual tangles provide generators on which isotopy specifies the comparison for a
   single motion. Planar webs provide generators on which the transformation spaces remain discrete
   under stacking. At the Lee specialization, where the theory is semisimple, we can compare the
   calculations on the two systems."
2. l.1337-1340: "When these tensor products of inputs are free in h = 0 and outputs have cohomology
   only in h = 0, the terms are discrete. The end then gives precisely ordinary natural
   transformations of degree (0, 0) on the generators".
3. l.1341-1345: detection at T = 1 for elements of fixed quantum degree in graded-free A-modules.
4. l.1372-1383: coherence of the transformation: "the only further boundary condition is equality of
   the two pastings at s = 2. Once it holds, extension over each higher simplex is contractible,
   since the relevant components are 1-truncated."
5. l.1395-1411: assembling an operad map by a homotopy pullback of operads and choosing an "operadic
   inverse".
6. l.1420-1447: coherent tangle assignment on the whole space of tangles via flags of subdivisions
   into elementary rows; "If the parent is elementary, the component of that equivalence is
   contractible by vanishing in negative h."
7. Lemma 2.1 (l.1045-1180): spatial operations from planar ones.
8. l.1455-1546: removal of tangent framings, reflection, adjunctions, disk turns.
Assessment: a strategy with plausible ingredients (rigidity from concentration in h = 0 is the same
mechanism used in the coherent Soergel-bimodule literature), written as a sketch. Each of steps 4-8
compresses an argument that in the literature takes a paper. There is no place where the operad,
the target infinity-category, or the Segal conditions are written down precisely enough to check.
Status: sketch, not proof.

### B(ii) Properties of the MWW skein lasagna module

- Definition and relations (isotopy, linearity, substitution) from [6] (l.199-210).
- "The bent map is the ball evaluation of [6]" (l.1300): S_0^2(B^4; L) = Kh(L) with the lasagna
  gluing maps, used for local full faithfulness of the marking.
- NOT used in [F]: S_0^2(S^4) = Q, diffeomorphism invariance of the ordinary module, the
  2-handlebody formula. [F] explicitly says (l.169-170): "We do not identify the resulting complex
  with other derived versions of the skein lasagna module." No comparison theorem
  S_0^2(X) = H^0 of anything is claimed; only a map S_0^2 -> H^*V.

### B(iii) Handle formulas, blob complex, factorization homology, HRW

- Manolescu-Neithalath [11]: l.160-161 precedent; l.3938-3939 "Manolescu and Neithalath computed the
  corresponding ordinary invariant of S^2 x D^2 [11, Theorem 1.2]" (comparison only; the derived
  bounds are re-derived at l.3939-3980). Not used as a black box.
- Manolescu-Walker-Wedrich [12], Blackwell-Krushkal-Luo [14], Martin-Stelow-Wattal [18], [19], [20]:
  cited as precedents only (l.160-165).
- Morrison-Walker [5]: inspiration only (l.166). The main paper cites the blob gluing theorem as
  "precedent" (X:l.257: "[34, Theorem 7.2.1]").
- Ayala-Francis [15]: l.1062 "To compute it, one may instead use a basis of disk unions ordered by
  inclusion [15]." Used for Kan extensions over disk unions. FLAG: [15] is for factorization
  homology of E_n-algebras on topological manifolds; here it is applied to algebroid-valued planar
  data with a tangle assignment. Analogy, not a direct application.
- Lurie [21,22], Gepner-Haugseng [23], Heine [24], Haugseng [25]: l.300 general framework of
  enriched infinity-categories. [21, Theorem 5.4.3.5] at l.3286-3287 (quasi-unital to unital algebra).
- Harpaz [26]: l.348 "extends by the unitality theorem for semi-Segal spaces [26]". FLAG: [26] is
  about quasi-unital infinity-categories (semi-Segal spaces); here applied to a colored operad
  action ("For this extension to be operadic it must preserve the inert projections", l.348-349).
- Galatius-Randal-Williams [27, Section 2.2, Proposition 2.8]: microfibration / open resolution
  (l.405-409).
- Cisinski-Moerdijk [34]: l.1503 "Mapping out of this colimit of Segal operads [34] gives homotopy
  fixed points."
- Hogancamp-Rose-Wedrich [17]: not used.
- Batson-Seed [35], Gujral-Levine [36]: origin of weight deformation (l.1589-1591); the affine disk
  theory is rebuilt in-house.
- Rouquier [37], Chenevier [38]: l.3111 "The pseudocharacter theorem [37, 38] realizes this
  determinant-one trace by a representation." Form used: a 2-dimensional determinant-one
  pseudocharacter (trace function satisfying the listed identities, 2 invertible) of a free group
  with values in an algebraically closed field is the trace of a representation.
- "Fundamental theorem of coalgebras" (l.3983), Kunneth, Smith normal form, Mayer-Vietoris, lying
  over, Chinese remainder theorem: standard.

### B(iv) Kirby calculus, Cerf theory, Laudenbach-Poenaru

- Laudenbach-Poenaru: NOT used in [F] (used in the main paper, X:l.154).
- Cerf [28] (the Gamma_4 = 0 volume) and Hatcher [29]: l.870-871 "Any two oriented identifications
  of the rounded four-ball boundary differ by a diffeomorphism of S^3 isotopic to the identity
  [28, 29]." Only pi_0 Diff^+(S^3) = 0 is needed here (Cerf). Rotation descent (l.1499-1513) uses that
  embeddings of balls deformation retract to frames, not Hatcher.
- l.880: "A generic path relative to the boundary has births, deaths and exchanges of two critical
  values [28]." FLAG (minor): the reference for one-parameter families of functions is Cerf's 1970
  IHES paper, not [28]. Also the relative version with corners (pasted pieces) is asserted.
- l.876-879: diffeomorphisms of the 4-ball rel boundary preserve classes of fillings by conjugating
  support into a small ball. Correct argument, no external input.
- Theorem 6.9 (l.4240-4250): standard handle theory, uncited: cancel extra 4-handles with 3-handles;
  turn upside down; boundary of P x I is the double; thickened 2-handles perform surgery on loops in
  #^r(S^1 x S^3); cellular boundary matrix unimodular by acyclicity.
- l.3611-3620, 3856-3864: general position in dimension 4 (homotopy of arcs/circles implies
  isotopy), uniqueness of tubular neighborhoods, framings of circles (pi_1 SO(3)).
- Palais/Cerf disc theorem (uniqueness of coordinate balls) implicit in "coordinate puncture".

---

## C. What the invariant is

**Disk algebra D.** For each color (3-ball with signed framed boundary points of total sign zero):
the perfect closure of the gl2 web/foam category of a disk (B_b at T = 0, l.1191-1200), i.e. the
dg category of complexes of Bar-Natan/Khovanov crossingless matchings with Hom given by Lemma 2.2.
Operations: an aperture (input balls plus exterior tangle) acts by an exact multilinear functor.
Nullary operations: a tangle gives its Khovanov complex.

**C(M;p)** (l.354-376): coend over finite lists of colors of (space of exteriors in M with ends p and
those input balls) tensored with the product of D(b). Objects are generated by actual tangles
(l.369-372). Morphisms between actual tangles x, y: a complex hom(x,y) receiving a class from every
ordinary lasagna filling of M x I between them (the marking, l.578-605). In the lifted version the
exterior carries a lift (l.943-947).

**Lifts** (l.220-236, 922-996): a null-homotopy of the Thom cocycle M -> K(Z,2) of the tangle,
relative to prescribed boundary lifts. On a 3-manifold all of whose components have boundary the
lift space is empty or a torsor for H^1(M,dM;Z) and the unlifted Hom is the sum of lifted Homs over
translates (l.964-977). On closed pieces loops of lifts (H^0) matter; this is the origin of the
class b (Lemma 6.7).

**Evaluation / cap K_U** (l.606-613): for a 4-dimensional piece U with a decomposition by product
caps and pastings, an exact functor K_U : C(dU) -> complexes with a vacuum class at the empty link.
Product cap: K_{M x I}(y cup xbar) = hom_{C(M;p)}(x,y){-|p|/2}. Pasting along N: formula (1.2), a
two-sided bar construction over C(N;p), realized by direct sums.

**V(X)** (l.997-999): the evaluation when all boundary faces are filled ("particularly of closed
manifolds"). X:l.258-259: "Pasting a sequence of product caps this way gives a complex V(X) when
all the boundary faces of X have been filled."

**P(S)** (X:l.281-282): the complex over C assigned to the coordinate puncture S^o with empty
boundary link and trivial lift, i.e. K_{S^o}(e) in [F]'s notation (lifted; by Lemma 6.6 equal to the
unlifted one for integral homology spheres). V(S) = P(S) (x)^L_B k where B = End_{C(S^3)}(e)
(l.4212).

**Map from the ordinary module.** For a fixed decomposition: put the filling transverse to all
cuts; on each product piece M x I the piece of the filling is a cylinder filling between its cut
tangles and gives a class in H^*hom by the marking; take the length-zero tensor of these classes in
the bars (l.692-713). Claimed properties: well defined on isotopy classes, linear in labels,
respects substitution, natural for boundary cylinders (l.276-280, 692-713). Lifted version requires
a lift of the filling; "For a fixed filling, the cohomology class depends only on the homotopy
class of the lift relative to the boundary" (l.961-962). On a homotopy sphere lifts exist and are
connected (X:l.274-279). So there is a linear map S_0^2(X; emptyset) (x) k -> H^*V(X), and also
S_0^2(X^o; emptyset) -> H^*P(X).
Nothing is claimed about injectivity or surjectivity. [F] does not claim H^0 V = S_0^2 or any
comparison (l.169-170).

**Theorem 1.1(1),(4) on B^4.** B^4 = B^3 x I is a product cap; K_{B^4}(e) = hom_{C(B^3;empty)}(e,e).
By (1) C(B^3; empty) is the perfect Khovanov disk category with empty ends, which by Lemma 2.2
(m = 0) is Perf(k) with End(e) = k. So H^*P(S^4) = k, the vacuum line. For a link L in S^3,
K_{B^4}(L) computes Kh(L) (l.1298-1299).

**Invariance.** Claimed: for two decompositions (or an oriented diffeomorphism) there EXISTS an
equivalence of boundary functors intertwining the two maps from ordinary fillings and preserving
vacua (l.281-287, 916-921). Not claimed: canonicity, functoriality in diffeomorphisms, independence
of the sequence of moves. So V(X) and P(X) are claimed to be diffeomorphism invariants up to
non-canonical quasi-isomorphism together with the image of the ordinary module. The proof (l.862-921)
is a sketch.

**What the main-paper deduction needs (X:l.273-296).**
(a) The marking for X_i and for X_i^o respects the relations of the ordinary module (Theorem 1.1(4),
first paragraph). Gives part (1) of main Theorem 1.1 from main Theorem 1.2.
(b) Naturality of the marking under filling the puncture, so independent classes in H^{0,0}V(X_i)
come from independent classes in H^*P(X_i) (length-zero pairing statement of (4)).
(c) Gluing formula (1.2) across a 3-ball with empty ends plus C(B^3; empty) = Perf(k):
P(X_i # S) = P(X_i) (x)_C P(S). Requires that the boundary-connected-sum decomposition computes P,
i.e. decomposition invariance (second paragraph of (4)), unless P(X_i # S) is by definition computed
from that decomposition.
(d) Kunneth over C.
(e) P(B^4) = C (Theorem 1.1(1),(4) + Lemma 2.2).
(f) Diffeomorphism invariance of H^*P (existence of an equivalence): if X_i # S were S^4 its
coordinate puncture would be a 4-ball and H^*P would be one-dimensional. This is the second
paragraph of (4), hence Lemma 1.2 and the Cerf argument.
Theorem F:6.9 is not needed for this; it gives the stronger handle statement.

---

## D. Proof chains and gaps

### D.1 Proof chain of Theorem 6.9 (l.4240-4267)

1. Forget lifts (Lemma 6.6).
2. Normalize the decomposition: one 0-handle (automatic without 1-handles), one 4-handle after
   cancelling extras against 3-handles.
3. Turn upside down, remove last ball: P_* has one 0-handle, r 1-handles, r 2-handles (chi = 1).
4. P_* x I: boundary after 1-handles is #^r(S^1 x S^3); 2-handles do framed surgery on r loops; the
   matrix A is the cellular boundary C_2 -> C_1, unimodular. Final boundary is the double of P_*.
5. Puncture the double on the dividing S^3. Theorem 6.1: one-dimensional cohomology spanned by the
   vacuum.
6. The punctured double is P_* glued to -P_* along a 3-ball; C(B^3; empty) = Perf(k); by (1.2) the
   evaluation is K_{P_*}(e) (x)_k K_{-P_*}(e) with vacuum the tensor of vacua.
7. Kunneth: each factor is its vacuum line in bidegree (0,0).
8. Restore lifts over C (Lemma 6.6). vac.b = 0 since the target bidegree (-1,-2) is zero. Spread
   out over Lambda and invert finitely many primes.
Hidden uses: step 5 and 6 compute the same manifold by two different decompositions, so Theorem
1.1(4) second paragraph (and its diffeomorphism clause for the identification of d(P x I) with the
surgery description) is essential. Step 6 uses K_{-P}: orientation reversal/reflection.

### D.2 Proof chain of Theorem 6.1 (l.3580-4076)

1. Geometric set-up (Section 6.1): connected graph of tube feet; framings confined to slots; cut
   W^o = V cup Z; (6.1).
2. Signed counts: nonsingular A forces zero signed count at every slot (l.3670-3679).
3. Sphere insertions U_S, D_S with tubing law (Lemma 6.2).
4. Leading pole coefficient v invertible modulo smaller width (Lemma 6.3).
5. Lemma 6.4: (i) v acts by zero on the E_1 page for hom(e,L) (move sphere to the empty end);
   (ii) on the Tor page for K_Z(L), polygon i gives one pair (U_i,D_i), generator j gives
   sum_i A_ji U_i D_i^{-1} = 0, so U_i = 0; (iii) vanishing on E_1/E_2 implies local nilpotence on
   cohomology by descending induction on bar length; (iv) width zero: links lie in balls, in the
   thick span of e; (v) induction on total width: on the cofiber C(L), v is invertible and locally
   nilpotent, so H^*C(L) = 0.
6. Exterior module: V = M x I standard; K_V(e) = R regular; so K_{W^o}(e) = K_Z(e).
7. Match bar at the vacuum: E_1 page is the graded bar over E^{(x) n}.
8. Lemma 6.5: E = k[t^{+-1}] (x) H, power maps invertible on H.
9. Modules: O(G^r) via u^*, O(ker f); Tor page = Tor^{E^{(x) r}}((E^{(x) r})_{[A]^*}, k).
10. Smith normal form: Tor_0 of dimension prod d_i = |det A| in bidegree (0,0), no higher Tor.
11. Convergence: length-p part has h <= -p.
12. Identification with H_2(W;Z) = coker(A^T).

### D.3 Checks I carried out

- Lemma 3.2 matrices (l.1646-1661, 1741-1745): with ts = st = W/(az) one gets
  d_+^2 = d_-^2 = W, and c d_+ = d_- c for c = diag((az)^{-1},1). Verified. zc at z = 0 has only the
  A-entry, c^{-1} only the B-entry. Verified. Potential on the oriented smoothing:
  W = z(X_R - X_L). Verified from (3.1).
- Degrees: [w^{-m/2}]U has bidegree (0,-2) + (m/2)(2,-2) = (m,-m-2) (l.3732). OK. Coefficient of
  (u-z_i)^{-m} in P_g: (2m,-2m) (l.2493). OK. Residue degree (2,-2)(1+sum j_i) (l.2479). OK.
  beta in Ext^{2,2}, z[b] in (h-2,q-2), delta = -4 (l.4208-4211). OK.
- Curl shifts l.3768: (-1/2,1/2)+(1/2,-3/2) = (0,-1); (1/2,-1/2)+(-1/2,3/2) = (0,1). OK.
- Trace identity l.2463 is the fundamental trace identity of 2x2 matrices (polarized
  Cayley-Hamilton). Recurrences l.2612-2617 follow (the pdftotext is garbled; intended
  d_b = (T_b^2 - T_{b^2})/2, T_{ab^2} = T_b T_{ab} - d_b T_a, P_g = T_g^2/d_g). OK.
  e_i^2 = 2e_i, e_1e_2e_1 = e_1 imply s_i = 1 - e_i are involutions satisfying the braid relation and
  the 3-strand alternator vanishes. OK.
- Lemma 4.3 pairing matrix is anti-triangular with ones on the anti-diagonal. OK.
- Lemma 2.2 formula agrees with the standard arc algebra grading
  q^m (q+q^{-1})^c = q^{m-c}(1+q^2)^c. OK.
- Lemma 5.4 root formula l.3336-3337: b^2 = a^2 D_R/D_L = D_R. OK. Remark 5.5:
  d_I d_J = (prod_{I cap J} D_j) d_{I symdiff J}. OK.
- Lemma 6.5: Y = U t^{-1} is primitive by the tubing law, power map sends Y to dY, consistent with
  invertibility in char 0 and with the h = 0 ring k[Y] of Lemma 6.7. Tor computation for r = 1:
  E (x)_{E,Psi_d} k = k[t]/(t^d - 1). OK. r = 1, A = (1) gives S^4 and dimension 1. OK.
- Handle count in Theorem 6.9 and unimodularity of the boundary matrix. OK.
- Consequence noted: H^*V(S^4) = Tor^B(k,k) contains [b] in bidegree (-2,-2), so closed evaluations
  are not vacuum lines. Consistent with Prop 6.8's hypothesis "closed evaluation whose cohomology
  vanishes in degree delta = -4" being a nontrivial condition, and with the main paper's use of
  punctures.

### D.4 Would the ordinary module suffice? Minimal set of [F] results

Known facts (outside [F]): (K1) S_0^2(X; Q) is a diffeomorphism invariant (MWW [6]).
(K2) S_0^2(S^4; Q) = Q, spanned by the empty filling (B^4 gives Kh(empty) = Q; 3- and 4-handles by
MWW [6]/Manolescu-Walker-Wedrich [12]). (K3) Manolescu-Neithalath [11] connected sum formula over a
field: S_0^2(X # X') = S_0^2(X) (x) S_0^2(X') (I recall this as [11, Theorem 1.4]; numbering not
checked).
Argument: main Theorem 1.2 gives infinitely many classes with independent images in H^{0,0}V(X_i).
If the marking S_0^2(X_i; Q) -> H^*V(X_i) is a well-defined linear map (for the one decomposition
used to compute V(X_i)), these classes are independent in S_0^2(X_i; Q). By (K1),(K2) X_i is not
diffeomorphic to S^4. By (K3), S_0^2(X_i # S) is infinite-dimensional or zero, so X_i # S is not
S^4 either. This is exactly the X:l.273-280 mechanism ("a rational linear relation in the ordinary
module would give the same relation in the derived evaluation") followed by classical facts.
Minimal [F] input for "X_i # S is not diffeomorphic to S^4":
- Theorem 1.1(1), (2), (3) and the FIRST paragraph of (4) for one fixed decomposition, in the
  version (lifted, one color, char 0) used by main Theorem 1.2: existence of D, C(M;p), excision,
  pasting, and the marking respecting isotopy, linearity, substitution.
- Whatever [F] results the main paper's proof of Theorem 1.2 itself uses (the lead's list: 2.2,
  3.1, 3.2, 3.5, 4.1, 4.2, 4.4, 5.1-5.5, possibly 3.6, 3.7, 6.8, and Lemma 1.2 if cuts are changed
  mid-proof, see X:l.1997).
NOT needed: Theorem 6.1, Lemmas 6.2-6.7, Theorem 6.9, the second paragraph of Theorem 1.1(4), the
Cerf argument, Section 2.5, Section 7. Lemma 1.2 only if the main paper changes decompositions.
Needed additionally only for the handle statement (main Theorem 1.1(2) "one-handle and
three-handle"): Theorem 6.9 with its whole chain.
Caveat: this reroutes the final step through (K1)-(K3) instead of F:1.1(4)/Kunneth; the main paper
as written uses the derived route (X:l.281-293).

### D.5 Gaps and suspicious steps, ranked

**Fatal if wrong, on the critical path**

G1. Existence of the coherent disk algebra (Section 2.3-2.4). Theorem 1.1 is conditional on it
(l.997 "This proves Theorem 1.1 conditional on the disk data constructed next"). Specific weak
points:
 - l.1372-1383: the full coherence of slide transformations is reduced to one equation at s = 2 by
   "the relevant components are 1-truncated". No statement of which mapping spaces, no obstruction
   theory written.
 - l.1395-1411: the operad of pairs (U,V) with an equivalence i U = H(V) i^{(x) n}: "Between chosen
   planar operations the fiber of its path space over a prescribed geometric motion is contractible.
   It is nonempty by the construction above." The marking i lands in the cohomology category H B_b,
   while V acts on the dg category B_b; the homotopy pullback of an operad acting on an
   infinity-category with one acting on its homotopy category is not defined in the text.
 - l.1420-1447: coherent functor from the space of tangles to the core of the Hom category, via
   elementary rows. Requires that every compact family of tangles admits, locally, cuts into rows
   that are "a matching without circles up to endpoint braids and framing shifts", with all subrows
   elementary, and that the resulting semisimplicial resolution is a weak equivalence. General
   position in families (finite order of contact, l.1425-1438) is asserted by reference to disk
   descent.
 - l.1341-1354 uses naturality of the motion movie with respect to all morphisms at T = 1 "by
   naturality on actual tangles with the Lee marking", which rests on the Lee lasagna theory of [8]
   being functorial in the required generality.
G2. Lemma 2.1 (l.1045-1180): passage from planar (bands over disks) to spatial operations with
knotted exteriors. Proof by grids and a multisimplicial bar; "This gives the inverse comparison in
families and proves the lemma" (l.1179-1180) after a two-paragraph argument. An additivity theorem
for a nonstandard colored operad; sketch.
G3. Excision and disk descent (l.378-530). Key claims "forgetting all levels after realization gives
an equivalence in each arity" (l.385) and the algebroid colimit colim_U A(U) = A(S) (l.447-451) are
argued by general position and a microfibration lemma quoted from [27]. Sketch. Note the blow-up
construction with "infinitesimal inputs" (l.386-398) changes the operation spaces; equivalence is
asserted.
G4. The marking (l.578-605, 692-713, 1287-1306): the map from ordinary fillings. "Here is why these
local rules suffice for isotopies of the whole filling" followed by one paragraph. The substitution
relation is "checked by shrinking inside a single chart" (l.601-602). The identification "The bent
map is the ball evaluation of [6]. This proves independence of the bending and of choices of the
input ball presentations, as well as the isomorphism on the Hom spaces" (l.1300-1302) silently
requires matching the ETW tangle movie functor with MWW's lasagna evaluation (sign and grading
conventions, mirror) and MWW's S^3 invariance. This map is exactly what the main deduction
X:l.273-280 needs.

**Serious (critical for the derived route and for Theorem 6.9, avoidable for the bare conclusion)**

G5. Change of decomposition (l.862-921). (a) citation for generic one-parameter families is wrong
([28]); (b) the reduction of an arbitrary "decomposition by product caps and pasting" to a handle
presentation is three sentences (l.909-915: "Proceed by induction on pastes. Suppose each piece can
already be computed by any absolute handle presentation..."); (c) the handle cap is "a four-ball cap
with a specified incoming face" whose independence of chart uses only pi_0 Diff^+(S^3), but the
attaching face identification varies in families and coherence along the Cerf path is not
discussed; (d) the 3/4 birth uses reassociation at a 2-sphere with extra ends r (l.897-907), sketch.
G6. Lemma 1.2 (l.726-860): the "disk turn" compatibility is an additional coherent structure on the
disk algebra, imposed at l.718-725 and verified in seven lines at l.1539-1546 ("On each actual tangle
the comparison is the identity by the marking. Removing product ends or transporting them by braids
allows us to use the discrete end on actual generators."). The proof of the lemma itself relies on
Figure 1 and descent over carriers and levels; sketch.
G7. Lemma 6.4, local nilpotence (l.3783-3837). The relation sum_i A_ji U_i D_i^{-1} = 0 is derived by
moving sphere insertions through caps "on Tor". It needs: (a) Lemma 6.2's isotopy invariance across
l including for spheres bounding balls that contain parts of the link (l.3725-3726 "A sphere
bounding a ball may be shrunk to one off l"); (b) that insertions at slots, matches and generator
ends induce the same operators on the E_2 page ("These comparisons place the two endomorphisms on
the same closed boundary link before applying the cap evaluation", l.3806-3808); (c) uniform pole
bounds (l.3803-3804). Each is plausible; none is written in detail. Sign bookkeeping between
"meridian orientation" and "boundary of deleted ball" (l.3636-3660) feeds directly into the matrix
A; an error would replace A by a matrix with different signs but the nonsingularity argument only
needs the correct matrix over k.
G8. Lemma 6.3 (l.3735-3776) and the torus analogue (l.2849-2933): the geometric identification of
cones with objects factoring through width m-2 after "clearing red intersections" is a picture
argument (Figure 3). The pole computation at the two poles of the sphere uses a splitting "since
the disk strand has endomorphisms concentrated in h = 0" (l.3770).
G9. Lemma 6.2 claims values in H^*End(l)((w)) (l.3686). The proof says only "takes values in
ordinary Hom cohomology with formal power-series coefficients" (l.3702-3703). At invertible w the
two-color endomorphisms of l are not End(l)((w)) in general (the auxiliary color has its own vacuum
endomorphisms, e.g. spheres); the intended route must be the clear-poles-then-reduce-mod-w^b
argument of l.2524-2543, which is not invoked. Fixable, but as written a gap.
G10. Lemma 6.5 degree bounds (l.3931-3980) depend on: generation of C(solid torus; empty) by
parallel blue cores (l.3944-3948, one paragraph), use of mixed (red) ends in self-gluing
(l.3949-3957), and "Dividing by two gives the required retraction" (l.3965). Also the Hopf algebra
structure maps are defined geometrically and their axioms asserted by pictures (l.3909-3918).
G11. Section 6.4 module identification (l.4020-4028): polygon and generator vacuum cohomologies as
E^{(x) n}-modules. Only the cohomology-level module structure is needed for the E_2 page, and the
page is a single column, so degeneration is fine (l.4058-4064). The identification of generator
module with O(ker f) uses "the antipode makes the last coordinate the negative of that sum".

**Minor**

G12. Theorem 1.1 is stated over a field of char 0, but Theorem 4.4, Lemma 5.4 etc. are stated over
"coefficient bases above, with 2 invertible"; the integral form (Section 2.5) is asserted in one
page: "Equations on elementary tangles, tangle generators and planar webs hold in free Homs because
they hold after rationalization" (l.1563-1565).
G13. l.1263-1270: semisimplicity of the Lee fiber on tangle generators; "after forgetting q".
Standard but stated tersely.
G14. Lemma 4.2 hypothesis "H_1(M;Z) has no 2-torsion" and its proof: "A homology between their red
cycles is realized by red crossing changes, circle births and deaths, and oriented reconnections"
(l.2384-2388), asserted.
G15. Section 5.2 (l.3088-3112) is an unnumbered claim with a nontrivial proof (adjoining square roots
of determinants in a "commutative series algebra", faithful flatness, lying over, pseudocharacters).
Used by the main paper via Section F:5.x; statement about "Laurent series P_g(v) in kappa((v))".
G16. Lemma 5.1: "We use two bar constructions" and a relative bar along S_a -> cohomology category;
the claim "the second page computes the derived pairing for these graded categories" (l.3019-3020)
is fine; support taken "on the direct sum of all cohomological degrees"; nonhomogeneous primes
handled by "retain only the parity grading" (l.3033).
G17. Theorem 6.9 "Take a single handle at each extreme" is fine; the statement is really about
integral homology spheres without 1-handles (which are simply connected).
G18. Terminology never defined precisely: "page", "pin", "carrier", "slot", "match", "cap",
"marking", "normalized ambidexterity", "disk turn". Definitions are given in running prose.
G19. Bibliography contains 2025-2026 preprints used substantively: [19] (framed web movie
functoriality, l.1190), [7] arXiv:2401.06600v3, [8] "to appear" (Lee lasagna, l.1303).

---

## E. Dependency edge list (within [F]; externals in brackets)

```
DiskAlgebra(Sec2.3-2.4) <- L2.1, L2.2, WebBicat, Marking_i, [ETW31], [RW30], [BHPW33], [Q32], [RSWWZ19], [MWW6], [RenWillis8], [Lee3], [CM34], [Lurie21-25]
WebBicat <- [RW30], [ETW31]
L2.2 <- WebBicat, [BHPW33 Prop3.4, Thm2.11], [RW30], [ETW31]
Marking_i <- [ETW31 Thm4.5, Rem4.21], [MWW6 Eq2.3 + ball evaluation + S^3 functoriality], [RenWillis8 Sec2], L2.2
L2.1 <- DiskDescent, OpenResolution, [AF15]
OpenResolution <- [GRW27]
Units <- [Harpaz26]
C(M;p) <- DiskAlgebra, OperadOfBalls, Units
Excision(1.1) <- C(M;p), OpenResolution, DiskDescent, Adjunctions
DiskDescent <- OpenResolution
Adjunctions(T1.1(2)) <- DiskAlgebra (reflection, Sec2.4), DiskDescent
MarkingOnM <- Marking_i, Excision
Pasting(1.2), Reassociation <- Excision, Adjunctions
T1.1(1)-(3) <- C(M;p), Excision, Adjunctions, MarkingOnM, L2.2
T1.1(4a: fixed decomposition, map from fillings) <- Pasting, MarkingOnM
L1.2 <- Excision, DiskDescent, Adjunctions, DiskTurns(Sec2.4)
T1.1(4b: change of decomposition, diffeo) <- L1.2, Reassociation, [Cerf28: pi_0 Diff S^3], [Cerf 1970 paths of Morse functions], T1.1(4a)
Lifts(Sec1.5), OrbitDecomposition <- C(M;p), T1.1
Integral(Sec2.5) <- DiskAlgebra, [ETW31]
P3.1 <- DiskAlgebra, L2.1, L2.2, Integral
L3.2 <- P3.1, [ETW31]
L3.3 <- P3.1, L3.2, L2.1, L2.2
L3.4 <- L3.3, P3.1
P3.5 <- T1.1, P3.1, L3.3, L3.4, Lifts
P3.6 <- P3.5, P3.1
L3.7 <- P3.6
L4.1 <- L2.2, DiskAlgebra, T1.1
L4.2 <- L4.1
L4.3 <- (pure algebra)
T4.4 <- T1.1, P3.1, L3.2, P3.5, P3.6, L3.4 (lattice part), L4.1, L4.2, L4.3, Lifts
L5.1 <- (homological algebra), T1.1 (bar form)
L5.2 <- T4.4, T1.1
Sec5.2(projective characters) <- T4.4, OrbitDecomposition, [Rouquier37], [Chenevier38]
L5.3 <- T4.4
Sec5.3 compat with weights <- L5.3, P3.5, P3.6, L4.3
L5.4 <- [Lurie21 Thm5.4.3.5], (separable algebras)
R5.5 <- (pure algebra)
RootedBand <- L5.4, L5.3, T4.4
L5.6 <- L5.4, L5.3, T1.1(1.1)
L6.2 <- L3.2, P3.1, P3.5, T4.4(proof: recovering coefficients, graph movie)
L6.3 <- L6.2, L3.2, L4.1, T4.4(proof: Figure 3)
L6.4 <- L6.2, L6.3, T1.1, L2.2
ExteriorModule <- T1.1, L2.2
L6.5 <- T1.1, OrbitDecomposition, L4.1, L2.2, L6.2
T6.1 <- T1.1(incl. 4b), L6.4, ExteriorModule, L6.5, (Smith normal form, Tor)
L6.6 <- Lifts, T1.1
L6.7 <- L6.5, L2.2, T1.1, Integral
P6.8 <- L6.7, T1.1
T6.9 <- T6.1, L6.6, T1.1(4b), L6.7, Integral
T7.1 <- T1.1, L2.2
C7.2 <- T7.1, T1.1
```

Main paper uses (from grep of "F:" in the main text):
```
X:Thm1.1(1) <- X:Thm1.2, F:T1.1(4a)
X:Thm1.1(2) "not S^4" <- X:Thm1.2, F:T1.1(1),(4a),(4b), F:L2.2   [or: F:T1.1(4a) + K1,K2,K3]
X:Thm1.1(2) "1-handle and 3-handle" <- F:T6.9
X:Thm1.2 proof <- F:T1.1, F:L1.2, F:L2.2, F:P3.1, F:L3.2, F:P3.5, F:P3.6, F:L3.7, F:L4.1, F:L4.2, F:T4.4, F:L5.1, F:L5.2, F:L5.3, F:L5.4, F:R5.5, F:Sec5.3, F:Sec5.4, F:P6.8
```

---

## F. Purely algebraic / computational early targets

1. **Lemma 4.3** (l.2418-2442). R commutative, D monic of degree |I|, M an R-module. Unique
   D-adic expansion in M^_D; Res_D well defined; pairing (A,B) -> [u^{n-1}] rem(AB, D^a) on
   R[u]/(D^a) is perfect. Mathlib: Polynomial.modByMonic, divByMonic, AdjoinRoot, adic completion.
   S-M. Formalized in `ExoticS4/Lib/Algebra/Toolkit.lean` and
   `ExoticS4/Lib/Algebra/ResiduePairing.lean` and `ExoticS4/Lib/Algebra/TotalResidueSplitting.lean`:
   the total residue `totalResidue` and its invariance under the clearing exponent
   (`totalResidue_mul`), under ring maps (`totalResidue_map`), and the shifted-basis moment
   criterion (`dvd_of_totalResidue_sub_C_pow_eq_zero`, matching the `(u - z_{i0})^j` basis at
   F l.2427–2428 and 2439–2441); the sweep-algebra `totalResidue_map` now reuses this
   general coefficient-map theorem. `residuePairing` is perfect; over nodal polynomials the pairing splits
   orthogonally over the CRT idempotents and the residue is the sum of the weighted local
   residues (`residuePairing_crt_orthogonal`, `totalResidue_eq_sum_localResidue`). Not yet
   formalized: the `M^_D`-adic expansion for an arbitrary `M` and the coefficientwise statement
   for the residue class of `f in LD(M)`; the current statements are for the numerator `F`.
2. **Crossing matrices of Lemma 3.2 / Prop 3.1** (l.1641-1661, 1741-1745). In any graded category
   with s : A -> B, t : B -> A, ts = st = W/(az): d_+^2 = d_-^2 = W and c d_+ = d_- c. S.
3. **Trace algebra identities** (l.2609-2619, 3095-3104). From cyclic invariance, T_1 = 2 and the
   polarized identity derive T_{ab^2} = T_b T_{ab} - d_b T_a, multiplicativity of d, P_g = T_g^2/d_g;
   the 2x2 matrix trace identity; TL_3 with loop value 2: alternator in s_i = 1 - e_i vanishes;
   integrality of B over B'. The 2x2 matrix part is formalized in `ExoticS4/Lib/Algebra/PolarizedTrace.lean`
   (`trace_polarized`, `two_mul_det`, `trace_mul_mul`, `trace_mul_inv`,
   `trace_sq_sub_sq`): given matrices over a commutative ring, the polarized identity,
   Cayley–Hamilton recurrence and denominator-free determinant identities hold. Inverse
   formulas require a unit determinant; formulas using division by 2 require 2 invertible,
   in which case d_b = (T_b^2 - T_{b^2})/2 = det b. The adjugate identity
   reuses `Characters.trace_mul_adjugate_fin_two`. TL_3 with loop value 2
   is in `Lib/Algebra/TemperleyLiebThree.lean`. Given a family of trace values, integrality
   of its ordinary trace ring over its squared-trace subalgebra is in
   `Lib/Algebra/TraceRing.lean`; identification with the paper's skein algebras remains open.
   The general skein algebras, the skein-module level statement of
   Theorem 4.4, and the pseudocharacter specialization remain open. Mathlib: Matrix.trace,
   Cayley-Hamilton. S-M.
4. **Lemma 2.2 as arc-algebra combinatorics** (l.1201-1247). Given the Bar-Natan/Khovanov disk
   category (or its arc algebra model over A = k[T], Frobenius algebra A[X]/(X^2 - T)):
   Hom(z_a,z_b) = q^{m-c(a,b)}(A[X]/(X^2-T))^{(x) c(a,b)}; perfect cup-cap pairing; delooping
   multiplicity (q+q^{-1})^j; detection at T = 1 of homogeneous elements of graded-free A-modules
   (l.1341-1343, S). Mathlib: noncrossing matchings/Catalan exist only partially; graded modules.
   M-L.
5. **Lee fiber semisimplicity** (l.1263-1270): idempotents (1 +- X)/2 in k[X]/(X^2-1), colored
   matchings. S-M.
6. **Local nilpotence toolkit** (l.2770-2787, 3161-3176, 3823-3833, 3847-3852): (a) a commuting sum
   of locally nilpotent operators is locally nilpotent; (b) L invertible, L - R locally nilpotent and
   commuting implies R invertible (geometric series); (c) telescope of a locally nilpotent map is
   acyclic; (d) on a direct-sum totalization of a bar complex with exhaustive length filtration, an
   operator vanishing on E_1 or E_2 is locally nilpotent on cohomology; (e) an operator both
   invertible and locally nilpotent on a module forces the module to be zero. Mathlib: filtered
   colimits, HomologicalComplex, spectral sequences (limited). S each, (d) M.
   Formalized in `ExoticS4/Lib/Algebra/Toolkit.lean`: (a) `locallyNilpotent_add`, its
   iterated form `locallyNilpotent_sum`, and the product rules `locallyNilpotent_mul_of_commute_left` /
   `locallyNilpotent_mul_of_commute_right`; (b) `ker_smul_add_locallyNilpotent_eq_bot` and
   `injective_smul_add_locallyNilpotent` (kernel/injectivity form; the commuting-unit case also uses
   `RingTheory.Nilpotent.isUnit_add_left_of_commute`); (e) `subsingleton_of_bijective_of_locallyNilpotent`
   and `subsingleton_of_locallyNilpotent_sub_of_commute_smul`. Not done: (c) the telescope complex and
   its acyclicity, and (d), which need the bar-complex infrastructure.
7. **Lemma 5.1 commutative-algebra core** (l.3027-3035): supports of derived tensor products over
   S_a (x) S_a with diagonal bimodules; lying over a localized vertex ring. M.
8. **Lemma 5.4 algebra** (l.3263-3269, 3318-3348): A_0 = R[t_j]/(t_j^2 - D_j) is finite free
   separable with separability element prod_j (1/2)(1 (x) 1 + D_j^{-1} t_j (x) t_j); vanishing of
   positive Hochschild cohomology; CRT splitting by (a_j - b_j)(a_j + b_j) nilpotent; unique square
   root b = a(1 + (D_R - D_L)D_L^{-1})^{1/2} with terminating binomial series over Z[1/2].
   Mathlib: Algebra.IsSeparable / Etale API partial; binomial series for nilpotents likely missing.
   M.
9. **Remark 5.5** (l.3399-3417): scalar extension by S = A[d_j]/(d_j^2 - D_j) of a graded linear
   category; (Z/2)^n invariants; descent of invariant idempotent sums and of factorizations of
   identities. S-M.
10. **Lemma 3.7 algebra** (l.2183-2203): in char 0, an element of an iterated Laurent series module
    with all partial derivatives zero is constant; coefficients nabla^nu/nu! from additivity of
    shifts. S-M. Done (one and two variables): `Lib/Algebra/LaurentDerivative.lean`
    (`eq_C_of_derivative_eq_zero`, `innerDeriv`, `eq_C_of_iterate_derivative_eq_zero`) — over a char-0
    field, a Laurent series with vanishing derivative is constant, and a nested series in two
    Laurent variables with both partial derivatives zero is constant. The general multi-variable form
    with the `nabla^nu/nu!` additivity of shifts remains open.
11. **Hopf algebra part of Lemma 6.5** (l.3981-4008): commutative cocommutative Hopf algebra H over
    a char 0 field, bigraded with H^{h,q} = 0 for h > 0 or (h = 0, q > 0) and H^{0,0} = k. Then H is
    conilpotent and Psi_s = sum_j binom(s,j) J^{*j} satisfies Psi_s Psi_v = Psi_{sv}; in particular
    the d-th power map is bijective. Also Eckmann-Hilton for the two products. Mathlib: Coalgebra,
    Bialgebra, HopfAlgebra exist; convolution algebra partially; conilpotence and the fundamental
    theorem of coalgebras missing. M.
12. **Tor computation of Theorem 6.1** (l.4029-4057): for E = k[t^{+-1}] (x) H as in 11, A an
    integral r x r matrix with det != 0, [A]^* the induced Hopf endomorphism of E^{(x) r}:
    Tor^{E^{(x) r}}_p((E^{(x) r})_{[A]^*}, k) = 0 for p > 0 and Tor_0 = k[Z^r/A^T Z^r] of dimension
    |det A|. Uses Smith normal form and freeness of k[t^{+-1}] over k[t^{+-d}]. Mathlib: Smith normal
    form over PIDs, Tor (basic), MonoidAlgebra. M.
13. **H_1, H_2 of W** (l.3565-3567, 4070-4076): H_1(W) = coker A, H_2(W) = coker A^T. Algebraic
    topology; L in Mathlib today (no handle/Mayer-Vietoris infrastructure for manifolds).
14. **Lemma 6.7 / Prop 6.8 algebra** (l.4185-4196, 4212-4229): for an augmented dg (or A-infinity)
    algebra B over k with H^{>0} = 0, H^0 = k: H^{-1}(k (x)^L_A k) = I_A/I_A^2 for the h = 0 ring A;
    a class b in H^{-1}B defines beta in Ext^2_B(k,k); if z.b = 0 in H(M) then the image of z in
    H(M (x)^L_B k) is beta.x. Needs bar constructions, minimal models. M-L.
15. **Theorem 6.9 endgame** (l.4251-4266): Kunneth over a field, dimension count
    1 = dim.dim, faithful flatness of field extension, clearing denominators. S.
16. **Hochschild class additivity** (l.2596-2601): in the perfect hull of the arrow category
    X -> Y the class of the identity of the cone is [1_Y] - [1_X]. M.
17. **Counting in Theorem 7.1** (l.4334-4351): Catalan bounds, compositions of integers. Off path. M.
18. **Co-Yoneda calculations** for (1.1), caps as kernels, reassociation (l.549-576, 616-690) in
    ordinary enriched or dg category theory with given adjoints: a 1-categorical or dg shadow of the
    gluing theorem could be formalized independently of the infinity-categorical framework. L.
