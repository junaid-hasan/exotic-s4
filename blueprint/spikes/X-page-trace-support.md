# The `δ = 0` part of the page cells and the residue-field test

Spike `fable-f1h-tres` (informal run). Sources: X 3921–3990 (Proposition X:7.2), X 4202–4290
(Proposition X:7.3), X 6036–6066 (ordinary localization), X 6741–6903 (Theorem X:11.1, Lemma
X:11.2, Section 11.2), X 6959–7067 (Lemma X:11.4), X 7153–7290 (Section 11.5). Earlier note:
[X-empty-filling-of-O](X-empty-filling-of-O.md), Sections 6 and 7, where (T-res) is stated.
Scripts: `scripts/four_holed_skein.py`, `scripts/check-page-trace-support.py`.
Lean: `ExoticS4/Paper/PageEstimate/ResidueEdgeTop.lean`.

> **Correction (run fable-f1h-ext1, [X-page-first-extensions](X-page-first-extensions.md)).**
> Formula (1.1) and the statement "`H⁰_δ` of the coend is the coend of `H⁰_δ`" in Section 1(c)
> describe only the summand of bar length zero of `H⁰_δ` of the trace: chains
> `(f₁, …, f_n; m)` with the `f_i` of `δ = 1` and `m` of `δ = 0` also have total degree
> `δ = 0`. `A_B` below is `H^{0,0} End(e)`, not `H⁰_δ End(e)` (the jets are missing). Theorems
> B and C stand for the summand of bar length zero. The corollary `H⁰_δ V(g_B, g_C)_o = 0`
> and the conclusion that the first Tor group vanishes "because the module is zero" are not
> established. For `w = 4` the class exists for one handedness only, in bidegree `(4, −4)`.

> **Update (run d-residue-test, [X-page-WC-filling](X-page-WC-filling.md)).**
> Section 0 and Section 6 below wrote `τ(a, b) = (a, b + 2a)` for the full twist about `c_C`;
> with `σ(a, b) = (a + b, b)`, the braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` forces the positive
> full twist of X 470–472 to be `τ(a, b) = (a, b − 2a)` (so `S₂(c_B)` sits at `μ = γ_{(1,1)}`,
> `τ μ = γ_{(1,−1)}`, in bidegree `(2, −2)`). The filled piece `W_C`, lifts, Input `(C)` of
> `R_cab` (Proposition X:9.3), `S₄(c_C)` vs. Section 11.6, and bar-length-one jet exclusion are
> treated there.

## Verdict

**(T-res) is not refuted at its first page, and the test proposed in the earlier note is
empty at the labels where it was aimed.** Four statements, all inside the paper's framework
(Propositions X:7.2 and X:7.3, the gluing formulas X (11.1) and (11.2), and the mapping torus
trace of Section 1 below).

1. *Item 1 (is `H V(z, z^∨)` in `h ≤ 0`): no.* A class of `δ = 0` of a Hom into a stack sits in
   bidegree `(j, −j)`, where `j` is the cube height of the state that carries it, and classes
   of `δ = 0` are carried by subobjects, which are the states of largest height. Already
   `Hom(c₃', c_B ⊗ c_C)` has its only class of `δ = 0` in bidegree `(1, −1)` (Section 2). For
   the cells of Lemma X:11.2 the first class of `δ = 0` at a label crossing the node of `B`
   is in bidegree `(4, −4)` or `(−4, 4)`, depending on the handedness of the half twist
   relative to the stacking order (Section 3). So the hypothesis of
   `residueTorOne_of_nonpositive` fails for these cells, and the bidegree `(−1, 0)` of
   `ResidueTorOne` is the wrong place to look: the relevant first Tor groups are in total
   bidegree `(j − 1, −j)`.
2. *Item 2 (the module `M`).* Write `M_B(g) = H⁰_δ hom_{C(W_B)}(e, g)` for a page label `g`
   placed in `W_B`, with any labels in the three collars. If `g` is the simple label of
   highest weight `w` on a curve crossing the node `c_B`, then (Theorem B) `M_B(g)` is a sum
   over the simple labels `L_μ` of the page whose nonperipheral part is one determined curve
   with one determined weight, and it is zero unless a divisibility condition holds. For the
   node `c_C` of `C`, which is the simplest curve crossing `c_B`: `M_B = 0` unless `4 | w`,
   and for `w = 4n` only `μ = S_n(γ_{(−1,2)})` times peripheral labels contributes. In
   particular `M_B = 0` for the labels of the two-intersection test of Section 11.5 and for
   the adjoint label. In every case the node class `c_B` annihilates `M_B(g)` (Theorem C),
   so the slot class `t = c_B²` of the node annihilates it and
   `M_B(g)_o = 0` after the ordinary localization at any pin with `t(pin) ≠ 0`. By X (11.1)
   the same holds for `H⁰_δ V(g, g_C)_o` for every `g_C`. Hence `Tor₁^A(κ, H⁰_δ V_o) = 0`
   at every pair of labels whose first entry crosses the node of `B`, for the trivial reason
   that the module is zero.
3. *What this confirms.* It is consistent with Theorem X:11.1 and with Section 11.5. It
   confirms two consequences of Section 7 that could have failed: positivity of the
   structure constants of the skein algebra of the four-holed sphere in the basis of
   irreducibly labelled multicurves (a consequence of Proposition X:7.3 in the Grothendieck
   group, checked on 22 stacks), and Lemma X:11.4 on the example `γ_{(1,2)} γ_{(−1,2)}`. It
   refutes nothing in X. It corrects the earlier note: the object to compute is
   `⊕_j H^{j,−j} V`, not `H^{0,0} V`, and it is governed by socles of stacks, not by the
   lowest quantum layer alone.
4. *`X_prod`.* Nothing here depends on the bars. The one place where the pin enters is
   `t(pin) ≠ 0` at the node slot of `W_B`. The slot traces of the product-bar pin are
   `± 77/20` and `± 28/5` (`seamFiveDefect_pin`), so the condition holds there as it does at
   the knot pins. No separation of `X_prod` from the knot spheres comes out of this run.

The first place where (T-res) can now fail at a label crossing a node is
`Tor₂^A(κ, H¹_δ V_o)`, in total `δ = −1` (Section 5). Deciding it needs the extensions of
degree one between irreducibly labelled multicurves, which the Grothendieck group does not
see (Section 7).

Not checked in this run: the identification of `hom_{C(W_B)}(e, i g)` with the twisted trace
of the page category (assumed, Section 1), lifts (the vanishing statements hold for the sum
over all lifts), the piece `W_C` with its filling at `q` (Section 6), and positive
characteristic (semisimplicity of the quantum layers is used).

## 0. Conventions and the engine

The four-punctured sphere is the pillowcase `ℝ² / G`, `G = {v ↦ ± v + 2w : w ∈ ℤ²}`, with
punctures at the four classes of `ℤ²` mod 2:

```
z = (0,0),   y = (1,0),   p = (0,1),   q = (1,1).
```

A line of primitive direction `(a, b)` missing `ℤ²` maps to the simple closed curve
`γ_{(a,b)}`, and every essential nonperipheral curve is one of these. `c_B = γ_{(1,0)}`
separates `{p, q}` from `{y, z}`, `c_C = γ_{(0,1)}` separates `{q, y}` from `{p, z}`. The half
twist about `c_B` exchanging `p` and `q` is `σ(a, b) = (a + b, b)`, the full twist about `c_C`
is `τ(a, b) = (a, b + 2a)`. Geometric intersection numbers are
`i(γ_u, γ_v) = 2 |det(u, v)|`. A curve crosses the node `c_B` twice (a pass of Section 11.5)
exactly when it is `γ_{(c,1)}`, and `σ` permutes the passes transitively, so for `W_B` it
is enough to treat `c_C`.

`scripts/four_holed_skein.py` computes the Kauffman bracket state sum of a stack of straight
multicurves: it finds all crossings in the pillowcase, traces every state, and identifies
each state circle by its conjugacy class in the fundamental groupoid of the pillowcase cut
along its four edges (trivial, one of four peripheral classes, or essential; an essential
simple closed curve is determined by this class). Conventions:
`⟨crossing⟩ = A ⟨A-smoothing⟩ + A⁻¹ ⟨B-smoothing⟩`, a contractible circle is `−A² − A⁻²`.
With `A² = −q^{∓1}` this is the Euler characteristic of the centred cube of Section F:4.1:
each crossing contributes its two smoothings in `(h, q) = (∓1/2, ±1/2)`, both of `δ = 0`, so
a state of height `j` without contractible circles contributes `A^{−2j}` and is a sum of
shifts `⟨j, −j⟩` of planar generators. `S_n(γ)` is the simple label of highest weight `n` on
`γ` (the Chebyshev polynomial of the second kind in parallel copies).

Checks (`scripts/check-page-trace-support.py`, part 1): the engine reproduces the
Bullock–Przytycki relations,

```
c_B c_C = A² γ_{(1,1)} + A⁻² γ_{(−1,1)} + y p + z q,
c_B c_C γ_{(1,1)} = A² c_B² + A⁻⁶ c_C² + A² γ_{(1,1)}² + (mixed terms) − A² − 2A⁻² − A⁻⁶,
```

and three-level stacks agree with iterated two-level products.

## 1. The framework

Write `D = C(F × I)` for the page category. Everything below uses the following.

- (H1) Proposition X:7.3: the shifts `⟨j, −j⟩` of irreducibly labelled multicurves `L_μ` are
  the simples of a finite-length heart `𝓗` for `δ`, pure labels are in `𝓗`, and stacking with
  a planar generator is exact on `𝓗`. In characteristic zero a simple label is a summand of a
  planar generator, so stacking with a simple label is exact too.
- (H2) Proposition X:7.2(2): between unshifted simple labels the Hom is in `δ ≥ 0`, its part
  of `δ = 0` is in bidegree `(0, 0)`, and it is `k` for equal labels and `0` otherwise.
- (H3) Bending (Theorem F:1.1, as used in the proof of Proposition X:7.3, X 4275–4281):
  `Hom(w, a ⊗ b) = Hom(a* ⊗ w, b) = Hom(w ⊗ b*, a)` with no shift, where `*` is reflection and
  preserves simple labels.
- (H4) The mapping torus trace: `hom_{C(W_B)}(e, i g) = ∫^{w ∈ D} hom_D(w, σ(w) ⊗ g)`, the
  action of `End(e) = ∫^{w} hom_D(w, σ w)` being `[u] · [f] = [u ⊗ f]`. This is Theorem F:1.1
  for the cut of `W_B` along a page. The paper computes `W_B` from its two seams instead and
  does not display this formula. It is the assumption of this note that most needs an
  independent check.

Consequences.

**(a) The Grothendieck group.** `K₀(D)` is the skein algebra of the four-holed sphere over
`ℤ[A^{±1}]`, `[L_μ⟨j, −j⟩] = A^{−2j} [L_μ]`, and by (H1) the class of a stack of a planar
generator, or of a simple label, on a simple label is a combination of the `[L_μ]` with
coefficients in `ℕ[A², A⁻²]`: the coefficient of `A^{−2j}` is the multiplicity of
`L_μ⟨j, −j⟩` as a composition factor.

**(b) Layers.** Call the composition factors with shift `j` the layer `j` of a stack `X`. In
characteristic zero each layer is semisimple (by (H2) there is no extension of degree one
between unshifted simples). The shift is normalized by
`Hom(L, G⟨b⟩)^x = Hom(L, G)^{x − b}`, so a state of height `j` is a sum of `G⟨j, −j⟩`. A Hom
of `δ = 0` from `L_μ⟨i, −i⟩` to `L_ν⟨j, −j⟩` has internal bidegree `(i − j, j − i)`, so it
vanishes for `i ≠ j`, and an extension of `L_μ⟨i, −i⟩` by the subobject `L_ν⟨j, −j⟩` has
internal bidegree `(1 − (j − i), j − i)`, which needs `j ≥ i + 1` because Homs between planar
generators are in `h ≤ 0`. So the layers of height `≥ j` form a subobject (this is the
filtration of Lemma X:11.4, X 7003–7016, and in the cube it is the subcomplex of the states
of height `≥ j`): **the top layer is in the socle, the bottom layer is in the head, and a
factor in a middle layer is a subobject only if its extensions with the higher layers
split.**

**(c) The `δ = 0` part of a trace.** All Homs between generators, and all values of the
bimodule `(w', w) ↦ hom(w', σ w ⊗ g)`, are in `δ ≥ 0`, so `H⁰_δ` of the coend is the coend of
`H⁰_δ` over the category `H⁰_δ(D)` of planar generators, which is semisimple with simples
`L_μ` by (H2). Hence

```
M_B(g)  =  H⁰_δ hom_{C(W_B)}(e, i g)  =  ⊕_μ  Hom^{δ=0}_𝓗(L_μ, σ(L_μ) ⊗ g),          (1.1)
A_B     =  H⁰_δ End_{C(W_B)}(e)       =  ⊕_{σ μ ≅ μ}  k · [L_μ],
```

the summand of `μ` being graded by the shift `j` of the copy of `L_μ` in the socle of
`σ(L_μ) ⊗ g`, in bidegree `(j, −j)`. `A_B` is the span of the `σ`-invariant simples: labels
on `c_B` and peripheral labels with equal weights at `p` and `q`. It is the part of
`SeamRing` at the two seams of `W_B` (with `x = [c_B]` at the node, `t = x²`).

**(d) The module structure.** For `ν` invariant and `f : L_μ → σ L_μ ⊗ g`, the class
`[L_ν] · [f]` is the trace class of `1 ⊗ f` on `X = L_ν ⊗ L_μ`. If `X` is a twisted complex
over shifts of simples from a set `S` (for a stack: the simple constituents of the states of
its cube), the trace class of any `φ : X → σ(X) ⊗ g` comes from the coend over the full
subcategory on `S`, and by (c) the `δ = 0` cohomology of that coend is
`⊕_{L ∈ S} Hom^{δ=0}(L, σ L ⊗ g)`. So `[L_ν] · [f]` is a combination of classes at the
simples of `S`, and it vanishes if `Hom^{δ=0}(L, σ L ⊗ g) = 0` for every `L ∈ S`.

By X (11.1), and the same right exactness,
`H⁰_δ V(g_B, g_C) = ⊕_a M_B(a g_B) ⊗ M_C(a g_C)` over the simple collar labels `a` at
`p, y, z`, where `M_C` is the corresponding module of `−W_C`. Collar labels are peripheral
and play no part in the arguments below.

## 2. The first example: a class in bidegree `(1, −1)`

`c_B ⊗ c_C` has two crossings and four states without contractible circles:

```
γ_{(1,1)}⟨−1, 1⟩  →  (y p) ⊕ (z q)  →  γ_{(−1,1)}⟨1, −1⟩ .
```

All four are simple, the arrows are saddles of internal bidegree `(0, 1)`. For `L` simple the
first page of the cube filtration of `Hom(L, c_B ⊗ c_C)` in `δ = 0` is the multiplicity of `L`
in each state, and the differential is composition with the saddles, which lands in the
Hom of bidegree `(0, 1)` between different simples. The identity of the last state has no
differential and nothing of `δ = −1` to bound it. So

```
H^{1,−1} Hom(γ_{(−1,1)}, c_B ⊗ c_C) = k .
```

This is the pattern for every stack: `δ = 0` classes sit at the height of the state that
carries them, and the heights are positive for the subobjects of a stack whose top layer is
reached by later smoothings. Section 11.5 of the paper uses the same phenomenon (the
all-through map `l⟨2, −2⟩ → l` raises `h` by two at fixed `δ`, X 7262–7266). The bound of
Lemma X:11.3(2) is an upper bound on `h`, not the bound `h ≤ 0`.

## 3. The support of the `δ = 0` trace (Theorem B)

**Lemma A (intersection bound).** If a simple `S_k(γ) ⊠ P`, `P` peripheral, is a composition
factor of a stack of simple labels `S_m(α) ⊗ S_n(β)` (with any peripheral labels), then
`k · i(γ, c) ≤ m · i(α, c) + n · i(β, c)` for every simple closed curve `c`.

*Proof.* By 1(a) it has a nonzero coefficient in the product, so it is a factor of a state
of `α^{m'} ∪ β^{n'}` with `m' ≤ m`, `n' ≤ n`. Put `α`, `β`, `c` in pairwise minimal position
(straight lines). A state meets `c` in at most `m' i(α, c) + n' i(β, c)` points, and a
factor `S_k(γ)` of a state containing `γ^{k'}` has `k ≤ k'`. ∎

**Theorem B.** Let `g = S_w(γ_v) ⊠ P` with `v = (x, y)`, `y ≥ 1` (a label crossing `c_B`).
If the summand of `μ` in (1.1) is nonzero, then the nonperipheral part of `μ` is
`S_n(γ_u)`, `u = (a, b)` with `b ≥ 1`, and

```
(2a + b, 2b)  is proportional to  (x, y),          w · |det(v, u)|  =  n · b² .          (3.1)
```

So the curve `γ_u` is determined by `γ_v` (`a/b = x/y − 1/2`) and then `n` is determined by
`w`. For `γ_v = c_C`: `u = (−1, 2)` and `w = 4n`.

*Proof.* Suppose `Hom^{δ=0}(L_μ, σ L_μ ⊗ g) ≠ 0`. By (H3) this group is also
`Hom^{δ=0}((σ L_μ)* ⊗ L_μ, g)` and `Hom^{δ=0}(L_μ ⊗ g*, σ L_μ)`, and by (H1) the three stacks
are in the heart. So

1. `L_μ` is a composition factor of `σ L_μ ⊗ g`,
2. `g` is a composition factor of `(σ L_μ)* ⊗ L_μ`,
3. `σ L_μ` is a composition factor of `L_μ ⊗ g*`.

If `μ` has no nonperipheral part, 1 fails (every state of a stack with `g` alone is `g`). Let
it be `S_n(γ_u)`. Apply Lemma A with `c = γ_u`: by 2, `w i(γ_v, γ_u) ≤ n i(γ_{σu}, γ_u)`, and
by 3, `n i(γ_{σu}, γ_u) ≤ w i(γ_v, γ_u)`. With `c = γ_{σu}`: by 2,
`w i(γ_v, γ_{σu}) ≤ n i(γ_u, γ_{σu})`, and by 1, `n i(γ_u, γ_{σu}) ≤ w i(γ_v, γ_{σu})`. Since
`i(γ_u, γ_{σu}) = 2b²`, this gives `w |det(v, u)| = n b² = w |det(v, σu)|`. If `b = 0` then
`det(v, u) = 0`, so `γ_v = c_B`, excluded. For `b ≥ 1` put `D = det(v, u) = xb − ya`. Then
`det(v, σu) = D − yb`, and `|D| = |D − yb|` with `yb ≠ 0` gives `2D = yb`, that is
`2xb = y(2a + b)`: `v` is proportional to `u + σu = (2a + b, 2b)`. ∎

**Corollary.** For the node `c_C` of `C` placed in `W_B`:

- `M_B(S_w(c_C) ⊠ P) = 0` for `w = 1, 2, 3` and whenever `4 ∤ w`. These include the labels of
  the two-intersection test (weight one, with odd peripheral labels at two cuffs) and the
  adjoint label.
- For `w = 4n` only `μ = S_n(γ_{(−1,2)}) ⊠ P'` can contribute.

**The case `w = 4`** (`check-page-trace-support.py`, parts 3 and 5).

```
γ_{(1,2)} ⊗ S_4(c_C)  =  A⁻⁸ γ_{(−1,2)}  +  (layers A⁻⁴, …, A⁸),
γ_{(1,2)} ⊗ γ_{(−1,2)} =  A⁸ S_4(c_C)  +  …  +  A⁻⁸ S_2(c_B).
```

`γ_{(−1,2)} = σ^{−1} γ_{(1,2)}` is alone in the top layer `j = 4` of `σ(γ_{(−1,2)}) ⊗ S_4(c_C)`,
so by 1(b) it is in the socle and

```
Hom^{δ=0}(γ_{(−1,2)}, σ γ_{(−1,2)} ⊗ S_4(c_C)) = k    in bidegree (4, −4).
```

Equivalently `S_4(c_C)` is alone in the bottom layer of `σ(γ)* ⊗ γ`, hence in its head, which
is the statement of Lemma X:11.4 for this through state (the bottom layer is `∇(4) = S_4`,
not the power `c_C⁴`: the engine confirms that the coefficient of `A⁸` is exactly `S_4(c_C)`).
With peripheral labels `(n_z, n_y, n_p, n_q)` on `μ`, a collar label `a` and `g = a ⊗ S_4(c_C)`,
the summand is `Hom(L(n_z)^{⊗2} ⊗ L(n_y)^{⊗2} ⊗ (L(n_p) ⊗ L(n_q))^{⊠2}, a)`, nonzero only for
`n_p = n_q`.

*Handedness.* The engine fixes one orientation of the page and one of the stacking
direction. Reversing one of them replaces `A` by `A⁻¹`: then `L_μ` is alone in the bottom
layer of `σ L_μ ⊗ g`, it is in the head and the class of `δ = 0` (in bidegree `(−4, 4)`)
belongs to the reversed trace `hom(i g, e)`; for `hom(e, i g)` it survives only if the
bottom layer splits off, which this run does not decide. The piece `Q = C(−W_C)` enters
X (11.1) through `hom_Q(a y₀, y)` with the vacuum in the second place, so both variances
occur in the cells. I have not matched the engine's handedness with the paper's
orientations of `W_B` and `−W_C`. The statements of Theorem B and Theorem C do not depend
on it.

*Scan.* Independently of the proof, part 4 of the script evaluates conditions 1, 2, 3 in the
Grothendieck group for `w ≤ 4`, `|a| ≤ 4`, `b ≤ 3`, `n ≤ 2` (160 cases, 150 within 16
crossings): the only survivor is `(w, u, n) = (4, (−1, 2), 1)`.

## 4. The node class annihilates (Theorem C)

**Theorem C.** For every label `g` crossing `c_B`, the class `[c_B]` acts by zero on
`M_B(g)`: if `ν ∈ A_B` has a factor `c_B` (for instance the slot class `t = c_B²` of the
node, or `c_B` times odd peripheral labels at `y` and `z`), then `ν · M_B(g) = 0`. In
particular `S_2(c_B) = c_B² − 1` acts by `−1`.

*Proof.* By Theorem B all classes of `M_B(g)` sit at simples whose nonperipheral part is the
one label `S_n(γ_u)`, `b ≥ 1`. Let `f` be a class at such a `μ`. Present `S_n(γ_u)` by its
tilting complex of powers `γ_u^{n'}`, `n' ≤ n`, and resolve the crossings with `c_B`: this
presents `c_B ⊗ L_μ` as a twisted complex over the simple constituents of the states of
`c_B ∪ γ_u^{n'}`. In the collar of `c_B` the hoop meets the `2n'b` strands, and by the row
count in the proof of Proposition X:7.3 (X 4244–4252) a state keeps all of them as through
arcs only for a constant choice of smoothing, which gives the multicurve of vector
`n' u ± (1, 0)`, not parallel to `γ_u`. Every other state has width less than `2nb`. So no
constituent of a state has nonperipheral part `S_n(γ_u)`, and by 1(d) and Theorem B
`[c_B] · [f] = 0`. As `c_B ⊗ c_B = S_2(c_B) ⊕ 1`, the class `[S_2(c_B)] + 1 = [c_B]²` acts by
zero. ∎

(Script, part 5: `c_B ⊗ γ_{(−1,2)}` has no factor on `γ_{(±1,2)}`, and
`S_2(c_B) ⊗ γ_{(−1,2)}` contains `γ_{(−1,2)}` once, in layer `0`. The induced map on that
factor is then `−f`.)

**Corollary (localization).** The slot class of the node of `W_B` is `t = c_B²` (the cuff
class of the pants seam with cuffs `c_B, y, z`, squared). The ordinary localization inverts
`t` as soon as `t(pin) ≠ 0` (X 6043–6045). Hence for every pair of labels with `g_B` crossing
`c_B`,

```
H⁰_δ V(g_B, g_C)_o  =  0      if t(pin) ≠ 0 at the node slot of W_B.
```

Before localization it is nonzero for suitable labels (`w = 4`), it is a torsion module over
`A`, and it is not flat. If a pin had `t = 0` at that slot (holonomy of order four around
`p` and `q`), `H⁰_δ V_o` would be a nonzero module killed by a nonunit of the local domain
`A_o`, its first Tor group against `κ` would be nonzero, and (T-res) would fail there as
soon as the top-degree condition of Section 5 holds. The paper never uses a pin with a
vanishing slot trace, but Theorem X:11.1 is stated without the hypothesis. Ledger:
PI-fable-tres.

## 5. What a Tor computation can decide, corrected

Let `R = R'_o`, `A = H⁰_δ(R) = H^{0,0}(R)`, `V` a cell, `κ` a residue field of `A`. The bar
filtration of `κ ⊗^L_R V` has second page `Tor_p^{H(R)}(κ, H(V))`, and `H(R)` is in `h ≤ 0`,
`q ≥ 0`, `δ ≥ 0`.

- The classes of `δ = 0` of `V` are `M = ⊕_j M_j`, `M_j = H^{j,−j}(V)`, each `M_j` an
  `A`-module, and `Tor₁^A(κ, M_j)` sits in total bidegree `(j − 1, −j)`, `δ = −1`. It supports
  no differential. A differential `d_r` into it starts in `Tor_{r+1}` at entries
  `(h_i, q_i)` of `H(R)` and `(h_V, q_V)` of `H(V)` with
  `h_V = j + r − 1 − Σ h_i ≥ j + 1` and `q_V = −j − Σ q_i ≤ −j`.
- So **`Tor₁^A(κ, M_j)` survives when `H^{h,q}(V) = 0` for `h > j` and `−h ≤ q ≤ −j`**, in
  particular for the largest `j` with `M_j ≠ 0` if `V` has no cohomology in `h > j` at all.
  The earlier note asked for `h ≤ 0`, which is the case `j = 0` and fails for the cells at
  hand.
- Lean: `ResidueTorOneAt ε L h q` and `residueTorOneAt_of_le` (chain-level form: if the dg
  category is in `h ≤ 0` and the left module has no chains in `h > n`, the residue-field test
  in bidegree `(n − 1, q)` implies the vanishing of the first Tor group in that bidegree;
  `residueTorOneAt_of_cohGE` for `q = −n` from the whole test).
  `ResidueTorOne` is the case `(−1, 0)`.

With Sections 3 and 4: at a pair of labels whose first entry crosses `c_B`, `M_o = 0`, so
every `Tor_p^A(κ, M_o)` vanishes and the first page gives no obstruction in `δ = −1` from
the row `δ = 0`. The next row is `N = H¹_δ(V)_o`. Its part of the second page is
`Tor_p^A(κ, N)` in total `δ = 1 − p` (the terms with one entry of `H¹_δ(R)` are tensored
with `M_o = 0`). `Tor₂^A(κ, N)` has `δ = −1`, its `d₂` lands in `κ ⊗ M_o = 0`, and it can only
be killed from `Tor_{2+r}` of the rows `δ = r ≥ 2`. So:

> (T-res) at a label crossing a node implies that `Tor_p^A(κ, H¹_δ V_o)`, `p ≥ 2`, is
> cancelled by the higher rows. If `H^{≥2}_δ(V_o)` does not reach the relevant bidegrees,
> it says that `H¹_δ(V)_o` has projective dimension at most one over the regular local ring
> `A_o` of dimension eleven.

Unlike `M`, the module `H¹_δ V` is not supported on finitely many simples: for the weight-one
pass the composition factors `L_μ` of `σ L_μ ⊗ c_C` that are not subobjects occur for every
`μ = γ_{(a,1)}`, `a ≥ 1` (coefficient `A²`, with peripheral labels `y p` or `z q`), and each
gives a class of `δ = 1` or cancels against one. The node class acts on these by shifting
`a`, so there is no reason for `H¹_δ V_o` to vanish.

## 6. The side of `C`

*(Sign note: `τ(a, b) = (a, b + 2a)` below is the inverse full twist; the positive full twist
matching `σ(a, b) = (a + b, b)` is `τ(a, b) = (a, b − 2a)`, with `S₂(c_B)` at `μ = γ_{(1,1)}`
in bidegree `(2, −2)`. For the filled piece `W_C`, its weight-one passes `z_{yz}` and `z_{pq}`,
and lifts, see [X-page-WC-filling](X-page-WC-filling.md).)*

For the full twist `τ(a, b) = (a, b + 2a)` about `c_C` the proof of Theorem B gives, for
`g = S_w(γ_v)` crossing `c_C` in the unfilled mapping torus: `u + τu ∝ v` and
`w |det(v, u)| = 2 n a²`. For a pass `v = (1, c)`: `u = (1, c − 1)`, `w = 2n`. So there the
adjoint label already has a class of `δ = 0`: for `g = S_2(c_B)`, `μ = γ_{(1,−1)}`,
`τ μ = γ_{(1,1)}`, and `S_2(c_B)` is an extreme layer of `γ_{(1,1)} ⊗ γ_{(1,−1)}`
(height `± 2`). The analogue of Theorem C holds with `c_C`. This ignores the filling at `q`:
`Q = C(−W_C)` is the trace of the page category followed by the gluing of a solid torus
along the torus of `q`, whose collar category contains links of every slope, not only page
peripherals (Section 11.4 of the paper). I have not carried the argument through the
filling.

## 7. Statements of X touched, and what is left

| Statement | Outcome |
| --- | --- |
| Proposition X:7.3 (X 4202–4205), stacking with a planar generator is exact on the heart | Consequence in `K₀` (positivity in the basis of irreducibly labelled multicurves) holds on all 22 stacks tested, up to 16 crossings, including simple on simple. |
| Lemma X:11.4 (X 6970–6986), the bottom layer of a through state is `∇(r) ⊠ P` | Confirmed on `γ_{(1,2)} γ_{(−1,2)}`: extreme layers `A⁸ S_4(c_C)` and `A⁻⁸ S_2(c_B)`. |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Not refuted. First page in `δ = −1` vanishes at labels crossing `c_B` because `H⁰_δ V_o = 0`. Needs `t(pin) ≠ 0` at the node slots, not stated. |
| Section 11.5 (X 7153–7189), two-intersection test | Consistent: the cells have no cohomology in `δ = 0` at all, before localization. |
| Earlier note, Section 7, and `ResidueTorOne` | Corrected: bidegrees `(j − 1, −j)`, socles instead of lowest layers. |

**Formalization targets.**

1. Done in this run: `ChainHLE`, `barLayer_deg_eq_bot_of_le`, `ResidueTorOneAt`,
   `residueTorOneAt_of_le`, `residueTorOneAt_of_cohGE`
   (`ExoticS4/Paper/PageEstimate/ResidueEdgeTop.lean`).
2. Done (formalization run `fable-f1h-skein`): `PageTrace.Skein`, the presented algebra
   (generators `x₁, x₂, x₃` over a ring containing `a = A²` and the four peripheral classes,
   three commutation relations and the cubic), `Skein.triple` (the Farey recursion from the
   two starting triples), `Skein.band`, `Skein.cone` and the `Prop` `Skein.BandsPositive`.
   Proved cases: `x₁_mul_x₂_mem_cone`, `x₂_mul_x₁_mem_cone`, `sq_mem_cone`, and the first
   product that uses the cubic relation, `x₃_mul_x₃'_mem_cone`
   (`ExoticS4/Paper/PageEstimate/FourHoledSkein.lean`). In
   `ExoticS4/Paper/PageEstimate/FourHoledSkeinFarey.lean`: the two moves of the recursion and
   the flip preserve the relations (`FareyRel.stepL`, `stepR`, `flip`), so every Farey triple
   satisfies them (`triple_fareyRel`); products of two curves meeting twice are positive in
   both orders (`adjacent_mem_cone`), the products of `γ_v` with `γ_{2u+v}` and of `γ_u` with
   `γ_{u+2v}`, curves meeting four times, are positive in both orders (`distTwo_mem_cone`,
   `distTwo_mem_cone'`), and so is `γ_u S₂(γ_{u+v})` (`mul_band_two_mem_cone`). For the
   weight-one pass at `μ = γ_{(1,1)}` this gives the five layers of `c_C ⊗ σ γ_{(1,1)}`:
   `c_C γ_{(2,1)} = a² S₂(c_B) + a P₁ c_B + (Σ S₂(aᵢ) + z y p q + 2) + a⁻¹ P₃ γ_{(1,1)} +
   a⁻² S₂(γ_{(1,1)})`. The general statement is not proved.
3. Done: `PageTrace.TraceHeart` (composition factors, the two bendings and Lemma A as
   fields), `TraceHeart.support_det`, `support_halfTwist` (Theorem B), `four_dvd_of_node`,
   `not_homInto_node_of_lt_four`, `support_fullTwist` (Section 6), `support_unique`
   (`ExoticS4/Paper/PageEstimate/TraceSupport.lean`).
4. Done: `PageTrace.TraceClasses.act_eq_zero` and `act_sq_eq_zero` (Theorem C, with the
   support of trace classes on the constituents of the states as a field),
   `localizedModule_atPrime_subsingleton`, and the consequence
   `DGCat.residueTorOneAt_of_slot_class`: no first Tor group on the line `δ = −1` when the
   slot class is invertible and zero on `H⁰_δ`.
5. Done, without a truncation: `DGCat.barPageTwoClass_one_eq_zero_of_Hdeg` (the edge with
   cohomological conditions on the layers; a primitive is shortened one layer at a time) and
   `DGCat.residueTorOneAt_of_cohCorner`: if `H(Hom)` is in `h ≤ 0`, `q ≥ 0` and
   `H^{h,q}(L) = 0` for `h > n`, `q ≤ q₀`, the residue-field test in bidegree `(n − 1, q₀)`
   implies the vanishing of the first Tor group there
   (`ExoticS4/Paper/PageEstimate/ResidueEdgeCohomology.lean`).

Not formalized: Lemma A itself (it needs the state sum, not only the presentation), the
identification (H4), and the general positivity statement.

**Next hardest step.** Decide `Tor₂^A(κ, H¹_δ V(z, g_C)_o)` for the weight-one pass
`z = c_C ⊠ V_q ⊠ V_y`. This needs:

- the extensions of degree one between irreducibly labelled multicurves of the four-holed
  sphere, that is the degree-one part of the Bar-Natan category of `F × I` (dotted
  cobordisms modulo the local relations) between the simples: which saddles are nonzero on
  which isotypic summands;
- with it, `Hom^{δ=1}(L_μ, σ L_μ ⊗ z)` for `μ = γ_{(a,1)} ⊠ P`, `a ≥ 1`, from the cube of
  `σ L_μ ⊗ z` (four crossings at `a = 1`), and the action of `c_B`, which moves `a`;
- the length-one bar terms `Hom^{δ=1}(L_μ, L_ν) ⊗ Hom^{δ=0}(L_ν, σ L_μ ⊗ z)`. Theorem B
  kills the diagonal groups `Hom^{δ=0}(L_μ, σ L_μ ⊗ z)` only; the off-diagonal ones are the
  socles of the stacks and are not zero. With `M = 0` the first page gives `H¹_δ` of the trace
  as the cokernel of the two faces
  `⊕_{μ,ν} Hom^{δ=1}(L_μ, L_ν) ⊗ Hom^{δ=0}(L_ν, σ L_μ ⊗ z) → ⊕_μ Hom^{δ=1}(L_μ, σ L_μ ⊗ z)`.
  So the module is computable from the cubes once the saddle maps are known.

A nonzero `Tor₂` not cancelled from the rows `δ ≥ 2` contradicts Theorem X:11.1 for every
choice of bars. Independently, (H4) should be checked against the seam computation of
`W_B` in Proposition X:9.3 on the label `S_4(c_C)`, where this note predicts a class of
`δ = 0` in bidegree `± (4, −4)` killed by the node class.
