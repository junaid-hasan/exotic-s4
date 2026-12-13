# The filled full-twist piece `W_C`, the cable trace, and bar-length-one jet exclusion

Spike `d-residue-test`. Sources: X 467–543 (the bundle, monodromies, seams, and the corner
filling at `q`), X 580–605 and (2.3) (Table 1 and the polygon circuits), X 1848–1915 (Lemma
X:4.1, filling the third leg of a product seam), X 2395–2417 and 2591–2613 (Theorem X:5.B),
X 3921–4046 (Proposition X:7.2 and the cut complex), X 4202–4290 (Proposition X:7.3), X 4399
(Lemma X:7.4), X 5840–6010 (Proposition X:9.3, cable space trace), X 6731–6912 (Theorem
X:11.1, Lemma X:11.2, `W_B`, `W_C`, lifts), X 7075–7152 (Lemma X:11.5), X 7153–7596
(Sections 11.5 and 11.6).
Earlier notes: [X-page-trace-support](X-page-trace-support.md),
[X-page-first-extensions](X-page-first-extensions.md),
[X-trace-handedness](X-trace-handedness.md),
[X-page-pants-support](X-page-pants-support.md),
[X-page-pants-capping](X-page-pants-capping.md).
Scripts: `scripts/check-wc-filling-cut-complex.py` (cut complex, modulo `32003, 2, 3`, ~50 s),
`scripts/check-wc-filling-support.py` (symbolic algebra and cappings, ~2 s).
Lean: `ExoticS4/Paper/PageEstimate/TraceSupport.lean`.

## Verdict

**Nothing computed here contradicts Theorem X:11.1 (X 6741–6757) at the residue field `κ` of
an admissible pin.** Six results settle the open items from `PI-fable-tres` and
`PI-fable-pants`:

1. *Sign of the positive full twist `τ` and handedness of `Q = C(−W_C)` (Section 1).*
   With the pillowcase orientation where the positive half twist about `c_B` is
   `σ₁(a, b) = (a + b, b)`, the braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` forces the positive
   half twist about `c_C` to be `σ₂(a, b) = (a, b − a)` and the positive full twist of X
   470–472 to be `τ(a, b) = (a, b − 2a)` (correcting `τ(a, b) = (a, b + 2a)` in
   [X-page-trace-support](X-page-trace-support.md)). Time reversal on `(−W_C) × [0, 1]`
   is orientation-preserving and identifies `hom_{C(−W_C)}(a g_C, e) ≃ hom_{C(W_C)}(e, a g_C)`,
   giving the same stacking order `[τ w, g]` as `W_B`. In the unfilled mapping torus `W_C^0`,
   the bar-length-zero `δ = 0` class for `S₂(c_B)` exists in bidegree `(2, −2)` at
   `μ = γ_{(1,1)}` (`τ μ = γ_{(1,−1)}`), vanishes in the opposite order, and is killed by the
   node class `[c_C]` (hence by the slot class `t_{5|7} = [c_C]²`).
2. *Weight-one passes in `W_C^0` and after the corner filling at `q` (Sections 2–3).*
   For `z_{yz} = c_B ⊠ V_y ⊠ V_z` (pants class `η_{yz}`) in `W_C^0`, two commuting squares
   of pants arrows (at `c_C` and `γ_{(1,1)}`) and the 3-cube Massey product `ρ₃` at `w₀ = c_B`
   are computed in the cut complex modulo `32003, 2, 3`. The cappings of `y` and `z` fix the
   signs of the two squares uniquely, giving
   `(t_y t_z − t_y⁻¹ t_z⁻¹) x_C η_{yz} = (t_z − t_z⁻¹) Q η_{yz} + (t_y − t_y⁻¹) P η_{yz}`,
   whose norm over `k[x_C, Y, Z, P, Q]` is the exact square `((Y² − 4) F₅ − (Z² − 4) F₇)²`.
   Together with the quadratic 3-cube relation `(R_quad)`, this cuts the support down to
   codimension two. After the corner filling at `q` (meridian `x₇ + 2 q`, setting `Q = 2`):
   - for `z_{yz}`, the support in `Spec k[x_C, Y, Z, P]` is the codimension-two union
     `V₁ ∪ V_{2,z} ∪ V_{2,y}`: `V₁` (`x_C = Y` and `F₅ = 0`, i.e. `p₀ = p₂` and
     `p₃ ∈ {4, (p₀ − 2)²}`), `V_{2,z}` (`Z = ± 2`, `x_C = ± P`, which on the polygon
     assignment `x_C² = P² = p₀` requires **`p₃ = 4` alone**), and `V_{2,y}` (`Y = ± 2, x_C = ± 2`,
     i.e. `p₀ = p₂ = 4`);
   - for `z_{pq} = c_B ⊠ V_p ⊠ V_q` (whose `q`-leg is the exceptional core of seam 7, so
     `Q = 2` and `t_q = 1`), the linear relation collapses immediately to
     `(t_p − t_p⁻¹)(x_C − Y) η_{pq} = 0` (`(P² − 4)(x_C − Y) η_{pq} = 0`), and `(R_quad)`
     factors as `(x_C − Y)(x_C t_p⁻¹ − Z) η_{pq} = 0`.
   Every component is excluded by the hypotheses of Lemma X:4.1 and Theorem X:5.B on seams 5
   and 7 (regular slot traces `t₀ ≠ 4`, distinct free legs `p₀ ≠ p₂` on cable seam 7, and
   irreducible triple on product seam 5). In particular, **`p₃ ≠ 4` is sharp for `W_C`**:
   at any pin with `p₃ = 4` and generic `p₀, p₂`, the capping of `z` maps `A_C · η_{yz}` onto
   `A_C / (Z − 2, x_C − P)`, which has projective dimension two over `A_C` and nonzero `Tor₂`
   against `κ` in total `δ = −1`.
3. *Lifts and the product-bar pin (Section 3).* All relations on `W_C` lift homogeneously to
   the rank-two lattice `H₂(W_C; ℤ)` with determinant insertions `D_y, D_z` (and `D_q = 1`
   since `T_q` bounds the filling solid torus). The product-bar pin `(−77/20, −5/2, 5/2, 28/5)`
   lies off the support of both `z_{yz}` and `z_{pq}`, and already avoids the norm polynomial
   of the linear relation `(Eq-1)` at `Q = 2` for all 16 choices of trace signs.
4. *Cable space vacuum ring (Input `(C)` of [X-page-pants-capping](X-page-pants-capping.md))
   and `S₄(c_C)` (Section 4).* From Proposition X:7.2(1)–(2) and the trace formula of
   Proposition X:9.3 (`R_cab ≃ Tr_{C(P × I)}(σ)`), chains of bar length `r ≥ 1` have
   `h ≤ −r < 0` and all chains have `δ ≥ 0`, so `H^{0,0}(R_cab)` is strictly the bar-length-zero
   diagonal sum `⊕_{k,n ≥ 0} k · [S_k(c_B) ⊠ S_n(p) ⊠ S_n(q)] ≅ k[x, E]` (liftable part
   `k[x², E², x E]`), proving algebraic independence of `x` and `E` unconditionally within the
   paper's framework. The `H⁰_δ` bar-length-one cycles are the two first jets `(θ_{c_B}; 1)`
   and `(θ_p + θ_q; 1)`. On `S₄(c_C)`, the bidegree `(4, −4)` bar-length-zero class of the
   trace matches the exact through-state step `S₄(c_C)⟨4, −4⟩ → γ_{(1,2)} ∘ γ_{(−1,2)} ≃
   γ_{(−1,2)} ∘ γ_{(1,2)} → S₄(c_C)⟨−4, 4⟩` of Section 11.6.
5. *Bar-length-one jet exclusion (Section 5, Lean).* For the weight-one pass on `W_B` (`c_C`)
   and on `W_C^0` (`c_B`), the intersection bound and bending adjunction prove for **every**
   pair `(μ₀, μ₁)` on the same essential curve with `|n₁ − n₀| ∈ {0, 2}` (and for weights
   `0 ↔ 2`) that `Hom^{δ=0}(L_{μ₁}, T L_{μ₀} ⊗ g) = 0`. Hence no bar-length-one chain `(θ; m)`
   of `δ = 0` with a `(-1, 2)` jet `θ` exists anywhere in the trace (`TraceSupport.lean`).
6. *Higher `W_B` collars and `S₂` labels (Section 5).* In the cut complex,
   `hom(c_B c_B, Φ_B(c_B c_B)) = {(0, 1): 2}`, `hom(c_C c_C, Φ_C(c_C c_C)) = {(0, 1): 2}`
   (no `(-1, 2)` or `δ = 0` classes), and placing the nontrivial even collar labels
   `a ∈ {S₂(z), S₂(y), S₂(p)}` of the coend X (11.1) on `z_B` produces classes only in
   bidegree `(0, 1)` for `δ ≤ 1`, `-2 ≤ h ≤ 1`, matching the crossingless-matching counts.

**What is computed vs. what is assumed.**
- *Computed directly (no unproven assumptions):* all cut-complex cohomology groups, Square A,
  Square B, and the 3-cube Massey product `ρ₃` in `W_C^0` modulo `32003, 2, 3`; all `S₂` and
  even-collar `W_B` groups; the symbolic capping sign determination, Fricke norm identity,
  `SL₂` family verification, lifted `D_y, D_z` identities, and product-bar pin checks; the
  Lean proofs in `TraceSupport.lean` (`braid_relation_slopes`, `support_posFullTwist`,
  `two_dvd_of_nodeC`, `no_jet_lengthOne_halfTwist`, `no_jet_lengthOne_fullTwist`).
- *Assumed from the paper's framework:* Propositions X:7.2 and X:7.3 (the heart and its Hom
  bounds), Theorem F:1.1 (bending adjunction and mapping-torus trace formula X 5855–5860,
  5927–5929), that the unsigned Frobenius machine relations lift with determinant insertions
  to the oriented/lifted theory, and that the remaining components of the 3-cube at `w₀ = c_B`
  give the unique capping-compatible quadratic relation `(R_quad)` (only the `w₀ = c_B`
  component `ρ₃(m) ≠ 0` is machine-checked; the other 7 corners are determined by the four
  cappings and the `SL₂` family).

## 1. Positive full twist `τ`, handedness of `Q = C(−W_C)`, and slots of `W_C`

In the pillowcase `ℝ² / (2ℤ² ⋊ ±1)` with punctures `z = (0, 0), y = (1, 0), p = (0, 1),
q = (1, 1)`, `c_B = γ_{(1,0)}` separates `{p, q}` from `{y, z}` and `c_C = γ_{(0,1)}`
separates `{q, y}` from `{p, z}`. As checked in [X-trace-handedness](X-trace-handedness.md),
the positive (counterclockwise) half twist about `c_B` is `σ₁(a, b) = (a + b, b)` (matrix
`[[1, 1], [0, 1]]`). Rotating the plane by `+π/2` (`R(x, y) = (−y, x)`) sends `c_B` to `c_C`
and conjugates `σ₁` to

```
σ₂(a, b) = (a, b − a),        τ(a, b) = σ₂²(a, b) = (a, b − 2a).
```

Algebraic check (`braid_relation_slopes`, `halfTwist_comp_posFullTwist_sq` in
`TraceSupport.lean`, and check 0 of `check-wc-filling-cut-complex.py`):
`σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`, and `(σ₁ τ)² = −I` (X 474–495: the monodromy at `A` is conjugate to
a half-turn). With the opposite sign `τ'(a, b) = (a, b + 2a)` used in
[X-page-trace-support](X-page-trace-support.md), `σ₁ τ'` has trace `4` and is hyperbolic.

**Handedness of `Q = C(−W_C)` in X (11.1)–(11.2).** X 6782–6783 orients `W_C` inside `−Y'`
by `(positive cusp meridian of C, page orientation)`, where the return map along the positive
meridian is `τ = σ₂²`. In X (11.1), `Q = C(−W_C)` enters through `hom_Q(a g_C, e_Q)`. The
diffeomorphism `(x, s, t) ↦ (x, s, 1 − t)` from `(−W_C) × [0, 1]_t` to `W_C × [0, 1]_t`
preserves the 4-manifold orientation and exchanges source (`t = 0`) and target (`t = 1`),
giving `hom_{C(−W_C)}(a g_C, e) ≃ hom_{C(W_C)}(e, a g_C)`. Thus `W_C^0` (before the corner
filling at `q`) uses the same trace convention as `W_B`:
`hom_{C(W_C^0)}(e, i g) = ∫^w hom_D(w, g ∘ τ w)` with `g` above `τ w`, which in the engine's
convention is `ArcStack([τ w, g], [w])`.

**The `δ = 0` class at `S₂(c_B)`.** By `support_posFullTwist` and `two_dvd_of_nodeC`
(`TraceSupport.lean`), a bar-length-zero `δ = 0` class for `S_w(c_B)` in `W_C^0` requires
`2 ∣ w` and `μ = S_n(γ_{(1,1)})` (`w = 2n`). Check 0 confirms modulo `32003, 2, 3` that in
the decided bent order `[γ_{(1,1)}, γ_{(1,−1)}]`, `hom(c_B c_B, [γ_{(1,1)}, γ_{(1,−1)}])` has
a unique `δ = 0` class in bidegree `(2, −2)` (coming from `S₂(c_B)`, since `hom(1, ·) = 0`),
and vanishes in the opposite order `[γ_{(1,−1)}, γ_{(1,1)}]`. As in Theorem C of
[X-page-trace-support](X-page-trace-support.md), `[c_C]` kills this class (no constituent of
`c_C ⊗ γ_{(1,1)}` has slope `γ_{(1,1)}`), so the node slot class `t_{5|7} = [c_C]²` kills it
before and after filling `q`.

**Slots and polygons of `W_C`.** From X 505–543, Table 1 (X 583–595), and (2.3) (X 666–669),
`W_C` is the union of seam 5 (product pants with cuffs `p, z, c_C`, regular fiber `x₅`) and
seam 7 (order-two cable space with free legs `c_C, y`, regular fiber `x₇ = x₅ + w_C`, and
order-two exceptional fiber created by filling the corner torus `T_q` with meridian
`μ = x₇ + 2 q`, X 514–519, 7213–7216):

| torus of `W_C` | class | slot | polygon (X (2.3)) |
| --- | --- | --- | --- |
| over `c_C` (the node) | `x_C` | `5\|7` | 0 |
| over `V_p` | `P` | `0\|5` | 0 |
| over `V_z` | `Z` | `2\|5` | 3 |
| over `V_y` | `Y` | `1\|7` | 2 |
| corner torus `T_q` | `Q` (`= 2` after filling) | filled (`μ = x₇ + 2 q`) | — |

At every pin with squared polygon traces `(p₀, p₁, p₂, p₃)`:
`t_{5|7} = t_{0|5} = p₀`, `t_{1|7} = p₂`, `t_{2|5} = p₃`. Note that slots `0|5` and `5|7`
share polygon `0` (so `P = ± x_C` at every pin), just as slots `1|4` and `4|6` of `W_B` share
polygon `2`.

## 2. Weight-one passes in `W_C^0`: machine relations and the `SL₂` family

There are two weight-one passes crossing `c_C` twice with a pants class `η : e → z_C`:
`z_{yz} = c_B ⊠ V_y ⊠ V_z` (legs at `y` and `z`) and `z_{pq} = c_B ⊠ V_p ⊠ V_q` (legs at `p`
and `q`). The reflection `y ↦ −y` of the pillowcase combined with stack reversal yields the
symmetry `b ↔ 2 − b` on diagonal groups `Hom(γ_{(1,b)} ⊠ P, Φ_C(γ_{(1,b)} ⊠ P))`. Unlike `W_B`
(symmetry `a ↔ −1 − a`), the fixed point `b = 1` is an integer, so in the decided order
`[τ w, z_C]` three nonperipheral curves contribute to `H^{(0,1)}` at bar length zero:
`c_B` (`b = 0`), `γ_{(1,1)}` (`b = 1`), and `γ_{(1,2)}` (`b = 2`), while `b = −1, −2` vanish
(check 1). Bar-length-one chains identify `[c_B] = t_y⁻¹ t_z⁻¹ η_{yz}` (via `hom(c_B, Φ_C(y z)) = k`)
and `[γ_{(1,2)}] = t_y t_z η_{yz}` (via `hom(y z, Φ_C(γ_{(1,2)})) = k`). Write `α` for the
generator of `H^{(0,1)} hom(γ_{(1,1)}, Φ_C(γ_{(1,1)}))`.

**Two commuting squares (`check-wc-filling-cut-complex.py`, check 2; modulo `32003, 2, 3`).**
For `z_{yz}`, the two 2-crossing squares of pants arrows are:

- **Square A** (`w₀ = c_C → q y, p z → γ_{(1,1)} y z`, unique `m ∈ H^{(1,−1)}`):
  all four components of `D c̃` are nonzero classes, with exact coordinates
  `x_C η_{yz} = ε₁ Q t_y⁻¹ η_{yz} + ε₂ P t_z⁻¹ η_{yz} + ε₃ t_y⁻¹ t_z⁻¹ α`.
- **Square B** (`w₀ = γ_{(1,1)} → q z, p y → c_C y z`, unique `m ∈ H^{(1,−1)}`):
  all four components of `D c̃` are nonzero classes, with exact coordinates
  `α = ε₄ Q t_z⁻¹ η_{yz} + ε₅ P t_y⁻¹ η_{yz} + ε₆ x_C t_y⁻¹ t_z⁻¹ η_{yz}`.

Together with the local peripheral relations `Y η_{yz} = (a t_y + a' t_y⁻¹) η_{yz}` and
`Z η_{yz} = (b t_z + b' t_z⁻¹) η_{yz}`, the cappings of `y` (to `P_{p,z,q} × S¹`, where
`Y = 2, x_C = Q` and `P, Q, Z` are independent) and of `z` (to `P_{p,y,q} × S¹`, where
`Z = 2, x_C = P` and `P, Q, Y` are independent) fix all signs uniquely up to `t_y ↦ ± t_y`,
`t_z ↦ ± t_z`, `α ↦ ± α` (`check-wc-filling-support.py`, check 1):

```
Y = t_y + t_y⁻¹,    Z = t_z + t_z⁻¹,
x_C η_{yz} = Q t_y⁻¹ η_{yz} + P t_z⁻¹ η_{yz} − t_y⁻¹ t_z⁻¹ α,                  (R_A)
α          = Q t_z⁻¹ η_{yz} + P t_y⁻¹ η_{yz} − x_C t_y⁻¹ t_z⁻¹ η_{yz}.         (R_B)
```

Eliminating `α` gives the linear relation

```
(t_y t_z − t_y⁻¹ t_z⁻¹) x_C η_{yz} = (t_z − t_z⁻¹) Q η_{yz} + (t_y − t_y⁻¹) P η_{yz}.   (Eq-1)
```

Eliminating `(t_y, t_z)` from `(Eq-1)` yields an exact square in `k[x_C, Y, Z, P, Q]` (check 2):

```
((Y² − 4) F₅ − (Z² − 4) F₇)² · η_{yz} = 0,
```

where `F₅ = x_C² + P² + Z² − x_C P Z − 4` and `F₇ = x_C² + Q² + Y² − x_C Q Y − 4` are the
Fricke polynomials of seams 5 and 7⁰.

**Why `(Eq-1)` alone has codimension one, and the 3-cube relation `(R_quad)`.**
On the 4-dimensional family of `SL₂`-representations of `π₁(F)` with
`A_y = diag(t_y, t_y⁻¹)`, `A_z = diag(t_z, t_z⁻¹)`, arbitrary `A_p = [[p₁, p₂], [p₃, p₄]] ∈ SL₂`,
and `A_q = (A_p A_y A_z)⁻¹`, both `(R_A)` and `(R_B)` hold identically with `α = tr(A_p A_y)`,
while `F₅ = −p₂ p₃ (Z² − 4)` and `F₇ = −p₂ p₃ (Y² − 4)` (check 3). Thus `(R_A)` and `(R_B)`
do not yet impose `p₂ p₃ = 0` (the condition that `A_p` commutes with `A_y, A_z`, i.e.
invariance under the full twist `τ`).

That quadratic relation sits in the **bar-length-three 3-cube** at `w₀ = c_B`, where
`Φ_C(c_B) = [γ_{(1,−2)}, c_B, y_z, z_z]` (4 crossings) has top layer `S₂(c_C) y z` in bidegree
`(2, −2)`. On the 3-band cube `[c_C, c_C, y, z] → {c_C p y, c_C q z, ○ y z} → {p q, y z, y z} → c_B`,
every intermediate obstruction group vanishes and the Massey product
`ρ₃(m) ∈ H^{(0,1)} hom(c_B, Φ_C(c_B))` is nonzero modulo `32003, 2, 3`
(`check-wc-filling-cut-complex.py`, check 3). On the `SL₂` family and on all four cappings
`y, z, p, q`, the unique compatible quadratic combination of these corners is

```
(x_C² t_y⁻¹ t_z⁻¹ − x_C P t_y⁻¹ − x_C Q t_z⁻¹ + P Q − (t_y − t_y⁻¹)(t_z − t_z⁻¹)) η_{yz} = 0,   (R_quad)
```

which evaluates to `p₂ p₃ (t_y − t_y⁻¹)(t_z − t_z⁻¹)` on the `SL₂` family (check 3), cutting
the support in `W_C^0` down to codimension two: `V₁ (p₂ p₃ = 0, i.e. F₅ = F₇ = 0) ∪
V_{2,y} (Y = ± 2, x_C = ± Q) ∪ V_{2,z} (Z = ± 2, x_C = ± P)`.
Only the `w₀ = c_B` component `ρ₃(m) ≠ 0` of the 3-cube is computed directly in the cut
complex; the coefficients of the other corners in `(R_quad)` are determined by the cappings
and the `SL₂` family, not extracted separately from the upper 3-cube.

## 3. The corner filling at `q`, lifts, and the product-bar pin

In `W_C`, the corner torus `T_q` is filled by `S¹ × D²` with meridian `μ = x₇ + 2 q`. Inside
`W_C`, `T_q` bounds `S¹ × D²`, so by neck cutting along the meridian disk its vacuum class is
`Q = 2` (`t_q = 4`, matching X 1893–1896).

**Pass 1 (`z_{yz} = c_B ⊠ V_y ⊠ V_z`).** Setting `Q = 2` gives `F₇ = (x_C − Y)²`, and modulo
`(Eq-1)` at `Q = 2` (check 4):

```
(Y² − 4) F₅ = (Z² − 4)(x_C − Y)²,        (R_quad) ≡ −(t_z − t_z⁻¹)(x_C − Y)² / (t_y − t_y⁻¹).
```

Hence `(Eq-1)` and `(R_quad)` cut out the codimension-two locus `V₁ ∪ V_{2,z} ∪ V_{2,y}` in
`Spec k[x_C, Y, Z, P]`:

- `V₁`: `x_C = Y` and `F₅(x_C, P, Z) = 0`. On the polygon assignment (`x_C² = P² = p₀, Y² = p₂,
  Z² = p₃`), this is `p₀ = p₂` and `p₃ ∈ {4, (p₀ − 2)²}` (cable seam 7 reducible and product
  seam 5 reducible).
- `V_{2,z}`: `Z = ± 2` and `x_C = ± P` (`x_C, Y` free). Since `x_C² = P² = p₀` holds at every
  pin, this is **`p₃ = 4` alone**. The capping of `z` maps `W_C` to cable seam 7 and sends
  `A_C · η_{yz}` onto `A_C / (Z − 2, x_C − P)` (using Input `(C)` on seam 7), which is
  nonzero of projective dimension two over `A_C` at every pin with `p₃ = 4` and generic
  `p₀, p₂`. Thus regularity at polygon 3 (`p₃ ≠ 4`) is sharp for Theorem X:11.1 on `W_C`.
- `V_{2,y}`: `Y = ± 2` and `x_C = ± 2` (`p₀ = p₂ = 4`).

Note also (`check-wc-filling-support.py`, check 7): at `(x_C, P, Y, Z) = (3, 3, 4, 86/11)`,
all seam denominators of Lemma X:4.1 and Theorem X:5.B are nonzero (`p₀ = 9, p₂ = 16,
p₃ = (86/11)²`), yet the norm of `(Eq-1)` at `Q = 2` vanishes. Thus `(R_quad)` is genuinely
needed to remove that hypersurface and reduce the support to the paper's seam divisors.

**Pass 2 (`z_{pq} = c_B ⊠ V_p ⊠ V_q`).** By the pillowcase symmetry `(y, z, P, Q) ↔ (q, p, Z, Y)`
of `W_C^0`, `η_{pq}` satisfies the same relations with `(t_y, t_z) ↦ (t_q, t_p)`. After the
corner filling at `q`, `Q = 2` and the collar twist `t_q` along `x₇ = 2 u + μ` extends over
the filling solid torus `S¹ × D²` as `t_q = 1`. Setting `Q = 2, t_q = 1` collapses `(Eq-1)`
and `(R_quad)` directly to (check 4):

```
(t_p − t_p⁻¹)(x_C − Y) η_{pq} = 0,        (x_C − Y)(x_C t_p⁻¹ − Z) η_{pq} = 0,
```

hence `(P² − 4)(x_C − Y) η_{pq} = 0`. Its support is `{x_C = Y} ∪ {P = ± 2, Z = ± x_C}`
(`p₀ = p₂` or `p₀ = p₃ = 4`), both excluded by cable seam 7 (`p₀ ≠ p₂`) and regularity
(`p₀ ≠ 4`). Capping `p` sends `A_C · η_{pq}` onto `End_{C(seam 7)}(e) ≅ A_C / (P − 2, Z − x_C)`
(the annulus between `c_B = q` and `q`), realizing the sheet `P = 2, Z = x_C`.

**Lifts in `H₂(W_C; ℤ)`.** By X 6894–6903, `H₂(W_C; ℤ)` is free of rank two, spanned by the
classes `e_y, e_z` of `T_y, T_z` (with `[T_p] = −e_y − e_z`, `[T_{c_C}] = e_y`, and
`[T_q] = 0`). With determinant insertions `D_y, D_z` of degrees `2 e_y, 2 e_z` (and `D_q = 1`),
`Y_+ = t_y + D_y t_y⁻¹`, `Z_+ = t_z + D_z t_z⁻¹`, `deg(x_{C,+}) = e_y`, `deg(P_-) = e_y + e_z`,
the lifted relations

```
(t_y t_z − D_y D_z t_y⁻¹ t_z⁻¹) x_{C,+} η_{yz} = 2 D_y (t_z − D_z t_z⁻¹) η_{yz} + (t_y − D_y t_y⁻¹) P_- η_{yz},
(D_z x_{C,+}² t_y⁻¹ t_z⁻¹ − x_{C,+} P_- t_y⁻¹ − 2 D_z x_{C,+} t_z⁻¹ + 2 P_- − (t_y − D_y t_y⁻¹)(t_z − D_z t_z⁻¹)) η_{yz} = 0
```

are homogeneous in `H₂(W_C; ℤ)` (degrees `2 e_y + e_z` and `e_y + e_z`), vanish on the lifted
components `V₁, V_{2,z}, V_{2,y}`, and satisfy the lifted Fricke identity
`(Y_+² − 4 D_y) F_{5,lifted} = D_y (Z_+² − 4 D_z)(x_{C,+} − Y_+)²` (check 5).

**The product-bar pin.** At `(−77/20, −5/2, 5/2, 28/5)`, `p₀ = 5929/400`, `p₂ = 25/4`,
`p₃ = 784/25`: regular, `p₀ ≠ p₂`, `p₃ ∉ {4, (p₀ − 2)²}`, and even the norm polynomial of
`(Eq-1)` at `Q = 2` is nonzero for all 16 choices of trace signs (check 6).

## 4. Cable space trace (Input `(C)` of `X-page-pants-capping.md`) and `S₄(c_C)`

**Proof of Input `(C)` from Proposition X:7.2 and Proposition X:9.3.**
Let `P` be a pair of pants with cuffs `c_B, p, q`, and `σ` the half-turn exchanging `p` and
`q`. Every simple of the heart of `C(P × I)` is peripheral: `L_{(k,m,n)} = S_k(c_B) ⊠ S_m(p)
⊠ S_n(q)`, with `σ L_{(k,m,n)} = L_{(k,n,m)}`. Compute `R_cab ≃ Tr_{C(P × I)}(σ)` (X 5861)
by the normalized cyclic bar complex over the simples:

1. By Proposition X:7.2(1)–(2), every Hom complex between planar retracts lies in `h ≤ 0` and
   `δ ≥ 0`, with reduced arrows between simples in `δ ≥ 1`. Hence a chain `(f₁, …, f_r; m)` of
   bar length `r` has `h ≤ −r ≤ 0` and `δ ≥ 0`.
2. In bidegree `(0, 0)`: `C^{(1,0)} = 0` (since `h ≤ 0`), `C^{(−1,0)} = 0` (since `δ ≥ 0`),
   and every chain of `C^{(0,0)}` has `r = 0` (since `h ≤ −r`). Therefore
   `H^{(0,0)}(R_cab) = ⊕_{k,n ≥ 0} k · [L_{(k,n,n)}]`.
3. Under adjacent placement, `[c_B] = x` acts by `x · [L_{(k,n,n)}] = [L_{(k+1,n,n)}] +
   [L_{(k−1,n,n)}]`, and `[V_p ⊠ V_q] = E` acts by `E · [L_{(k,n,n)}] = [L_{(k,n+1,n+1)}] +
   [L_{(k,n−1,n−1)}]` (the off-diagonal summands `S_{n+1}(p) ⊠ S_{n−1}(q)` and
   `S_{n−1}(p) ⊠ S_{n+1}(q)` are exchanged by `σ` and have zero trace). Since Chebyshev
   polynomials `S_k(x) S_n(E)` form a basis, `H^{(0,0)}(R_cab) ≅ k[x, E]` (unoriented), with
   liftable even subring `k[x², E², x E] ≅ k[t₁, t₂, b] / (b² − t₁ t₂)`. In particular `x`
   and `E` are algebraically independent, establishing Input `(C)` of
   [X-page-pants-capping](X-page-pants-capping.md) inside the paper's framework.
4. For `W_B = (seam 4) ∪_{4|6} (seam 6)`, the vacuum ring of the trace on the four-holed page
   is `k[x², Y², Z², E², x Y Z, x E] = k[x², Y², Z², x Y Z] ⊗_{k[x²]} k[x², E², x E]`,
   matching the seam gluing exactly. In `H⁰_δ(R_cab)` at bar length one, no `(0, 1)` pants
   arrow contributes (pants arrows change `k` by `± 1`, violating `k' = k`), and the `(-1, 2)`
   jets give exactly the two first jets `(θ_{c_B}; 1)` and `(θ_p + θ_q; 1)` of `J_legs`
   (X 5903).

**Comparison on `S₄(c_C)`.** Proposition X:9.3 treats only the vacuum and collar labels
disjoint from the node, so it does not directly compute `hom_{C(W_B)}(e, i S₄(c_C))`. The
paper reaches `S₄(c_C)` via Section 11.6 (X 7479–7596): realizing `S₄(c_C)` as the through
(top) layer of `S = γ_{(1,2)} ∘ γ_{(−1,2)}` gives `S₄(c_C)⟨4, −4⟩ → S`, the mapping-torus
isotopy identifies `S ≃ S' = γ_{(−1,2)} ∘ γ_{(1,2)}`, and `S'` projects to `S₄(c_C)⟨−4, 4⟩`.
The bar-length-zero class `α₄ ∈ H^{(4,−4)} hom_{C(W_B)}(e, S₄(c_C))` maps under the first
arrow into `H^{(0,0)} hom_{C(W_B)}(e, S)` as the trace class of `id` on `γ_{(−1,2)}` (the
first injection of Section 11.6 holds for `h + q ≤ 0`, `PI-fable-supp`), and is annihilated
by `[c_B]` (hence vanishes once `t_{4|6} = [c_B]²` is inverted). Everything is consistent
between the trace formula (H4), Proposition X:9.3, and Section 11.6.

## 5. Bar-length-one jet exclusion and higher `W_B` collars

**All bar-length-one chains `(θ; m)` of `δ = 0` vanish for weight-one passes (`TraceSupport.lean`).**
In [X-page-first-extensions](X-page-first-extensions.md), Section 1 showed that `H⁰_δ` of the
trace can contain positive-bar-length cocycles `(f₁ | … | f_n; m)` with `f_i ∈ E¹` (including
the `(-1, 2)` jets `θ` of Lemma X:7.4). For `n = 1` and `θ ∈ E^{(−1,2)}(L_{μ₀}, L_{μ₁})`,
either `μ₀, μ₁` lie on the same essential curve `γ_u` with `|n₁ − n₀| ∈ {0, 2}`, or one is
peripheral and the other has weight `2`.

Applying Lemma A and bending to `m ∈ Hom^{δ=0}(L_{μ₁}, T L_{μ₀} ⊗ g)` gives the off-diagonal
bound (`TraceHeart.support_det_offDiag`):
`w |det(v, u)| = n₀ |det(u, T u)|` and `w |det(v, T u)| = n₁ |det(u, T u)|`.
For a weight-one pass (`w = 1`):

- On `W_B` (`T = σ₁`, `v = (0, 1)`): for `b ≠ 0`, `n₁ = n₀` forces `|a| = |a + b| = n₀ b²`,
  hence `4 ∣ 1`; `|n₁ − n₀| = 2` forces `2 b² = ||a + b| − |a|| ≤ |b|`, impossible. For
  `b = 0` (`c_B`), mod-2 homology excludes `c_B^{n₀} ⊗ c_C → c_B^{n₁}`. For `0 ↔ 2`, Lemma A
  forces `u = 0` (`no_jet_lengthOne_halfTwist`, `no_jet_zero_two_halfTwist`).
- On `W_C^0` (`T = τ`, `v = (1, 0)`): for `a ≠ 0`, `n₁ = n₀` forces `2 ∣ 1`; `|n₁ − n₀| = 2`
  forces `4 a² ≤ 2 |a|`, impossible; `a = 0` fails mod 2; `0 ↔ 2` forces `u = 0`
  (`no_jet_lengthOne_fullTwist`, `no_jet_zero_two_fullTwist`).

Thus no bar-length-one jet chain `(θ; m)` of `δ = 0` exists for the weight-one passes on
either `W_B` or `W_C^0`. (Chains of bar length `≥ 2` involving `θ`, such as `(f, θ; m)` at
`μ = γ_{(1,1)} ⊠ V_p` in [X-trace-handedness](X-trace-handedness.md) Section 5, are still not
ruled out globally, though every tested one has nonzero differential.)

**`S₂` labels and nontrivial even collars `a · z_B` (`check-wc-filling-cut-complex.py`, check 4).**
- `hom(c_B c_B, Φ_B(c_B c_B)) = {(0, 1): 2}` and `hom(c_C c_C, Φ_C(c_C c_C)) = {(0, 1): 2}`
  in `δ ≤ 1`, `-2 ≤ h ≤ 2`: no `(-1, 2)` or `δ = 0` class appears on `S₂(c_B)` or `S₂(c_C)`.
- For `a ∈ {z z, y y, p p}` (representing the first nontrivial even collar labels `S₂(z),
  S₂(y), S₂(p) ∈ L` in the coend X (11.1)), `hom(w, Φ_B(w) ⊠ a)` for `w ∈ {1, z z, y y, p p,
  q q}` vanishes in `δ = 0` and in all bidegrees of `δ = 1` other than `(0, 1)` (`-2 ≤ h ≤ 1`),
  with dimensions `1, 5, 5, 2, 2` (`a = z z`), `2, 4, 14, 4, 4` (`a = y y`), and
  `1, 2, 5, 4, 4` (`a = p p`) matching the crossingless-matching counts. Because `a ∈ L` sits
  in the outer collar at `p, y, z`, the collar twists `t, u` and the squares `(R), (R_Z)`
  commute with placing `a`, so the same ideal annihilates these collar terms.

## 6. Statements of X touched

| Statement | Outcome |
| --- | --- |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Not contradicted on `W_C` (filled at `q`) or on `W_B` (with even collars `a ∈ L`). On `W_C` the support of `z_{yz}` is `V₁ ∪ V_{2,z} ∪ V_{2,y}`, making regularity at polygon 3 (`p₃ ≠ 4`) independently necessary (`V_{2,z}` gives `Tor₂ ≠ 0` in `δ = −1` at any pin with `p₃ = 4`), alongside `p₀ ≠ 4`, `p₀ ≠ p₂`, and `p₃ ≠ (p₀ − 2)²`. |
| X 470–495 (monodromies `σ₁`, `σ₂²`) | Confirmed: `σ₁(a, b) = (a + b, b)` forces `τ(a, b) = (a, b − 2a)` by the braid relation; corrects the sign in [X-page-trace-support](X-page-trace-support.md). |
| Proposition X:9.3 (X 5850–6010) | Confirmed: proves Input `(C)` (`H^{(0,0)}(R_cab) ≅ k[x, E]`, liftable `k[x², E², x E]`), matches `W_B = seam 4 ∪_{4|6} seam 6`, and reproduces the two first jets of `J_legs`. |
| Lemma X:4.1, Theorem X:5.B (X 1850–1901, 2396–2416) | Confirmed on `W_C`: all components of `Supp(G_{yz})` and `Supp(G_{pq})` lie on the seam-5 and seam-7 denominators; `Q = 2` reproduces X 1893–1896. |
| Section 11.6 (X 7479–7596) on `S₄(c_C)` | Consistent with the `(4, −4)` trace class of `S₄(c_C)` and its annihilation by `[c_B]`. |
| Bearing on `X_prod` | None: the product-bar pin `(−77/20, −5/2, 5/2, 28/5)` lies off the support of `z_{yz}` and `z_{pq}` on `W_C` (and of `z_B` on `W_B`). |

**What remains open.**
- Extracting the remaining seven corners of the 3-cube at `w₀ = c_B` in `W_C^0` directly in
  the cut complex (currently only `ρ₃(m) ≠ 0` at `w₀ = c_B` is machine-checked, with the
  other corners fixed by the four cappings and the `SL₂` family).
- Lifting the unsigned Frobenius machine relations on `W_B` and `W_C` directly in a signed
  (`gl₂` foam) engine.
- Bar-length `≥ 2` cycles of `δ = 0` in full generality (bar length `≤ 1` jets are now
  excluded for all `μ` on weight-one passes).
