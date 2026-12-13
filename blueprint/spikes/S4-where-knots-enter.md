# Where the proof of the detection theorem in Paper X uses the knots

Sources: Paper X, Sections 2–6, 8, 10, 13–15 (especially Proposition 3.2 at X 1153–1313, Proposition 3.3 at X 1327–1414, Proposition 3.4 at X 1456–1629, Lemma 4.1 at X 1856–1961, Sections 5.1–5.7 at X 1984–3098, Sections 6.1–6.6 at X 3122–3792, Sections 8.5–8.6 at X 5250–5721, Section 10.1 at X 6031–6177, Section 10.4 at X 6359–6523, Section 13 at X 7954–8180). Earlier notes: [X-product-bar](X-product-bar.md), [X-twisted-unknot-family](X-twisted-unknot-family.md), [X-product-bar-sections-7-12](X-product-bar-sections-7-12.md). Lean: [`ProductBar.lean`](../../ExoticS4/Spikes/ProductBar.lean), [`ProductBarAffine.lean`](../../ExoticS4/Spikes/ProductBarAffine.lean), [`ProductBarFuchsian.lean`](../../ExoticS4/Spikes/ProductBarFuchsian.lean), [`ProductBarPin.lean`](../../ExoticS4/Spikes/ProductBarPin.lean), [`ProductBarPoles.lean`](../../ExoticS4/Spikes/ProductBarPoles.lean), [`ProductBarPages.lean`](../../ExoticS4/Spikes/ProductBarPages.lean), [`ChartGeneric.lean`](../../ExoticS4/Spikes/ChartGeneric.lean), [`ProductBarJacobian.lean`](../../ExoticS4/Spikes/ProductBarJacobian.lean). Ledger rows: `PI-fable-prodbar`, `PI-fable-prodbara`, `PI-fable-charts`, `PI-h-where-knots-enter`, `PI-h-where-knots-entera`.

## Verdict

We check every step of Sections 3, 5, 6, 8, and 10 of Paper X (including the previously unchecked transcendence conditions of Proposition 3.4 and Sections 5.2–6.3 line by line) against the knot-free homotopy four-sphere $Z_{\mathrm{prod}}$ built by placing the product bar $S^1 \times \Sigma_{1,1} \times I$ in all three handle-bar positions `03`, `12`, `45` (X 624–632, 712).

1. **No step of the proof of Theorem 1.2 (torus detection, one colour in characteristic zero, X 8156–8180) genuinely needs the knots.** Every bar-dependent hypothesis in Sections 2, 3, 4, 5, 6, 8, and 10 that enters Theorem 1.2 holds for $Z_{\mathrm{prod}}$ at the generic point of the four-dimensional matched character variety $V_4$ (or at an algebraically independent real Fuchsian point of $V_4(\mathbb{R})$), using unstabilized genus-two Heegaard surfaces parallel to $\partial H$ on all three bars.
2. **Two new discrepancies with the text of Paper X appear when bars `03` and `12` are product bars** (in addition to the previously recorded failure of $\mathbb{P}^1$-rigidity in Proposition 3.2(2) and the coordinate-independence sentence at X 5520–5521):
   - **Proposition 3.4 on unstabilized bar `03` (X 1471–1475, 1619–1629, `PI-h-where-knots-enter`).** Because polygon `0` carries both the first self circle and the external circle of bar `03` (X (2.3)), the unstabilized theta-graph cuff traces $(x, y, z')$ on bar `03` satisfy $x^2 + y^2 + (z')^2 - x y z' - 2 = x$, so they have transcendence degree $2$ rather than $3$ and their squares lie on a proper hypersurface $H_{03} \subset \mathbb{A}^3$. Thus the algebraic-independence proof of X 1625–1628 fails for bar `03`, and Proposition 3.4(3) (meeting an arbitrary nonempty Zariski open subset of $\mathbb{A}^3$) fails without stabilization. **However**, Proposition 3.4(1) and (2) (transcendence of all three cuff traces and multiplicative independence of the three eigenvalue ratios modulo algebraic constants, in characteristic $0$ and every odd characteristic $\ell$) **still hold without stabilization** (proved below via the $(\mathbb{Z}/2)^3$ Galois action on $\Delta_1 = x^2 - 4$, $\Delta_2 = y^2 - 4$, $\Delta_3 = (z')^2 - 4$), every denominator actually used in Lemma 4.1 and Theorem 5.B is nonzero on $H_{03}$, and stabilizing bar `03` by X 1489–1618 with one zone and no cycles recovers Proposition 3.4(3) verbatim.
   - **Lemma 10.1's unsquared $X$-formula and Theorem 10.6 Part 2 (X 6098–6099, 6122–6123, 6361–6365, 6384–6394, `PI-h-where-knots-entera`).** On three product bars, simultaneous negation of the $\mathrm{SL}_2$-lifts of $a_{12}$ and $a_{45}$ preserves every projective representation and every squared trace while negating $X = \operatorname{tr} a_{12}$ (proved in Lean: `ProductBar.not_exists_sqTrace_formula_X`), and $t_2 = X^2$ is not a square in $\overline{k}(V_4 / \sigma) \supset A_{00}$. Hence $X$ is **not** expressible in ordinary exterior squared readings (in the knot case, X 6122–6123 uses the fixed knot meridian trace $C$ on bar `12` to extract $X = (XYC)/(YC)$). Consequently, in Theorem 10.6 Part 2, $H^{0,0} V_0 = A_{00}[b/x]/((b/x)^2 - t_2)$ is the integral domain of the double cover $V_4 \to V_4/\sigma$, and $\ker \partial | H^{0,0} N_f = k$ is one-dimensional (no nonconstant horizontal cable profile $v = b/(xX)$). **This does not affect Theorem 1.2**: Theorem 13.1 and the proof of Theorem 1.2 consume only Part 1 of Theorem 10.6 ($N, N_f$ in $\delta \ge 0$, injection $A_f \hookrightarrow H^0_\delta N_f$ in the positive seam-volume sector $u = 1$, and $d(x^2) \neq 0$ on $V_4/\sigma$), all of which hold verbatim.
3. **Where the knots genuinely enter the two-paper argument.** The knots $K(p_1), K(p_2)$ are genuinely used only in the apparatus for the connected-sum monoid `[M]` (multi-colour collisions and horizontal profiles): (a) $\mathbb{P}^1$-rigidity (Proposition 3.2(2)) in the affine residue test for colliding weights in Theorem 5.A; (b) satellite companion braid-axis Galois orbits (Lemma 3.1, Proposition 3.3(3)); (c) fixing the knot meridian trace $C$ on bar `12` to express $X \in A_{00}$ and split the $2^{|I|}$-dimensional horizontal cable profile space in Theorem 10.6 Part 2 and Sections 14–15; and (d) producing the infinite family $X_{p_{i1}, p_{i2}}$.

---

## 1. Master table: every place the bars enter in Paper X

Sections 7 (annular heart), 9 (cable space), 11 (page estimate on $O$), 12 (four-holed page), 13 (changing seam algebras), and the proof of Theorem 1.2 (X 8156–8180) do not mention the bars or knots. The table below lists every passage in Sections 2–6, 8, and 10 where the handle bars enter.

| Paper lines | Statement / step | What it needs from the bars | Satisfied by three product bars? | Proof / Lean reference |
| --- | --- | --- | --- | --- |
| X 624–656, 716–907 | Sec. 2.2–2.4, Thm. 2.2, Prop. 2.3 | Genus-two boundary marking; two self circles normally generate $\pi_1 H$. | **Yes** (stated explicitly at X 720–721, 819–820). | $Z_{\mathrm{prod}}$ is a smooth oriented homotopy $S^4$. |
| X 926–1116 | Sec. 3.1–3.2, Lem. 3.1 | Satellite $K(p)$, braid-axis trace, double-twist curve $(c, h)$ of genus $\|n\| - 1$ with $h \not\equiv 0$. | **N/A** (product bar has $h = H' = 1$ with $c, C$ free; Lem. 3.1 is for `[M]` only). | `ProductBar.ext_conj_long`, `ProductBar.fuchsianPinData`. |
| X 1117–1159 | Prop. 3.2(1) | Matched representations; Zariski-dense image on every constituent; smooth chart with $dx, dy, dX, dY \neq 0$; $x, y, X, Y$ algebraically independent. | **Yes** on the smooth geometrically integral fourfold $V_4$ (and $V_4/\sigma$), where $x, y, X, Y$ are free coordinates. | Sec. 2.1 below; rational point in `ProductBarPin.lean` (`fuchsianPinData`, `fuchsianRep_dense`). |
| X 1160–1163 | Prop. 3.2(2) ($\mathbb{P}^1$ form) | Regular family on any nonempty open of $\mathbb{P}^1$ through the pin is constant. | **No** (4-punctured rational family). **Not used in Thm. 1.2** (only in colliding-weight affine residue test for `[M]`). | `ProductBar.not_externalRigid`, `ProductBar.fuchsianPinData_not_rigid` (`PI-fable-prodbar`). |
| X 2206–2207, 1164–1165 | Prop. 3.2(2) ($\mathbb{A}^1$ form) & Prop. 3.2(3) | Regular family on $\mathbb{A}^1$ through the pin is constant (char 0 and odd char $\ell$). | **Yes** at every `AffineGeneric` point, including the generic point of $V_4$ (char $0$ and every odd char $\ell$) and an algebraically independent real Fuchsian point of $V_4(\mathbb{R})$. | `ProductBar.externalAffineRigid`, `ProductBar.affineGeneric_of_fuchsian`, `ProductBar.rigidity_forms_differ`; Sec. 2.2 below. |
| X 1314–1417 | Prop. 3.3 | (1)–(2) Good reduction at an odd prime $\ell$ in a quadratic tower; (3) braid-axis Galois orbit size divisible by $\ell$. | (1)–(2) **Yes** (Gauss valuation on $\mathbb{Q}(V_4)$); (3) **No** (satellite-specific, `[M]` only). **Not used in Thm. 1.2** (char 0, X 8156). | Sec. 2.3 below. |
| X 1423–1629 | Prop. 3.4(1)–(2) | Heegaard surface with cuff words in single vertex groups; transcendental cuff traces; three eigenvalue ratios per pair of pants multiplicatively independent mod algebraic constants. | **Yes, without stabilization** on all three bars at the generic point of $V_4$ (char 0 and every odd char $\ell$). Note: X 1625–1628's algebraic-independence proof fails for bar `03`, but multiplicative independence still holds. | Sec. 2.4 below (Galois proof on $S_{03}$); `ProductBarPages.bar03_quad_identities`. |
| X 1471–1475 | Prop. 3.4(3) | In residue characteristic, cuff squared traces meet an arbitrary prescribed nonempty Zariski open $U \subset \mathbb{A}^3$ per pair of pants. | **No without stabilization** on bar `03` (traces lie on a hypersurface $H_{03} \subset \mathbb{A}^3$); **Yes with stabilization** (1 zone, 0 cycles). Specific denominators of Lem. 4.1 / Thm. 5.B are already nonzero on $H_{03}$. | Sec. 2.4 below (`PI-h-where-knots-enter`); `ProductBarPages.bar03_pantsRed`. |
| X 1848–1969 | Lem. 4.1 | Transcendental leg traces; $(t_1+t_2+t_3-4)^2 - t_1 t_2 t_3 \neq 0$ on pants; two algebraically independent free-leg traces on each cable seam. | **Yes** on $V_4$ (cables `6`, `7` have legs on polygons `0`, `2` with traces $x^2, X^2$; unstabilized bar `03` pants have $(x-2)(2xyz'+x-2) \neq 0$). | Sec. 2.4 & 3.3 below; `ChartGeneric.lean`, `bar03_pantsRed`. |
| X 1984–2253 | Sec. 5.1, Thm. 5.A | Realization of $\operatorname{Spec} A_{\mathrm{ext}}$ near the pin; 9-word Gram minor; nonseparating belt system; $\mathbb{A}^1$-rigidity (one colour / separated individual test) or $\mathbb{P}^1$-rigidity (colliding affine test). | **Yes** for one colour and separated individual tests (Thm. 1.2); **No** for colliding affine residue test (`[M]`). | `ProductBar.realizable`, `ProductBar.external_integral_series_productBar`, `SignedStringAt.regular`. |
| X 2254–2362 | Sec. 5.2 | Leg localizations on $\mathcal{G}$, $\mathcal{U}$, $\mathcal{A}$, $\mathcal{B}$; compression caps $\mathcal{H}$; eigenvalue ordering ($t(t-4)$ a unit). | **Yes** verbatim (unstabilized $\Sigma_j \parallel \partial H_j$, minus compression is a collar). | Sec. 3.2 below. |
| X 2363–2691 | Sec. 5.3, Thm. 5.B | Transcendental leg traces; multiplicative independence of 3 eigenvalue ratios mod algebraic constants on Heegaard pants; Lem. 4.1 denominators; independent polygon parameters on $Y$. | **Yes** verbatim at the generic point of $V_4$ (or algebraically independent real Fuchsian pin). | Sec. 3.3 below. |
| X 2692–3098 | Sec. 5.4–5.7, Prop. 5.1–5.4 | Connected Heegaard pages; Thm. 5.B; boundary circuit table (2.3) of $Y$; Thm. 5.A at separated endpoints (for collisions). | **Yes** verbatim in one colour (Prop. 5.1, 5.2, 5.4, and Prop. 5.3 without collisions). Collisions use Thm. 5.A's affine test (`[M]`). | Sec. 3.4–3.7 below. |
| X 3122–3420 | Sec. 6.1–6.3, Lem. 6.1–6.4, Prop. 6.5 | Individual vs total-residue vacuum test (Lem. 6.1); transverse disk excision (Lem. 6.2–6.3); charge decomposition on $\partial H$ and $\Sigma$ (Lem. 6.4); vertical caps (Prop. 6.5). | **Yes** verbatim (and simplifies: on all three product bars, minus compression is $\partial H \times I$ and plus cap is $\Sigma_{1,1} \times I$). | Sec. 4.1–4.3 below. |
| X 3421–3541 | Sec. 6.4, Lem. 6.6 | Transport of denominators $a$ on $\mathcal{A}$ to $d$ on $\mathcal{B}_H \otimes Q$. | **Yes** (by collar identities on all three unstabilized product bars, as X 3441, 3522 do for bar `45`; no knot Gram minor needed). | Sec. 4.4 below. |
| X 3542–3792 | Sec. 6.5–6.6, Lem. 6.7, Thm. 6.8 | Fixed local system evaluation $\epsilon_{T,\rho}$ on knot exteriors; product cap $L_{45}$ on bar `45`. | **Yes** (simplifies: $Q_{\mathrm{knot}} = \emptyset$, Lem. 6.7 unused, $L_{03}, L_{12}, L_{45}$ all product handlebody caps). | Sec. 4.5 below. |
| X 5388–5405 | Sec. 8.5, Cor. 8.4 | Classical chart of $L_{03} \otimes L_{12} \otimes L_{45}$ is an affine scheme (free quotient); graph estimate (8.2). | **Yes** (product of three irreducible free-pair character varieties, affine of order-zero dimension $3+3+3=9$). | Sec. 5.2 below. |
| X 5454–5721 | Sec. 8.6, Thm. 8.5 | Transcendental regular legs (1); finite étale classical charts for pants and punctured tori avoiding discriminant/norm divisors (2); Zariski-dense pants holonomies (3). | **Yes**, with qualification at X 5520–5521 (`PI-fable-charts`): bar `03` uses diagonal $w = x$ rather than three independent polygon coordinates, but `chartPoly` is nonzero there. | Sec. 5.3 below; `ChartGeneric.lean` (`chartPoly_ne_zero`, `chartConditions_of_algebraicIndependent`). |
| X 6031–6177 | Sec. 10.1, Lem. 10.1 | Smooth geometrically integral order-zero fourfold; Jacobian rank $9$ in dimension $13$; $dx^2, dy^2, dX^2, dY^2 \neq 0$; $A$ discrete domain; $x, X$ in exterior squared readings. | Main conclusions **Yes** (fourfold $V_4/\sigma$, Jacobian rank $9$, $A$ discrete domain, $d(x^2) \neq 0$). **Clause "$X$ in exterior squared readings" (X 6098–6099) FAILS.** | `ProductBar.Jacobian.rankNine`; Sec. 6.1 below; `ProductBar.not_exists_sqTrace_formula_X` (`PI-h-where-knots-entera`). |
| X 6359–6523 | Sec. 10.4, Thm. 10.6 | Part 1: $N, N_f$ in $\delta \ge 0$, $A_f \hookrightarrow H^0_\delta N_f$ in $u = 1$ sector. Part 2: $\ker \partial \| H^{0,0} N_f \cong \bigotimes k[v_i]/(v_i^2 - 1)$ via $v = b/(xX)$. | **Part 1 (all Thm. 1.2 uses): Yes.** **Part 2 (used in Sec. 14–15, `[M]`): No** ($\ker \partial \| H^{0,0} N_f = k$ is 1-dimensional; no nonconstant profile $v$). | Sec. 6.2 below (`PI-h-where-knots-entera`). |

---

## 2. Section 3 line by line (including Proposition 3.4)

### 2.1. Matched varieties $V_4$ and $V_4/\sigma$, and Proposition 3.2(1) (X 1117–1207)

For three product bars $H_j = \Sigma_{1,1} \times I$ ($j \in \{03, 12, 45\}$), each bar group is free of rank two, $\pi_1 H_j = F(a_j, b_j)$, with external circle $d_j = [a_j, b_j]$. By the trace table X 1131–1136, ordinary traces $(x, y, X, Y)$ on polygons `0`, `1`, `2`, `3` assign to the three bars:
- bar `03`: $(\operatorname{tr} a_0, \operatorname{tr} b_0, \operatorname{tr}[a_0, b_0]) = (x, y, x)$,
- bar `12`: $(\operatorname{tr} a_1, \operatorname{tr} b_1, \operatorname{tr}[a_1, b_1]) = (X, Y, y)$,
- bar `45`: $(\operatorname{tr} a_2, \operatorname{tr} b_2, \operatorname{tr}[a_2, b_2]) = (X, x, Y)$.

Writing $z_i = \operatorname{tr}(a_i b_i)$ and $\kappa(p, q, r) = p^2 + q^2 + r^2 - pqr - 2$, the ordinary-trace matched variety is
$$V_4 : \quad \kappa(x, y, z_1) = x, \qquad \kappa(X, Y, z_2) = y, \qquad \kappa(X, x, z_3) = Y.$$
In discriminant coordinates $W_1 = 2z_1 - xy$, $W_2 = 2z_2 - XY$, $W_3 = 2z_3 - Xx$:
$$W_1^2 = (x^2 - 4)(y^2 - 4) + 4(x - 2), \quad W_2^2 = (X^2 - 4)(Y^2 - 4) + 4(y - 2), \quad W_3^2 = (X^2 - 4)(x^2 - 4) + 4(Y - 2).$$
Over any algebraically closed field $\overline{k}$ of characteristic $\neq 2$, the three right-hand sides $D_1, D_2, D_3 \in \overline{k}[x, y, X, Y]$ are distinct irreducible polynomials: $D_1 = (x - 2)((x + 2)y^2 - 4(x + 1))$ depends only on $(x, y)$ and is square-free (its $y$-discriminant in the second factor is $16(x+2)(x+1) \neq 0$); $D_2$ is linear in $y$ with content $\gcd(X^2-4, 4) = 1$; $D_3$ is linear in $Y$ with content $1$. No nonempty product of $D_1, D_2, D_3$ is a square in $\overline{k}(x, y, X, Y)$. Hence $V_4$ is a **smooth, geometrically integral fourfold** away from $W_1 W_2 W_3 = 0$, étale of degree $8$ over $\mathbb{A}^4_{(x, y, X, Y)}$.

All four claims of Proposition 3.2(1) hold at the generic point of $V_4$:
- Matched representations exist by the diagonal-basis construction (X 1195–1197) whenever $x^2, X^2, y^2 \neq 4$ and $x, y, Y \neq 2$.
- Each free group image is Zariski dense in $\mathrm{SL}_2$ by X 1197–1207 (commutator trace $\neq 2$, generator traces nonzero, and transcendental traces excluding finite image).
- Smoothness, nonzero differentials of $x, y, X, Y$, and algebraic independence of $x, y, X, Y$ hold directly because $x, y, X, Y$ are étale coordinates on $V_4$.

### 2.2. Rigidity (Proposition 3.2(2)–(3)) and simultaneous existence of a transcendental `AffineGeneric` pin

As proved in Lean (`ProductBar.not_externalRigid`, `ProductBar.fuchsianPinData_not_rigid`), the $\mathbb{P}^1$ form of Proposition 3.2(2) (X 1160–1163) fails on $V_4$, while the $\mathbb{A}^1$ form (X 2206–2207) holds at every point satisfying `AffineGeneric` (`ProductBar.externalAffineRigid`).

A subtle point left open by `ProductBarPin.lean`: the explicit rational pin `fuchsianRep` over $\mathbb{Q}$ satisfies `AffineGeneric` (`fuchsianPinData_affineRigid`), but cannot satisfy the transcendence requirements of Proposition 3.4(2), Lemma 4.1, or Theorem 5.B (`isEmpty_narrowMarking_rat`). We verify that a **single pin** on $V_4$ satisfies both `AffineGeneric` and algebraic independence of $(x, y, X, Y)$, by two independent arguments:

**Proposition 2.1 (Generic point of $V_4$ is `AffineGeneric`, in characteristic $0$ and every odd characteristic $\ell$).** *Let $k_0 = \mathbb{Q}$ or $\mathbb{F}_\ell$ ($\ell$ odd), and let $K = k_0(V_4)$ be the function field of $V_4$ (a degree-$8$ extension of $k_0(x, y, X, Y)$). The tautological matched representation $\rho_{\mathrm{gen}}$ over a quadratic extension of $K$ satisfies:*
1. *$x, y, X, Y$ are algebraically independent over $k_0$, and*
2. *`AffineGeneric` $\rho_{\mathrm{gen}}$ holds; hence $\rho_{\mathrm{gen}}$ is rigid on $\mathbb{A}^1$ over any algebraically closed extension of $K$.*

*Proof.* (1) is immediate. For (2), check the three clauses of `AffineGeneric` (`ProductBarAffine.lean` l.328–336):
- $x \neq 0$ in $K$.
- **Bar `03` surface $S_{03}$.** The point $\pi_+ = (x, y^2, z_1^2, y z_1)$ lies on $S_{03} : W^2 = QR, \; \xi^2 + Q + R - \xi W - 2 - \xi = 0$. Could a second point $\pi_- = (-x, y^2, z_1^2, W')$ with $\xi = -x$ lie on $S_{03}$? If so, subtracting $(x^2 + y^2 + z_1^2 - 2 \mp x)^2 = x^2 y^2 z_1^2$ gives $4x(x^2 + y^2 + z_1^2 - 2) = 4x(xyz_1 + x) = 0$. Since $2 \neq 0$ and $x(y z_1 + 1) \neq 0$ in $K$, no point with $\xi = -x$ lies on $S_{03}$. For $\pi_+$ itself, $\pi_+$ is the generic point of the irreducible surface $S_{03}$ over $\overline{k_0}$. Every word $w$ of Vieta involutions (`SelfPoint.moves w`) is an automorphism of $S_{03}$ over $\mathbb{Z}$ (with inverse `SelfPoint.moves w.reverse`, `SelfPoint.move_move`). If any coordinate $\xi, Q, R$ of `SelfPoint.moves w π_+` took a constant value $c_0 \in \{0, 2, -2, -1, 3, 4\} \subset \overline{k_0}$, then that coordinate composed with the automorphism would be identically $c_0$ on $S_{03}$, forcing the original coordinate ($\xi = x$, $Q = y^2$, or $R = z_1^2$) to be identically $c_0$ on $S_{03}$, contradiction.
- **Bar `12` surface $\Sigma_c$ with $c^2 = y^2$.** The point $v = (X^2, Y^2, z_2^2)$ lies on $\Sigma_y$. Could it also lie on $\Sigma_{-y}$? Subtracting $(X^2 + Y^2 + z_2^2 - 2 \mp y)^2 = X^2 Y^2 z_2^2$ gives $4y(X^2 + Y^2 + z_2^2 - 2) = 4y(XYz_2 + y) = 0$, impossible in $K$. On $\Sigma_y$, $v$ is the generic point of the irreducible surface $\Sigma_y$ over $K_1 = \overline{k_0(x, y)}$. Every Vieta word `FrickeDescent.moves w` is a $K_1$-automorphism of $\Sigma_y$ (`FrickeDescent.move_move`), so no coordinate of `FrickeDescent.moves w v` can lie in $\{0, 4, 2 + y\} \subset K_1$, as none of $X^2, Y^2, z_2^2$ is constant on $\Sigma_y$.

Finally, inspect `FrickeDescent.lean`, `FrickeDescentSelf.lean`, and `ProductBarAffine.lean`: the Vieta descent uses only polynomial degrees and units of $L[T]$ (no characteristic hypothesis), and `exists_selfPoint` / `affine_core` require only $2 \neq 0$. Thus `AffineGeneric` implies $\mathbb{A}^1$-rigidity in characteristic $0$ and in every odd characteristic $\ell$. $\square$

*Alternative real-analytic proof in characteristic $0$.* In `ProductBarFuchsian.lean`, `affineGeneric_of_fuchsian` depends only on open real inequalities ($x < -2$, $y < -2$, $z_1^2 > 4$, $X > 2$, $Y > 2$, $z_2 > 2$, $D_1, D_2, D_3 > 0$), which hold on a nonempty Euclidean open ball $U \subset \mathbb{R}^4$ around the rational point $(-77/20, -5/2, 5/2, 28/5)$ of `fuchsianRep`. Because $\mathbb{R}$ has uncountable transcendence degree over $\mathbb{Q}$, $U$ contains points $(x, y, X, Y)$ algebraically independent over $\mathbb{Q}$, which lift to real matched representations satisfying `AffineGeneric` and algebraic independence simultaneously.

### 2.3. Proposition 3.3 (Good reduction and Galois orbits, X 1314–1417)

- **Not used in Theorem 1.2**: X 8156 explicitly works in one colour in characteristic zero.
- **Parts (1)–(2)** (good reduction at a discrete valuation over an odd prime $\ell$ in a tower of quadratic extensions of a rational function field): hold for $Z_{\mathrm{prod}}$ at every odd prime $\ell$ outside the finitely many primes excluded by Lemma 4.1 (X 1966–1968), taking the Gauss valuation on $\mathbb{Q}(x, y, X, Y)$ and three quadratic extensions for $z_1, z_2, z_3$ (with Proposition 2.1 supplying $\mathbb{A}^1$-rigidity on the residue fibre).
- **Part (3)** (braid-axis Galois orbit size divisible by $\ell$): specific to the satellite companions $T(2, p)$ and used only in `[M]`.

### 2.4. Proposition 3.4 (Narrow Heegaard markings, X 1423–1629) — NEW FINDING (`PI-h-where-knots-enter`)

Proposition 3.4 asks, for each handle bar $H$, for a Heegaard splitting with $\partial H$ on the negative side, complete disk systems with nonseparating boundaries, and a pants decomposition of the Heegaard surface $\Sigma$ such that:
1. each pants curve is conjugate in $\pi_1 H$ into a single vertex group;
2. in each pair of pants, the three eigenvalue ratios at the pin are multiplicatively independent modulo algebraic constants, in characteristic $0$ and at the residue reduction (in particular each leg has transcendental trace);
3. in the residue characteristic, the squared traces on each pair of pants meet a prescribed nonempty Zariski open subset of $\mathbb{A}^3$ over the algebraic constants.

At X 1474–1475 and X 1619–1629 ("Bar 45"), the paper takes $\Sigma \parallel \partial H$ (genus two, without stabilization), identifies the inner handlebody with the exterior of a planar theta graph with face generators $1, A, B$ (the two self curves), so that both pairs of pants on $\Sigma$ have the three edge-meridian cuffs $A, B, AB^{-1}$, and argues:
> "At the matched pin the traces of the two self curves and the external commutator are algebraically independent in both characteristics. Hence all three edge traces and likewise their squares are algebraically independent. The eigenvalue ratios are also algebraically independent... This gives all three conclusions on both pairs of pants with this single genus-two marking." (X 1625–1629.)

Testing this unstabilized marking on the three product bars of $Z_{\mathrm{prod}}$ at the generic point of $V_4$:
- **Bar `45`**: self curves and external commutator lie on polygons `2`, `0`, `3` with traces $(X, x, Y)$, algebraically independent on $V_4$. X 1625–1629 holds verbatim; all three parts (1)–(3) hold without stabilization.
- **Bar `12`**: self curves and external commutator lie on polygons `2`, `3`, `1` with traces $(X, Y, y)$, algebraically independent on $V_4$. X 1625–1629 holds verbatim; all three parts (1)–(3) hold without stabilization.
- **Bar `03`**: self curves and external commutator lie on polygons `0`, `1`, `0` with traces $(x, y, x)$. The three edge-meridian traces $(x, y, z')$ (where $z' = \operatorname{tr}(A B^{-1}) = xy - z_1$) satisfy the Fricke relation
  $$P(z') := (z')^2 - x y z' + (x^2 + y^2 - x - 2) = 0.$$
  Hence:
  1. **X 1625–1628's proof fails verbatim for bar `03`**: $(x, y, z')$ has transcendence degree $2$, not $3$.
  2. **Proposition 3.4(3) fails without stabilization on bar `03`**: the squared traces $(t_1, t_2, t_3) = (x^2, y^2, (z')^2)$ lie on a proper hypersurface $H_{03} \subset \mathbb{A}^3$, namely $((t_1 + t_2 + t_3 - 2)^2 + t_1 - t_1 t_2 t_3)^2 = 4 t_1 (t_1 + t_2 + t_3 - 2)^2$, so an arbitrary nonempty Zariski open $U \subset \mathbb{A}^3$ (such as $\mathbb{A}^3 \setminus H_{03}$) is missed.
  3. **Proposition 3.4(1) holds trivially without stabilization**: there is only one vertex group $F(a, b)$.
  4. **Proposition 3.4(2) STILL HOLDS without stabilization on bar `03`**, in characteristic $0$ and in every odd characteristic $\ell$:

**Proposition 2.2 (Multiplicative independence on unstabilized bar `03`).** *Let $k$ be a field of characteristic $\neq 2$, $F = \overline{k}(x, y)$ with $x, y$ algebraically independent over $\overline{k}$, and $K = F(z')$ where $P(z') = (z')^2 - x y z' + (x^2 + y^2 - x - 2) = 0$. Let $\alpha_1, \alpha_2, \alpha_3$ be eigenvalue ratios for the three cuff traces $\tau_1 = x, \tau_2 = y, \tau_3 = z'$ (so $\alpha_i + \alpha_i^{-1} = \tau_i^2 - 2$). Then:*
1. *$x, y, z'$ are each transcendental over $\overline{k}$, and*
2. *$\alpha_1, \alpha_2, \alpha_3$ are multiplicatively independent modulo $\overline{k}^\times$: if $\alpha_1^{n_1} \alpha_2^{n_2} \alpha_3^{n_3} \in \overline{k}^\times$ with $n_i \in \mathbb{Z}$, then $n_1 = n_2 = n_3 = 0$.*

*Proof.* (1) If $z' = c_0 \in \overline{k}$, then $x^2 + y^2 - c_0 x y - x + (c_0^2 - 2) = 0$, contradicting algebraic independence of $x, y$.

(2) Let $\Delta_1 = x^2 - 4$, $\Delta_2 = y^2 - 4$, $\Delta_3 = (z')^2 - 4$. We show $\Delta_1, \Delta_2, \Delta_3$ are linearly independent in $K^\times / (K^\times)^2$ (using the polynomial identities verified in Lean as `ProductBarPages.bar03_quad_identities`):
- The discriminant of $P(Z)$ over $F$ is
  $$D = x^2 y^2 - 4(x^2 + y^2 - x - 2) = (x - 2)\bigl((x + 2)y^2 - 4(x + 1)\bigr).$$
  The second factor is irreducible in $\overline{k}[x, y]$ (its $y$-discriminant is $16(x + 2)(x + 1) \neq 0$ since $\operatorname{char} k \neq 2$, and at $x = 2$ it evaluates to $4(y^2 - 3) \neq 0$), so $D$ is square-free. Hence $[K : F] = 2$, and $f \in F^\times$ is a square in $K^\times$ if and only if $f$ or $f D$ is a square in $F^\times$.
- None of $\Delta_1, \Delta_2, \Delta_1 \Delta_2$ is a square in $K^\times$: in the UFD $\overline{k}[x, y]$, $x + 2$ divides $\Delta_1$, $\Delta_1 D$, $\Delta_1 \Delta_2$, and $\Delta_1 \Delta_2 D$ to odd multiplicity $1$; $y - 2$ divides $\Delta_2$ to multiplicity $1$; and $x - 2$ divides $\Delta_2 D$ to multiplicity $1$.
- The norm of $\Delta_3 = (z')^2 - 4$ from $K$ to $F$ is
  $$N_{K/F}(\Delta_3) = P(2) P(-2) = \bigl((x - y)^2 - (x - 2)\bigr)\bigl((x + y)^2 - (x - 2)\bigr).$$
  Each factor is quadratic in $y$ with $y$-discriminant $4(x - 2)$, which is square-free of degree $1$ in $x$, so both $P(2)$ and $P(-2)$ are irreducible in $\overline{k}[x, y]$. Since $P(-2) - P(2) = 4xy \neq 0$ ($\operatorname{char} k \neq 2$), they are distinct irreducibles, so $N_{K/F}(\Delta_3)$ is not a square in $F^\times$. For every $a, b \in \{0, 1\}$, $N_{K/F}(\Delta_1^a \Delta_2^b \Delta_3) = \Delta_1^{2a} \Delta_2^{2b} N_{K/F}(\Delta_3)$ is not a square in $F^\times$, so $\Delta_1^a \Delta_2^b \Delta_3 \notin (K^\times)^2$.

Since $\alpha_i^2 - (\tau_i^2 - 2)\alpha_i + 1 = 0$ has roots $\frac{1}{2}(\tau_i^2 - 2 \pm \tau_i \sqrt{\Delta_i})$ and $\tau_i \in K^\times$, we have $K(\alpha_i) = K(\sqrt{\Delta_i})$. By Kummer theory in characteristic $\neq 2$, $E = K(\alpha_1, \alpha_2, \alpha_3)$ has $\operatorname{Gal}(E/K) \cong (\mathbb{Z}/2)^3$, generated by $\sigma_1, \sigma_2, \sigma_3$ with $\sigma_i(\alpha_j) = \alpha_j^{-1}$ for $i = j$ and $\sigma_i(\alpha_j) = \alpha_j$ for $i \neq j$. If $\alpha_1^{n_1} \alpha_2^{n_2} \alpha_3^{n_3} = c \in \overline{k}^\times$, applying $\sigma_i$ (which fixes $\overline{k} \subset K$) yields $\alpha_i^{2 n_i} = 1$. Since $\tau_i^2 = \alpha_i + \alpha_i^{-1} + 2$ is transcendental over $\overline{k}$, $\alpha_i$ is not a root of unity, so $n_i = 0$ for each $i$. $\square$

5. **The specific denominators of Lemma 4.1 and Theorem 5.B are already nonzero on $H_{03}$.** The only joint pants denominator in Lemma 4.1 (X 1852, 1899–1900, 2605) is
   $$(t_1 + t_2 + t_3 - 4)^2 - t_1 t_2 t_3 = (x - 2)(2 x y z' + x - 2)$$
   (proved in Lean: `ProductBarPages.bar03_pantsRed`), which does not vanish on $S_{03}$ (at `fuchsianRep` it equals $-289809/640 \neq 0$). Every offset-orthogonality denominator in Theorem 5.B (X 2649–2651) is the norm of $\prod_{l=1}^3 \alpha_l^{k_l} - 1$ for $(k_1, k_2, k_3) \neq (0, 0, 0)$, which is nonzero by Proposition 2.2. Thus **unstabilized bar `03` suffices for every downstream use of Proposition 3.4**.
6. **Optional recovery of Proposition 3.4(3) verbatim via stabilization.** If an arbitrary prescribed Zariski open $U \subset \mathbb{A}^3$ is demanded on each pair of pants in residue characteristic, the general proof of Proposition 3.4 (X 1489–1618) applies directly to $H_{03} = \Sigma_{1,1} \times I$ with **one zone** ($G = F(a, b)$) and **zero edge cycles**: the hypotheses at X 1431–1435 reduce to Zariski-dense image of $F(a, b)$ in $\mathrm{SL}_2$ and a nonconstant squared trace ($x^2$), both satisfied on $V_4$.

---

## 3. Sections 5.1–5.7 line by line

### 3.1. Section 5.1: Width reduction (Theorem 5.A, X 1984–2253)

Previously audited in [X-product-bar](X-product-bar.md) §5 and formalized for the pole-exclusion chain in `ExoticS4/Spikes/ProductBarPoles.lean`. In summary:
- **External words (X 1998–2001)**: on all three product bars, take every word on the Heegaard page (as X 1999–2000 does for bar `45`). This includes every pants cuff and every matched peripheral loop.
- **Compression systems and Gram minor (X 2075–2115)**: on each unstabilized product bar, the positive handlebody $\Sigma_{1,1} \times I$ has a complete system of two nonseparating compressing disks $\alpha_1 \times I, \alpha_2 \times I$, and the negative compression body is the collar $\partial H \times I$ (no negative belts). Each bar group $F(a, b)$ has Zariski-dense image in $\mathrm{SL}_2$, supplying the nine-word adjoint Gram minor.
- **Realization of $\operatorname{Spec} A_{\mathrm{ext}}$ (X 2130–2138)**: trivial with one vertex group per bar (`ProductBar.realizable`).
- **Pole exclusion (X 2143–2219)**:
  - **One colour / individual test (X 2206–2207)**: single root $D(s) = s^m$, domain $\mathbb{A}^1$. Uses only $\mathbb{A}^1$-rigidity, which holds at the generic point of $V_4$ (`ProductBar.external_integral_series_productBar`, Proposition 2.1).
  - **Affine residue test for colliding weights (X 2166, 2205, 2208–2219)**: several reduced roots, domain $\mathbb{P}^1 \setminus \{\text{roots}\}$. **Fails** for product bars; used only for `[M]`, not for Theorem 1.2.
- **Verdier quotient to width zero (X 2221–2252)**: bar-independent beyond regularity of external series.

### 3.2. Section 5.2: The recipient $W$ and its comparison map (X 2254–2362)

Line-by-line check:
- **X 2259–2267 (Trivializing lifts at width zero)**: purely local to each cutting torus (annular cup/cap value $2$). Independent of the bars.
- **X 2268–2288 (Categories $\mathcal{G}, \mathcal{U}, \mathcal{A}, \mathcal{B}$ and leg localizations)**:
  - On $\mathcal{G}$ (each cutting torus): invert nonzero one-variable polynomials in $t$ at the pinned value. All four polygon traces $(x^2, y^2, X^2, Y^2)$ and all Heegaard cuff traces (including $(x^2, y^2, (z_1')^2)$ on bar `03`) are transcendental on $V_4$, so every nonzero one-variable polynomial is inverted.
  - On $\mathcal{U}$ (seams of $Y$): identical seam diagonals to the knot case; both cable seams `6`, `7` have free legs on polygons `0`, `2` ($x^2, X^2$ algebraically independent).
  - On $\mathcal{A}$ (Heegaard pants): invert joint polynomials in the three cuff values that are nonzero at the assigned pin. On bars `45` and `12` the three cuff traces are algebraically independent; on unstabilized bar `03` they have transcendence degree $2$ (lying on $H_{03}$), so the joint localization inverts all polynomials in $k_0[t_1, t_2, t_3]$ not vanishing identically on $H_{03}$ (exactly as on the product seams of $Y$, whose cuff triples have transcendence degree $1$ or $2$). As verified in Section 2.4, this inverts every denominator used in Lemma 4.1 and Theorem 5.B.
- **X 2289–2293 (Commutation of external and leg localizations on $\mathcal{A}$)**: page leg words are in the external list on all three product bars (all words are external). Holds verbatim.
- **X 2295–2315 (Cap modules $K, F, \mathcal{H}, G$ and $W = G \otimes_{\mathcal{U} \otimes \mathcal{A}} (K \otimes F)$)**: with unstabilized Heegaard surfaces $\Sigma_j \parallel \partial H_j$, the minus compression bodies in $\mathcal{H}$ are collars $\partial H_j \times I$; polygon contraction and slot balancing are unchanged.
- **X 2317–2336 (Ordering eigenvalues, $\mathcal{G}^\circ$, $W^\circ$)**: requires only $t(t - 4)$ to be a unit at every leg, which holds by transcendence of all leg traces.
- **X 2338–2362 (Comparison from closed evaluation)**: formal composition of localization, inverse of the width-zero inclusion (Theorem 5.A), and leg/cap/root extensions. In one colour (or on the separated lattice with individual denominators), holds verbatim.

### 3.3. Section 5.3: Charges on a torus and offsets at a seam (Theorem 5.B, X 2363–2691)

Line-by-line check:
- **X 2363–2396 (Setup)**: needs $t$ and $t(t - 4)$ invertible at every leg. Holds on $V_4$.
- **X 2397–2413 (Statement of Theorem 5.B)**: explicitly states the exact hypotheses on the pins:
  1. "On Heegaard pants the three eigenvalue ratios must be multiplicatively independent modulo algebraic constants, as in Proposition 3.4 and the genus-two marking of bar 45." — Holds on all three unstabilized product bars: bars `45` and `12` by algebraic independence, bar `03` by **Proposition 2.2**.
  2. "On the seams of $Y$ use the polygon assignments of Part I, with independent free-leg values on each order-two cable." — Holds on $V_4$: $(x^2, y^2, X^2, Y^2)$ are algebraically independent, and both cable seams `6`, `7` have free legs on polygons `0` and `2` ($x^2, X^2$).
- **X 2414–2565 (Moving one color, torus lines, restoring lifts, descending splittings)**: depends on the bars only through X 2511–2513 ($a^j - 1$ invertible for all $j \neq 0$, using transcendence of each pinned eigenvalue ratio $a$). Holds on every leg of $Y$ and of all three Heegaard pages at the generic point of $V_4$.
- **X 2567–2624 (Offsets on pants and cables)**: applies Lemma 4.1.
  - Pair retraction denominator $(t_1 + t_2 + t_3 - 4)^2 - t_1 t_2 t_3$ (X 2605): nonzero on all six product seams of $Y$ (`ChartGeneric.lean`) and nonzero on all Heegaard pants (excluded by multiplicative independence of the three eigenvalue ratios, X 2606–2608; explicitly $(x - 2)(2xyz' + x - 2) \neq 0$ on bar `03`, `bar03_pantsRed`).
  - Cable single-fiber retraction (Lemma 4.1, X 1949–1953, X 2610–2611): requires $u^2 + v^2 - (c + c^{-1})uv + (c - c^{-1})^2$ to be a unit for every $c \in k^\times$ where $u = t_1 - 2, v = t_2 - 2$. Uses algebraic independence of the two free-leg traces $(x^2, X^2)$ on cables `6` and `7`, which holds on $V_4$.
- **X 2628–2691 (Orthogonality of distinct offsets)**:
  - On Heegaard pants (X 2628–2651): twice the regular-fiber rotation acts on a template with offsets $(n_1, n_2, n_3)$ by $c \prod_{l=1}^3 a_l^{n_l}$ ($c = 1$ on product pants since $d_1 d_2 d_3 = 1$). Separating two distinct offset tuples $(n_1, n_2, n_3) \neq (n'_1, n'_2, n'_3)$ after taking the norm over the sign group $(\mathbb{Z}/2)^3$ (which flips $a_l \mapsto a_l^{-1}$) requires precisely that $\prod_{l=1}^3 a_l^{\varepsilon_l (n_l - n'_l)} \neq 1$ for all $\varepsilon_l \in \{\pm 1\}$. This uses **multiplicative independence of $(a_1, a_2, a_3)$ modulo algebraic constants** (Proposition 2.2), **not** algebraic independence of the three traces!
  - On cable seams (X 2649–2651): $(x^2, X^2)$ are algebraically independent, hence $(a_1, a_2)$ are multiplicatively independent modulo algebraic constants.
  - On product seams of $Y$ with repeated polygon parameters (X 2651–2688): uses only the polygon repetition patterns of $Y$ (identical for all bars) and independence of the four distinct polygon parameters $(x^2, y^2, X^2, Y^2)$ on $V_4$.

### 3.4–3.7. Sections 5.4–5.7 (Propositions 5.1–5.4, X 2692–3098)

- **Section 5.4 (Proposition 5.1, X 2692–2762)**: uses only Theorem 5.B, nonzero fiber intersection $\det_e \neq 0$ at every slot of $Y$, and parallel fiber axes $x$ at every pants cuff of a Heegaard page. Holds verbatim for three product bars (genus-two pages).
- **Section 5.5 (Proposition 5.2, X 2763–2844)**: $\Gamma_{\mathrm{tors}} \cong (\mathbb{Z}/2)^5$ uses only that there are three connected closed Heegaard pages (giving $(\mathbb{Z}/2)^3$ in $B_\Sigma$) and the boundary circuit table (2.3) of $Y$ (giving $(\mathbb{Z}/2)^2$ in $B_{YM}$). Holds verbatim (and is not used in Theorem 1.2).
- **Section 5.6 (Proposition 5.3, X 2845–3015)**:
  - Descent of the $\Gamma^I$-grading at slots (X 2874–2921) uses only match coends, rigidity of band lines, and orthogonality of $\mathcal{A}^\circ$; X 2904 explicitly notes it needs no internal grading on $\mathcal{H}$. Holds verbatim in one colour (all Theorem 1.2 uses).
  - Collision of several colours (X 2923–3015, used in `[M]` only) invokes Theorem 5.A at separated endpoints with total-residue denominators (X 3005–3006), where $\mathbb{P}^1$-rigidity fails for product bars.
- **Section 5.7 (Proposition 5.4, X 3016–3098)**: neutral projection $\pi_0 : W \to W^e$ uses only Proposition 5.1, Theorem 5.B, match charge decomposition, and sign-invariants. Holds verbatim.

---

## 4. Sections 6.1–6.6 line by line

### 4.1. Section 6.1: Comparing the two localizations at the vacuum (Lemma 6.1, X 3122–3193)

The equality $W^e = W^{\mathrm{red}}$ with individual denominators (and specialization at $r = 0$) depends only on regularity of sweeps at the vacuum (no old strands to cross, X 3161–3168). Completely independent of the bars. (The second half of Lemma 6.1 compares with total-residue localization at collisions for `[M]`; in one colour the two tests already agree by X 2018.)

### 4.2. Section 6.2: Placement in transverse disks (Lemmas 6.2–6.3, X 3194–3324)

Defines $\mathcal{B} = \mathcal{C}(x \times D^2; e)$ and $\mathcal{V}(U) = \int_U \mathcal{B}$ for an arbitrary oriented collared surface $U$. Lemma 6.2 (transverse excision), compression caps, Lemma 6.3 (interchange of disjoint 1-handle attachments), word-value comparisons (X 3274–3309), and coefficient changes (X 3311–3324) are general properties of $x \times U$ and 3-dimensional handlebodies with zero dependence on the bars. (With unstabilized product bars, Lemma 6.3 is not even invoked.)

### 4.3. Section 6.3: Vertical model of the neutral gluing (Lemma 6.4 and Proposition 6.5, X 3325–3420)

- **Setup (X 3325–3352)**: $\mathcal{B}_H = \mathcal{V}(\partial H)$ and $\mathcal{A} = \mathcal{V}(\Sigma)$. Note the distinction between the two pants decompositions on a product bar $H_j$:
  - $\partial H_j$ carries the **seam-pants decomposition** along the cuffs $(a_j, b_j, d_j)$ (cutting $\partial H_j$ into two pairs of pants with cuffs $(a_j, a_j, d_j)$ and $(b_j, b_j, d_j)$, which carry the repeated polygon parameters of the attaching seams of $Y$ — identical for knot bars and product bars!).
  - $\Sigma_j \parallel \partial H_j$ carries the **theta-graph pants decomposition** along the cuffs $(A_j, B_j, A_j B_j^{-1})$ (two pairs of pants whose three eigenvalue ratios are multiplicatively independent modulo algebraic constants — verified for bar `03` by Proposition 2.2).
- **Lemma 6.4 (X 3353–3375)**: full faithfulness of the leg-localized vertical comparison on $\partial H$ and $\Sigma$, identifying its image with the vacuum-generated factor. Uses only parallel-core generation on $x \times D^2$ (Section 4) and the charge decomposition of Section 5.3 (Theorem 5.B, verified above on both $\partial H$ and $\Sigma$). Holds verbatim.
- **Proposition 6.5 (X 3376–3420)**: vertical computation of $W^{\mathrm{red}}$. For bar `45` (X 3385–3388, 3398–3399), the positive cap is the product $\Sigma_{1,1} \times I$ (computed by a Hom on the open half-surface via Lemma 6.2), and the negative compression is the collar $\partial H \times I$ (compared by Lemma 6.4 after leg fractions $b$). With three product bars, all three bars use this simpler product-bar case. Holds verbatim.

### 4.4. Section 6.4: Transport of external denominators (Lemma 6.6, X 3421–3541)

With three unstabilized product bars, set $Q = \mathcal{V}(\partial H^{03}) \otimes \mathcal{V}(\partial H^{12}) \otimes \mathcal{V}(\partial H^{45})$ with all $d$-denominators on $\mathcal{B}_H$ (all words on all three outer surfaces) and no denominators on $Q$, treating bars `03` and `12` identically to bar `45` (X 3438, 3441, 3444–3445). Both compression modules on each bar are the collar $\partial H_j \times I$ (diagonal bimodule of $\mathcal{V}(\partial H_j)$), so every $a$-test on $\mathcal{A}$ agrees on cohomological support with the identical $d$-test on $\mathcal{B}_H$ by local nilpotence of opposite end actions on the closed surface (X 3290–3298, X 3522: "At 45 they are the collar identities"). Neither the link-group Gram minor (X 3500) nor even the free-pair Gram minor (X 3488) is needed. (If bar `03` were stabilized to satisfy Proposition 3.4(3) verbatim, the single free-pair Gram minor on $\mathcal{B}_H$ suffices to kill all positive and negative belts by X 3488–3524, again with no link-group minor.)

### 4.5. Sections 6.5–6.6: Local-system evaluation and vertical reduction (Lemma 6.7, Theorem 6.8, X 3542–3792)

For three product bars, $Q_{\mathrm{knot}}$ is empty, Lemma 6.7 is not used, all three parallel $Q$-cuts contract by co-Yoneda before outer localization (X 3753–3755), and $L_{03}, L_{12}, L_{45}$ are all original product handlebody caps. Theorem 6.8 holds verbatim (and does not require extending the ground field by knot matrix entries at X 3719).

---

## 5. Section 8 line by line

- **Sections 8.1–8.4 (Proposition 8.1, Lemma 8.2, Proposition 8.3, X 4947–5249)**: concern only the transverse disk category $\mathcal{B}$, arc group $P$, infinitesimal translation, and the $(p, n)$-filtrations of the disk comparison. Completely bar-independent.
- **Section 8.5 (Corollary 8.4, X 5250–5405)**: each of the three product bars retracts onto a rank-two graph $\bigvee_2 S^1$. On the irreducible chart (where $x, y, w \neq 0, 4$ and `torusDisc`, `torusNorm` $\neq 0$, guaranteeing $\operatorname{tr}[A_1, A_2] \neq 2$ and trivial projective stabilizer, X 5510–5513), the stack $[H^2/H]$ is a free quotient (affine scheme of order-zero dimension $3$ per bar, total dimension $9$). The classical term $S_H$ of $L_{03} \otimes L_{12} \otimes L_{45}$ is the arc ring of the product of these three affine charts, and the graph estimate (8.2) gives relative bound $n - p \ge 1$ for $p > 0$. Holds verbatim.
- **Section 8.6 (Theorem 8.5, X 5406–5721)**:
  - **(1) Annular leg $J_i \to C_i \to E_i$**: uses $t_0(t_0 - 4)$ a unit and $t_0$ transcendental. Holds for all four polygons on $V_4$.
  - **(2) Classical chart $S$ of pants and punctured tori, strictness of $S \to R_U$**:
    - For the six product seams of $Y$, the polygon diagonals are identical to the knot case.
    - For the three punctured-torus handle pages, the coordinates $(x, y; w)$ are $(X^2, x^2; Y^2)$ on bar `45`, $(X^2, Y^2; y^2)$ on bar `12`, and $(x^2, y^2; x^2)$ on bar `03`. As recorded in `PI-fable-charts`, X 5520–5521 ("For the punctured torus the two self traces and the external trace use three independent polygon coordinates") is **false** for bar `03`, where $w = x$. However, `torusNorm(x, y, x) = ((x - 4)(y - 4) - 8)^2 - 16x` does not vanish identically on the diagonal $w = x$; the single polynomial `chartPoly` combining all regularity, pants reducibility, and punctured-torus discriminant/norm conditions (for all three bars and both signs of each external trace) is nonzero (`ChartGeneric.lean`: `chartPoly_ne_zero`), so any algebraically independent tuple $(x, y, X, Y)$ satisfies every chart condition (`chartConditions_of_algebraicIndependent`). The rest of the proof of Theorem 8.5(2) (X 5525–5546: graph estimate, flatness of finite étale charts, opposite-end localization) uses no coordinate independence and holds after base change along the diagonal $w = x$.
  - **(3) Pants with selected cuffs $I$**: applies only to the seams of $Y$ (bar-independent); Zariski density of pants holonomies (X 5615–5619) holds on $V_4$ since all four polygon traces are transcendental and `pantsRed ≠ 0`.

---

## 6. Section 10: Lemma 10.1 and Theorem 10.6 — NEW FINDING (`PI-h-where-knots-entera`)

### 6.1. Lemma 10.1 (X 6031–6177): order-zero chart $V_4/\sigma$ and failure of the unsquared $X$-formula

On a single projective free-pair character variety $\mathcal{X}_{\mathrm{PGL}_2}(F_2)$, changing the $\mathrm{SL}_2$-lifts of the generators by signs $(A, B) \mapsto (\varepsilon_1 A, \varepsilon_2 B)$ preserves $p = (\operatorname{tr} A)^2$, $q = (\operatorname{tr} B)^2$, $d = \operatorname{tr}[A, B]$, and $z = \operatorname{tr} A \operatorname{tr} B \operatorname{tr}(AB)$, subject to
$$z^2 - p q z + p q (p + q - 2 - d) = 0$$
(X 5509). Taking three product bars $(p_i, q_i, d_i, z_i)$ ($i = 0, 1, 2$ for bars `03`, `12`, `45`) and imposing the nine polygon-matching equations against squared polygon traces $(t_0, t_1, t_2, t_3)$ gives:
- Polygon `0`: $p_0 = t_0$, $d_0^2 = t_0$, $q_2 = t_0$;
- Polygon `1`: $q_0 = t_1$, $d_1^2 = t_1$;
- Polygon `2`: $p_1 = t_2$, $p_2 = t_2$;
- Polygon `3`: $q_1 = t_3$, $d_2^2 = t_3$.

Choosing the component containing the pin selects the signs $d_0 = x$, $d_1 = y$, $d_2 = Y$ (so $t_0 = d_0^2$, $t_1 = d_1^2$, $t_3 = d_2^2$), leaving the four free étale coordinates $(d_0, d_1, t_2, d_2) = (x, y, X^2, Y)$ and the three quadratics for $z_0, z_1, z_2$:
$$z_0^2 - d_0^2 d_1^2 z_0 + d_0^2 d_1^2(d_0^2 + d_1^2 - 2 - d_0) = 0,$$
$$z_1^2 - t_2 d_2^2 z_1 + t_2 d_2^2(t_2 + d_2^2 - 2 - d_1) = 0,$$
$$z_2^2 - t_2 d_0^2 z_2 + t_2 d_0^2(t_2 + d_0^2 - 2 - d_2) = 0.$$
Their discriminants over $\overline{k}(d_0, d_1, t_2, d_2)$ are
$$\Delta_0 = d_0^2 d_1^2\bigl((d_0^2 - 4)(d_1^2 - 4) + 4(d_0 - 2)\bigr),$$
$$\Delta_1 = t_2 d_2^2\bigl((t_2 - 4)(d_2^2 - 4) + 4(d_1 - 2)\bigr),$$
$$\Delta_2 = t_2 d_0^2\bigl((t_2 - 4)(d_0^2 - 4) + 4(d_2 - 2)\bigr).$$
The nontrivial factors are distinct irreducibles in $\overline{k}[d_0, d_1, t_2, d_2]$ (the last two are linear in $d_1$ and $d_2$, respectively, while the first is independent of $t_2, d_2$). Thus:
- **What holds in Lemma 10.1**: the order-zero matched chart is the smooth, geometrically integral fourfold $V_4 / \sigma$ (where $\sigma : (x, y, X, Y, z_1, z_2, z_3) \mapsto (x, y, -X, Y, z_1, -z_2, -z_3)$); the Jacobian of the nine matching equations in dimension $3 + 3 + 3 + 4 = 13$ has rank $9$ (`ProductBar.Jacobian.rankNine`); the derived tensor $A = J_{\mathrm{pol}} \otimes^L_{J_m} (S_H \otimes_B J_c)$ is discrete in $\delta$ and an integral domain; $x^2, y^2, X^2, Y^2$ have nowhere vanishing differential on $V_4 / \sigma$; all slot first jets are nonzero; translation is the total arc derivative; and $x = d_0 = \operatorname{tr}[a_{03}, b_{03}]$ is a polynomial in exterior squared readings.
- **What fails in Lemma 10.1 (X 6098–6099)**: *"The functions $x$ and $X$ are expressions in ordinary exterior squared readings and the inverses in $d$."* **This fails for $X$ on three product bars.**
  - *Representation-theoretic proof (proved in Lean: `ProductBar.not_exists_sqTrace_formula_X` in `ExoticS4/Spikes/ProductBarPin.lean`).* Given any matched triple $\rho$ of three product bars, define $\sigma(\rho) = \texttt{flipX}\,\rho$ by negating the $\mathrm{SL}_2$-lifts of $a_{12}$ and $a_{45}$ while fixing bar `03`, $b_{12}$, and $b_{45}$. Because $-I$ is central in $\mathrm{SL}_2$, every word $g \in F_2$ on every bar has $(\operatorname{tr}(\sigma(\rho)_i(g)))^2 = (\operatorname{tr}(\rho_i(g)))^2$ (`flipX_sq_trace`), and all three commutator traces $x, y, Y$ are unchanged (`flipX_commutator`), while $\operatorname{tr}(\sigma(\rho)_1(a)) = -X$ (`flipX_matched`). Hence no function of the squared traces of all words in the three bars can equal $X$.
  - *Algebraic proof on $V_4/\sigma$.* No product of $t_2 = X^2$ with any subset of $\{\Delta_0, \Delta_1, \Delta_2\}$ is a square in $\overline{k}(d_0, d_1, t_2, d_2)$: any product containing $\Delta_1$ keeps the irreducible linear-in-$d_1$ factor, any containing $\Delta_2$ keeps the irreducible linear-in-$d_2$ factor, and $\Delta_0$ is independent of $t_2$. Hence $t_2$ is not a square in $\overline{k}(V_4/\sigma) \supset A_{00}$, so $X \notin A_{00}$.
  - *Why it worked for knot bars (X 6122–6123)*: fixing the knot representation on $E(K_1)$ (Lemma 6.7) fixes the ordinary trace $C = \operatorname{tr}(a_{12} b_{12})$ of the knot meridian as a constant in $k^\times$, allowing $X = (XYC)/(YC)$ to be recovered from the triple product $XYC$ (a polynomial in exterior squared readings) and $Y = \operatorname{tr}[a_{45}, b_{45}]$.

### 6.2. Consequence for Theorem 10.6 (X 6359–6523) and Section 13

Theorem 10.6 has two distinct halves:

1. **Part 1 (X 6380–6383, proved at X 6398–6453 and 6498–6523) — ALL THAT THEOREM 13.1 AND THEOREM 1.2 USE:**
   - $N$ and $N_f$ have cohomology in $\delta \ge 0$;
   - In one colour, $A_f \hookrightarrow H^0_\delta N_f$ at length zero, sending $1$ to the vacuum and powers of $t_0 = x^2$ to parallel pairs of tori on polygon `0`;
   - This image lies in the positive seam-volume sector ($u = 1$).
   - **Check**: None of X 6398–6453 uses $X \in A_{00}$ or the profile $v = b/(xX)$. In X 6498–6523, on each handle bar the product of the coherent boundary-trace triple products of its two attaching seams is $(\operatorname{tr} a)^2 (\operatorname{tr} b)^2 (\operatorname{tr}[a, b])^2$ (every factor is a squared trace, invariant under $\sigma$), and on the cable bar the product of the two cable seams acts by $b^2 = t_L t_R = x^2 X^2$, so the product over all eight seams equals $\prod_{e \text{ a slot}} t_e$, giving $u = 1$ on $A_f$. **Part 1 holds completely for three product bars.**

2. **Part 2 (X 6384–6394, proved at X 6454–6497) — Horizontal classes $\ker \partial | H^{0,0} N_f$ (used in Sections 14–15 and `[M]`):**
   - By Lemma 10.5 (X 6314–6317), $H^{0,0} R_c$ is generated over $J_{c,0}$ by $b$ with $b^2 = t_L t_R = t_0 t_2 = x^2 t_2$.
   - Since $x = d_0 \in A_{00}^\times$ while $t_2$ is **not** a square in $A_{00}$, setting $w = b/x$ gives
     $$H^{0,0} V_0 = A_{00}[w]/(w^2 - t_2),$$
     which is an **integral domain** — the coordinate ring of the smooth geometrically integral double cover $V_4 \to V_4 / \sigma$ (with $w = X$).
   - Differentiating $w^2 = t_2$ gives $2w\,\partial w = \partial t_2 = (t_2)_1 \neq 0$, so $\partial w \neq 0$; more generally, an element of $A_{00}[w]/(w^2 - t_2)$ killed by $\partial$ has zero differential on the geometrically integral characteristic-zero fourfold $V_4$, hence lies in $k$.
   - Therefore, for three product bars in one colour (and similarly in $|I|$ colours, where $H^{0,0} V_0$ is the coordinate ring of $V_4^{|I|}$),
     $$\ker \partial \big|_{H^{0,0} N_f} = k \qquad (\text{dimension } 1, \text{ spanned by the vacuum } 1),$$
     instead of $\bigotimes_{i \in I} k[v_i]/(v_i^2 - 1)$ (dimension $2^{|I|}$). The nonconstant horizontal cable profile $v = b/(xX)$ does not exist on $Z_{\mathrm{prod}}$.

3. **Theorem 13.1 and the proof of Theorem 1.2 (X 8132–8180)** use only Part 1 of Theorem 10.6, Theorem 11.1, Theorem 8.5 for pants, and Lemma 10.1's assertion that $t = x^2$ has nonzero differential on the smooth order-zero chart $V_4/\sigma$. They never invoke Part 2 of Theorem 10.6, $X \in A_{00}$, or Sections 14–15.

---

## 7. Summary: what the knots actually do

Auditing Sections 2–6, 8, and 10 line by line confirms the conclusion of `decisions/ref-expert-note.md` and resolves its two remaining unchecked items (Proposition 3.4 and Sections 5.2–6.3):

- **Torus detection (Theorem 1.2, X 8156–8180)**: **no step in Sections 2–13 fails for the knot-free sphere $Z_{\mathrm{prod}}$.** The two text statements that fail for product bar `03` (algebraic independence of cuff traces in X 1625–1628 and of punctured-torus coordinates in X 5520–5521) are stronger than what the proofs of Theorem 5.B and Theorem 8.5(2) actually consume, and the actual needed properties (multiplicative independence of eigenvalue ratios modulo algebraic constants, and nonvanishing of `chartPoly`) hold on $Z_{\mathrm{prod}}$.
- **Connected sums and multi-colour horizontal classes (Sections 3.4, 5.1 affine test, 10.4 Part 2, 14–15, and `[M]`)**: here the knots enter genuinely in four distinct ways:
  1. **$\mathbb{P}^1$-rigidity (Proposition 3.2(2))**, required for the colliding-weight affine residue test in Theorem 5.A;
  2. **Satellite companion braid-axis Galois orbits (Lemma 3.1, Proposition 3.3(3))**, separating distinct members of the infinite sequence $X_{p_{i1}, p_{i2}}$;
  3. **Fixing the ordinary knot meridian trace $C$ on bar `12` (Lemma 6.7, Lemma 10.1 at X 6122–6123)**, required to express $X \in A_{00}$ and thereby split $H^{0,0} V_0$ into the $2^{|I|}$-dimensional horizontal cable profile space $\bigotimes_{i \in I} k[v_i]/(v_i^2 - 1)$ of Theorem 10.6 Part 2 and Sections 14–15;
  4. **Varying the primes $(p_{i1}, p_{i2})$** to produce infinitely many spheres.
