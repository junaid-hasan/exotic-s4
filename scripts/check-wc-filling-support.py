#!/usr/bin/env python3
"""Algebraic and capping checks for blueprint/spikes/X-page-WC-filling.md (paper X,
Sections 4, 5, 9, 11): the pants class modules of the two weight-one passes
`z_yz = c_B [x] V_y [x] V_z` and `z_pq = c_B [x] V_p [x] V_q` in the full-twist mapping
torus `W_C^0` and after the corner filling at `q` (`W_C`, meridian `x_7 + 2 q`, `Q = 2`),
including the lifted relations with determinant insertions `D_y, D_z` and the product-bar pin.

Run `uv run --no-project --with sympy python3 scripts/check-wc-filling-support.py`
(a few seconds). Every claim is an assertion.

1. Capping `y` (`Y = 2, x_C = Q`, `P, Q, Z` independent) and capping `z` (`Z = 2, x_C = P`,
   `P, Q, Y` independent) on the machine relations `(R_A)` and `(R_B)` select a unique sign
   pattern (up to `t_y -> +-t_y, t_z -> +-t_z` and `alpha -> +-alpha`), giving
       (t_y t_z - t_y^-1 t_z^-1) x_C eta = (t_z - t_z^-1) Q eta + (t_y - t_y^-1) P eta.
   Compatible also with capping `p` and capping `q`.
2. Eliminating `(t_y, t_z)` from `(Eq-1)` yields the exact square
   `((Y^2 - 4) F_5 - (Z^2 - 4) F_7)^2` in `k[x_C, Y, Z, P, Q]`.
3. The 4-dimensional SL_2 family on the four-holed sphere (`A_y = diag(t_y, t_y^-1)`,
   `A_z = diag(t_z, t_z^-1)`, arbitrary `A_p in SL_2`, `A_q = (A_p A_y A_z)^-1`) satisfies
   `(R_A)` and `(R_B)` identically with `alpha = tr(A_p A_y)`, has `F_5 = -p_2 p_3 (Z^2 - 4)`
   and `F_7 = -p_2 p_3 (Y^2 - 4)`, and the quadratic 3-cube relation `(R_quad)` evaluates to
   `p_2 p_3 (t_y - t_y^-1)(t_z - t_z^-1)` on it, cutting out `p_2 p_3 = 0` (`F_5 = F_7 = 0`)
   away from `Y = +-2` and `Z = +-2`.
4. Corner filling at `q` (`Q = 2`):
   - For `z_yz`: `(Eq-1)` + `(R_quad)` cut out the codimension-2 union `V_1 U V_{2,z} U V_{2,y}`
     where `V_1` has `x_C = Y` and `F_5 = 0` (`p_0 = p_2` and `p_3 in {4, (p_0 - 2)^2}`),
     `V_{2,z}` has `Z = +-2, x_C = +-P` (`p_3 = 4` alone on the polygon assignment), and
     `V_{2,y}` has `Y = +-2, x_C = +-2` (`p_0 = p_2 = 4`).
   - For `z_pq` (`Q = 2, t_q = 1`): `(Eq-1)` collapses to `(t_p - t_p^-1)(x_C - Y) eta_pq = 0`
     (so `(P^2 - 4)(x_C - Y) eta_pq = 0`) and `(R_quad)` factors as `(x_C - Y)(x_C/t_p - Z) = 0`.
5. Lifted / oriented relations with determinant insertions `D_y, D_z` (`H_2(W_C)` grading):
   all identities persist identically with `(Y^2 - 4 D_y) F_{5,lifted} = D_y (Z^2 - 4 D_z) (x_C - Y)^2`.
6. Product-bar pin `(-77/20, -5/2, 5/2, 28/5)` (slots `5|7` and `0|5` on polygon 0, `1|7` on
   polygon 2, `2|5` on polygon 3): off the support of `z_yz` and `z_pq`, and the norm of `(Eq-1)`
   at `Q = 2` is nonzero for all 16 choices of trace signs.
7. Explicit point `(x_C, P, Y, Z) = (3, 3, 4, 86/11)` where `(Eq-1)` at `Q = 2` vanishes while
   all seam-5 and seam-7 denominators (`t(t-4)`, `p_0 - p_2`, `d(p_0, p_3, p_0)`) are nonzero,
   showing that `(R_quad)` is required to remove the extra hypersurface.
"""
import itertools
from fractions import Fraction as Fr

import sympy as sp

SIGNS = (1, -1)

# 1 ---------------------------------------------------------------------------------------
# Machine relations from Square A and Square B:
#   Y = a t_y + a' t_y^-1,   Z = b t_z + b' t_z^-1
#   x_C = e1 Q t_y^-1 + e2 P t_z^-1 + e3 t_y^-1 t_z^-1 alpha             (R_A)
#   alpha = e4 Q t_z^-1 + e5 P t_y^-1 + e6 x_C t_y^-1 t_z^-1             (R_B)
# Eliminating alpha gives:
#   (1 - e3 e6 t_y^-2 t_z^-2) x_C = (e1 t_y^-1 + e3 e4 t_y^-1 t_z^-2) Q
#                                 + (e2 t_z^-1 + e3 e5 t_y^-2 t_z^-1) P.
# Test compatibility with capping y (t_y = tau, Y = 2, x_C = Q, P/Q/t_z independent)
# and capping z (t_z = ups, Z = 2, x_C = P, P/Q/t_y independent).
# Note: only the products p4 = e3*e4, p5 = e3*e5, p6 = e3*e6 enter the eliminated equation,
# while e3 just rescales alpha -> e3 * alpha.
ty_s, tz_s, P_s, Q_s = sp.symbols("ty tz P Q")
sols = []
for a, a2, b, b2, e1, e2, p4, p5, p6, tau_s, ups_s in itertools.product(SIGNS, repeat=11):
    # Local relations under cappings: Y = 2 at ty = tau_s, Z = 2 at tz = ups_s
    if a * tau_s + a2 * tau_s != 2 or b * ups_s + b2 * ups_s != 2:
        continue
    # Cap y: ty = tau_s, x_C = Q; must vanish identically in (P, Q, tz)
    lhs_y = (1 - p6 / tz_s**2) * Q_s
    rhs_y = (e1 * tau_s + p4 * tau_s / tz_s**2) * Q_s + (e2 + p5) / tz_s * P_s
    if sp.simplify(lhs_y - rhs_y) != 0:
        continue
    # Cap z: tz = ups_s, x_C = P; must vanish identically in (P, Q, ty)
    lhs_z = (1 - p6 / ty_s**2) * P_s
    rhs_z = (e1 + p4) / ty_s * Q_s + (e2 * ups_s + p5 * ups_s / ty_s**2) * P_s
    if sp.simplify(lhs_z - rhs_z) != 0:
        continue
    sols.append((a, a2, b, b2, e1, e2, p4, p5, p6, tau_s, ups_s))

assert len(sols) == 4 and {(t, u) for *_, t, u in sols} == set(itertools.product(SIGNS, repeat=2))
for a, a2, b, b2, e1, e2, p4, p5, p6, tau_s, ups_s in sols:
    # Normalise ty -> tau_s * ty, tz -> ups_s * tz
    assert (a * tau_s, a2 * tau_s, b * ups_s, b2 * ups_s) == (1, 1, 1, 1)
    assert (e1 * tau_s, e2 * ups_s, p4 * tau_s, p5 * ups_s, p6) == (1, 1, -1, -1, 1)
print("1. cappings of y and z uniquely fix the signs of (R_A), (R_B) (4 of 2048): ok")

# 2 ---------------------------------------------------------------------------------------
ty, tz, xC, P, Q, Y, Z = sp.symbols("ty tz xC P Q Y Z")
Y_v, Z_v = ty + 1 / ty, tz + 1 / tz
eq1 = (ty * tz - 1 / (ty * tz)) * xC - (tz - 1 / tz) * Q - (ty - 1 / ty) * P

# Compatibility with capping p (P=2, xC=Z_v, Q=ty*tz + 1/(ty*tz)) and capping q:
assert sp.simplify(eq1.subs({P: 2, xC: Z_v, Q: ty * tz + 1 / (ty * tz)})) == 0
assert sp.simplify(eq1.subs({Q: 2, xC: Y_v, P: ty * tz + 1 / (ty * tz)})) == 0

F5 = xC**2 + P**2 + Z**2 - xC * P * Z - 4
F7 = xC**2 + Q**2 + Y**2 - xC * Q * Y - 4
E_num = sp.expand(ty * tz * eq1)
res_all = sp.factor(sp.resultant(sp.resultant(E_num, ty**2 - Y * ty + 1, ty),
                                 tz**2 - Z * tz + 1, tz))
diff_F = sp.expand((Y**2 - 4) * F5 - (Z**2 - 4) * F7)
assert sp.expand(res_all - diff_F**2) == 0
print("2. eliminating (t_y, t_z) from (Eq-1) gives ((Y^2 - 4) F_5 - (Z^2 - 4) F_7)^2: ok")

# 3 ---------------------------------------------------------------------------------------
p1, p2, p3 = sp.symbols("p1 p2 p3")
p4 = (1 + p2 * p3) / p1
Ay = sp.Matrix([[ty, 0], [0, 1 / ty]])
Az = sp.Matrix([[tz, 0], [0, 1 / tz]])
Ap = sp.Matrix([[p1, p2], [p3, p4]])
Aq = Ap.inv() * Az.inv() * Ay.inv()
P_sl = sp.simplify(Ap.trace())
Q_sl = sp.simplify(Aq.trace())
xC_sl = sp.simplify((Aq * Ay).trace())
xD_sl = sp.simplify((Ap * Ay).trace())

# Verify (R_A), (R_B) with alpha = xD_sl (and e3 = -1, e4 = e5 = +1, e6 = -1):
assert sp.simplify(xC_sl - (Q_sl / ty + P_sl / tz - xD_sl / (ty * tz))) == 0
assert sp.simplify(xD_sl - (Q_sl / tz + P_sl / ty - xC_sl / (ty * tz))) == 0
assert sp.simplify(eq1.subs({P: P_sl, Q: Q_sl, xC: xC_sl})) == 0
assert sp.simplify(F5.subs({P: P_sl, Z: Z_v, xC: xC_sl}) + p2 * p3 * (Z_v**2 - 4)) == 0
assert sp.simplify(F7.subs({Q: Q_sl, Y: Y_v, xC: xC_sl}) + p2 * p3 * (Y_v**2 - 4)) == 0

# Quadratic 3-cube relation (R_quad):
rquad = (xC**2 / (ty * tz) - xC * P / ty - xC * Q / tz + P * Q) - (ty - 1 / ty) * (tz - 1 / tz)
assert sp.simplify(rquad.subs({P: P_sl, Q: Q_sl, xC: xC_sl})
                   - p2 * p3 * (ty - 1 / ty) * (tz - 1 / tz)) == 0
# Compatibility of (R_quad) with all four cappings:
assert sp.simplify(rquad.subs({ty: 1, xC: Q})) == 0
assert sp.simplify(rquad.subs({tz: 1, xC: P})) == 0
assert sp.simplify(rquad.subs({P: 2, xC: Z_v, Q: ty * tz + 1 / (ty * tz)})) == 0
assert sp.simplify(rquad.subs({Q: 2, xC: Y_v, P: ty * tz + 1 / (ty * tz)})) == 0
print("3. SL_2 family satisfies (R_A), (R_B) identically; (R_quad) = p_2 p_3 (t_y-t_y^-1)(t_z-t_z^-1): ok")

# 4 ---------------------------------------------------------------------------------------
# Pass 1 (z_yz) at Q = 2:
eq1_Q2 = eq1.subs(Q, 2)
rquad_Q2 = rquad.subs(Q, 2)
P_sol_Q2 = sp.solve(eq1_Q2, P)[0]
assert sp.simplify(rquad_Q2.subs(P, P_sol_Q2)
                   + (tz - 1 / tz) * (xC - Y_v)**2 / (ty - 1 / ty)) == 0
assert sp.simplify(F5.subs({Z: Z_v, P: P_sol_Q2})
                   - (Z_v**2 - 4) * (xC - Y_v)**2 / (Y_v**2 - 4)) == 0

# Pass 2 (z_pq): swap (y, z, P, Q) <-> (q, p, Z, Y), then set Q = 2, t_q = 1:
tp = sp.symbols("tp")
eq1_pq = eq1.subs({ty: 1, tz: tp, Q: Y, P: Z})
rquad_pq = rquad.subs({ty: 1, tz: tp, Q: Y, P: Z})
assert sp.simplify(eq1_pq - (tp - 1 / tp) * (xC - Y)) == 0
assert sp.simplify(rquad_pq - (xC - Y) * (xC / tp - Z)) == 0
print("4. corner filling Q = 2: z_yz cuts out V_1 U V_{2,z} U V_{2,y}; "
      "z_pq gives (t_p - t_p^-1)(x_C - Y) = 0 and (x_C - Y)(x_C/t_p - Z) = 0: ok")

# 5 ---------------------------------------------------------------------------------------
Dy, Dz = sp.symbols("Dy Dz")
Yl = ty + Dy / ty
Zl = tz + Dz / tz
eq1_l = (ty * tz - Dy * Dz / (ty * tz)) * xC - 2 * Dy * (tz - Dz / tz) - (ty - Dy / ty) * P
rq_l = Dz * xC**2 / (ty * tz) - xC * P / ty - 2 * Dz * xC / tz + 2 * P - (ty - Dy / ty) * (tz - Dz / tz)
F5_l = Dz * xC**2 + P**2 + Dy * Zl**2 - xC * P * Zl - 4 * Dy * Dz
# Check V_1, V_{2,z}, V_{2,y}:
for subs_d in (
    {xC: Yl, P: ty * tz + Dy * Dz / (ty * tz)},
    {Dz: tz**2, P: xC * tz},
    {Dy: ty**2, xC: 2 * ty},
):
    assert sp.simplify(eq1_l.subs(subs_d)) == 0
    assert sp.simplify(rq_l.subs(subs_d)) == 0
Pl_sol = sp.solve(eq1_l, P)[0]
assert sp.simplify(F5_l.subs(P, Pl_sol) * (Yl**2 - 4 * Dy)
                   - Dy * (Zl**2 - 4 * Dz) * (xC - Yl)**2) == 0
assert sp.simplify(rq_l.subs(P, Pl_sol) * (ty - Dy / ty)
                   + (tz - Dz / tz) * (xC - Yl)**2) == 0
print("5. lifted relations with determinant insertions D_y, D_z in H_2(W_C): ok")

# 6 ---------------------------------------------------------------------------------------
POLY = [Fr(-77, 20), Fr(-5, 2), Fr(5, 2), Fr(28, 5)]  # polygons 0, 1, 2, 3
# W_C slots: 5|7 (x_C) and 0|5 (P) on polygon 0, 1|7 (Y) on polygon 2, 2|5 (Z) on polygon 3
p0, p2, p3 = POLY[0]**2, POLY[2]**2, POLY[3]**2
assert p0 not in (0, 4) and p2 not in (0, 4) and p3 not in (0, 4)
assert p0 != p2 and p3 not in (4, (p0 - 2)**2)
norm_Q2 = diff_F.subs(Q, 2)
for sx, sP, sY, sZ in itertools.product(SIGNS, repeat=4):
    val = norm_Q2.subs({
        xC: sp.Rational(sx * POLY[0].numerator, POLY[0].denominator),
        P: sp.Rational(sP * POLY[0].numerator, POLY[0].denominator),
        Y: sp.Rational(sY * POLY[2].numerator, POLY[2].denominator),
        Z: sp.Rational(sZ * POLY[3].numerator, POLY[3].denominator),
    })
    assert val != 0, (sx, sP, sY, sZ)
print("6. product-bar pin is off the support of z_yz and z_pq (all 16 trace sign choices): ok")

# 7 ---------------------------------------------------------------------------------------
pt = {xC: sp.Integer(3), P: sp.Integer(3), Y: sp.Integer(4), Z: sp.Rational(86, 11)}
assert norm_Q2.subs(pt) == 0
p0_pt, p2_pt, p3_pt = Fr(9), Fr(16), Fr(86, 11)**2
assert p0_pt not in (0, 4) and p2_pt not in (0, 4) and p3_pt not in (0, 4)
assert p0_pt != p2_pt and p3_pt not in (4, (p0_pt - 2)**2)
assert F5.subs(pt) != 0 and (xC - Y).subs(pt) != 0
print("7. explicit point (3, 3, 4, 86/11) on norm(Eq-1)=0 off all seam divisors: ok")
