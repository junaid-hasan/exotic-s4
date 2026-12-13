#!/usr/bin/env python3
"""Cut-complex checks for blueprint/spikes/X-page-WC-filling.md (paper X, Sections 7, 9, 11):
the full-twist mapping torus `W_C^0` (before the corner filling at `q`), its `S_2(c_B)` class
in `delta = 0`, the weight-one passes `z_yz = c_B [x] V_y [x] V_z` and `z_pq = c_B [x] V_p [x] V_q`,
their bar-length-two squares and bar-length-three Massey product, and extensions for `W_B`
(`S_2(c_B)` and nontrivial even collar labels `a * z_B`).

Run `uv run --no-project --with numpy python3 scripts/check-wc-filling-cut-complex.py`
(about one minute). Every claim is an assertion; arithmetic is modulo 32003, 2 and 3.

Checks:
0. Braid relation `sigma_1 sigma_2 sigma_1 = sigma_2 sigma_1 sigma_2` fixes the positive
   full twist `tau(a, b) = (a, b - 2a)` about `c_C`; in the decided stacking order
   `[tau(w), g]` (`g` above `tau(w)` in X), `S_2(c_B)` has its bar-length-zero `delta = 0`
   class in bidegree `(2, -2)` at `mu = gamma_(1,1)` and vanishes in the opposite order.
1. Diagonal groups `Hom^{delta <= 1}(L, Phi_C L)` for `z_yz` and `z_pq`, symmetry `b <-> 2 - b`,
   and the bar-length-one identifications `hom(y z, Phi_C(gamma_(1,2))) = k` and
   `hom(c_B, Phi_C(y z)) = k`.
2. Square A (`c_C -> qy, pz -> gamma_(1,1) y z`) and Square B (`gamma_(1,1) -> qz, py -> c_C y z`)
   for `z_yz` in `W_C^0`, modulo 32003, 2, 3: all four components nonzero with exact coordinates
   `(x_C eta, Q t_y^-1 eta, P t_z^-1 eta, t_y^-1 t_z^-1 alpha)` and
   `(alpha, Q t_z^-1 eta, P t_y^-1 eta, x_C t_y^-1 t_z^-1 eta)`.
3. The 3-cube at `w_0 = c_B` (`c_C c_C y z -> {c_C py, c_C qz, O y z} -> {pq, yz, yz} -> c_B`)
   into `Phi_C(c_B)`: all intermediate obstruction groups vanish and the Massey product
   `rho_3(m) in H^(0,1) hom(c_B, Phi_C(c_B))` is nonzero modulo 32003, 2, 3.
4. `W_B` extensions: `hom(c_B c_B, Phi_B(c_B c_B)) = {(0,1): 2}` and `hom(c_C c_C, Phi_C(c_C c_C))
   = {(0,1): 2}` (no `(-1, 2)` or `delta = 0` class), and nontrivial even collar labels
   `a in {z z, y y, p p}` on `z_B` stay strictly in bidegree `(0, 1)` for `delta <= 1`, `-2 <= h <= 1`,
   with the exact Catalan dimensions.
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cut_complex_arc import (ArcStack, Primitives, add_to, apply_map, class_reps,  # noqa: E402
                             dot_map, find_site, signed, site_map)
from cut_complex_trace import (CB, CC, G11, GM, System, line, per, square)  # noqa: E402

PRIMES = (32003, 2, 3)


def sigma1(v):
    return (v[0] + v[1], v[1])


def sigma2(v):
    return (v[0], v[1] - v[0])


def tau(v):
    return (v[0], v[1] - 2 * v[0])


def hom_table(S, hs=(-2, -1, 0, 1, 2), ds=(0, 1)):
    out = {}
    for h in hs:
        for d in ds:
            q = d - h
            if S.basis(h, q):
                v = S.homology(h, q)
                if v:
                    out[(h, q)] = v
    return out


def square_at(Y, w2, a, b, h_m, q_m):
    """Same as `cut_complex_trace.square`, with explicit `(h_m, q_m)` for `m`."""
    H = Y.hom
    w1, w1p, w0 = w2 ^ {a}, w2 ^ {b}, w2 ^ {a, b}
    p = Y.p
    s0, s1, s2 = H(w2, w0), H(w1, w0), H(w1p, w0)
    t1, t2 = H(w2, w1), H(w2, w1p)
    q_m1 = q_m + 1
    assert Y.commute(s0, [s1, H(w0, w0)], [s2, H(w0, w0)], [(h_m, q_m)]) == {"+"}
    sgn_set = Y.commute(s0, [t1, H(w2, w2)], [t2, H(w2, w2)], [(h_m, q_m)])
    assert len(sgn_set) == 1 and sgn_set <= {"+", "-"}, sgn_set
    sgn = 1 if "+" in sgn_set else -1
    assert Y.S(s1).homology(h_m, q_m1) == 0 and Y.S(s2).homology(h_m, q_m1) == 0
    assert Y.S(t1).homology(h_m, q_m1) == 0 and Y.S(t2).homology(h_m, q_m1) == 0
    pr1, pr2 = Primitives(Y.S(s1), h_m - 1, q_m1), Primitives(Y.S(s2), h_m - 1, q_m1)
    pt1, pt2 = Primitives(Y.S(t1), h_m - 1, q_m1), Primitives(Y.S(t2), h_m - 1, q_m1)
    out = []
    for m in class_reps(Y.S(s0), h_m, q_m):
        k = pr1.solve(Y.mv(m, s0, s1))
        kp = pr2.solve(Y.mv(m, s0, s2))
        k3 = pt1.solve(Y.mv(m, s0, t1))
        k3p = pt2.solve(Y.mv(m, s0, t2))
        c0 = Y.mv(k, s1, H(w0, w0))
        add_to(c0, Y.mv(kp, s2, H(w0, w0)), -1, p)
        c1 = Y.mv(k3, t1, H(w1, w1))
        add_to(c1, Y.mv(k, s1, H(w1, w1)), -1, p)
        c1p = Y.mv(kp, s2, H(w1p, w1p))
        add_to(c1p, Y.mv(k3p, t2, H(w1p, w1p)), -1, p)
        c2 = Y.mv(k3p, t2, H(w2, w2))
        if sgn == -1:
            c2 = {x: (-v) % p for x, v in c2.items()}
        add_to(c2, Y.mv(k3, t1, H(w2, w2)), -1, p)
        out.append({"w0": (w0, c0), "w1": (w1, c1), "w1'": (w1p, c1p), "w2": (w2, c2)})
    return out


def dot_pairs(S, c, group, p):
    """Pairs `(name1, name2)` in `group = [(name, curve_idx), ...]` whose dots agree on `c`."""
    pr = Primitives(S, -1, 3)
    eqs = []
    for (n1, i1), (n2, i2) in itertools.combinations(group, 2):
        d1 = apply_map(dot_map(S, (i1, 0)), c, p)
        d2 = apply_map(dot_map(S, (i2, 0)), c, p)
        diff = dict(d1)
        add_to(diff, d2, -1, p)
        if not pr.residue(diff):
            eqs.append((n1, n2))
    return eqs


# 0 ---------------------------------------------------------------------------------------
for a in range(-3, 4):
    for b in range(-3, 4):
        v = (a, b)
        assert sigma1(sigma2(sigma1(v))) == sigma2(sigma1(sigma2(v)))
        assert tau(v) == sigma2(sigma2(v))
        # Conjugating sigma1 * tau by sigma2 gives sigma2 * sigma1 * sigma2, whose square is -I.
        w = sigma1(tau(v))
        assert sigma1(tau(w)) == (-a, -b)

for p in PRIMES:
    S_dec = ArcStack([line(G11, 0), line(GM, 1)], [line(CB, 2), line(CB, 3)], p)
    S_dec_1 = ArcStack([line(G11, 0), line(GM, 1)], [], p)
    S_opp = ArcStack([line(GM, 1), line(G11, 0)], [line(CB, 2), line(CB, 3)], p)
    assert hom_table(S_dec, range(-2, 3), (0,)) == {(2, -2): 1}
    assert hom_table(S_dec_1, range(-2, 3), (0,)) == {}
    assert hom_table(S_opp, range(-2, 3), (0, 1)) == {}
print("0. positive full twist tau(a,b)=(a,b-2a) and S_2(c_B) class in (2,-2) mod 32003, 2, 3: ok")

# 1 ---------------------------------------------------------------------------------------
z_yz = [line(CB, 0), per("y", 1), per("z", 1)]
z_pq = [line(CB, 0), per("p", 1), per("q", 1)]


def mk_bot(spec):
    return [per(x, 9) if isinstance(x, str) else line(x, 2) for x in spec]


def mk_tau(spec):
    return [per(x, 5) if isinstance(x, str) else line(tau(x), 1) for x in spec]


expected_yz = [
    ([], {(0, 1): 1}, {(0, 1): 1}),
    (["y"], {(0, 1): 2}, {(0, 1): 2}),
    (["z"], {(0, 1): 2}, {(0, 1): 2}),
    (["p"], {(0, 1): 1}, {(0, 1): 1}),
    (["q"], {(0, 1): 1}, {(0, 1): 1}),
    (["y", "z"], {(0, 1): 4}, {(0, 1): 4}),
    (["p", "q"], {(0, 1): 1}, {(0, 1): 1}),
    ([CC], {(0, 1): 1}, {(0, 1): 1}),
    ([CB], {(0, 1): 1}, {(0, 1): 1}),
    ([G11], {(0, 1): 1}, {}),
    ([GM], {}, {(0, 1): 1}),
    ([(1, 2)], {(0, 1): 1}, {(0, 1): 1}),
]
for spec, exp_dec, exp_opp in expected_yz:
    w_b, tw = mk_bot(spec), mk_tau(spec)
    assert hom_table(ArcStack(tw + z_yz, w_b), range(-2, 3), (0, 1)) == exp_dec, spec
    assert hom_table(ArcStack(z_yz + tw, w_b), range(-2, 3), (0, 1)) == exp_opp, spec

expected_pq = [
    ([], {(0, 1): 1}, {(0, 1): 1}),
    (["p"], {(0, 1): 2}, {(0, 1): 2}),
    (["q"], {(0, 1): 2}, {(0, 1): 2}),
    (["y"], {(0, 1): 1}, {(0, 1): 1}),
    (["z"], {(0, 1): 1}, {(0, 1): 1}),
    (["p", "q"], {(0, 1): 4}, {(0, 1): 4}),
    ([CC], {(0, 1): 1}, {(0, 1): 1}),
    ([CB], {(0, 1): 1}, {(0, 1): 1}),
    ([G11], {(0, 1): 1}, {}),
    ([GM], {}, {(0, 1): 1}),
]
for spec, exp_dec, exp_opp in expected_pq:
    w_b, tw = mk_bot(spec), mk_tau(spec)
    assert hom_table(ArcStack(tw + z_pq, w_b), range(-2, 3), (0, 1)) == exp_dec, spec
    assert hom_table(ArcStack(z_pq + tw, w_b), range(-2, 3), (0, 1)) == exp_opp, spec

# Bar-length-1 identifications at gamma_(1,2) and c_B:
assert ArcStack(mk_tau([(1, 2)]) + z_yz, mk_bot(["y", "z"])).homology(0, 0) == 1
assert ArcStack(mk_tau(["y", "z"]) + z_yz, mk_bot([CB])).homology(0, 0) == 1
print("1. diagonal groups for z_yz and z_pq and bar-length-1 identifications: ok")

# 2 ---------------------------------------------------------------------------------------
# Square A: w0 = c_C, w1 = q y, w1' = p z, w2 = g(1,1) y z
topA = [line(GM, 1), per("y", 5), per("z", 5), line(CB, 0), per("y", 1), per("z", 1)]
botA = [line(G11, 2), per("y", 9), per("z", 9)]
sA = find_site(topA, botA, 0, 2, nth=0)
sB = find_site(topA, botA, 0, 1, others=[sA], nth=6)
bA = find_site(topA, botA, 6, 8, others=[sA, sB])
bB = find_site(topA, botA, 6, 7, others=[sA, sB, bA])
sitesA = {"sA": sA, "sB": sB, "bA": bA, "bB": bB}
for nm, i, j, u in [("ny_z", 3, 4, 1), ("nz_z", 3, 5, 2), ("ny_s", 3, 1, None),
                    ("nz_s", 3, 2, None), ("cup_y", 1, 4, None), ("cup_z", 2, 5, None)]:
    sitesA[nm] = find_site(topA, botA, i, j, others=list(sitesA.values()), under=u)

# Square B: w0 = g(1,1), w1 = q z, w1' = p y, w2 = c_C y z
topB = [line(CC, 1), per("y", 5), per("z", 5), line(CB, 0), per("y", 1), per("z", 1)]
botB = [line(CC, 2), per("y", 9), per("z", 9)]
s1B = find_site(topB, botB, 0, 1, under=3, nth=0)
s2B = find_site(topB, botB, 0, 2, others=[s1B], under=3, nth=0)
b1B = find_site(topB, botB, 6, 7, others=[s1B, s2B], nth=0)
b2B = find_site(topB, botB, 6, 8, others=[s1B, s2B, b1B], nth=3)

E = frozenset()
for p in PRIMES:
    YA = System(topA, botA, sitesA, {"bA": "sA", "bB": "sB"}, p)
    w0, w1, w1p = frozenset({"bA", "bB"}), frozenset({"bA"}), frozenset({"bB"})
    compsA, = square(YA, E, "bA", "bB")
    for nm, (w, c) in compsA.items():
        assert YA.is_class(YA.hom(w, w), c), (p, nm)
    st1 = YA.hom(w1, w1)
    co1 = YA.coords(st1, compsA["w1"][1],
                    [YA.named(st1, ["ny_z", "nz_z"])[0], YA.named(st1, ["ny_s", "nz_z"])[0]])
    assert co1[0] == 0 and (p == 2 or co1[1] in (1, -1)), (p, co1)
    st1p = YA.hom(w1p, w1p)
    co1p = YA.coords(st1p, compsA["w1'"][1],
                     [YA.named(st1p, ["ny_z", "nz_z"])[0], YA.named(st1p, ["ny_z", "nz_s"])[0]])
    assert co1p[0] == 0 and (p == 2 or co1p[1] in (1, -1)), (p, co1p)
    assert dot_pairs(YA.S(E), compsA["w2"][1], [("y_w", 7), ("y_s", 1), ("y_z", 4)], p) == [("y_w", "y_z")]
    assert dot_pairs(YA.S(E), compsA["w2"][1], [("z_w", 8), ("z_s", 2), ("z_z", 5)], p) == [("z_w", "z_z")]

    YB = System(topB, botB, {"s1": s1B, "s2": s2B, "b1": b1B, "b2": b2B},
                {"b1": "s1", "b2": "s2"}, p)
    compsB, = square_at(YB, E, "b1", "b2", 1, -1)
    for nm, (w, c) in compsB.items():
        assert YB.is_class(YB.hom(w, w), c), (p, nm)
    w1B, c1B = compsB["w1"]
    w1pB, c1pB = compsB["w1'"]
    w2B, c2B = compsB["w2"]
    assert dot_pairs(YB.S(YB.hom(w1B, w1B)), c1B, [("z_w", 8), ("z_s", 2), ("z_z", 5)], p) == [("z_w", "z_z")]
    assert dot_pairs(YB.S(YB.hom(w1pB, w1pB)), c1pB, [("y_w", 7), ("y_s", 1), ("y_z", 4)], p) == [("y_w", "y_z")]
    assert dot_pairs(YB.S(YB.hom(w2B, w2B)), c2B, [("y_w", 7), ("y_s", 1), ("y_z", 4)], p) == [("y_w", "y_z")]
    assert dot_pairs(YB.S(YB.hom(w2B, w2B)), c2B, [("z_w", 8), ("z_s", 2), ("z_z", 5)], p) == [("z_w", "z_z")]
print("2. Square A (c_C) and Square B (gamma_(1,1)) in W_C^0, all 4 components mod 32003, 2, 3: ok")

# 3 ---------------------------------------------------------------------------------------
# 3-cube at w0 = c_B into Phi_C(c_B) = [gamma_(1,-2), c_B, y_z, z_z]
top3 = [line((1, -2), 1), line(CB, 0), per("y", 1), per("z", 1)]
bot3 = [line(CC, 2), line(CC, 3), per("y", 9), per("z", 9)]
b1_3 = find_site(top3, bot3, 4, 7)
b2_3 = find_site(top3, bot3, 5, 6, others=[b1_3])
b3_3 = find_site(top3, bot3, 4, 5, others=[b1_3, b2_3], nth=0)
sites3 = [b1_3, b2_3, b3_3]

for p in PRIMES:
    S3 = {st: ArcStack(top3, bot3, p, sites=sites3, site_state=st)
          for st in itertools.product((0, 1), repeat=3)}
    assert S3[(0, 0, 0)].homology(2, -2) == 1
    for st in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        assert S3[st].homology(2, -1) == 0 and S3[st].homology(1, 0) == 0
    for st in ((1, 1, 0), (1, 0, 1), (0, 1, 1)):
        assert S3[st].homology(1, 0) == 0 and S3[st].homology(0, 1) == 0
    assert S3[(1, 1, 1)].homology(0, 1) == 1

    def mv3(a, b, v):
        return apply_map(site_map(S3[a], S3[b]), v, p)

    m, = class_reps(S3[(0, 0, 0)], 2, -2)
    k1 = Primitives(S3[(1, 0, 0)], 1, -1).solve(mv3((0, 0, 0), (1, 0, 0), m))
    k2 = Primitives(S3[(0, 1, 0)], 1, -1).solve(mv3((0, 0, 0), (0, 1, 0), m))
    k3 = Primitives(S3[(0, 0, 1)], 1, -1).solve(mv3((0, 0, 0), (0, 0, 1), m))

    def sub(v1, v2):
        out = dict(v1)
        add_to(out, v2, -1, p)
        return out

    l12 = Primitives(S3[(1, 1, 0)], 0, 0).solve(sub(mv3((1, 0, 0), (1, 1, 0), k1),
                                                    mv3((0, 1, 0), (1, 1, 0), k2)))
    l13 = Primitives(S3[(1, 0, 1)], 0, 0).solve(sub(mv3((1, 0, 0), (1, 0, 1), k1),
                                                    mv3((0, 0, 1), (1, 0, 1), k3)))
    l23 = Primitives(S3[(0, 1, 1)], 0, 0).solve(sub(mv3((0, 1, 0), (0, 1, 1), k2),
                                                    mv3((0, 0, 1), (0, 1, 1), k3)))
    rho3 = mv3((1, 1, 0), (1, 1, 1), l12)
    add_to(rho3, mv3((1, 0, 1), (1, 1, 1), l13), -1, p)
    add_to(rho3, mv3((0, 1, 1), (1, 1, 1), l23), 1, p)
    assert not apply_map(S3[(1, 1, 1)].d, rho3, p)
    assert Primitives(S3[(1, 1, 1)], -1, 1).residue(rho3), p
print("3. 3-cube Massey product rho_3(m) at w_0 = c_B nonzero mod 32003, 2, 3: ok")

# 4 ---------------------------------------------------------------------------------------
z_B = [line(CC, 0), per("q", 1), per("y", 1)]
assert hom_table(ArcStack([line(CB, 1), line(CB, 2)] + z_B, [line(CB, 3), line(CB, 4)]),
                 range(-2, 3), (0, 1)) == {(0, 1): 2}
assert hom_table(ArcStack([line(CC, 1), line(CC, 2)] + z_yz, [line(CC, 3), line(CC, 4)]),
                 range(-2, 3), (0, 1)) == {(0, 1): 2}

collar_expected = {
    "z": ([per("z", 2), per("z", 3)], [1, 5, 5, 2, 2]),
    "y": ([per("y", 2), per("y", 3)], [2, 4, 14, 4, 4]),
    "p": ([per("p", 2), per("p", 3)], [1, 2, 5, 4, 4]),
}
w_cases = [
    ([], []),
    ([per("z", 8), per("z", 9)], [per("z", 5), per("z", 6)]),
    ([per("y", 8), per("y", 9)], [per("y", 5), per("y", 6)]),
    ([per("p", 8), per("p", 9)], [per("q", 5), per("q", 6)]),
    ([per("q", 8), per("q", 9)], [per("p", 5), per("p", 6)]),
]
for a_nm, (a_curves, dims) in collar_expected.items():
    for (w_bot, sw_top), dim in zip(w_cases, dims):
        S = ArcStack(sw_top + z_B + a_curves, w_bot)
        assert hom_table(S, range(-2, 2), (0, 1)) == {(0, 1): dim}, (a_nm, dim)
print("4. S_2(c_B), S_2(c_C) and nontrivial even collar labels a*z_B stay in (0,1): ok")
