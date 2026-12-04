"""verify3 / check_pairings.py -- equivariant alternating pairings (Lemmas vanishing, interp, block7;
Prop A case analysis). Exact arithmetic mod p. Usage: python check_pairings.py PART
PART in: interp, vanish7, vanish5, vanish11, block7, ker4"""
import sys
from math import comb
from ff import partitions, jordan_nilpotent, matmul, matvec, nullspace
from equiv import equiv_space, pair_nonzero, beta_eval


def setup(vparts, wparts, p):
    D, lab = jordan_nilpotent(vparts)
    E, _ = jordan_nilpotent(wparts)
    maps = equiv_space(D, E, p)
    return D, E, lab, maps


def hyp_ii_max(lab, maps):
    """max{u+w : beta(x^c_{i+u}, x^{c'}_{j+w}) != 0 for distinct sources x^c_i != x^{c'}_j}; -1 if beta==0."""
    best = -1
    n = len(lab)
    for A in range(n):
        for B in range(A + 1, n):
            if not pair_nonzero(maps, A, B):
                continue
            (c, s), (c2, s2) = lab[A], lab[B]
            for i in range(s + 1):
                for j in range(s2 + 1):
                    if (c, i) == (c2, j):
                        continue
                    best = max(best, (s - i) + (s2 - j))
    return best


# ---- polynomial helpers over F_p (coefficient lists, low degree first) ----
def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def binom_poly(u, p):
    """binom(t,u) = t(t-1)...(t-u+1)/u! as polynomial in t over F_p (requires u<p)."""
    r = [1]
    for k in range(u):
        r = pmul(r, [(-k) % p, 1], p)
    f = 1
    for k in range(1, u + 1):
        f = f * k
    iv = pow(f % p, p - 2, p)
    return [(x * iv) % p for x in r]


def step2_degree(D, maps, m, p):
    """max over basis maps and pairs a<b of deg_t beta(h(t)e_a, h(t)e_b), h(t)=sum_{u<=6} C(t,u) D^u."""
    d = len(D)
    Dp = [[[int(i == j) for j in range(d)] for i in range(d)]]
    for u in range(1, p):
        Dp.append(matmul(Dp[-1], D, p))
    bp = [binom_poly(u, p) for u in range(p)]
    deg = -1
    for B in maps:
        for a in range(d):
            for b in range(a + 1, d):
                poly = [[0] * m for _ in range(2 * p)]
                for u in range(p):
                    xa = [Dp[u][i][a] for i in range(d)]
                    if not any(xa):
                        continue
                    for w in range(p):
                        xb = [Dp[w][i][b] for i in range(d)]
                        if not any(xb):
                            continue
                        val = beta_eval(B, xa, xb, m, p)
                        if not any(val):
                            continue
                        cw = pmul(bp[u], bp[w], p)
                        for t, c in enumerate(cw):
                            if c:
                                for k in range(m):
                                    poly[t][k] = (poly[t][k] + c * val[k]) % p
                for t in range(len(poly)):
                    if any(poly[t]):
                        deg = max(deg, t)
    return deg


def part_interp():
    p = 7
    ranges = {2: 9, 3: 7, 4: 5}
    total = fails = 0
    worst = {}
    for m, dmax in ranges.items():
        cnt = 0
        for d in range(1, dmax + 1):
            for vp in partitions(d, 7):
                for wp in partitions(m):
                    D, E, lab, maps = setup(vp, wp, p)
                    mx = hyp_ii_max(lab, maps)
                    dg = step2_degree(D, maps, m, p)
                    cnt += 1
                    if mx > 6 or dg > 6:
                        fails += 1
                        print("FAIL", m, vp, wp, mx, dg)
                    worst[m] = max(worst.get(m, -1), mx)
                    assert dg <= mx, (vp, wp, mx, dg)
        print(f"m={m}: {cnt} cases, worst hyp(ii) value {worst[m]}")
        total += cnt
    print(f"interp total {total} cases, {fails} failures")
    # sensitivity controls
    for vp, wp in [((7,), (3,)), ((7, 7), (2,)), ((7,), (4,)), ((6, 6), (2,))]:
        D, E, lab, maps = setup(vp, wp, p)
        print("control", vp, wp, "hyp(ii) max =", hyp_ii_max(lab, maps), " step-2 degree =",
              step2_degree(D, maps, sum(wp), p))


def kernel_basis(M, p):
    return nullspace(M, len(M[0]), p)


def part_vanish(p, dmax):
    """Lemma vanishing, strengthened: for ALL x0 in ker D^a, y0 in ker D^b (bilinear, so bases suffice)."""
    cases = viol = 0
    tight = 0      # cases where bound-1 is attained (shows the check can fail)
    ctrl_viol = 0
    for d in range(1, dmax + 1):
        for vp in partitions(d):
            D, lab = jordan_nilpotent(vp)
            Dp = [[[int(i == j) for j in range(d)] for i in range(d)]]
            for _ in range(d + 1):
                Dp.append(matmul(Dp[-1], D, p))
            kers = {a: kernel_basis(Dp[a], p) for a in set(vp)}
            for m in range(1, 5):
                for wp in partitions(m):
                    E, _ = jordan_nilpotent(wp)
                    maps = equiv_space(D, E, p)
                    cases += 1
                    hit_ctrl = False
                    for a in kers:
                        for b in kers:
                            bound = min(a, b) + m - 1
                            for x0 in kers[a]:
                                for y0 in kers[b]:
                                    for i in range(0, d + 1):
                                        xi = matvec(Dp[i], x0, p)
                                        if not any(xi):
                                            continue
                                        for j in range(0, d + 1):
                                            if i + j < bound - 1:
                                                continue
                                            yj = matvec(Dp[j], y0, p)
                                            if not any(yj):
                                                continue
                                            for B in maps:
                                                if any(beta_eval(B, xi, yj, m, p)):
                                                    if i + j >= bound:
                                                        viol += 1
                                                        print("VIOLATION", p, vp, wp, a, b, i, j)
                                                    else:
                                                        hit_ctrl = True
                                                    break
                    if hit_ctrl:
                        ctrl_viol += 1
    print(f"vanishing p={p}, d<={dmax}, m<=4: {cases} (V,W) type pairs, {viol} violations; "
          f"bound lowered by 1 is violated in {ctrl_viol} pairs (negative control)")


def part_block7():
    def test(p, wp):
        D, E, lab, maps = setup((7,), wp, p)
        idx = {l: i for i, l in enumerate(lab)}
        r = []
        for s, t in [(2, 6), (3, 5)]:
            r.append(pair_nonzero(maps, idx[(0, s)], idx[(0, t)]))
        return r
    for wp in partitions(3):
        print("p=7 V=(7) W=", wp, "beta(x2,x6)!=0?, beta(x3,x5)!=0? :", test(7, wp))
    for p, wp in [(7, (4,)), (7, (3, 1)), (11, (3,)), (5, (3,)), (13, (3,))]:
        print("control p=%d W=%s :" % (p, wp), test(p, wp))


def part_ker4():
    p = 7
    bigs = [vp for d in range(1, 10) for vp in partitions(d) if max(vp) >= 8]
    print("types with d<=9 and a block >=8:", bigs)
    for vp in bigs + [(7, 2), (7, 1, 1)]:
        for wp in [(2,), (1, 1), (3,)]:
            D, E, lab, maps = setup(vp, wp, p)
            D4 = D
            for _ in range(3):
                D4 = matmul(D4, D, p)
            K = kernel_basis(D4, p)
            iso = all(not any(beta_eval(B, x, y, len(wp), p)) for B in maps for x in K for y in K)
            print("ker D^4 isotropic:", vp, wp, "dim", len(K), iso)


if __name__ == "__main__":
    part = sys.argv[1]
    if part == "interp":
        part_interp()
    elif part.startswith("vanish"):
        p = int(part[6:])
        part_vanish(p, 9 if p == 7 else 8)
    elif part == "block7":
        part_block7()
    elif part == "ker4":
        part_ker4()
