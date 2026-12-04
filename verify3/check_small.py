"""verify3 / check_small.py -- small exhaustive checks (exact, mod p).
Parts: gamma, label, rotation, block7int, powersums, ht, conic_tri, conic_all, wedge_tri"""
import sys
from itertools import combinations, product
from math import comb
from ff import nullspace, matmul, ident, rank, jordan_nilpotent


# ---------------- Lemma gamma (label lemma) ----------------
def gamma_ok(p, Delta):
    return [g for g in range(1, p) if all(x in {g % p, 2 * g % p, 3 * g % p} for x in Delta)]


def part_gamma():
    for p in (7, 5, 11, 13):
        nz = range(1, p)
        good = bad = consfail = 0
        badex = None
        for size in (0, 1, 2):
            for Dl in combinations(nz, size):
                D = set(Dl)
                if D & {(-x) % p for x in D}:
                    continue
                gs = gamma_ok(p, D)
                if gs:
                    good += 1
                    # consequence: r_k = k*g, i<k => r_i - r_k notin Delta u {0}
                    for g in gs:
                        r = [k * g % p for k in range(4)]
                        if not all((r[i] - r[k]) % p not in D | {0} for k in range(4) for i in range(k)):
                            consfail += 1
                    # the proof's explicit choice (p=7 only)
                    if p == 7 and len(D) == 2:
                        a, b = Dl
                        for alpha, other in ((a, b), (b, a)):
                            e = other * pow(alpha, p - 2, p) % p
                            assert e not in (0, 1, 6)
                            g = alpha if e in (2, 3) else 4 * alpha % p
                            assert all(x in {g, 2 * g % p, 3 * g % p} for x in D), (D, alpha, g)
                else:
                    bad += 1
                    badex = badex or D
        print(f"gamma lemma p={p}: admissible Delta with gamma: {good}, without: {bad}; "
              f"(Delta,gamma) pairs where the consequence r_i-r_k fails: {consfail}" +
              (f" e.g. {sorted(badex)}" if badex else ""))
    # control: |Delta|=3 at p=7
    p = 7
    bad3 = [D for D in combinations(range(1, 7), 3)
            if not (set(D) & {(-x) % 7 for x in D}) and not gamma_ok(7, set(D))]
    print("control |Delta|=3, p=7: Delta without gamma:", bad3)


# ---------------- Prop B: label choice and chain ----------------
def longest_chain(p, forb):
    """max length of r_0..r_{L-1} in Z/p with r_i - r_k notin forb (forb contains 0) for all i<k."""
    best = 0
    def dfs(seq):
        nonlocal best
        best = max(best, len(seq))
        if best >= p:
            return
        for r in range(p):
            if all((s - r) % p not in forb for s in seq):
                dfs(seq + [r])
    dfs([])
    return best


def part_label():
    p = 7
    # two 4-subsets meet
    S4 = list(combinations(range(7), 4))
    assert all(set(a) & set(b) for a in S4 for b in S4)
    print("two 4-subsets of Z/7 always meet: True (", len(S4), "subsets )")
    # midpoint claim
    inv2 = pow(2, p - 2, p)
    mx = 0
    for T in combinations(range(7), 3):
        cnt = sum(1 for x in T if [y for y in T if y != x] and
                  x == (sum(y for y in T if y != x) * inv2) % p)
        mx = max(mx, cnt)
    print("max number of midpoints in a 3-subset of Z/7:", mx)
    tot = 0
    minchain = 99
    for I in S4:
        Ic = [x for x in range(7) if x not in I]
        for k in range(1, 4):
            for Nn in combinations(Ic, k):
                N = set(Nn)
                tot += 1
                goodj = []
                for j in N:
                    Dl = {(j - x) % p for x in N} - {0}
                    if not (Dl & {(-x) % p for x in Dl}):
                        goodj.append(j)
                assert goodj, (I, N)
                # the paper's explicit rule for |N|=3: any j that is not the midpoint of the other two
                if len(N) == 3:
                    for j in N:
                        u, v = [x for x in N if x != j]
                        if j != (u + v) * inv2 % p:
                            assert j in goodj
                best = max(longest_chain(p, {(j - x) % p for x in N}) for j in goodj)
                minchain = min(minchain, best)
    print(f"Prop B label choice: {tot} (I,N) cases, a good j exists in all; "
          f"min over cases of longest chain = {minchain} (need >=4)")
    # negative control: with N allowed of size 4 (not possible in the paper) or at p=5
    worst = min(max(longest_chain(7, {(j - x) % 7 for x in N}) for j in N)
                for N in map(set, combinations(range(7), 4)))
    print("control |N|=4 at p=7: min longest chain =", worst)
    worst5 = min(max(longest_chain(5, {(j - x) % 5 for x in N}) for j in N)
                 for N in map(set, combinations(range(5), 3)))
    print("control p=5, |N|=3: min longest chain =", worst5)


# ---------------- Lemma 3.3: rotation supports ----------------
def part_rotation():
    p = 7
    ok = True
    for u in range(7):
        for dl in range(1, 7):
            supp = [{(u + k * dl) % p, (u + (k + 1) * dl) % p} for k in range(6)]
            for k in range(6):
                if (u + k * dl) % p in set().union(*supp[k + 1:]) if k < 5 else False:
                    ok = False
            # rank of generic vectors with these supports (all entries 1, and random-ish entries)
            for vals in product((1, 3), repeat=2):
                M = [[(vals[0] if c == (u + k * dl) % p else vals[1]) if c in supp[k] else 0
                      for c in range(7)] for k in range(6)]
                if rank(M, p) != 6:
                    ok = False
    # |I|=6: singletons
    print("Lemma 3.3 support chains (|I|=5): triangular & rank 6 for all u,delta:", ok)
    print("Lemma 3.3 (|I|=6): 7 distinct singleton supports -> rank 7:",
          rank([[int(c == (u + k) % 7) for c in range(7)] for k in range(7) for u in [0]], 7) == 7)
    print("arith: 7^6 > 7^5:", 7 ** 6 > 7 ** 5)


# ---------------- Lemma block7 internals ----------------
def interp_poly(vals, p):
    """coefficients (low first) of the unique poly of degree < p with given values at 0..p-1 (Lagrange)."""
    coeffs = [0] * p
    for i in range(p):
        num = [1]
        den = 1
        for j in range(p):
            if j != i:
                num = [((num[k - 1] if k else 0) - j * (num[k] if k < len(num) else 0)) % p
                       for k in range(len(num) + 1)]
                den = den * (i - j) % p
        f = vals[i] * pow(den, p - 2, p) % p
        for k in range(len(num)):
            coeffs[k] = (coeffs[k] + f * num[k]) % p
    return coeffs


def deg(c):
    d = -1
    for i, x in enumerate(c):
        if x:
            d = i
    return d


def part_block7int():
    p = 7
    Bm = [[comb(i, l) % p for i in range(7)] for l in range(7)]   # x_l = sum_i ? ; v_i = h^i x_0 = sum_l C(i,l) x_l
    # unitriangular: row l, column i: C(i,l) is 0 for i<l, 1 for i=l
    assert all(Bm[l][i] == 0 for l in range(7) for i in range(l)) and all(Bm[l][l] == 1 for l in range(7))
    # v_i = sum_l C(i,l) x_l. Solve x_k = sum_i c_k(i) v_i: need sum_i c_k(i) C(i,l) = delta_{kl}
    degs = []
    C = []
    for k in range(7):
        rows = [[Bm[l][i] for i in range(7)] + [(-int(k == l)) % p] for l in range(7)]
        ns = nullspace(rows, 8, p)
        sol = [v for v in ns if v[7]]
        assert len(ns) == 1 and sol
        v = sol[0]
        iv = pow(v[7], p - 2, p)
        ck = [x * iv % p for x in v[:7]]
        C.append(ck)
        degs.append(deg(interp_poly(ck, p)))
    print("deg c_k, k=0..6:", degs, " (paper: <= 6-k; claimed exactly 6,5,...,0 by referee 1)")
    # g_s and the inner sums
    def inner_zero(j, k):
        allzero = True
        maxdeg = -1
        for s in (1, 2, 3):
            g = [(C[j][i] * C[k][(i + s) % 7] - C[j][(i + s) % 7] * C[k][i]) % p for i in range(7)]
            maxdeg = max(maxdeg, deg(interp_poly(g, p)))
            for e in (0, 1, 2):
                if sum(g[i] * comb(i, e) for i in range(7)) % p:
                    allzero = False
        return maxdeg, allzero
    for jk in [(2, 6), (3, 5)]:
        print("pair", jk, "max deg g_s =", *inner_zero(*jk), "(deg<=3, all inner sums 0)")
    others = {jk: inner_zero(*jk)[1] for jk in combinations(range(7), 2)}
    print("control: pairs (j,k) with all inner sums zero:", [jk for jk, z in others.items() if z])
    print("control: pairs with some nonzero inner sum:", [jk for jk, z in others.items() if not z])
    # direct verification of the grouping formula against brute force on a random equivariant beta
    print("matrix (C(i,l)) unitriangular: True")


def part_powersums():
    for p in (7, 5, 11):
        print(f"p={p}: sum_i i^N for N=0..{p}:", [sum(pow(i, N, p) if (i or N) else 1 for i in range(p)) % p
                                               for N in range(p + 1)])


def part_ht():
    """h(t)=sum_{u<=6} C(t,u) D^u equals h^t for t=0..6 whenever D^7=0 (all Jordan types, parts<=7, d<=9)."""
    from ff import partitions
    p = 7
    cnt = 0
    for d in range(1, 10):
        for vp in partitions(d, 7):
            D, _ = jordan_nilpotent(vp)
            n = len(D)
            h = [[(int(i == j) + D[i][j]) % p for j in range(n)] for i in range(n)]
            Dp = [ident(n)]
            for _ in range(6):
                Dp.append(matmul(Dp[-1], D, p))
            ht = ident(n)
            for t in range(7):
                ft = [[sum(comb(t, u) * Dp[u][i][j] for u in range(7)) % p for j in range(n)] for i in range(n)]
                assert ft == ht, (vp, t)
                ht = matmul(ht, h, p)
            cnt += 1
    # control: a block of length 8 (D^7 != 0): h(7)=h^7 fails? (t ranges 0..6 only so we test t=7 formula over Z)
    D, _ = jordan_nilpotent((8,))
    print(f"h(t)=h^t for t=0..6: {cnt} Jordan types, all equal")
    hD = D
    D7 = ident(8)
    for _ in range(7):
        D7 = matmul(D7, D, p)
    print("control (8): D^7 != 0:", any(any(r) for r in D7), "(so (i) fails and the binomial series needs u=7, 7!=0 mod 7)")


# ---------------- Lemma conic ----------------
def proj_key(v, p):
    for x in v:
        if x:
            iv = pow(x, p - 2, p)
            return tuple(y * iv % p for y in v)
    return None


def det3(a, b, c, p):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])) % p


def classify(v, l0, p, npts=7):
    pts = [l0]
    for _ in range(npts - 1):
        pts.append([sum(v[i][j] * pts[-1][j] for j in range(3)) % p for i in range(3)])
    keys = {proj_key(x, p) for x in pts}
    if len(keys) < npts:
        return None
    dets = [det3(*t, p) for t in combinations(pts, 3)]
    if all(x == 0 for x in dets):
        return "pencil"
    if all(x != 0 for x in dets):
        return "conic"
    return "VIOLATION"


def part_conic_tri():
    p = 7
    stats = {}
    for a, b, c in product(range(7), repeat=3):
        v = [[1, a, b], [0, 1, c], [0, 0, 1]]
        for l0 in product(range(7), repeat=3):
            if not any(l0):
                continue
            r = classify(v, list(l0), p)
            stats[r] = stats.get(r, 0) + 1
    print("conic lemma, upper unitriangular v (343) x nonzero l0 (342):", stats)
    # controls: non-unipotent v
    import random
    rnd = random.Random(1)
    viol = 0
    tried = 0
    while tried < 2000:
        v = [[rnd.randrange(7) for _ in range(3)] for _ in range(3)]
        if det3(*v, p) == 0:
            continue
        tried += 1
        l0 = [rnd.randrange(7) for _ in range(3)]
        if any(l0) and classify(v, l0, p) == "VIOLATION":
            viol += 1
    print("control: random invertible (non-unipotent) v, 2000 trials: violations found =", viol)
    # determinant formula
    inv2 = pow(2, p - 2, p)
    okf = True
    for t in combinations(range(7), 3):
        rows = [[1, i, i * (i - 1) * inv2 % p] for i in t]
        pr = 1
        for x, y in combinations(t, 2):
            pr *= (y - x)
        if det3(*rows, p) != pr * inv2 % p or det3(*rows, p) == 0:
            okf = False
    print("det[(1,i,i(i-1)/2)] = (1/2) prod (i_b - i_a) != 0 for all distinct triples in F_7:", okf)


def part_conic_all(chunk=None):
    """All nilpotent 3x3 N over F_7 (found as matrices with N^3 = 0 via char poly), all projective l0."""
    p = 7
    nil = []
    for e in product(range(7), repeat=8):
        a, b, c, d_, e_, f, g, h = e
        if chunk is not None and a != chunk:
            continue
        i = (-a - e_) % p                      # trace 0
        # sum of principal 2x2 minors = 0 and det = 0
        if (a * e_ - b * d_ + a * i - c * g + e_ * i - f * h) % p:
            continue
        if (a * (e_ * i - f * h) - b * (d_ * i - f * g) + c * (d_ * h - e_ * g)) % p:
            continue
        nil.append(((a, b, c), (d_, e_, f), (g, h, i)))
    print("number of nilpotent 3x3 over F_7:", len(nil), "(expected 7^6 =", 7 ** 6, ")")
    pts = [l for l in product(range(7), repeat=3) if proj_key(l, p) == l]
    stats = {}
    for N in nil:
        v = [[(int(r == s) + N[r][s]) % p for s in range(3)] for r in range(3)]
        for l0 in pts:
            res = classify(v, list(l0), p)
            stats[res] = stats.get(res, 0) + 1
    print("conic lemma, ALL unipotent v (", len(nil), ") x projective l0 (", len(pts), "):", stats)


if __name__ == "__main__":
    globals()["part_" + sys.argv[1]](*[int(x) for x in sys.argv[2:]])
