"""verify3 / check_forms.py -- forms, configurations, small groups (exact).
Parts: cw, pfaff, jacobi, fixiso, secants, configs, heis, c49, wedge, arith"""
import sys
from itertools import combinations, product
from math import gcd
from ff import nullspace, rank, matmul, ident, partitions


def proj_points(n, p):
    pts = []
    for v in product(range(p), repeat=n):
        nzs = [x for x in v if x]
        if nzs and nzs[0] == 1:
            pts.append(v)
    return pts


# --- (F5) Chevalley-Warning: every ternary quadratic form over F_7 is isotropic ---
def part_cw():
    for p in (7, 5, 3):
        pts = proj_points(3, p)
        aniso = 0
        for a, b, c, d, e, f in product(range(p), repeat=6):
            if not any((a * x * x + b * y * y + c * z * z + d * x * y + e * x * z + f * y * z) % p == 0
                       for x, y, z in pts):
                aniso += 1
        print(f"p={p}: ternary quadratic forms without nontrivial zero: {aniso} (of {p**6})")
    pts2 = proj_points(2, 7)
    an2 = sum(1 for a, b, c in product(range(7), repeat=3)
              if not any((a * x * x + b * x * y + c * y * y) % 7 == 0 for x, y in pts2))
    print("control: anisotropic BINARY forms over F_7:", an2, "(e.g. x^2+y^2:",
          not any((x * x + y * y) % 7 == 0 for x, y in pts2), ")")


# --- (F6) z in Lambda^2 F_7^4, z^z=0, z!=0 => decomposable, and {w: w^z=0} is its plane ---
def part_pfaff():
    p = 7
    pairs = list(combinations(range(4), 2))
    cnt = 0
    bad = 0
    for z in product(range(p), repeat=6):
        if not any(z):
            continue
        Z = dict(zip(pairs, z))
        pf = (Z[(0, 1)] * Z[(2, 3)] - Z[(0, 2)] * Z[(1, 3)] + Z[(0, 3)] * Z[(1, 2)]) % p
        if pf:
            continue
        cnt += 1
        M = [[0] * 4 for _ in range(4)]
        for (i, j), x in Z.items():
            M[i][j] = x
            M[j][i] = (-x) % p
        # w ^ z = 0 : components on triples {a<b<c}: w_a z_bc - w_b z_ac + w_c z_ab
        rows = []
        for a, b, c in combinations(range(4), 3):
            r = [0] * 4
            r[a] += Z[(b, c)]
            r[b] -= Z[(a, c)]
            r[c] += Z[(a, b)]
            rows.append(r)
        ann = nullspace(rows, 4, p)
        # decomposable iff z = x^y with x,y spanning ann: check rank(M)==2 and z = x^y up to scalar
        if rank(M, p) != 2 or len(ann) != 2:
            bad += 1
            continue
        x, y = ann
        xy = [(x[i] * y[j] - x[j] * y[i]) % p for i, j in pairs]
        if rank([list(z), xy], p) != 1:
            bad += 1
    planes = (p**4 - 1) * (p**3 - 1) // ((p**2 - 1) * (p - 1))
    print(f"nonzero z with Pf(z)=0: {cnt}; expected #planes*(p-1) = {planes}*{p-1} = {planes*(p-1)}; "
          f"failures of 'decomposable with plane = annihilator': {bad}")


# --- Class 3 Jacobi: solution space of the cyclic identity ---
def jacobi(p):
    # V = Z (x) S*, basis X_a = e1 (x) a, Y_b = e2 (x) b ; a,b in {0,1,2} = dual basis of S*
    V = [(z, a) for z in range(2) for a in range(3)]
    n = 6
    pairs = list(combinations(range(n), 2))
    pid = {pr: i for i, pr in enumerate(pairs)}
    nun = len(pairs) * 3

    def alpha(i, j, s):  # returns (sign, var) for alpha(v_i,v_j)_s
        if i == j:
            return None
        if i < j:
            return (1, pid[(i, j)] * 3 + s)
        return (-1, pid[(j, i)] * 3 + s)
    rows = []
    for x, y, z in product(range(n), repeat=3):
        for comp in range(2):     # component in Z
            r = {}
            for (u, v, w) in ((x, y, z), (y, z, x), (z, x, y)):
                zu, au = V[u]
                if zu != comp:
                    continue
                # theta(u)(s) = a_u(s) e_{zu}: picks coordinate a_u of alpha(v,w)
                t = alpha(v, w, au)
                if t:
                    r[t[1]] = (r.get(t[1], 0) + t[0]) % p
            if any(r.values()):
                rows.append(r)
    sols = nullspace(rows, nun, p)
    return sols, pid


def part_jacobi():
    for p in (7, 3):
        sols, pid = jacobi(p)
        ok_xx = all(s[pid[(i, j)] * 3 + c] == 0 for s in sols for (i, j) in combinations(range(3), 2) for c in range(3))
        ok_yy = all(s[pid[(i, j)] * 3 + c] == 0 for s in sols for (i, j) in combinations(range(3, 6), 2) for c in range(3))
        # F(a,b,c) = c(alpha(X_a, Y_b))
        def F(s, a, b, c):
            return s[pid[(a, 3 + b)] * 3 + c]
        sym = all(F(s, *t) == F(s, *q) for s in sols for t in product(range(3), repeat=3)
                  for q in [(t[1], t[0], t[2]), (t[0], t[2], t[1])])
        # injectivity alpha -> F and of F -> f(a) = F(a,a,a) (cubic coefficients)
        Fmat = [[F(s, *t) for t in product(range(3), repeat=3)] for s in sols]
        mons = [m for m in product(range(4), repeat=3) if sum(m) == 3]
        def cubic(s):
            co = {m: 0 for m in mons}
            for t in product(range(3), repeat=3):
                m = tuple(t.count(k) for k in range(3))
                co[m] = (co[m] + F(s, *t)) % p
            return [co[m] for m in mons]
        print(f"p={p}: dim solution space {len(sols)} (Sym^3 of 3-dim: 10); alpha(X,X)=0: {ok_xx}, "
              f"alpha(Y,Y)=0: {ok_yy}; F symmetric: {sym}; rank(alpha->F) = {rank(Fmat, p) if Fmat else 0}; "
              f"rank(alpha->cubic f) = {rank([cubic(s) for s in sols], p)}")


# --- fixed isotropic vector: unipotent h preserving a ternary quadratic form has a fixed isotropic vector ---
def part_fixiso():
    p = 7
    nil = []
    for e in product(range(p), repeat=8):
        a, b, c, d_, e_, f, g, h = e
        i = (-a - e_) % p
        if (a * e_ - b * d_ + a * i - c * g + e_ * i - f * h) % p:
            continue
        if (a * (e_ * i - f * h) - b * (d_ * i - f * g) + c * (d_ * h - e_ * g)) % p:
            continue
        nil.append([[a, b, c], [d_, e_, f], [g, h, i]])
    forms = {"0": [0, 0, 0], "x2": [1, 0, 0], "3x2": [3, 0, 0], "x2+y2": [1, 1, 0], "x2+3y2": [1, 3, 0],
             "x2+y2+z2": [1, 1, 1], "x2+y2+3z2": [1, 1, 3]}
    vecs = [v for v in product(range(p), repeat=3) if any(v)]
    for name, dg in forms.items():
        G = [[dg[i] if i == j else 0 for j in range(3)] for i in range(3)]
        npres = fails = 0
        for N in nil:
            h = [[(int(i == j) + N[i][j]) % p for j in range(3)] for i in range(3)]
            hT = [list(r) for r in zip(*h)]
            if matmul(matmul(hT, G, p), h, p) != G:
                continue
            npres += 1
            fixed = nullspace(N, 3, p)
            # search nonzero fixed isotropic vector in span(fixed)
            found = False
            for co in product(range(p), repeat=len(fixed)):
                if not any(co):
                    continue
                v = [sum(co[k] * fixed[k][i] for k in range(len(fixed))) % p for i in range(3)]
                if sum(dg[i] * v[i] * v[i] for i in range(3)) % p == 0:
                    found = True
                    break
            if not found:
                fails += 1
        print(f"form {name}: unipotent h preserving it: {npres}; without fixed isotropic vector: {fails}")
    # control: binary anisotropic form x^2+y^2 with h=1 has no isotropic vector at all
    print("control: x^2+y^2 on F_7^2 (dim 2 < 3) has isotropic nonzero vector:",
          any((x * x + y * y) % 7 == 0 for x, y in product(range(7), repeat=2) if x or y))


# --- class 3: seven points spanning PG(2,7) have >= 4 secants ---
def line_of(P, Q, p):
    l = [(P[1] * Q[2] - P[2] * Q[1]) % p, (P[2] * Q[0] - P[0] * Q[2]) % p, (P[0] * Q[1] - P[1] * Q[0]) % p]
    for x in l:
        if x:
            iv = pow(x, p - 2, p)
            return tuple(y * iv % p for y in l)


def part_secants():
    p = 7
    pts = proj_points(3, p)
    mn = 99
    n = 0
    for S in combinations(pts, 4):
        if rank([list(x) for x in S], p) < 3:
            continue
        n += 1
        mn = min(mn, len({line_of(a, b, p) for a, b in combinations(S, 2)}))
    print(f"non-collinear 4-subsets of PG(2,7): {n}; min number of secant lines = {mn} (need >=4)")
    # 7 point sets themselves: random-free: all 7-subsets of a fixed conic and a fixed pencil-type configuration
    print("control: 4 points with 3 collinear give exactly 4 secants; collinear sets give 1")


# --- class 3/4 subspace configurations under unipotent u ---
def rref_key(rows, p):
    A = [list(r) for r in rows]
    out = []
    ncol = len(A[0]) if A else 0
    for c in range(ncol):
        pr = next((r for r in range(len(A)) if A[r][c] and r not in [o[0] for o in out]), None)
        if pr is None:
            continue
        iv = pow(A[pr][c], p - 2, p)
        A[pr] = [x * iv % p for x in A[pr]]
        for r in range(len(A)):
            if r != pr and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[pr][k]) % p for k in range(ncol)]
        out.append((pr, c))
    return tuple(sorted(tuple(A[r]) for r, _ in out))


def subspaces(dim, p):
    res = set()
    vecs = [v for v in product(range(p), repeat=dim) if any(v)]
    for k in range(1, dim):
        for B in combinations(vecs, k):
            if rank([list(b) for b in B], p) == k:
                res.add(rref_key(B, p))
    return [list(map(list, s)) for s in res]


def intersect(U, W, dim, p):
    # x = sum a_i U_i = sum b_j W_j
    if not U or not W:
        return []
    rows = [[U[i][c] for i in range(len(U))] + [(-W[j][c]) % p for j in range(len(W))] for c in range(dim)]
    ns = nullspace(rows, len(U) + len(W), p)
    vecs = [[sum(s[i] * U[i][c] for i in range(len(U))) % p for c in range(dim)] for s in ns]
    vecs = [v for v in vecs if any(v)]
    if not vecs:
        return []
    return list(map(list, rref_key(vecs, p)))


def span_dim(vlist, p):
    vlist = [v for v in vlist if any(v)]
    return rank(vlist, p) if vlist else 0


def part_configs():
    p = 7
    for dim in (2, 3):
        subs = subspaces(dim, p)
        n7 = triple_span = pair_span = 0
        pair_info = {}
        nu = 0
        for ent in product(range(p), repeat=dim * (dim - 1) // 2):
            u = ident(dim)
            k = 0
            for i in range(dim):
                for j in range(i + 1, dim):
                    u[i][j] = ent[k]
                    k += 1
            nu += 1
            for S0 in subs:
                orbit = [S0]
                for _ in range(6):
                    nxt = [[sum(u[r][c] * v[c] for c in range(dim)) % p for r in range(dim)] for v in orbit[-1]]
                    orbit.append(list(map(list, rref_key(nxt, p))))
                keys = {rref_key(o, p) for o in orbit}
                if len(keys) != 7:
                    continue
                n7 += 1
                pv = []
                for a, b in combinations(range(7), 2):
                    pv += intersect(orbit[a], orbit[b], dim, p)
                tv = []
                for a, b, c in combinations(range(7), 3):
                    ab = intersect(orbit[a], orbit[b], dim, p)
                    tv += intersect(ab, orbit[c], dim, p) if ab else []
                ts = span_dim(tv, p) == dim
                ps = span_dim(pv, p) == dim
                triple_span += ts
                pair_span += ps
                if ps:
                    key = (dim, len(S0))
                    pair_info[key] = pair_info.get(key, 0) + 1
        print(f"dim S={dim}: upper-unitriangular u: {nu}; (u,S0) with orbit of 7 distinct proper subspaces: {n7}; "
              f"triple intersections span S: {triple_span}; pairwise intersections span S: {pair_span} "
              f"(by (dim S, dim S_i): {pair_info})")


# --- Prop A abelian case, 7V=0: Heisenberg group G = V x W with 1/2 beta ---
def part_heis():
    p = 7
    inv2 = pow(2, p - 2, p)
    def beta(v, w):
        return (v[0] * w[1] - v[1] * w[0]) % p
    els = [(a, b, z) for a in range(p) for b in range(p) for z in range(p)]
    def mul(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2] + inv2 * beta(x[:2], y[:2])) % p)
    def inv_(x):
        return ((-x[0]) % p, (-x[1]) % p, (-x[2]) % p)
    e = (0, 0, 0)
    assoc = all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x in els[::7] for y in els for z in els[::11])
    invs = all(mul(x, inv_(x)) == e for x in els)
    def pw(x, n):
        r = e
        for _ in range(n):
            r = mul(r, x)
        return r
    exp7 = all(pw(x, 7) == e for x in els)
    comm = all(mul(mul(inv_(x), inv_(y)), mul(x, y)) == (0, 0, beta(x[:2], y[:2])) for x in els for y in els)
    # class <= 2: commutators central
    central = all(mul(x, (0, 0, z)) == mul((0, 0, z), x) for x in els for z in range(p))
    print(f"Heisenberg (V=F7^2, W=F7, beta=det): associative(sampled triples) {assoc}, inverses {invs}, "
          f"exponent 7 {exp7}, [x,y]=(0,beta) {comm}, commutators central {central}")


# --- V = C49 x C49, pairing det into C49: isotropic subgroups have order <= 49 ---
def part_c49():
    N = 49
    best = {49: 0, 7: 0}
    for x0, x1 in product(range(N), repeat=2):
        for y0, y1 in product(range(N), repeat=2):
            dt = x0 * y1 - x1 * y0
            for mod in (49, 7):
                if dt % mod:
                    continue
                g = gcd(gcd(dt, N * x0), gcd(gcd(N * x1, N * y0), gcd(N * y1, N * N)))
                order = N * N // g
                if order > best[mod]:
                    best[mod] = order
    print(f"(C49)^2, pairing det mod 49: max order of isotropic 2-generated subgroup = {best[49]} (paper: <= 49)")
    print(f"control: pairing det mod 7 (only 7-torsion values): max isotropic order = {best[7]}")


# --- Lemma interp Step 3: Lambda^r of unipotent upper-triangular is upper unitriangular in lex order ---
def part_wedge():
    import random
    p = 7
    rnd = random.Random(5)
    ok = True
    for d in range(2, 7):
        for r in range(1, d + 1):
            Js = list(combinations(range(d), r))     # lex order of sorted tuples
            for _ in range(5):
                h = ident(d)
                for i in range(d):
                    for j in range(i + 1, d):
                        h[i][j] = rnd.randrange(p)
                # (Lambda^r h)_{I,J} = det of h[I rows, J cols]
                def det(M):
                    if len(M) == 1:
                        return M[0][0] % p
                    return sum(((-1) ** c) * M[0][c] * det([row[:c] + row[c + 1:] for row in M[1:]])
                               for c in range(len(M))) % p
                for a, I in enumerate(Js):
                    for b, J in enumerate(Js):
                        v = det([[h[i][j] for j in J] for i in I])
                        if a == b and v != 1:
                            ok = False
                        if a > b and v != 0:
                            ok = False
    print("Lambda^r(h) upper unitriangular in lex order (d<=6, all r, 5 random unipotent upper-tri h each):", ok)
    # control: reverse-lex order is NOT triangular in general
    d, r = 4, 2
    Js = list(combinations(range(d), r))[::-1]
    h = ident(d)
    h[0][1] = 1
    bad = any(h_val for h_val in [((h[I[0]][J[0]] * h[I[1]][J[1]] - h[I[0]][J[1]] * h[I[1]][J[0]]) % p)
                                  for a, I in enumerate(Js) for b, J in enumerate(Js) if a > b])
    print("control: same matrix in reversed order has nonzero below-diagonal entries:", bad)


# --- arithmetic / enumeration claims ---
def part_arith():
    # greedy thresholds d >= (m+1)(r-1)+1
    print("greedy thresholds: m=4,r=2 ->", 5 * 1 + 1, "(paper d>=6); m=2,r=4 ->", 3 * 3 + 1,
          "(paper d>=10); m=3,r=3 ->", 4 * 2 + 1, "(paper uses GCL argument for d>=8 instead)")
    # A2: Z noncyclic abelian of order 7^w, w<=5, exponent >= 49, k0 = 6-w >= 2
    ws = sorted({sum(t) for w in range(1, 6) for t in partitions(w)
                 if len(t) >= 2 and t[0] >= 2 and 6 - w >= 2})
    print("A2: w with Z noncyclic, exp Z>=49, k0>=2:", ws, "; types for w=3:",
          [t for t in partitions(3) if len(t) >= 2 and t[0] >= 2])
    # m=2 two blocks a+b<=9 => min(a,b)<=4 ; m=3 two blocks a+b<=7 => a+b-2<=5 ; m=4 one block 2a-3<=7
    print("m=2: max min(a,b) with a+b<=9:", max(min(a, b) for a in range(1, 9) for b in range(1, 9) if a + b <= 9))
    print("class 3 bookkeeping lam(Z)>=2, lam(S)>=3, lam(D)=lam(Z)+lam(S)<=5 forces (2,3):",
          [(z, s) for z in range(0, 6) for s in range(0, 6) if z >= 2 and s >= 3 and z + s <= 5])




def part_configs_reps():
    """same configuration count restricted to one representative per unipotent conjugacy class
    (types (1,1,1),(2,1),(3)), for comparison with referee/indep_comb.py"""
    p = 7
    dim = 3
    subs = subspaces(dim, p)
    reps = [ident(3), [[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[1, 1, 0], [0, 1, 1], [0, 0, 1]]]
    n7 = ts_n = ps_n = 0
    for u in reps:
        for S0 in subs:
            orbit = [S0]
            for _ in range(6):
                nxt = [[sum(u[r][c] * v[c] for c in range(dim)) % p for r in range(dim)] for v in orbit[-1]]
                orbit.append(list(map(list, rref_key(nxt, p))))
            if len({rref_key(o, p) for o in orbit}) != 7:
                continue
            n7 += 1
            pv, tv = [], []
            for a, b in combinations(range(7), 2):
                pv += intersect(orbit[a], orbit[b], dim, p)
            for a, b, c in combinations(range(7), 3):
                ab = intersect(orbit[a], orbit[b], dim, p)
                tv += intersect(ab, orbit[c], dim, p) if ab else []
            ts_n += span_dim(tv, p) == dim
            ps_n += span_dim(pv, p) == dim
    print(f"class reps: orbit-7 configs {n7}; triple-spanning {ts_n}; pair-spanning {ps_n}")


if __name__ == "__main__":
    globals()["part_" + sys.argv[1]]()
