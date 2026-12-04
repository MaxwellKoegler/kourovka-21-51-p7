"""Independent referee check (written from scratch). Over F_7, for h with Jordan types on V and W:
 (A) the space of h-equivariant alternating maps beta: L2(V)->W, computed as kernel of
     beta o L2(h_V) - h_W o beta (unknowns = matrix of beta, m x C(d,2));
 (B) for every basis beta: coefficients of t^k, k>=7, in beta(h(t)e_a, h(t)e_b) vanish
     (h(t) = sum_{u<=6} binom(t,u) D^u as a polynomial matrix in t), i.e. Step 2 of Lemma 1.3 directly;
 (C) m=2, types (8),(9),(8,1): ker D^4 is isotropic for every equivariant beta.
Exact mod-7 integer arithmetic; polynomials in t represented by coefficient lists over F_7."""
import itertools, sys
p = 7
def parts(n, mx):
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
def jordanD(ps):
    d = sum(ps); D = [[0]*d for _ in range(d)]; heads = []; o = 0
    for a in ps:
        heads.append(o)
        for s in range(a-1): D[o+s+1][o+s] = 1   # D x_s = x_{s+1}
        o += a
    return D
def mm(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][l]*B[l][j] for l in range(k)) % p for j in range(m)] for i in range(n)]
def rref_null(rows, n):
    rows = [r[:] for r in rows]; piv = []; r = 0
    for c in range(n):
        pr = None
        for i in range(r, len(rows)):
            if rows[i][c]: pr = i; break
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        iv = pow(rows[r][c], p-2, p); rows[r] = [x*iv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x-f*y) % p for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(piv): v[c] = -rows[i][f] % p
        out.append(v)
    return out
def setup(vp, wp):
    d, m = sum(vp), sum(wp)
    D = jordanD(vp); E = jordanD(wp)
    hV = [[(D[i][j]+(i == j)) % p for j in range(d)] for i in range(d)]
    hW = [[(E[i][j]+(i == j)) % p for j in range(m)] for i in range(m)]
    prs = list(itertools.combinations(range(d), 2)); P = {q: n for n, q in enumerate(prs)}
    # L2(hV) matrix: column for e_a^e_b = (hV e_a)^(hV e_b)
    L2 = [[0]*len(prs) for _ in prs]
    for n, (a, b) in enumerate(prs):
        for i in range(d):
            for j in range(d):
                c = hV[i][a]*hV[j][b] % p
                if c and i != j:
                    if i < j: L2[P[(i, j)]][n] = (L2[P[(i, j)]][n]+c) % p
                    else: L2[P[(j, i)]][n] = (L2[P[(j, i)]][n]-c) % p
    # unknown B (m x np), B[k][q] at index k*np+q. Equation: B*L2 - hW*B = 0
    npr = len(prs); rows = []
    for k in range(m):
        for n in range(npr):
            row = [0]*(m*npr)
            for q in range(npr):
                if L2[q][n]: row[k*npr+q] = (row[k*npr+q]+L2[q][n]) % p
            for l in range(m):
                if hW[k][l]: row[l*npr+n] = (row[l*npr+n]-hW[k][l]) % p
            rows.append(row)
    basis = rref_null(rows, m*npr)
    return d, m, D, prs, P, basis
# binomial polynomials binom(t,u) over F_7 as coefficient lists
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] = (r[i+j]+x*y) % p
    return r
def binom_poly(u):
    r = [1]
    for i in range(u): r = pmul(r, [(-i) % p, 1])
    f = 1
    for i in range(1, u+1): f = f*i % p
    iv = pow(f, p-2, p)
    return [x*iv % p for x in r]
BP = [binom_poly(u) for u in range(7)]
def degree_check(vp, wp):
    d, m, D, prs, P, basis = setup(vp, wp)
    # h(t) e_a = sum_u binom(t,u) D^u e_a -> vector of polys
    Dp = [[[int(i == j) for j in range(d)] for i in range(d)]]
    for u in range(1, 7): Dp.append(mm(D, Dp[-1]))
    def hcol(a):  # list over i of poly
        col = [[0] for _ in range(d)]
        for u in range(7):
            for i in range(d):
                c = Dp[u][i][a]
                if c:
                    bp = BP[u]
                    if len(col[i]) < len(bp): col[i] += [0]*(len(bp)-len(col[i]))
                    for k, x in enumerate(bp): col[i][k] = (col[i][k]+c*x) % p
        return col
    cols = [hcol(a) for a in range(d)]
    npr = len(prs); worst = 0
    for B in basis:
        for (a, b) in prs:
            for k in range(m):
                acc = [0]*13
                for i in range(d):
                    for j in range(d):
                        if i == j: continue
                        q = (i, j) if i < j else (j, i); sg = 1 if i < j else -1
                        coef = B[k*npr+P[q]]
                        if not coef: continue
                        pr_ = pmul(cols[a][i], cols[b][j])
                        for e, x in enumerate(pr_): acc[e] = (acc[e]+sg*coef*x) % p
                for e in range(12, -1, -1):
                    if acc[e]: worst = max(worst, e); break
    return worst, len(basis)
def kerD4_iso(vp, wp):
    d, m, D, prs, P, basis = setup(vp, wp)
    D4 = D
    for _ in range(3): D4 = mm(D, D4)
    K = rref_null(D4, d)  # basis vectors of ker D^4 (as coordinate vectors)
    npr = len(prs)
    for B in basis:
        for x in K:
            for y in K:
                for k in range(m):
                    s = 0
                    for (a, b) in prs:
                        c = B[k*npr+P[(a, b)]]
                        if c: s += c*(x[a]*y[b]-x[b]*y[a])
                    if s % p: return False
    return True
mode = sys.argv[1]
if mode == 'deg':
    m, dmax = int(sys.argv[2]), int(sys.argv[3])
    n = 0; bad = []
    for wp in parts(m, m):
        for d in range(1, dmax+1):
            for vp in parts(d, 7):
                w, nb = degree_check(vp, wp); n += 1
                if w > 6: bad.append((vp, wp, w))
    print('m=%d d<=%d cases=%d failures=%s' % (m, dmax, n, bad))
elif mode == 'long':
    for wp in parts(2, 2):
        for vp in ((8,), (9,), (8, 1)):
            print('long', vp, wp, 'kerD4 isotropic:', kerD4_iso(vp, wp))
elif mode == 'control':
    print('control (7,7),(2): deg', degree_check((7, 7), (2,))[0], '; (8,),(2): deg', degree_check((8,), (2,))[0] if False else 'skip')
    print('control (6,),(4) [m=4,d=6 outside range]:', degree_check((6,), (4,))[0])
