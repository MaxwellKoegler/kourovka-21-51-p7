"""Class-3 computer lemmas of the paper (class three, n = 7), re-derived from the statements only.

Setting: H = C (x) S^* = Hom(S, C); V <= H (theta = inclusion, theta injective in these cases);
alpha : Lambda^2 V -> S unknown; constraints
  Jacobi:   theta(x) alpha(y,z) + theta(y) alpha(z,x) + theta(z) alpha(x,y) = 0   (all x,y,z in V)
  isotropy: alpha(T_i, T_i) = 0, T_i = theta(V_i) = (u_C (x) v)^i T_0, i in Z/7.
(Extra true constraints such as g-equivariance are NOT imposed: fewer constraints = stronger check.)

Hypotheses / kill criteria:
 X1  (3,3), c=3: C = F^3, S = F^3, l_i = v^i l_0 on a conic, T_0 = Gamma_0 (x) l_0, Gamma_0 any plane, any u_C:
     only alpha = 0.   Kill: a nonzero solution.
 X2  (2,4), s_B=3, dim Lambda=4: C = F^2, T_i = C (x) l_i, l_i on twisted cubic: only alpha = 0.
     Also dim Lambda = 2, 3 (hand cases): every solution has alpha(V,V) <= Lambda^perp.
 GCL (3,3) c=2 / (2,3) analogue: C = F^2, S = F^3, conic: only alpha = 0 (sanity vs the hand proof).
 X3  (2,4), s_B=2: S_0 = 3 centraliser-orbit reps (from orbits.py), u_S type (4), u_C in {(2),(1,1)},
     T_0 any 3-dim subspace of C (x) S_0^perp (400): span of alpha(V,V) over ALL solutions has dim <= 1
     (claim in the paper: dim alpha(V,V) <= 1 < 4).  Kill: some config with span = 4 (span 2,3 would still
     be fine for the proof but would contradict the record).
Negative controls: same systems with isotropy imposed only on T_0 (and T_0..T_2) -- must produce nonzero
solutions / larger images, so the test can fail.
Each solution basis vector is re-verified by evaluating Jacobi and isotropy on random vectors.
"""
import sys, random
from itertools import combinations, product
from f7 import P, Echelon, jordan_unipotent, ident, matmul, matvec, matinv, transpose, all_subspaces, rank, span_basis

random.seed(20261204)


def kron(A, B):
    return [[A[i][j] * B[k][l] % P for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def coords(B, x):
    """coordinates of x in the independent list B (raises if x not in span)."""
    d = len(B)
    n = len(x)
    # augmented system: sum c_a B[a] = x ; solve by elimination on columns
    rows = [[B[a][j] for a in range(d)] + [x[j]] for j in range(n)]
    e = Echelon()
    for r in rows:
        e.add({i: v for i, v in enumerate(r) if v % P})
    assert d not in e.piv, "x not in span"
    sol = e.nullspace(d + 1)
    # pick the null vector with last coordinate 1
    for s in sol:
        if s[d] % P:
            f = pow(s[d], P - 2, P)
            return [(-c * f) % P for c in s[:d]]
    raise AssertionError


def solve(cdim, sdim, Ts, iso_idx):
    """Ts: list of subspaces of H (lists of vectors of length cdim*sdim, index c*sdim+f).
    Returns (dimV, list of solution alphas as dict (a,b)->S-vector, image dim)."""
    allv = [v for T in Ts for v in T]
    Vb = span_basis(allv, cdim * sdim)
    d = len(Vb)
    pairs = list(combinations(range(d), 2))
    pidx = {pq: k for k, pq in enumerate(pairs)}
    nunk = len(pairs) * sdim

    def var(a, b, s):  # alpha(e_a,e_b)_s with sign
        if a < b:
            return 1, pidx[(a, b)] * sdim + s
        return -1, pidx[(b, a)] * sdim + s

    th = [[[Vb[a][c * sdim + f] for f in range(sdim)] for c in range(cdim)] for a in range(d)]  # theta(e_a)[c][f]
    E = Echelon()
    for a, b, c in combinations(range(d), 3):
        for g in range(cdim):
            row = {}
            for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
                for s in range(sdim):
                    coef = th[x][g][s]
                    if coef:
                        sg, k = var(y, z, s)
                        row[k] = (row.get(k, 0) + sg * coef) % P
            E.add(row)
    Tco = [[coords(Vb, v) for v in T] for T in Ts]
    for i in iso_idx:
        T = Tco[i]
        for x, y in combinations(T, 2):
            for s in range(sdim):
                row = {}
                for (a, b) in pairs:
                    cf = (x[a] * y[b] - x[b] * y[a]) % P
                    if cf:
                        k = pidx[(a, b)] * sdim + s
                        row[k] = (row.get(k, 0) + cf) % P
                E.add(row)
    ns = E.nullspace(nunk)
    assert E.rank() + len(ns) == nunk
    sols = []
    for vec in ns:
        sols.append({pq: vec[k * sdim:(k + 1) * sdim] for k, pq in enumerate(pairs)})
    # independent re-verification on random vectors
    def alpha(al, x, y):
        out = [0] * sdim
        for (a, b), val in al.items():
            cf = (x[a] * y[b] - x[b] * y[a]) % P
            if cf:
                for s in range(sdim):
                    out[s] = (out[s] + cf * val[s]) % P
        return out

    def theta(x, svec):  # theta(x)(s), x in V-coords
        h = [sum(x[a] * Vb[a][j] for a in range(d)) % P for j in range(cdim * sdim)]
        return [sum(h[c * sdim + f] * svec[f] for f in range(sdim)) % P for c in range(cdim)]

    for al in sols[:6]:
        for _ in range(3):
            x, y, z = ([random.randrange(P) for _ in range(d)] for _ in range(3))
            tot = [0] * cdim
            for (p, q, r) in ((x, y, z), (y, z, x), (z, x, y)):
                t = theta(p, alpha(al, q, r))
                tot = [(u + w) % P for u, w in zip(tot, t)]
            assert tot == [0] * cdim, "Jacobi re-check failed"
        for i in iso_idx:
            T = Tco[i]
            cx = [random.randrange(P) for _ in T]
            cy = [random.randrange(P) for _ in T]
            x = [sum(c * t[a] for c, t in zip(cx, T)) % P for a in range(d)]
            y = [sum(c * t[a] for c, t in zip(cy, T)) % P for a in range(d)]
            assert alpha(al, x, y) == [0] * sdim, "isotropy re-check failed"
    img = [val for al in sols for val in al.values()]
    return d, sols, rank(img) if img else 0, img


def orbitT(T0, U, n=7):
    Ts = [T0]
    for _ in range(n - 1):
        Ts.append([matvec(U, v) for v in Ts[-1]])
    # closure check
    assert span_basis([matvec(U, v) for v in Ts[-1]], len(T0[0])) == span_basis(T0, len(T0[0]))
    return Ts


def tensor(cvec, fvec):
    return [c * f % P for c in cvec for f in fvec]


def X1(control=False):
    cdim, sdim = 3, 3
    v = jordan_unipotent((3,))
    l0 = [1, 0, 0]
    res = {}
    for uc_t in ((3,), (2, 1), (1, 1, 1)):
        uc = jordan_unipotent(uc_t)
        U = kron(uc, v)
        for G in all_subspaces(3, 2):
            T0 = [tensor(list(g), l0) for g in G]
            Ts = orbitT(T0, U)
            iso = [0, 1, 2] if control else range(7)
            d, sols, im, _ = solve(cdim, sdim, Ts, iso)
            res.setdefault((uc_t, d), [0, 0, 0])
            r = res[(uc_t, d)]
            r[0] += 1
            r[1] = max(r[1], len(sols))
            r[2] = max(r[2], im)
    return res


def X2():
    out = []
    # dim Lambda = k inside S^* = F^4, l_i = v^i e_0 with v having a block of size k containing e_0
    for k, vt in ((4, (4,)), (3, (3, 1)), (2, (2, 1, 1)), (2, (2, 2))):
        v = jordan_unipotent(vt)
        ls = [[1, 0, 0, 0]]
        for _ in range(6):
            ls.append(matvec(v, ls[-1]))
        assert rank(ls) == k
        # distinct projective points
        assert len({tuple(span_basis([l], 4)[0]) for l in ls}) == 7
        Ts = [[tensor(c, l) for c in ([1, 0], [0, 1])] for l in ls]
        for iso, lab in ((range(7), "all 7"), ([0, 1, 2], "control: 3 points"), ([0], "control: 1 point")):
            d, sols, im, img = solve(2, 4, Ts, iso)
            # alpha(V,V) <= Lambda^perp  <=>  components 0..k-1 vanish (Lambda = <f_0..f_{k-1}>)
            inperp = all(all(val[s] == 0 for s in range(k)) for val in img)
            out.append((k, vt, lab, d, len(sols), im, inperp))
    return out


def GCL():
    v = jordan_unipotent((3,))
    ls = [[1, 0, 0]]
    for _ in range(6):
        ls.append(matvec(v, ls[-1]))
    Ts = [[tensor(c, l) for c in ([1, 0], [0, 1])] for l in ls]
    o = []
    for iso, lab in ((range(7), "all 7"), ([0, 1, 2], "control: 3 points")):
        d, sols, im, _ = solve(2, 3, Ts, iso)
        o.append((lab, d, len(sols), im))
    return o


REPS = [[(0, 1, 0, 4), (1, 0, 4, 3)], [(0, 1, 0, 2), (1, 0, 5, 5)], [(0, 1, 6, 0), (1, 0, 1, 5)]]


def X3(rep_idx, ucs=((2,), (1, 1)), control=False, limit=None):
    us = jordan_unipotent((4,))
    v = transpose(matinv(us))  # contragredient on S^*
    S0 = [list(x) for x in REPS[rep_idx]]
    # sanity: the rep is a plane whose u_S-orbit pair intersections span S (recomputed here)
    perp = []
    for f in product(range(P), repeat=4):
        if all(sum(a * b for a, b in zip(f, s)) % P == 0 for s in S0):
            perp.append(list(f))
    Pb = span_basis(perp, 4)
    assert len(Pb) == 2
    res = {}
    for uct in ucs:
        uc = jordan_unipotent(uct)
        U = kron(uc, v)
        # basis of C (x) S_0^perp
        Hb = [tensor(c, f) for c in ([1, 0], [0, 1]) for f in Pb]
        for cnt, T in enumerate(all_subspaces(4, 3)):
            if limit and cnt >= limit:
                break
            T0 = [[sum(t[k] * Hb[k][j] for k in range(4)) % P for j in range(8)] for t in T]
            # check T_0 <= C (x) S_0^perp : theta(T_0) kills S_0
            for x in T0:
                for s in S0:
                    assert all(sum(x[c * 4 + f] * s[f] for f in range(4)) % P == 0 for c in range(2))
            Ts = orbitT(T0, U)
            iso = [0] if control else range(7)
            d, sols, im, _ = solve(2, 4, Ts, iso)
            key = (uct, im)
            res[key] = res.get(key, 0) + 1
    return res


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "X1":
        for k, r in sorted(X1().items()):
            print("X1", k, "configs", r[0], "max #solutions", r[1], "max image dim", r[2])
        for k, r in sorted(X1(control=True).items()):
            print("X1-control(iso T0..T2)", k, "configs", r[0], "max #solutions", r[1], "max image dim", r[2])
    elif what == "X2":
        for row in X2():
            print("X2 dimLambda=%d v=%s %s: dimV=%d #sol=%d imgdim=%d image<=Lambda^perp:%s" % row)
        for row in GCL():
            print("GCL(C=2,S=3,conic) %s: dimV=%d #sol=%d imgdim=%d" % row)
    elif what == "X3":
        i = int(sys.argv[2])
        ctrl = len(sys.argv) > 3 and sys.argv[3] == "ctrl"
        lim = int(sys.argv[4]) if len(sys.argv) > 4 else None
        r = X3(i, control=ctrl, limit=lim)
        print("X3 rep", i, "control" if ctrl else "", "{(u_C type, span dim of alpha(V,V)): #configs} =", dict(sorted(r.items())))
