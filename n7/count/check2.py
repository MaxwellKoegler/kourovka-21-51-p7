"""INDEPENDENT second check (different code paths from lib.py/count.py), exact mod 7.
Claim: for h of the given Jordan type on V (dim d) and W (dim m), r = 7-m, and EVERY h-equivariant alternating
beta: V x V -> W, the number of h-invariant beta-isotropic r-subspaces of V is = 1 (mod 7).
Method: (1) equivariant beta space from full d x d x m tensors (antisymmetry imposed as equations);
(2) h-invariant r-subspaces enumerated bottom-up, S(U) via the kernel of [N | -U^T], last-column echelon form;
(3) for each U, K_U = {c : U isotropic for sum c_t beta_t} computed as a nullspace; group U's by K_U;
claim holds iff (#U with K_U = everything) = 1 mod 7 and every other group has size = 0 mod 7
(then N(c) = sum_groups [c in K] * size = 1 mod 7 for all c)."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import sys
P = 7
def ech(rows, n):
    """reduced echelon form via elimination from the LAST column backwards (different canonical form)."""
    A = [list(map(lambda x: x % P, r)) for r in rows]
    piv = []; rk = 0
    for c in reversed(range(n)):
        k = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if k is None: continue
        A[rk], A[k] = A[k], A[rk]
        inv = pow(A[rk][c], P - 2, P)
        A[rk] = [x * inv % P for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c]:
                f = A[i][c]; A[i] = [(x - f * y) % P for x, y in zip(A[i], A[rk])]
        piv.append(c); rk += 1
    return [tuple(r) for r in A[:rk]], piv
def kernel(rows, n):
    if not rows: return [[int(i == j) for j in range(n)] for i in range(n)]
    R, piv = ech(rows, n)
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        x = [0] * n; x[f] = 1
        for r, c in zip(R, piv): x[c] = (-r[f]) % P
        out.append(x)
    return out
def unip(parts):
    n = sum(parts); H = [[int(i == j) for j in range(n)] for i in range(n)]; N = [[0]*n for _ in range(n)]
    o = 0
    for a in parts:
        for s in range(a - 1):
            H[o + s + 1][o + s] = 1; N[o + s + 1][o + s] = 1
        o += a
    return H, N
m = int(sys.argv[1]); vp = eval(sys.argv[2]); wp = eval(sys.argv[3]); r = (int(sys.argv[4]) if len(sys.argv) > 4 else 7) - m
hV, NV = unip(vp); hW, _ = unip(wp); d = len(hV)
# (1) unknown T[k][a][b], index (k*d + a)*d + b
nv = m * d * d
I = lambda k, a, b: (k * d + a) * d + b
eqs = []
for k in range(m):
    for a in range(d):
        row = [0]*nv; row[I(k, a, a)] = 1; eqs.append(row)
        for b in range(a + 1, d):
            row = [0]*nv; row[I(k, a, b)] = 1; row[I(k, b, a)] = 1; eqs.append(row)
for a in range(d):
    for b in range(d):
        for k in range(m):
            row = [0]*nv
            for s in range(d):
                if not hV[s][a]: continue
                for t in range(d):
                    if hV[t][b]: row[I(k, s, t)] = (row[I(k, s, t)] + hV[s][a] * hV[t][b]) % P
            for l in range(m):
                row[I(l, a, b)] = (row[I(l, a, b)] - hW[k][l]) % P
            eqs.append(row)
Bs = kernel(eqs, nv); e = len(Bs)
# (2) h-invariant r-subspaces of V, bottom-up: U -> U + <v> with v in S(U) = {v : N v in U}, v not in U.
#     S(U) is obtained by solving N v = sum_i a_i u_i for (v, a) (kernel of [N | -U^T]) and projecting to v.
def S_of(U):
    k = len(U)
    rows = []
    for i in range(d):
        rows.append([NV[i][j] for j in range(d)] + [(-U[t][i]) % P for t in range(k)])
    sol = kernel(rows, d + k)
    vs = [x[:d] for x in sol]
    return [list(r) for r in ech(vs, d)[0]] if vs else []
level = {tuple()}
for k in range(r):
    nxt = set()
    for Ut in level:
        U = [list(x) for x in Ut]
        cur = list(U); comp = []
        for f in S_of(U):
            if len(ech(cur + [f], d)[0]) > len(cur): cur.append(f); comp.append(f)
        t = len(comp)
        for num in range(1, P ** t):
            co = [(num // P ** i) % P for i in range(t)]
            lead = max(i for i in range(t) if co[i])
            if co[lead] != 1: continue
            v = [sum(co[i] * comp[i][j] for i in range(t)) % P for j in range(d)]
            nxt.add(tuple(ech(U + [v], d)[0]))
    level = nxt
Us = [[list(x) for x in Ut] for Ut in level]
assert all(len(U) == r for U in Us)
# (3) grouping by K_U
Mats = [[[(t, a, b, T[I(k, a, b)]) for a in range(d) for b in range(d) if T[I(k, a, b)]] for k in range(m)] for t, T in enumerate(Bs)]
def bval(c_idx, u, v, k):
    return sum(c * u[a] * v[b] for (_, a, b, c) in Mats[c_idx][k]) % P
groups = {}
for U in Us:
    rows = []
    for i in range(r):
        for j in range(i + 1, r):
            for k in range(m):
                rows.append([bval(t, U[i], U[j], k) for t in range(e)])
    rows = [x for x in rows if any(x)]
    K = tuple(ech(kernel(rows, e), e)[0])
    groups[K] = groups.get(K, 0) + 1
full = tuple(ech([[int(i == j) for j in range(e)] for i in range(e)], e)[0])
nf = groups.get(full, 0)
bad = [s for K, s in groups.items() if K != full and s % P]
ok = (nf % P == 1) and not bad
print("CHECK2", m, vp, wp, "e", e, "#inv", len(Us), "forced", nf, "groups", sorted(s for K, s in groups.items() if K != full)[:5], "...", "bad", bad, "OK" if ok else "FAIL")
