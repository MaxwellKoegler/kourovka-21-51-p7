#!/usr/bin/env python3
"""Referee 3, from scratch (uses equiv.py from this directory only).

End-to-end sanity test of Proposition A's linear algebra for cyclic H=<h>:
for a Jordan type of h_V, h_W and r = 6 - m, pick a random r-subspace U, a random h-equivariant
alternating beta for which U is isotropic (linear constraints), then enumerate ALL h-invariant
r-subspaces and check that at least one is isotropic.  Also records how many invariant r-subspaces
there are and how many are isotropic (non-vacuity).  Exact arithmetic mod 7; seeded RNG only picks
test instances.
"""
import random, sys
from equiv import Setup, nullspace, P

def rref(vecs, d):
    rows = [list(v) for v in vecs]; r = 0
    for c in range(d):
        pr = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = pow(rows[r][c], P-2, P); rows[r] = [x*inv % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x-f*y) % P for x, y in zip(rows[i], rows[r])]
        r += 1
    return tuple(tuple(x) for x in rows[:r])

def Dvec(S, x):
    y = [0]*S.d
    for i, c in enumerate(x):
        if c and S.Dmap[i] is not None: y[S.Dmap[i]] = (y[S.Dmap[i]] + c) % P
    return y

def beta(S, coeffs, x, y):
    """beta(x,y) for general vectors, coeffs = solution vector (in S's column layout)."""
    out = [0]*S.m
    for a, xa in enumerate(x):
        if not xa: continue
        for b, yb in enumerate(y):
            if not yb or a == b: continue
            s, _ = S.col(a, b, 0)
            base = S.pidx[(min(a, b), max(a, b))]*S.m
            for k in range(S.m):
                out[k] = (out[k] + s*xa*yb*coeffs[base+k]) % P
    return out

def invariant_subspaces(S, r):
    level = {()}
    for j in range(r):
        new = set()
        for U in level:
            # preimage of U under D, modulo U: solve D x in U. Build via linear algebra:
            # x in D^{-1}(U) iff D x lies in span(U). Compute basis of {x : Dx in U} by brute nullspace.
            d = S.d
            # unknowns: x (d) and lambda (len U); equation D x - sum lambda_i U_i = 0
            rows = []
            for i in range(d):
                row = {}
                for a in range(d):
                    if S.Dmap[a] == i: row[a] = 1
                for t, u in enumerate(U):
                    if u[i]: row[d+t] = (-u[i]) % P
                rows.append(row)
            ns = nullspace(rows, d+len(U))
            pre = [v[:d] for v in ns]
            # complement of U in pre
            base = list(U); comp = []
            cur = rref(base, d)
            for v in pre:
                t = rref(list(cur)+[v], d)
                if len(t) > len(cur): comp.append(v); cur = t
            q = len(comp)
            for coefs in iter_proj(q):
                x = [sum(c*w[i] for c, w in zip(coefs, comp)) % P for i in range(d)]
                new.add(rref(list(U)+[x], d))
        level = new
    return level

def iter_proj(q):
    from itertools import product
    for lead in range(q):
        for rest in product(range(P), repeat=q-lead-1):
            yield [0]*lead + [1] + list(rest)

def isotropic(S, coeffs, U):
    return all(not any(beta(S, coeffs, U[i], U[j])) for i in range(len(U)) for j in range(i+1, len(U)))

def trial(S, r, rng):
    d = S.d
    while True:
        U = [[rng.randrange(P) for _ in range(d)] for _ in range(r)]
        if len(rref(U, d)) == r: break
    # constraints: beta(U_i,U_j)=0, as linear conditions on the solution-space coordinates
    B = S.basis
    if not B: return None
    rows = []
    for i in range(r):
        for j in range(i+1, r):
            vals = [beta(S, b, U[i], U[j]) for b in B]
            for k in range(S.m):
                rows.append({t: vals[t][k] for t in range(len(B)) if vals[t][k]})
    ns = nullspace(rows, len(B))
    if not ns: return None
    lam = [rng.randrange(P) for _ in ns]
    if not any(lam): lam[0] = 1
    coeffs = [sum(l*v[t] for l, v in zip(lam, ns)) % P for t in range(len(B))]
    sol = [sum(c*b[i] for c, b in zip(coeffs, B)) % P for i in range(S.ncols)]
    if not any(sol): return None
    assert isotropic(S, sol, rref(U, d))
    return sol

def main():
    lamV = tuple(int(x) for x in sys.argv[1].split(','))
    lamW = tuple(int(x) for x in sys.argv[2].split(','))
    ntr = int(sys.argv[3]) if len(sys.argv) > 3 else 15
    S = Setup(lamV, lamW); S.solve()
    r = 6 - S.m
    inv = invariant_subspaces(S, r)
    rng = random.Random(hash((lamV, lamW)) % 1000003)
    done = 0; fails = 0; min_iso = None; skipped = 0
    for _ in range(ntr):
        sol = trial(S, r, rng)
        if sol is None: skipped += 1; continue
        n_iso = sum(1 for U in inv if isotropic(S, sol, U))
        done += 1
        if n_iso == 0: fails += 1
        min_iso = n_iso if min_iso is None else min(min_iso, n_iso)
    print(f"V={lamV} W={lamW} r={r} equiv-dim={len(S.basis)} invariant r-spaces={len(inv)} "
          f"trials={done} skipped={skipped} FAILS={fails} min#isotropic-invariant={min_iso}")
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
