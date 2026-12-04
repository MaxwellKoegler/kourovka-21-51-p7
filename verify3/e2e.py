"""verify3 / e2e.py -- end-to-end sanity test of the linear core of Proposition A (cyclic H=<h>):
if some r-subspace is isotropic for an h-equivariant alternating beta: V x V -> W, then some
h-INVARIANT r-subspace is isotropic.  Invariant isotropic subspaces are searched by DFS over
invariant isotropic flags (every invariant isotropic U has a complete invariant flag, all isotropic).
Usage: python e2e.py p m dmin dmax trials [r]"""
import sys
import random
from ff import partitions, jordan_nilpotent, nullspace, rank
from equiv import equiv_space, beta_eval


def key(vecs, p):
    # canonical RREF of span
    A = [list(v) for v in vecs]
    n = len(A[0])
    piv = []
    r0 = 0
    for c in range(n):
        pr = next((r for r in range(r0, len(A)) if A[r][c]), None)
        if pr is None:
            continue
        A[r0], A[pr] = A[pr], A[r0]
        iv = pow(A[r0][c], p - 2, p)
        A[r0] = [x * iv % p for x in A[r0]]
        for r in range(len(A)):
            if r != r0 and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][k] - f * A[r0][k]) % p for k in range(n)]
        r0 += 1
    return tuple(tuple(x) for x in A[:r0])


def find_inv_iso(D, B, m, p, r):
    d = len(D)
    seen = set()

    def dfs(U):
        if len(U) == r:
            return U
        k = key(U, p) if U else ()
        if k in seen:
            return None
        seen.add(k)
        j = len(U)
        # unknowns: x (d), c (j):  D x - sum c_i U_i = 0 ; beta(x, U_i) = 0
        rows = []
        for row in range(d):
            rw = [D[row][col] for col in range(d)] + [(-U[i][row]) % p for i in range(j)]
            rows.append(rw)
        for i in range(j):
            for kk in range(m):
                rw = [0] * (d + j)
                for col in range(d):
                    e = [int(t == col) for t in range(d)]
                    rw[col] = beta_eval(B, e, U[i], m, p)[kk]
                rows.append(rw)
        ns = nullspace(rows, d + j, p)
        X = [v[:d] for v in ns]
        X = [x for x in X if any(x)]
        # reduce X modulo U: pick basis of X/U
        base = list(U)
        comp = []
        for x in X:
            if rank(base + [x], p) > len(base):
                base.append(x)
                comp.append(x)
        if not comp:
            return None
        # projective points of span(comp): enumerate coefficient vectors with first nonzero = 1
        k2 = len(comp)
        import itertools
        for co in itertools.product(range(p), repeat=k2):
            nz = [c for c in co if c]
            if not nz or nz[0] != 1:
                continue
            x = [sum(co[t] * comp[t][i] for t in range(k2)) % p for i in range(d)]
            res = dfs(U + [x])
            if res:
                return res
        return None
    return dfs([])


def is_invariant(D, U, p):
    d = len(D)
    base = rank(U, p)
    for u in U:
        Du = [sum(D[i][j] * u[j] for j in range(d)) % p for i in range(d)]
        if rank(U + [Du], p) > base:
            return False
    return True


def main():
    p, m, dmin, dmax, trials = map(int, sys.argv[1:6])
    r = int(sys.argv[6]) if len(sys.argv) > 6 else 6 - m
    rs = int(sys.argv[7]) if len(sys.argv) > 7 else r   # control: search a larger dimension than planted
    rnd = random.Random(1000 * p + 10 * m + dmax)
    tot = fail = nonvac = 0
    for d in range(max(dmin, r), dmax + 1):
        for vp in partitions(d):
            if p == 7 and max(vp) > 7 and not (m == 2):
                pass
            D, _ = jordan_nilpotent(vp)
            for wp in partitions(m):
                E, _ = jordan_nilpotent(wp)
                maps = equiv_space(D, E, p)
                if not maps:
                    continue
                for _ in range(trials):
                    U = [[rnd.randrange(p) for _ in range(d)] for _ in range(r)]
                    if rank(U, p) < r:
                        continue
                    # linear conditions on coefficients: sum_c a_c beta_c(U_i,U_j) = 0
                    rows = []
                    for i in range(r):
                        for j in range(i + 1, r):
                            vals = [beta_eval(Bc, U[i], U[j], m, p) for Bc in maps]
                            for kk in range(m):
                                rows.append([v[kk] for v in vals])
                    sol = nullspace(rows, len(maps), p) if rows else [[int(a == b) for b in range(len(maps))] for a in range(len(maps))]
                    if not sol:
                        continue
                    co = [0] * len(maps)
                    for s in sol:
                        f = rnd.randrange(p)
                        co = [(co[a] + f * s[a]) % p for a in range(len(maps))]
                    B = {pr: [sum(co[a] * maps[a][pr][kk] for a in range(len(maps))) % p for kk in range(m)]
                         for pr in maps[0]}
                    if not any(any(v) for v in B.values()):
                        continue
                    tot += 1
                    if not is_invariant(D, U, p):
                        nonvac += 1
                    res = find_inv_iso(D, B, m, p, rs)
                    if res is None:
                        fail += 1
                        if rs == r: print("NO INVARIANT ISOTROPIC", r, "-SUBSPACE:", "p", p, "V", vp, "W", wp, "beta", B)
    print(f"p={p} m={m} r={r} d={dmin}..{dmax}: {tot} nonzero planted beta, planted U non-invariant in {nonvac}, "
          f"failures {fail}" + (f" (CONTROL: searched dim {rs})" if rs != r else ""))


if __name__ == "__main__":
    main()
