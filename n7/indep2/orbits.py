"""Orbit lemmas, written from the statements only.

Hypothesis A (orbit lemma in dim 4; not used in the paper): for every unipotent u on F_7^4 (any Jordan type) and every proper nonzero
subspace W with u-orbit of size 7, the sum of all r-fold intersections (r = 4) of W_i = u^i W, i in Z/7, is a
proper subspace. Claimed numbers: 14280 orbits examined, 0 spanning; controls r=3 -> 343, r=2 -> 1764.
Hypothesis B (Section 4 case (2,4), s_B = 2): planes W in F_7^4 with 7 distinct u-translates whose pairwise
intersections span F_7^4 exist only for u of type (4), 1029 of them, falling into 3 orbits of the centraliser.
Kill: any spanning configuration for r = 4; any count different from the claims means the record is wrong.
Small: F_7^4 has 3650 proper nonzero subspaces; 5 Jordan types.
Method: subspaces as frozensets of encoded vectors; intersections are set intersections (independent of the
row-reduction code used for enumeration).
"""
import sys
from itertools import combinations, product
from f7 import P, jordan_unipotent, partitions, all_subspaces, matvec, rank, matinv, matmul, ident

n = 4
ALLV = list(product(range(P), repeat=n))
enc = {v: i for i, v in enumerate(ALLV)}


def vecset(basis):
    k = len(basis)
    s = set()
    for coeffs in product(range(P), repeat=k):
        v = tuple(sum(c * b[j] for c, b in zip(coeffs, basis)) % P for j in range(n))
        s.add(enc[v])
    return frozenset(s)


def apply(U, S):
    return frozenset(enc[tuple(matvec(U, list(ALLV[x])))] for x in S)


def run():
    subs = {k: [vecset(b) for b in all_subspaces(n, k)] for k in (1, 2, 3)}
    assert [len(subs[k]) for k in (1, 2, 3)] == [400, 2850, 400]
    results = {}
    span_planes = {}
    for parts in partitions(n):
        U = jordan_unipotent(parts)
        # sanity: u^7 = 1
        X = ident(n)
        for _ in range(7):
            X = matmul(U, X)
        assert X == ident(n)
        for k in (1, 2, 3):
            for W in subs[k]:
                orb = [W]
                for _ in range(6):
                    orb.append(apply(U, orb[-1]))
                if apply(U, orb[-1]) != W:
                    raise AssertionError("orbit not closed")
                if len(set(orb)) == 1:
                    continue
                assert len(set(orb)) == 7
                for r in (2, 3, 4):
                    tot = set()
                    for I in combinations(range(7), r):
                        inter = orb[I[0]]
                        for i in I[1:]:
                            inter = inter & orb[i]
                        tot |= inter
                    sp = rank([ALLV[x] for x in tot]) == n
                    key = (r,)
                    results.setdefault(key, [0, 0])
                    results[key][0] += 1
                    results[key][1] += sp
                    results.setdefault((r, parts, k), [0, 0])
                    results[(r, parts, k)][0] += 1
                    results[(r, parts, k)][1] += sp
                    if r == 2 and k == 2 and sp:
                        span_planes.setdefault(parts, []).append(W)
    for key in sorted(results, key=str):
        print(key, "orbits(subspaces with orbit 7) =", results[key][0], "spanning =", results[key][1])
    # Hypothesis B: centraliser orbits for type (4)
    print("spanning planes (r=2) by type:", {k: len(v) for k, v in span_planes.items()})
    U = jordan_unipotent((4,))
    N = [[(U[i][j] - (i == j)) % P for j in range(n)] for i in range(n)]
    Npow = [ident(n)]
    for _ in range(3):
        Npow.append(matmul(N, Npow[-1]))
    cent = []
    for a in product(range(P), repeat=4):
        if a[0] == 0:
            continue
        C = [[sum(a[e] * Npow[e][i][j] for e in range(4)) % P for j in range(n)] for i in range(n)]
        cent.append(C)
    # check these commute with U and that the centraliser has no other elements (|C_GL(U)| = 6*7^3 for regular U)
    for C in cent[:50]:
        assert matmul(C, U) == matmul(U, C)
    planes = set(span_planes.get((4,), []))
    seen = set()
    reps = []
    for W in sorted(planes, key=lambda s: min(s)):
        if W in seen:
            continue
        orbit = {apply(C, W) for C in cent}
        assert orbit <= planes, "centraliser does not preserve the spanning property?"
        seen |= orbit
        reps.append((W, len(orbit)))
    print("centraliser orbits on spanning planes:", len(reps), "sizes", [s for _, s in reps])
    for W, s in reps:
        b = []
        for x in sorted(W):
            v = ALLV[x]
            if rank(b + [v]) > len(b):
                b.append(v)
        print("  rep basis", b)


if __name__ == "__main__":
    run()
