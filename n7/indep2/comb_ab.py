"""Finite combinatorics behind the top-layer lemma and the class-5 Step 1 chain, checked directly.

(a) the top-layer lemma: for |I| = 5 with I^c = {u, u+delta}, the 6 rotations y_k (k=0..5) of a support-{u,u+delta} vector
    are triangular (coordinate u+k*delta of y_k is outside supp y_{k+1..5}) -> rank 6 in any coordinatewise
    nonzero model; for |I| = 6 the 7 rotations have distinct singleton supports -> rank 7.
    Model check: supports as F_7 vectors with generic nonzero entries; rank computed exactly.
(b) Step 1: for every 4-subset I of Z/7 and every nonempty N subset of I^c, there is j in N and r_0..r_3 distinct
    in Z/7 such that for i < k: r_i - r_k not in (j - N)  [then f_{r_k}(t_{r_i}) = 1, f_{r_k}(t_{r_k}) != 1].
    This is checked by brute force (not via the label lemma), and also the label lemma's explicit choice is checked.
    Control: chain length 5 must fail for some N (so the test can fail); and choosing j = midpoint must fail.
"""
from itertools import combinations, permutations, product
import random
from f7 import rank

Z = range(7)
random.seed(1)

# (a)
for delta in range(1, 7):
    for u in Z:
        vecs = []
        for k in range(6):
            v = [0] * 7
            for pos in (u + k * delta, u + (k + 1) * delta):
                v[pos % 7] = random.randrange(1, 7)
            vecs.append(v)
        # triangularity
        for k in range(6):
            pos = (u + k * delta) % 7
            assert all(vecs[l][pos] == 0 for l in range(k + 1, 6))
        assert rank(vecs) == 6
print("(a) |I|=5: 6 triangular rotations, rank 6, for all u, delta: OK")
# |I|=6 trivially 7 distinct singletons; control: 7 rotations of a support-2 vector have rank only 6 when
# entries make the circulant singular (e.g. x - y with equal weights), so 7 is NOT automatic for |I|=5
vecs = []
for k in range(7):
    v = [0] * 7; v[k] = 1; v[(k + 1) % 7] = 6
    vecs.append(v)
print("(a) control: 7 rotations of e_k - e_{k+1} have rank", rank(vecs), "(expected 6 < 7)")


def chain_exists(Nset, L):
    for j in Nset:
        bad = {(j - x) % 7 for x in Nset}
        for rs in permutations(Z, L):
            if all((rs[i] - rs[k]) % 7 not in bad for k in range(L) for i in range(k)):
                return True
    return False


ok = True
fail5 = 0
tot = 0
for I in combinations(Z, 4):
    Ic = [x for x in Z if x not in I]
    for m in range(1, 4):
        for Nset in combinations(Ic, m):
            tot += 1
            ok &= chain_exists(Nset, 4)
            if not chain_exists(Nset, 5):
                fail5 += 1
            # the label lemma recipe: j not a midpoint; Delta = (j-N)\{0}; gamma as in the lemma
            for j in Nset:
                others = [x for x in Nset if x != j]
                if len(others) == 2 and (2 * j - others[0] - others[1]) % 7 == 0:
                    # midpoint: Delta meets -Delta; check this j indeed fails (control)
                    D = {(j - x) % 7 for x in others}
                    assert D & {(-d) % 7 for d in D}
                    continue
                D = sorted({(j - x) % 7 for x in Nset} - {0})
                assert not (set(D) & {(-d) % 7 for d in D})
                gams = [g for g in range(1, 7) if set(D) <= {g, 2 * g % 7, 3 * g % 7}]
                assert gams, (Nset, j)
                g = gams[0]
                rs = [k * g % 7 for k in range(4)]
                assert all((rs[i] - rs[k]) % 7 not in set(D) | {0} for k in range(4) for i in range(k))
print("(b) chain of length 4 exists for all", tot, "(I, N):", ok)
print("(b) control: (I,N) pairs with NO chain of length 5:", fail5, "(must be > 0)")
