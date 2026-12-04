"""Independent referee checks: Lemma 1.5 / class-4 configuration, Prop B label/chain combinatorics, Lemma 1.4 c_k degrees,
rotation chains in (3.3). Exact mod-7 arithmetic."""
import itertools
p = 7
def rank(vs):
    rows = [list(v) for v in vs]; r = 0; n = len(rows[0]) if rows else 0
    for c in range(n):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]; iv = pow(rows[r][c], p-2, p)
        rows[r] = [x*iv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(x-f*y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r
def mv(M, v): return tuple(sum(M[i][j]*v[j] for j in range(3)) % p for i in range(3))
# (1) Class-4 configuration, fully: for every unipotent u in a set of conjugacy reps, every subspace S0 of F_7^3
# (dim 1 or 2) whose u-orbit has size 7: is span of all triple intersections the whole space? Must be NO.
reps = {'(1,1,1)': [[1,0,0],[0,1,0],[0,0,1]], '(2,1)': [[1,0,0],[1,1,0],[0,0,1]], '(3)': [[1,0,0],[1,1,0],[0,1,1]]}
vecs = [v for v in itertools.product(range(p), repeat=3) if any(v)]
def span(vs):
    S = {(0,0,0)}
    for v in vs:
        S = {tuple((a+c*b) % p for a, b in zip(s, v)) for s in S for c in range(p)}
    return frozenset(S)
subs = set()
for v in vecs: subs.add(span([v]))
for v, w in itertools.combinations(vecs, 2):
    if rank([v, w]) == 2: subs.add(span([v, w]))
print('subspaces dim1/2:', len(subs))
bad = 0; cnt = 0
for name, U in reps.items():
    for S0 in subs:
        orb = [S0]
        for i in range(6): orb.append(frozenset(mv(U, x) for x in orb[-1]))
        if len(set(orb)) != 7: continue
        cnt += 1
        tri = set()
        for a, b, c in itertools.combinations(range(7), 3): tri |= (orb[a] & orb[b] & orb[c])
        if rank(list(tri) or [(0,0,0)]) == 3: bad += 1; print('COUNTEREXAMPLE', name, sorted(S0))
print('class-4 configs with orbit 7:', cnt, ' spanning cases:', bad)
# also orbit size 1 proper subspaces cannot span (trivial). And the GCL-style pair intersections DO span sometimes (sanity: shows test is not vacuous)
sp2 = 0
for name, U in reps.items():
    for S0 in subs:
        orb = [S0]
        for i in range(6): orb.append(frozenset(mv(U, x) for x in orb[-1]))
        if len(set(orb)) != 7: continue
        pr = set()
        for a, b in itertools.combinations(range(7), 2): pr |= (orb[a] & orb[b])
        if rank(list(pr) or [(0,0,0)]) == 3: sp2 += 1
print('sanity: orbit-7 configs whose PAIR intersections span:', sp2)
# (2) Prop B: for every 4-set I, nonempty N subset of I^c: exists j in N and r_0..r_3 with r_i - r_k not in (j - N) for i<k
okB = True
for I in itertools.combinations(range(p), 4):
    Ic = [x for x in range(p) if x not in I]
    for k in range(1, 4):
        for N in itertools.combinations(Ic, k):
            found = False
            for j in N:
                forb = {(j-x) % p for x in N}
                for r in itertools.permutations(range(p), 4):
                    if all((r[i]-r[kk]) % p not in forb for kk in range(4) for i in range(kk)):
                        found = True; break
                if found: break
            if not found: okB = False; print('PropB FAIL', I, N)
print('Prop B chain of length 4 always exists:', okB)
# maximal chain lengths for info
# (3) Lemma 1.4: c_k = coordinates of x_k in basis v_i = sum_l C(i,l) x_l; degree of c_k as polynomial function <= 6-k
from math import comb
M = [[comb(i, l) % p for l in range(7)] for i in range(7)]  # v_i = sum_l M[i][l] x_l
# invert M^T: x_k = sum_i c_k(i) v_i  => sum_i c_k(i) M[i][l] = delta_kl
def inv(A):
    n = len(A); Aug = [A[i][:] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        pr = next(i for i in range(c, n) if Aug[i][c] % p); Aug[c], Aug[pr] = Aug[pr], Aug[c]
        iv = pow(Aug[c][c], p-2, p); Aug[c] = [x*iv % p for x in Aug[c]]
        for i in range(n):
            if i != c and Aug[i][c] % p:
                f = Aug[i][c]; Aug[i] = [(x-f*y) % p for x, y in zip(Aug[i], Aug[c])]
    return [r[n:] for r in Aug]
MT = [[M[i][l] for i in range(7)] for l in range(7)]
Ci = inv(MT)  # c = Ci * delta_k
def interp_deg(vals):  # degree of the polynomial function on F_7 via Lagrange/finite differences
    # coefficients via solving Vandermonde
    V = [[pow(x, e, p) for e in range(7)] for x in range(7)]
    Vi = inv(V); co = [sum(Vi[e][x]*vals[x] for x in range(7)) % p for e in range(7)]
    return max([e for e in range(7) if co[e]] or [-1])
okc = all(interp_deg([Ci[i][k] for i in range(7)]) <= 6-k for k in range(7))
print('Lemma 1.4 deg c_k <= 6-k:', okc, [interp_deg([Ci[i][k] for i in range(7)]) for k in range(7)])
# (4) (3.3) rotation: images y_k with supports; verify rank (over F_7, generic nonzero entries can only help? use the triangular
# order claim as a set statement): supports {u+k d, u+(k+1)d}, k=0..5 -> 6 elements each with a private coordinate in reverse order
ok3 = True
for u in range(p):
    for dl in range(1, p):
        sup = [{(u+k*dl) % p, (u+(k+1)*dl) % p} for k in range(6)]
        for k in range(6):
            later = set().union(*sup[k+1:]) if k < 5 else set()
            if (u+k*dl) % p in later: ok3 = False
print('(3.3) private-coordinate chain for 5-fold supports:', ok3)
