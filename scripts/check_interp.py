"""(C3) Independent check of the interpolation condition (ii) in Prop 2.2 for p=7, n=6.
For each Jordan type of h on V (parts<=7) and on W, compute ALL h-equivariant alternating maps
beta: V x V -> W over F_7, and check: for distinct Jordan basis vectors e=x^c_i, e'=x^c'_j,
max{u+w : beta(x^c_{i+u}, x^c'_{j+w}) != 0 for some equivariant beta} <= 6.
Also checks that ker D^4 is isotropic for the long-block types (8),(9),(8,1) when m=2.
Exact arithmetic mod 7 only."""
import itertools
p = 7

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def jordan(parts):
    """Nilpotent D in Jordan basis: basis index (c,s) with D x_s = x_{s+1}. Returns list of labels and matrix."""
    labels = [(c, s) for c, a in enumerate(parts) for s in range(a)]
    idx = {l: n for n, l in enumerate(labels)}
    d = len(labels)
    D = [[0]*d for _ in range(d)]
    for (c, s), n in idx.items():
        if s + 1 < parts[c]:
            D[idx[(c, s+1)]][n] = 1  # column n = image of basis vector n
    return labels, idx, D

def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]

def nullspace(M, ncols):
    """Basis of {x : M x = 0} over F_p. M is list of rows."""
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], p-2, p)
        M[r] = [v*inv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f*b) % p for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        x = [0]*ncols; x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-M[i][f]) % p
        basis.append(x)
    return basis

def equivariant_betas(vparts, wparts):
    labs, idx, D = jordan(vparts)
    _, _, E = jordan(wparts)
    d, m = len(labs), sum(wparts)
    hV = [[(D[i][j] + (i == j)) % p for j in range(d)] for i in range(d)]
    hW = [[(E[i][j] + (i == j)) % p for j in range(m)] for i in range(m)]
    pairs = [(a, b) for a in range(d) for b in range(a+1, d)]
    pidx = {pr: n for n, pr in enumerate(pairs)}
    nv = len(pairs) * m  # unknown beta[(a,b)][k] at position pidx*m + k
    def wedge_coords(u, v):
        """coords of u^v in basis e_a^e_b (a<b) as dict."""
        out = {}
        for a in range(d):
            for b in range(d):
                if a == b: continue
                c = u[a]*v[b] % p
                if not c: continue
                if a < b: out[(a, b)] = (out.get((a, b), 0) + c) % p
                else: out[(b, a)] = (out.get((b, a), 0) - c) % p
        return out
    cols = [[hV[i][j] for i in range(d)] for j in range(d)]  # images of basis vectors
    rows = []
    for (a, b) in pairs:
        img = wedge_coords(cols[a], cols[b])
        # equation: sum_{pairs q} img[q] * beta[q] - hW * beta[(a,b)] = 0  (vector in W)
        for k in range(m):
            row = [0]*nv
            for q, c in img.items():
                row[pidx[q]*m + k] = (row[pidx[q]*m + k] + c) % p
            for l in range(m):
                row[pidx[(a, b)]*m + l] = (row[pidx[(a, b)]*m + l] - hW[k][l]) % p
            rows.append(row)
    basis = nullspace(rows, nv)
    return labs, idx, pairs, pidx, basis, m

def check_case(vparts, wparts):
    labs, idx, pairs, pidx, basis, m = equivariant_betas(vparts, wparts)
    # support: which unordered pairs of basis vectors can have beta != 0
    supp = set()
    for x in basis:
        for (a, b), n in pidx.items():
            if any(x[n*m + k] for k in range(m)):
                supp.add((a, b))
    def nz(a, b):
        return a != b and ((min(a, b), max(a, b)) in supp)
    worst = 0
    for e in range(len(labs)):
        for f in range(e+1, len(labs)):
            (c, i), (c2, j) = labs[e], labs[f]
            for u in range(0, vparts[c] - i):
                for w in range(0, vparts[c2] - j):
                    if nz(idx[(c, i+u)], idx[(c2, j+w)]):
                        worst = max(worst, u + w)
    return worst, len(basis)

def check_kerD4_isotropic(vparts, wparts):
    labs, idx, pairs, pidx, basis, m = equivariant_betas(vparts, wparts)
    ker = [idx[(c, s)] for c, a in enumerate(vparts) for s in range(a) if s >= a - 4]  # ker D^4 basis
    for x in basis:
        for a in ker:
            for b in ker:
                if a < b and any(x[pidx[(a, b)]*m + k] for k in range(m)):
                    return False
    return True

bad = []
ncase = 0
for m, dmax in ((2, 9), (3, 7), (4, 5)):
    for wparts in partitions(m):
        for d in range(1, dmax+1):
            for vparts in partitions(d, 7):
                worst, dim = check_case(vparts, wparts)
                ncase += 1
                if worst > 6:
                    bad.append((m, vparts, wparts, worst))
print("interpolation cases checked:", ncase, " failures:", bad)
for wparts in partitions(2):
    for vparts in ((8,), (9,), (8, 1)):
        print("m=2 long block", vparts, "W type", wparts, "ker D^4 isotropic:", check_kerD4_isotropic(vparts, wparts))
# sanity: the check must detect a known failure (m=3, single block 7 WITHOUT the extra vanishing would be degree 7);
# show raw index-bound max for m=3,(7,) using Lemma-V-only reasoning is 7, but actual support gives <=6:
print("m=3, V=(7), W=(3): worst =", check_case((7,), (3,))[0])
print("m=2, V=(7,7)(not needed, d=14), W=(2): worst =", check_case((7, 7), (2,))[0])
