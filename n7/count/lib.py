"""Exact F_7 linear algebra for the n=7 class-2 counterexample analysis (written from scratch, 2026-12-04).
No floats anywhere. Vectors are tuples/lists of ints mod p."""
p = 7

def rref(rows, n):
    M = [[x % p for x in r] for r in rows]
    out = []; piv = []
    r = 0
    for c in range(n):
        pr = next((i for i in range(r, len(M)) if M[i][c]), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]
        iv = pow(M[r][c], p - 2, p)
        M[r] = [v * iv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    return tuple(tuple(x) for x in M[:r]), piv

def rank(rows, n):
    return len(rref(rows, n)[0]) if rows else 0

def nullspace(rows, n):
    R, piv = rref(rows, n) if rows else ((), [])
    free = [c for c in range(n) if c not in piv]
    B = []
    for f in free:
        x = [0] * n; x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-R[i][f]) % p
        B.append(x)
    return B

def jordan_nil(parts):
    """basis labels (c,s); D e_(c,s) = e_(c,s+1). Returns labels, idx, D as list of columns images (function)."""
    labels = [(c, s) for c, a in enumerate(parts) for s in range(a)]
    idx = {l: i for i, l in enumerate(labels)}
    n = len(labels)
    D = [[0] * n for _ in range(n)]          # D[i][j]: row i col j ; column j = image of e_j
    for (c, s), j in idx.items():
        if s + 1 < parts[c]:
            D[idx[(c, s + 1)]][j] = 1
    return labels, idx, D

def matvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) % p for i in range(len(A))]

def matmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(m)] for i in range(n)]

def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def add(A, B):
    return [[(a + b) % p for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

class Form:
    """beta given as coefficients: B[(a,b)] = vector in W (a<b)."""
    def __init__(self, d, m, coeff):
        self.d, self.m, self.c = d, m, coeff   # coeff: dict (a,b)->list len m
    def ev(self, u, v):
        out = [0] * self.m
        for (a, b), w in self.c.items():
            t = (u[a] * v[b] - u[b] * v[a]) % p
            if t:
                for k in range(self.m):
                    out[k] = (out[k] + t * w[k]) % p
        return out

def equivariant_space(hV, hW):
    """All alternating beta with beta(hV x, hV y) = hW beta(x,y). Returns list of Form (a basis)."""
    d, m = len(hV), len(hW)
    pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
    pidx = {q: i for i, q in enumerate(pairs)}
    nv = len(pairs) * m
    col = [[hV[i][j] for i in range(d)] for j in range(d)]
    rows = []
    for (a, b) in pairs:
        u, v = col[a], col[b]
        img = {}
        for s in range(d):
            if not u[s]: continue
            for t in range(d):
                if s == t or not v[t]: continue
                cf = u[s] * v[t] % p
                if s < t: img[(s, t)] = (img.get((s, t), 0) + cf) % p
                else: img[(t, s)] = (img.get((t, s), 0) - cf) % p
        for k in range(m):
            row = [0] * nv
            for q, cf in img.items():
                row[pidx[q] * m + k] = (row[pidx[q] * m + k] + cf) % p
            for l in range(m):
                row[pidx[(a, b)] * m + l] = (row[pidx[(a, b)] * m + l] - hW[k][l]) % p
            rows.append(row)
    B = nullspace(rows, nv)
    forms = []
    for x in B:
        coeff = {}
        for q, i in pidx.items():
            w = x[i * m:(i + 1) * m]
            if any(w): coeff[q] = w
        forms.append(Form(d, m, coeff))
    return forms

def isotropy_rows(forms, U):
    """Linear conditions on coefficient vector c (len e) for span(U) to be isotropic for sum c_t forms[t].
    Returns list of rows (each len e)."""
    e = len(forms); rows = []
    m = forms[0].m if forms else 0
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            vals = [f.ev(U[i], U[j]) for f in forms]
            for k in range(m):
                r = [vals[t][k] for t in range(e)]
                if any(r): rows.append(r)
    return rows

def invariant_subspaces(gens, n, maxdim):
    """All subspaces of F_p^n invariant under the nilpotent maps N in gens (N = g-1), of dims 0..maxdim.
    Returns dict dim -> list of RREF tuples. Uses: every invariant subspace has an invariant complete flag."""
    levels = {0: [()]}
    for k in range(maxdim):
        new = set()
        for U in levels[k]:
            # S = {v : N v in U for all N}; fixed vectors of the quotient
            # solve: for each N, N v in span(U)  <=> (proj to complement) ... do via nullspace of stacked
            Ub = list(U)
            # complement coordinates: non-pivot columns of U
            piv = [next(i for i, x in enumerate(r) if x) for r in Ub]
            nonpiv = [c for c in range(n) if c not in piv]
            # reduce vector w modulo U: w - sum w[piv_i] * U_i ; coordinates on nonpiv
            def red_matrix(N):
                # matrix R (len(nonpiv) x n) with R v = nonpiv-coords of (N v reduced mod U)
                cols = []
                for j in range(n):
                    w = [N[i][j] for i in range(n)]
                    for t, pc in enumerate(piv):
                        if w[pc]:
                            f = w[pc]; w = [(a - f * b) % p for a, b in zip(w, Ub[t])]
                    cols.append([w[c] for c in nonpiv])
                return [[cols[j][i] for j in range(n)] for i in range(len(nonpiv))]
            rows = []
            for N in gens: rows += red_matrix(N)
            S = nullspace(rows, n)
            # S contains U; pick vectors of S independent mod U
            base = list(Ub); comp = []
            for v in S:
                if rank(base + [v], n) > len(base):
                    base.append(v); comp.append(v)
            f = len(comp)
            # projective points of span(comp)
            for lead in range(f):
                for tail in range(p ** (f - lead - 1)):
                    coef = [0] * f; coef[lead] = 1; t = tail
                    for i in range(lead + 1, f):
                        coef[i] = t % p; t //= p
                    v = [sum(coef[i] * comp[i][x] for i in range(f)) % p for x in range(n)]
                    R, _ = rref(Ub + [v], n)
                    new.add(R)
        levels[k + 1] = sorted(new)
    return levels

def block_mat(parts):
    """unipotent h = 1 + D for Jordan type parts."""
    _, _, D = jordan_nil(parts)
    return add(ident(len(D)), D), D
