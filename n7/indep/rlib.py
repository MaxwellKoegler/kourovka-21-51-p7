"""Independent library (written from scratch, no imports from the other scripts).
Exact arithmetic over F_7 via numpy int64 with reduction mod 7 after every operation.
Conventions: Jordan basis e_(c,s), s = 0..a_c-1, D e_(c,s) = e_(c,s+1) (0 past the end). h = 1 + D.
A bilinear map beta: V x V -> W is a list of m d x d matrices B_w with beta(x,y)_w = x^T B_w y.
Equivariance: beta(hx,hy) = h_W beta(x,y)  <=>  H^T B_w H = sum_l (H_W)[w,l] B_l  for all w.
"""
import numpy as np
P = 7


def partitions(n, mx=None):
    if mx is None:
        mx = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def jordan(parts):
    labels = [(c, s) for c, a in enumerate(parts) for s in range(a)]
    ix = {l: i for i, l in enumerate(labels)}
    d = len(labels)
    D = np.zeros((d, d), dtype=np.int64)
    for (c, s), i in ix.items():
        if s + 1 < parts[c]:
            D[ix[(c, s + 1)], i] = 1
    return labels, ix, D


def rref(M):
    """Reduced row echelon form mod P. Returns (R with zero rows removed, pivot columns)."""
    M = np.array(M, dtype=np.int64) % P
    if M.size == 0:
        return M.reshape(0, M.shape[1] if M.ndim == 2 else 0), []
    rows, cols = M.shape
    r = 0
    piv = []
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        if k != r:
            M[[r, k]] = M[[k, r]]
        M[r] = (M[r] * pow(int(M[r, c]), P - 2, P)) % P
        f = M[:, c].copy()
        f[r] = 0
        M = (M - np.outer(f, M[r])) % P
        piv.append(c)
        r += 1
    return M[:r], piv


def nullspace(M, ncols):
    R, piv = rref(M) if len(M) else (np.zeros((0, ncols), dtype=np.int64), [])
    free = [c for c in range(ncols) if c not in piv]
    out = []
    for f in free:
        x = np.zeros(ncols, dtype=np.int64)
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-R[i, f]) % P
        out.append(x)
    return np.array(out, dtype=np.int64).reshape(len(out), ncols)


def equivariant_forms(vparts, wparts):
    """Basis of the space of h-equivariant alternating beta, each as array (m, d, d)."""
    _, _, DV = jordan(vparts)
    _, _, DW = jordan(wparts)
    d, m = DV.shape[0], DW.shape[0]
    H = (np.eye(d, dtype=np.int64) + DV) % P
    HW = (np.eye(m, dtype=np.int64) + DW) % P
    pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
    nu = len(pairs) * m
    if nu == 0:
        return []
    # unknown index (pair k, w) -> k*m + w ; build the linear map beta -> H^T B_w H - sum_l HW[w,l] B_l
    # by evaluating on unit vectors (columns).
    cols = []
    for k, (a, b) in enumerate(pairs):
        for w in range(m):
            B = np.zeros((m, d, d), dtype=np.int64)
            B[w, a, b] = 1
            B[w, b, a] = P - 1
            lhs = np.einsum('ia,wij,jb->wab', H, B, H) % P
            rhs = np.einsum('wl,lab->wab', HW, B) % P
            cols.append(((lhs - rhs) % P).reshape(-1))
    A = np.array(cols, dtype=np.int64).T  # rows = equations
    A = A[np.any(A, axis=1)]
    ns = nullspace(A, nu)
    out = []
    for x in ns:
        B = np.zeros((m, d, d), dtype=np.int64)
        for k, (a, b) in enumerate(pairs):
            for w in range(m):
                B[w, a, b] = x[k * m + w]
                B[w, b, a] = (-x[k * m + w]) % P
        out.append(B)
    return out


def check_equivariant(B, vparts, wparts):
    _, _, DV = jordan(vparts)
    _, _, DW = jordan(wparts)
    H = (np.eye(DV.shape[0], dtype=np.int64) + DV) % P
    HW = (np.eye(DW.shape[0], dtype=np.int64) + DW) % P
    lhs = np.einsum('ia,wij,jb->wab', H, B, H) % P
    rhs = np.einsum('wl,lab->wab', HW, B) % P
    return np.all(lhs == rhs) and np.all((B + B.transpose(0, 2, 1)) % P == 0) and all(
        np.all(np.diag(B[w]) == 0) for w in range(B.shape[0]))


def key(R):
    return R.tobytes() + bytes(str(R.shape), 'ascii')


def invariant_subspaces(D, r):
    """All D-invariant r-dim subspaces, as RREF arrays (r x d). Bottom-up: U = U' + <x>, D x in U'."""
    d = D.shape[0]
    level = {b'': np.zeros((0, d), dtype=np.int64)}
    for k in range(r):
        nxt = {}
        for U in level.values():
            # S = {x : D x in U}. Solve: x such that D x is in rowspace(U).
            # Equivalent: (D x) annihilated by every linear form killing U.
            ann = nullspace(U, d) if len(U) else np.eye(d, dtype=np.int64)  # rows f with f.U^T = 0
            cond = (ann @ D) % P  # f(Dx)=0
            S = nullspace(cond, d) if len(cond) else np.eye(d, dtype=np.int64)
            # complement of U in S: extend
            basisU = list(U)
            comp = []
            cur = np.array(basisU, dtype=np.int64).reshape(len(basisU), d)
            rk = len(basisU)
            for s in S:
                t = np.vstack([cur, s[None, :]]) if len(cur) else s[None, :]
                R, _ = rref(t)
                if len(R) > rk:
                    cur = t
                    rk = len(R)
                    comp.append(s)
            q = len(comp)
            # projective points of span(comp)
            for lead in range(q):
                for tail in np.ndindex(*([P] * (q - lead - 1))):
                    coef = [0] * lead + [1] + list(tail)
                    x = sum(c * v for c, v in zip(coef, comp)) % P
                    R, _ = rref(np.vstack([U, x[None, :]]) if len(U) else x[None, :])
                    nxt.setdefault(key(R), R)
        level = nxt
    return list(level.values())


def iso_rows(U, forms):
    """Rows (linear functionals on coefficient vector c in F_7^e) expressing beta(U,U)=0."""
    r = U.shape[0]
    rows = []
    vals = np.array([np.einsum('ai,wij,bj->wab', U, B, U) % P for B in forms])  # e x m x r x r
    for a in range(r):
        for b in range(a + 1, r):
            for w in range(vals.shape[1]):
                rows.append(vals[:, w, a, b])
    return np.array(rows, dtype=np.int64).reshape(len(rows), len(forms))


def is_isotropic(U, B):
    return np.all(np.einsum('ai,wij,bj->wab', U, B, U) % P == 0)
