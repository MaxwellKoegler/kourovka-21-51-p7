"""verify3: minimal exact linear algebra over F_p (written from scratch, 2026-12-03).
Row reduction is done column-by-column with a pivot search from the BOTTOM row up
(deliberately a different elimination order from a textbook top-down RREF)."""


def inv(a, p):
    return pow(a % p, p - 2, p)


def nullspace(rows, ncols, p):
    """Basis of {x in F_p^ncols : A x = 0}, A given as list of rows (lists or dicts col->coef)."""
    A = []
    for r in rows:
        if isinstance(r, dict):
            v = [0] * ncols
            for c, x in r.items():
                v[c] = (v[c] + x) % p
        else:
            v = [x % p for x in r]
        if any(v):
            A.append(v)
    piv = []  # list of (row, col)
    used = [False] * len(A)
    for c in range(ncols):
        pr = -1
        for r in range(len(A) - 1, -1, -1):          # bottom-up pivot search
            if not used[r] and A[r][c]:
                pr = r
                break
        if pr < 0:
            continue
        used[pr] = True
        iv = inv(A[pr][c], p)
        A[pr] = [(x * iv) % p for x in A[pr]]
        for r in range(len(A)):
            if r != pr and A[r][c]:
                f = A[r][c]
                Ar, Ap = A[r], A[pr]
                A[r] = [(Ar[k] - f * Ap[k]) % p for k in range(ncols)]
        piv.append((pr, c))
    pivcols = {c for _, c in piv}
    free = [c for c in range(ncols) if c not in pivcols]
    basis = []
    for f in free:
        x = [0] * ncols
        x[f] = 1
        for r, c in piv:
            x[c] = (-A[r][f]) % p
        basis.append(x)
    return basis


def rank(rows, p):
    if not rows:
        return 0
    n = len(rows[0])
    return n - len(nullspace(rows, n, p))


def rank_rows(rows, p):
    """rank of the row space = rank of transpose: compute via nullspace of transpose."""
    if not rows:
        return 0
    ncols = len(rows[0])
    T = [[rows[i][j] for i in range(len(rows))] for j in range(ncols)]
    return len(rows) - len(nullspace(T, len(rows), p))


def matmul(A, B, p):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][l] * B[l][j] for l in range(k)) % p for j in range(m)] for i in range(n)]


def matvec(A, v, p):
    return [sum(A[i][j] * v[j] for j in range(len(v))) % p for i in range(len(A))]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def jordan_nilpotent(parts):
    """Nilpotent D in a Jordan basis: basis vector (c,s) for block c, 0<=s<a_c, D x_s = x_{s+1}.
    Returns (D as matrix, list of labels (c,s))."""
    labels = [(c, s) for c, a in enumerate(parts) for s in range(a)]
    idx = {l: i for i, l in enumerate(labels)}
    n = len(labels)
    D = [[0] * n for _ in range(n)]
    for (c, s), i in idx.items():
        if s + 1 < parts[c]:
            D[idx[(c, s + 1)]][i] = 1
    return D, labels
