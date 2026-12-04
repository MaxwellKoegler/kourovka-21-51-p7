"""Independent F_7 linear algebra for the second independent check of the class 3-5 lemmas (written from scratch, no reuse of ../scripts)."""
P = 7
INV = [0, 1, 4, 5, 2, 3, 6]  # inverses mod 7
assert all((a * INV[a]) % P == 1 for a in range(1, P))


class Echelon:
    """Incremental sparse echelon basis of a row space over F_7. Rows: dict col -> nonzero value."""

    def __init__(self):
        self.piv = {}  # pivot col -> row dict with row[col] == 1, all other cols > pivot col

    def add(self, row):
        row = {c: v % P for c, v in row.items() if v % P}
        while row:
            c = min(row)
            if c in self.piv:
                f = row[c]
                for cc, vv in self.piv[c].items():
                    nv = (row.get(cc, 0) - f * vv) % P
                    if nv:
                        row[cc] = nv
                    else:
                        row.pop(cc, None)
            else:
                f = INV[row[c]]
                self.piv[c] = {cc: (vv * f) % P for cc, vv in row.items()}
                return True
        return False

    def rank(self):
        return len(self.piv)

    def nullspace(self, n):
        """Basis of {x in F_7^n : row.x = 0 for all rows}."""
        # full back-reduction
        cols = sorted(self.piv, reverse=True)
        red = {}
        for c in cols:
            row = dict(self.piv[c])
            for cc in sorted(k for k in list(row) if k != c):
                if cc in red and cc in row:
                    f = row[cc]
                    for k, v in red[cc].items():
                        nv = (row.get(k, 0) - f * v) % P
                        if nv:
                            row[k] = nv
                        else:
                            row.pop(k, None)
            red[c] = row
        free = [j for j in range(n) if j not in red]
        basis = []
        for fcol in free:
            x = [0] * n
            x[fcol] = 1
            for c, row in red.items():
                x[c] = (-row.get(fcol, 0)) % P
            basis.append(x)
        return basis


def rank(vectors):
    e = Echelon()
    for v in vectors:
        e.add({i: a for i, a in enumerate(v) if a % P})
    return e.rank()


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % P for j in range(len(B[0]))] for i in range(len(A))]


def matvec(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) % P for i in range(len(A))]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matinv(A):
    n = len(A)
    M = [list(A[i]) + ident(n)[i] for i in range(n)]
    for c in range(n):
        r = next(r for r in range(c, n) if M[r][c] % P)
        M[c], M[r] = M[r], M[c]
        f = INV[M[c][c] % P]
        M[c] = [(x * f) % P for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] % P:
                g = M[r][c]
                M[r] = [(x - g * y) % P for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def transpose(A):
    return [list(r) for r in zip(*A)]


def jordan_unipotent(parts):
    """1 + N with N the nilpotent Jordan matrix of the given block sizes; N e_k = e_{k+1} inside a block."""
    n = sum(parts)
    U = ident(n)
    o = 0
    for b in parts:
        for k in range(b - 1):
            U[o + k + 1][o + k] = 1
        o += b
    return U


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def span_basis(vectors, n):
    """Return an echelon basis (list of lists) of span(vectors)."""
    e = Echelon()
    for v in vectors:
        e.add({i: a for i, a in enumerate(v) if a % P})
    out = []
    for c in sorted(e.piv):
        x = [0] * n
        for k, v in e.piv[c].items():
            x[k] = v
        out.append(x)
    return out


def all_subspaces(n, k):
    """All k-dim subspaces of F_7^n, each as an RREF basis (tuple of tuples)."""
    from itertools import combinations, product
    res = []
    for pivs in combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(n) if j > pivs[i] and j not in pivs]
        for vals in product(range(P), repeat=len(free)):
            M = [[0] * n for _ in range(k)]
            for i in range(k):
                M[i][pivs[i]] = 1
            for (i, j), v in zip(free, vals):
                M[i][j] = v
            res.append(tuple(tuple(r) for r in M))
    return res


def canon(vectors, n):
    """Canonical RREF tuple of span(vectors)."""
    e = Echelon()
    for v in vectors:
        e.add({i: a for i, a in enumerate(v) if a % P})
    cols = sorted(e.piv)
    # full reduce
    rows = {c: dict(e.piv[c]) for c in cols}
    for c in reversed(cols):
        for c2 in cols:
            if c2 < c and c in rows[c2]:
                f = rows[c2][c]
                for k, v in rows[c].items():
                    nv = (rows[c2].get(k, 0) - f * v) % P
                    if nv:
                        rows[c2][k] = nv
                    else:
                        rows[c2].pop(k, None)
    out = []
    for c in cols:
        x = [0] * n
        for k, v in rows[c].items():
            x[k] = v
        out.append(tuple(x))
    return tuple(out)
