"""verify3: space of alternating bilinear beta: V x V -> W with beta(hx,hy) = h beta(x,y),
h_V = 1+D, h_W = 1+E (any matrices). Written from scratch.
Equations used (expanded form, D,E only):  beta(Dx,y)+beta(x,Dy)+beta(Dx,Dy) - E beta(x,y) = 0."""
from ff import nullspace


def col(M, j):
    return [M[i][j] for i in range(len(M))]


def equiv_space(D, E, p):
    d, m = len(D), len(E)
    pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
    pidx = {pr: i for i, pr in enumerate(pairs)}
    nun = len(pairs) * m

    def var(a, b, k):
        return pidx[(a, b)] * m + k

    def beta_form(u, v, k, coef, acc):
        # adds coef * beta(u,v)_k as linear form into acc (dict var->coef)
        for a in range(d):
            if not u[a]:
                continue
            for b in range(d):
                if not v[b] or a == b:
                    continue
                c = coef * u[a] * v[b]
                if a < b:
                    acc[var(a, b, k)] = (acc.get(var(a, b, k), 0) + c) % p
                else:
                    acc[var(b, a, k)] = (acc.get(var(b, a, k), 0) - c) % p

    rows = []
    e = [[int(i == j) for i in range(d)] for j in range(d)]
    for (a, b) in pairs:
        Da, Db = col(D, a), col(D, b)
        for k in range(m):
            acc = {}
            beta_form(Da, e[b], k, 1, acc)
            beta_form(e[a], Db, k, 1, acc)
            beta_form(Da, Db, k, 1, acc)
            for l in range(m):
                if E[k][l]:
                    acc[var(a, b, l)] = (acc.get(var(a, b, l), 0) - E[k][l]) % p
            rows.append(acc)
    basis = nullspace(rows, nun, p)
    maps = []
    for x in basis:
        B = {}
        for (a, b), i in pidx.items():
            B[(a, b)] = x[i * m:(i + 1) * m]
        maps.append(B)
    return maps


def beta_eval(B, u, v, m, p):
    d = len(u)
    out = [0] * m
    for a in range(d):
        if not u[a]:
            continue
        for b in range(d):
            if a == b or not v[b]:
                continue
            c = u[a] * v[b]
            if a < b:
                w = B[(a, b)]
            else:
                w = [-x for x in B[(b, a)]]
            for k in range(m):
                out[k] = (out[k] + c * w[k]) % p
    return out


def pair_nonzero(maps, a, b):
    """Is beta(e_a, e_b) nonzero for some beta in the space?"""
    if a == b:
        return False
    key = (a, b) if a < b else (b, a)
    return any(any(B[key]) for B in maps)
