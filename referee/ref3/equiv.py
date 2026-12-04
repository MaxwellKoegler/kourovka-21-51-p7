#!/usr/bin/env python3
"""Referee 3, from scratch.  Exact arithmetic mod 7, standard library only.

For a unipotent h with Jordan type lamV on V and lamW on W, compute the full space of
h-equivariant alternating bilinear maps beta: V x V -> W, i.e. beta(hx,hy) = h_W beta(x,y),
and check, on a basis of that space (all conditions are linear in beta):

 (VAN)  Lemma 3.2 (vanishing): beta(D^i x0, D^j y0) = 0 whenever i+j >= min(a,b)+m-1.
 (B7)   Lemma 3.4: V=(7), m<=3: beta(x2,x6)=beta(x3,x5)=0.
 (II)   hypothesis (ii) of Lemma 3.3 in the ranges of Prop. A:
        m=2, d<=9, parts<=7;  m=3, d<=7;  m=4, d<=5.
 (DEG)  directly: every entry of beta(h(t)e_a, h(t)e_b) is a polynomial of degree <= 6 in t,
        h(t) = sum_{u<=6} binom(t,u) D^u  (Step 2 of Lemma 3.3), computed as polynomials.
 (K4)   ker D^4 is isotropic for V in {(8),(9),(8,1)}, m=2, all types of W.
 Controls: (7,7) with m=2 must violate (II) / (DEG); (8) with m=3 must violate the K4-type claim
 (shows the checks can fail).
"""
import sys
P = 7

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def nullspace(rows, ncols):
    """rows: list of dict col->val mod P. Returns basis of nullspace as lists."""
    piv = {}  # pivot col -> row (dict), fully reduced
    for r in rows:
        r = {c: v % P for c, v in r.items() if v % P}
        # reduce by existing pivots
        changed = True
        for pc, pr in list(piv.items()):
            if pc in r:
                f = r[pc]
                for c, v in pr.items():
                    r[c] = (r.get(c, 0) - f * v) % P
                    if r[c] == 0: del r[c]
        if not r: continue
        pc = min(r)
        inv = pow(r[pc], P - 2, P)
        r = {c: v * inv % P for c, v in r.items()}
        # eliminate pc from other pivot rows
        for oc, orow in piv.items():
            if pc in orow:
                f = orow[pc]
                for c, v in r.items():
                    orow[c] = (orow.get(c, 0) - f * v) % P
                    if orow[c] == 0: del orow[c]
        piv[pc] = r
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        vec = [0] * ncols
        vec[fc] = 1
        for pc, pr in piv.items():
            vec[pc] = (-pr.get(fc, 0)) % P
        basis.append(vec)
    return basis

class Setup:
    def __init__(self, lamV, lamW):
        self.lamV, self.lamW = lamV, lamW
        self.idx = {}  # (block, s) -> global index
        n = 0
        for c, a in enumerate(lamV):
            for s in range(a):
                self.idx[(c, s)] = n; n += 1
        self.d = n
        self.Dmap = [None] * n
        for (c, s), i in self.idx.items():
            self.Dmap[i] = self.idx.get((c, s + 1))
        # W
        m = 0; self.EW = []  # EW[k] = image index of e_k under E (or None)
        for a in lamW:
            for s in range(a):
                self.EW.append(m + s + 1 if s + 1 < a else None)
            m += a
        self.m = m
        self.pairs = [(a, b) for a in range(self.d) for b in range(a + 1, self.d)]
        self.pidx = {p: i for i, p in enumerate(self.pairs)}
        self.ncols = len(self.pairs) * m

    def col(self, a, b, k):
        """returns (sign, column) for beta(e_a,e_b)_k, or None if a==b."""
        if a == b: return None
        if a < b: return (1, self.pidx[(a, b)] * self.m + k)
        return (-1, self.pidx[(b, a)] * self.m + k)

    def solve(self):
        rows = []
        for (a, b) in self.pairs:
            xa = [a] + ([self.Dmap[a]] if self.Dmap[a] is not None else [])
            yb = [b] + ([self.Dmap[b]] if self.Dmap[b] is not None else [])
            for k in range(self.m):
                r = {}
                def add(sc, coef):
                    if sc is None: return
                    s, c = sc
                    r[c] = (r.get(c, 0) + s * coef) % P
                for x in xa:
                    for y in yb:
                        add(self.col(x, y, k), 1)
                add(self.col(a, b, k), -1)
                # -(E beta(e_a,e_b))_k : E e_{k'} = e_{k'+1}; coefficient at k from k' with EW[k']==k
                for kp in range(self.m):
                    if self.EW[kp] == k:
                        add(self.col(a, b, kp), -1)
                rows.append(r)
        self.basis = nullspace(rows, self.ncols)
        return self.basis

    def val(self, vec, a, b):
        """beta(e_a,e_b) as tuple in W, for a basis vector vec of the solution space."""
        if a is None or b is None or a == b: return (0,) * self.m
        out = []
        for k in range(self.m):
            s, c = self.col(a, b, k)
            out.append(s * vec[c] % P)
        return tuple(out)

    def nonzero_pair(self, a, b):
        return any(any(self.val(v, a, b)) for v in self.basis)

# ---------------- polynomial helpers (coefficient lists mod P) ----------------
def pmul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                h[i + j] = (h[i + j] + x * y) % P
    return h

def binom_poly(u):
    f = [1]
    for i in range(u):
        f = pmul(f, [(-i) % P, 1])
    inv = 1
    for i in range(1, u + 1): inv = inv * i % P
    inv = pow(inv, P - 2, P)
    return [c * inv % P for c in f]

BP = [binom_poly(u) for u in range(7)]

def deg_check(S):
    """max degree in t of beta(h(t)e_a, h(t)e_b) over basis of solutions and all pairs."""
    worst = -1
    # h(t) e_a = sum_u BP[u] * D^u e_a
    def htv(a):
        out = []  # list of (poly, index)
        x = a
        for u in range(7):
            if x is None: break
            out.append((BP[u], x))
            x = S.Dmap[x]
        return out
    H = [htv(a) for a in range(S.d)]
    for v in S.basis:
        for (a, b) in S.pairs:
            acc = [[0] for _ in range(S.m)]
            for pa, x in H[a]:
                for pb, y in H[b]:
                    w = S.val(v, x, y)
                    if any(w):
                        pp = pmul(pa, pb)
                        for k in range(S.m):
                            if w[k]:
                                cur = acc[k]
                                if len(cur) < len(pp): cur += [0] * (len(pp) - len(cur))
                                for i, c in enumerate(pp):
                                    cur[i] = (cur[i] + w[k] * c) % P
            for k in range(S.m):
                dg = max([i for i, c in enumerate(acc[k]) if c] or [-1])
                worst = max(worst, dg)
    return worst

def check_II(S):
    """hypothesis (ii) of Lemma 3.3 as stated: worst u+w."""
    worst = -1
    for (c, s), i in S.idx.items():
        for (c2, s2), j in S.idx.items():
            if i >= j: continue
            if not S.nonzero_pair(i, j): continue
            # max over distinct sources (c,i0),(c2,j0) with i0<=s, j0<=s2 of (s-i0)+(s2-j0)
            if c != c2:
                best = s + s2
            else:
                best = -1
                for i0 in range(s + 1):
                    for j0 in range(s2 + 1):
                        if i0 != j0:
                            best = max(best, s - i0 + s2 - j0)
            worst = max(worst, best)
    return worst

def check_VAN(S):
    bad = []
    for (c, s), i in S.idx.items():
        for (c2, s2), j in S.idx.items():
            a, b = S.lamV[c], S.lamV[c2]
            if s + s2 >= min(a, b) + S.m - 1 and S.nonzero_pair(i, j):
                bad.append(((c, s), (c2, s2)))
    return bad

def main():
    fails = 0; ncase = 0
    out = []
    # (VAN) for all types d<=9, m<=4  (all parts)
    for d in range(1, 10):
        for lamV in partitions(d):
            for m in range(1, 5):
                for lamW in partitions(m):
                    S = Setup(lamV, lamW); S.solve()
                    bad = check_VAN(S); ncase += 1
                    if bad:
                        fails += 1; out.append(("VAN FAIL", lamV, lamW, bad[:3]))
    print("VAN: cases", ncase, "fails", fails)
    # (B7)
    for lamW in [w for m in (1, 2, 3) for w in partitions(m)]:
        S = Setup((7,), lamW); S.solve()
        z = [S.nonzero_pair(S.idx[(0, 2)], S.idx[(0, 6)]), S.nonzero_pair(S.idx[(0, 3)], S.idx[(0, 5)])]
        print("B7", lamW, "dim", len(S.basis), "beta(x2,x6) nonzero?", z[0], "beta(x3,x5) nonzero?", z[1],
              "beta(x1,x6) nonzero? (sum 7, expected possible)", S.nonzero_pair(S.idx[(0, 1)], S.idx[(0, 6)]))
        if any(z): fails += 1
    # (II) and (DEG) in the ranges of Prop A
    ranges = [(2, 9), (3, 7), (4, 5)]
    nII = 0; worstII = {}; worstDEG = {}
    for m, dmax in ranges:
        for d in range(1, dmax + 1):
            for lamV in partitions(d, 7):
                for lamW in partitions(m):
                    S = Setup(lamV, lamW); S.solve(); nII += 1
                    w2 = check_II(S); wd = deg_check(S)
                    worstII[m] = max(worstII.get(m, -1), w2)
                    worstDEG[m] = max(worstDEG.get(m, -1), wd)
                    if w2 > 6 or wd > 6:
                        fails += 1; out.append(("II/DEG FAIL", lamV, lamW, w2, wd))
    print("II/DEG: cases", nII, "worst (ii) per m", worstII, "worst degree per m", worstDEG)
    # (K4)
    for lamV in [(8,), (9,), (8, 1)]:
        for lamW in partitions(2):
            S = Setup(lamV, lamW); S.solve()
            D = S.Dmap
            def dpow(i, k):
                for _ in range(k):
                    if i is None: return None
                    i = D[i]
                return i
            K = [i for i in range(S.d) if dpow(i, 4) is None]  # basis vectors killed by D^4 (Jordan basis)
            iso = not any(S.nonzero_pair(a, b) for a in K for b in K if a < b)
            print("K4", lamV, lamW, "dim kerD^4", len(K), "isotropic", iso)
            if not iso or len(K) < 4: fails += 1
    # Controls
    S = Setup((7, 7), (2,)); S.solve()
    print("CONTROL (7,7),W=(2): worst (ii) =", check_II(S), " worst degree =", deg_check(S), "(expect 7)")
    S = Setup((8,), (3,)); S.solve()
    K = [S.idx[(0, s)] for s in range(4, 8)]
    print("CONTROL (8),W=(3): ker D^4 isotropic?", not any(S.nonzero_pair(a, b) for a in K for b in K if a < b),
          "(expect False)")
    S = Setup((7,), (4,)); S.solve()
    print("CONTROL (7),W=(4): beta(x2,x6) or beta(x3,x5) nonzero?",
          S.nonzero_pair(S.idx[(0, 2)], S.idx[(0, 6)]) or S.nonzero_pair(S.idx[(0, 3)], S.idx[(0, 5)]),
          "(expect True: B7 needs m<=3)")
    for o in out: print(o)
    print("TOTAL FAILS", fails)

if __name__ == "__main__":
    main()
