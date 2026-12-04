"""Independent re-derivation of the 40-type list (Lemma on Jordan types, n = 7 class two), from the stated criteria only.
Range: 2 <= m <= z <= 5 (m >= 2 as shown in the paper; z <= 5 since z = 6 gives r = 1, trivially settled; z >= m), r = 7 - z,
1 <= d <= (m+1)(6-z) (else the greedy lemma applies), ALL partitions of d for h_V, all of m for h_W.
A type is settled if
  (I) all parts <= 7 and interpolation condition (ii) holds for every equivariant beta, or
  (K) ker D^r is isotropic for every equivariant beta, or
  (E8) exactly one part equals 8 and the rest are <= 7 (propagation lemma).
Also reported: whether #parts > r (impossible for h in P\\M since V = V_0 + DV).
Prints, per (z,m), the unsettled types, and finally compares with the claimed 40.
"""
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from rlib import P, jordan, equivariant_forms, partitions

cache = {}


def support(vparts, wparts):
    k = (vparts, wparts)
    if k not in cache:
        forms = equivariant_forms(vparts, wparts)
        labels, ix, _ = jordan(vparts)
        sup = set()
        for B in forms:
            nz = np.nonzero(np.any(B % P != 0, axis=0))
            for a, b in zip(*nz):
                if a < b:
                    sup.add((a, b))
        cache[k] = (labels, sup, len(forms))
    return cache[k]


def interp_worst(vparts, wparts):
    labels, sup, _ = support(vparts, wparts)
    worst = 0
    for a, b in sup:
        (c, s), (c2, s2) = labels[a], labels[b]
        # distinct basis vectors x^c_i, x^c2_j with i<=s, j<=s2; maximise (s-i)+(s2-j)
        val = s + s2 if c != c2 else s + s2 - 1
        worst = max(worst, val)
    return worst


def kerDr_iso(vparts, wparts, r):
    labels, sup, _ = support(vparts, wparts)
    ker = set(i for i, (c, s) in enumerate(labels) if s >= vparts[c] - r)
    return not any(a in ker and b in ker for a, b in sup)


claimed = set()
V5 = [(9, 2), (9, 1, 1), (9, 3), (9, 2, 1), (9, 1, 1, 1), (10, 2), (10, 1, 1)]
for v in V5:
    for w in [(2,), (1, 1)]:
        claimed.add((2, 2, v, w))
    for w in [(3,), (2, 1), (1, 1, 1)]:
        claimed.add((3, 3, v, w))
for v in [(7, 2), (7, 1, 1), (7, 3), (7, 2, 1), (7, 1, 1, 1)]:
    claimed.add((4, 4, v, (4,)))

found = set()
for z in range(2, 6):
    r = 7 - z
    for m in range(2, z + 1):
        dmax = (m + 1) * (6 - z)
        rem = []
        for w in partitions(m):
            for d in range(1, dmax + 1):
                for v in partitions(d):
                    I = max(v) <= 7 and interp_worst(v, w) <= 6
                    K = kerDr_iso(v, w, r)
                    E8 = max(v) == 8 and sorted(v)[-2:-1] != [8]
                    if I or K or E8:
                        continue
                    rem.append((v, w, 'parts>r' if len(v) > r else ''))
                    found.add((z, m, v, w))
        print('z', z, 'm', m, 'r', r, 'dmax', dmax, 'unsettled', len(rem), rem, flush=True)
print('found but not claimed:', sorted(found - claimed))
print('claimed but not found (settled, harmless):', sorted(claimed - found))
print('total found', len(found))
