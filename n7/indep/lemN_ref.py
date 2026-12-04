"""Independent check of Lemma N, written from the statement only.
For a joint type (vparts, wparts) and r: enumerate D-invariant r-subspaces U, compute K_U (isotropy conditions on
the equivariant-form coefficient vector), group by row space, and verify:
  sum over U of [beta in K_U] == 1 mod 7 for ALL beta,
via the sufficient criterion: #(U with K_U = everything) == 1 mod 7 and every other group has size == 0 mod 7.
Then direct counts N(beta) for: beta=0, random betas, a random beta inside each group's K, and random betas in
random intersections of 2-3 groups' K (these exercise the degenerate betas).
usage: lemN_ref.py VPARTS WPARTS r [seed]
"""
import sys, random
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from rlib import P, jordan, equivariant_forms, check_equivariant, invariant_subspaces, iso_rows, rref, nullspace, \
    is_isotropic, key

vparts = tuple(eval(sys.argv[1])); wparts = tuple(eval(sys.argv[2])); r = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
rnd = random.Random(seed)
_, _, D = jordan(vparts)
forms = equivariant_forms(vparts, wparts)
assert all(check_equivariant(B, vparts, wparts) for B in forms)
e = len(forms)
F = np.array(forms)
subs = invariant_subspaces(D, r)
for U in subs:
    assert U.shape[0] == r
    # invariance check: D u in span U
    DU = (U @ D.T) % P
    R1, _ = rref(np.vstack([U, DU]))
    assert len(R1) == r
groups = {}
for i, U in enumerate(subs):
    R, _ = rref(iso_rows(U, forms))
    groups.setdefault(key(R), (R, []))[1].append(i)
zero_key = None
for k, (R, l) in groups.items():
    if len(R) == 0:
        zero_key = k
forced = len(groups[zero_key][1]) if zero_key else 0
other = sorted(len(l) for k, (R, l) in groups.items() if k != zero_key)
crit = forced % P == 1 and all(s % P == 0 for s in other)


def N(beta):
    return sum(1 for U in subs if is_isotropic(U, beta))


def beta_of(c):
    return np.einsum('k,kwij->wij', np.array(c, dtype=np.int64), F) % P


tests = [np.zeros(e, dtype=np.int64)]
for _ in range(4):
    tests.append(np.array([rnd.randrange(P) for _ in range(e)], dtype=np.int64))
gl = [R for k, (R, l) in groups.items() if k != zero_key]
rnd.shuffle(gl)
for R in gl[:6]:
    K = nullspace(R, e)
    if len(K):
        tests.append(np.array([rnd.randrange(P) for _ in range(len(K))]) @ K % P)
for _ in range(4):
    if len(gl) >= 2:
        pick = rnd.sample(gl, min(len(gl), rnd.choice([2, 3])))
        K = nullspace(np.vstack(pick), e)
        if len(K):
            tests.append(np.array([rnd.randrange(P) for _ in range(len(K))]) @ K % P)
direct = [N(beta_of(c)) % P for c in tests]
ok = crit and all(x == 1 for x in direct)
print(vparts, wparts, 'r', r, 'e', e, '#inv', len(subs), 'forced', forced, 'other group sizes',
      dict((s, other.count(s)) for s in sorted(set(other))), 'direct N mod 7', direct,
      'OK' if ok else ('CRITERION-FAILS' if not crit else 'DIRECT-FAILS'), flush=True)
