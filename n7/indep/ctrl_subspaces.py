"""Control: invariant_subspaces vs brute force over all subspaces, small d."""
import sys, itertools
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from rlib import P, jordan, invariant_subspaces, rref, key, partitions
def proj_points(d):
    for lead in range(d):
        for tail in itertools.product(range(P), repeat=d-lead-1):
            yield np.array([0]*lead+[1]+list(tail), dtype=np.int64)
for d in (3, 4):
    pts = list(proj_points(d))
    for parts in partitions(d):
        _, _, D = jordan(parts)
        for r in (1, 2):
            allsub = {}
            if r == 1:
                for x in pts: R,_ = rref(x[None,:]); allsub[key(R)] = R
            else:
                for i in range(len(pts)):
                    for j in range(i+1, len(pts)):
                        R,_ = rref(np.vstack([pts[i],pts[j]]))
                        allsub[key(R)] = R
            inv = [R for R in allsub.values() if len(rref(np.vstack([R, (R@D.T)%P]))[0]) == r]
            mine = invariant_subspaces(D, r)
            print(d, parts, r, 'brute', len(inv), 'mine', len(mine), 'match', set(key(R) for R in inv) == set(key(R) for R in mine), flush=True)
