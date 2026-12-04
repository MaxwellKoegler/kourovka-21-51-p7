import os
import itertools,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ff import *
# (1) Lemma 1.5 exhaustive: all unipotent upper-triangular v on F7^3 (every unipotent is conjugate to one), all l0.
bad=0;cases=0;kinds={'pencil':0,'conic':0}
for a,b,c in itertools.product(range(7),repeat=3):
    v=[[1,a,b],[0,1,c],[0,0,1]]
    for l0 in itertools.product(range(7),repeat=3):
        if l0==(0,0,0): continue
        pts=[list(l0)]
        for i in range(6): pts.append(matvec(v,pts[-1]))
        lines=set(tuple(rref([p],3)[0][0]) for p in pts)
        if len(lines)<7: continue
        cases+=1
        if rank(pts,3)==2: kinds['pencil']+=1; continue
        ok=all(rank(list(t),3)==3 for t in itertools.combinations(pts,3))
        if ok: kinds['conic']+=1
        else: bad+=1
print('Lemma1.5: configs with 7 distinct points',cases,kinds,'violations',bad)
# (2) Prop B combinatorics, exhaustive: for each 4-set I and each nonempty N subset of I^c, find j in N and 4 distinct
# shifts r_0..r_3 with: for i<k, f_{r_k}(t_{r_i}) forced trivial, i.e. r_i - r_k not in (j - N)  (includes 0 since j in N).
fails=0
for I in itertools.combinations(range(7),4):
    Ic=[x for x in range(7) if x not in I]
    for n in range(1,4):
        for N in itertools.combinations(Ic,n):
            found=False
            for j in N:
                bad_d={(j-x)%7 for x in N}
                for rs in itertools.permutations(range(7),4):
                    if all((rs[i]-rs[k])%7 not in bad_d for k in range(4) for i in range(k)):
                        found=True;break
                if found:break
            if not found: fails+=1; print('PropB fail',I,N)
print('PropB chain-of-4 failures:',fails)
# max chain length per (j,N) -- to see slack
