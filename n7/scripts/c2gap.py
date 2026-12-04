# Class-2 gap at n=7: V=Q/Z (dim d), W=Q' (dim m), r=7-z, z>=m, d<=(m+1)(6-z) (else greedy).
# An element h of P settles the case if (I) all parts<=7 and interpolation (ii) holds [needs also all of M good:
# automatic], or (K) ker (h-1)^r is isotropic for every h-equivariant beta (then the P-invariant flag member F_r,
# contained in ker D^r, is isotropic). List types (h_V,h_W) that are neither.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interp_lib import partitions, check_case, equivariant_betas
def kerDr_isotropic(vparts, wparts, r):
    labs, idx, pairs, pidx, basis, m = equivariant_betas(vparts, wparts)
    ker=[idx[(c,s)] for c,a in enumerate(vparts) for s in range(a) if s>=a-r]
    if len(ker)<r: return False
    return all(not any(x[pidx[(a,b)]*m+k] for k in range(m)) for x in basis for a in ker for b in ker if a<b)
z,m=int(sys.argv[1]),int(sys.argv[2]); r=7-z; dmax=(m+1)*(6-z)
rem=[]
for w in partitions(m):
    for d in range(8 if len(sys.argv)<4 else 1,dmax+1):
        for v in partitions(d):
            if max(v)<=7 and check_case(v,w)[0]<=6: continue
            if kerDr_isotropic(v,w,r): continue
            rem.append((v,w))
print("z",z,"m",m,"r",r,"dmax",dmax,"remaining",len(rem),rem,flush=True)
