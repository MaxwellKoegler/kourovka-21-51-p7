# For the class-2 gap at n=7 (V=Q/Z, W=Q', r=7-z, m<=z, d<=(m+1)(6-z)), list Jordan types with all parts<=7
# for which the interpolation condition (ii) fails (worst degree >6). Uses interp_lib (CHECKED in n=6 work).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interp_lib import partitions, check_case
for z in range(2,6):
    for m in range(2,z+1):
        dmax=(m+1)*(6-z)
        bad=[]
        for wparts in partitions(m):
            for d in range(1,dmax+1):
                for v in partitions(d):
                    if max(v)<=7 and check_case(v,wparts)[0]>6: bad.append((v,wparts))
        print("z",z,"m",m,"dmax",dmax,"fail(parts<=7):",bad,flush=True)
