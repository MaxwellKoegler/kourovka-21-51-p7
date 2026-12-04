# Class-3 Jacobi linear-algebra engine over F_7 (exact, integer numpy mod 7).
# V: list of c x s integer matrices (theta of basis vectors, linearly independent).
# subs: list of lists of coefficient vectors (in V-basis) spanning the isotropic V_i.
# Unknown alpha(v_a,v_b) in F^s for a<b. Constraints: Jacobi (C-valued), isotropy of each V_i,
# optional extra linear constraints via callback. Returns basis of solution space (list of dicts).
import numpy as np, itertools
p=7
def nullspace(A):
    A=np.array(A,dtype=np.int64)%p; m,n=A.shape; piv=[]; r=0
    for c in range(n):
        if r==m: break
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; A[[r,k]]=A[[k,r]]; A[r]=(A[r]*pow(int(A[r,c]),p-2,p))%p
        for i in range(m):
            if i!=r and A[i,c]: A[i]=(A[i]-A[i,c]*A[r])%p
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; out=[]
    for f in free:
        v=np.zeros(n,dtype=np.int64); v[f]=1
        for i,c in enumerate(piv): v[c]=(-A[i,f])%p
        out.append(v)
    return out
def rank(rows):
    if len(rows)==0: return 0
    A=np.array(rows,dtype=np.int64)%p; return A.shape[1]-len(nullspace(A))
def solve(V,subs,s,c,extra=None):
    n=len(V); pairs=list(itertools.combinations(range(n),2)); pid={pr:i for i,pr in enumerate(pairs)}
    N=len(pairs)*s
    def var(a,b,k):   # returns (index,sign) for alpha(v_a,v_b)_k
        if a<b: return pid[(a,b)]*s+k,1
        return pid[(b,a)]*s+k,-1
    rows=[]
    for a,b,cc in itertools.combinations(range(n),3):
        for out in range(c):
            row=np.zeros(N,dtype=np.int64)
            for x,y,z in ((a,b,cc),(b,cc,a),(cc,a,b)):
                for k in range(s):
                    coef=V[x][out][k]
                    if coef:
                        i,sg=var(y,z,k); row[i]+=sg*coef
            rows.append(row%p)
    for sub in subs:
        for u,w in itertools.combinations(sub,2):
            for k in range(s):
                row=np.zeros(N,dtype=np.int64)
                for a in range(n):
                    for b in range(n):
                        if a!=b and u[a] and w[b]:
                            i,sg=var(a,b,k); row[i]+=sg*u[a]*w[b]
                rows.append(row%p)
    if extra: rows+=extra(var,N)
    sol=nullspace(rows) if rows else [np.eye(N,dtype=np.int64)[i] for i in range(N)]
    return sol,pairs
def image_span(sol,pairs,s):
    vecs=[v[i*s:(i+1)*s] for v in sol for i in range(len(pairs))]
    return rank([x for x in vecs if any(x)])
