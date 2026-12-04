# CHECK: orbit lemma in dim delta over F_7. For every unipotent Jordan type u on F_7^delta and every subspace W0
# (dim 1..delta-1) whose u-orbit has 7 distinct members, compute span of all r-fold intersections (r given).
# Exact arithmetic mod 7, written from scratch.
import itertools, sys
p=7
def rref(rows,n):
    rows=[list(r) for r in rows]; piv=[]; R=[]
    for r in rows:
        r=[x%p for x in r]
        for (c,pr) in zip(piv,R):
            if r[c]: f=r[c]; r=[(a-f*b)%p for a,b in zip(r,pr)]
        nz=[i for i,x in enumerate(r) if x]
        if nz:
            c=nz[0]; inv=pow(r[c],p-2,p); r=[(x*inv)%p for x in r]
            newR=[]
            for pr in R:
                if pr[c]: f=pr[c]; pr=[(a-f*b)%p for a,b in zip(pr,r)]
                newR.append(pr)
            R=newR+[r]; piv=piv+[c]
            order=sorted(range(len(piv)),key=lambda i:piv[i]); piv=[piv[i] for i in order]; R=[R[i] for i in order]
    return tuple(tuple(r) for r in R)
def perp(rows,n):  # annihilator under standard dot
    R=rref(rows,n); piv=[next(i for i,x in enumerate(r) if x) for r in R]
    free=[j for j in range(n) if j not in piv]; out=[]
    for f in free:
        v=[0]*n; v[f]=1
        for r,c in zip(R,piv): v[c]=(-r[f])%p
        out.append(v)
    return out
def intersect(A,B,n): return rref(perp(list(perp(A,n))+list(perp(B,n)),n),n) if A and B else ()
def jordan(parts):
    n=sum(parts); M=[[0]*n for _ in range(n)]; o=0
    for a in parts:
        for i in range(a):
            M[o+i][o+i]=1
            if i+1<a: M[o+i+1][o+i]=1   # u e_i = e_i + e_{i+1}
        o+=a
    return M
def apply(M,v,n): return [sum(M[i][j]*v[j] for j in range(n))%p for i in range(n)]
def partitions(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in partitions(n-a,a): yield (a,)+r
def subspaces(n,k):
    seen=set()
    for vecs in itertools.product(range(p),repeat=n*k) if p**(n*k)<=7**8 else []:
        pass
    # enumerate via RREF shapes
    for piv in itertools.combinations(range(n),k):
        free=[(i,j) for i in range(k) for j in range(n) if j>piv[i] and j not in piv]
        for vals in itertools.product(range(p),repeat=len(free)):
            rows=[[0]*n for _ in range(k)]
            for i in range(k): rows[i][piv[i]]=1
            for (i,j),v in zip(free,vals): rows[i][j]=v
            yield rref(rows,n)
delta=int(sys.argv[1]); r=int(sys.argv[2]); KONLY=int(sys.argv[3])
bad=0; tested=0
for parts in partitions(delta):
    M=jordan(parts)
    for k in [KONLY]:
        for W in subspaces(delta,k):
            orb=[W]
            for i in range(6): orb.append(rref([apply(M,v,delta) for v in orb[-1]],delta))
            if len(set(orb))!=7: continue
            tested+=1
            span=[]
            for I in itertools.combinations(range(7),r):
                X=orb[I[0]]
                for i in I[1:]:
                    X=intersect(X,orb[i],delta)
                    if not X: break
                span+=list(X)
            dim=len(rref(span,delta)) if span else 0
            if dim==delta: bad+=1; print("SPANNING",parts,k,W)
print("delta",delta,"r",r,"orbits tested",tested,"spanning configs",bad)
