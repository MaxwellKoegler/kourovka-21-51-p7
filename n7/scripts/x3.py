# CHECK class-3 subcase X3: c=2, s=4, S_i=u_S^i S_0 planes (u_S=J4: the only type with spanning pair
# intersections, see orbit4k.py), theta(V_0)=3-dim subspace of C (x) S_0^perp, theta(V_i)=g^i theta(V_0)
# with g.M = U_C M U_S^{-1}. Claim: every Jacobi+isotropy solution alpha has alpha(V,V) != S.
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import itertools, numpy as np, sys
from jac import solve, image_span, nullspace, rank, p
from x12 import basis_of, coords, flat
def jord(parts):
    n=sum(parts); M=np.zeros((n,n),dtype=np.int64); o=0
    for a in parts:
        for i in range(a):
            M[o+i,o+i]=1
            if i+1<a: M[o+i+1,o+i]=1
        o+=a
    return M
def inv(M):
    n=M.shape[0]; A=np.concatenate([M%p,np.eye(n,dtype=np.int64)],axis=1)
    for c in range(n):
        k=c+np.nonzero(A[c:,c])[0][0]; A[[c,k]]=A[[k,c]]; A[c]=(A[c]*pow(int(A[c,c]),p-2,p))%p
        for i in range(n):
            if i!=c and A[i,c]: A[i]=(A[i]-A[i,c]*A[c])%p
    return A[:,n:]
def rrefkey(vecs):
    B=basis_of([list(np.array(v)%p) for v in vecs]); 
    A=np.array(B,dtype=np.int64)%p; r=0; n=A.shape[1]
    for c in range(n):
        nz=[i for i in range(r,len(A)) if A[i,c]]
        if not nz: continue
        k=nz[0]; A[[r,k]]=A[[k,r]]; A[r]=(A[r]*pow(int(A[r,c]),p-2,p))%p
        for i in range(len(A)):
            if i!=r and A[i,c]: A[i]=(A[i]-A[i,c]*A[r])%p
        r+=1
    return tuple(map(tuple,A.tolist()))
US=jord((4,)); USi=inv(US)
planes=[]
for piv in itertools.combinations(range(4),2):
    free=[(i,j) for i in range(2) for j in range(4) if j>piv[i] and j not in piv]
    for vals in itertools.product(range(p),repeat=len(free)):
        rows=np.zeros((2,4),dtype=np.int64)
        for i in range(2): rows[i,piv[i]]=1
        for (i,j),v in zip(free,vals): rows[i,j]=v
        planes.append(rrefkey(rows))
def orbit(W):
    o=[W]
    for i in range(6): o.append(rrefkey([US.dot(np.array(v))%p for v in o[-1]]))
    return o
def inter_span(o):
    vs=[]
    for a,b in itertools.combinations(range(7),2):
        # intersection via nullspace of [A^T | -B^T]
        A=np.array(o[a]).T; B=np.array(o[b]).T
        for v in nullspace(np.concatenate([A,(-B)%p],axis=1)):
            vs.append(list(A.dot(v[:2])%p))
    return rank(vs)
good=[W for W in planes if len(set(orbit(W)))==7 and inter_span(orbit(W))==4]
# centralizer of US: polynomials in N
N=(US-np.eye(4,dtype=np.int64))%p
cent=[]
for a in itertools.product(range(p),repeat=4):
    if a[0]==0: continue
    M=sum(a[k]*np.linalg.matrix_power(N,k) for k in range(4))%p; cent.append(M)
seen=set(); reps=[]
for W in good:
    if W in seen: continue
    reps.append(W)
    for M in cent: seen.add(rrefkey([M.dot(np.array(v))%p for v in W]))
print("good planes",len(good),"centralizer orbit reps",len(reps),flush=True)
tot={}
for W in reps:
    o=orbit(W)
    perp0=nullspace(np.array(W))      # row vectors f with W f = 0  -> S_0^perp (2-dim)
    amb=[np.outer(e,f)%p for e in np.eye(2,dtype=np.int64) for f in perp0]   # 4 matrices
    for uc in [(2,),(1,1)]:
        UC=jord(uc)
        for h in itertools.product(range(p),repeat=4):
            nzs=[k for k in range(4) if h[k]]
            if not nzs or h[nzs[0]]!=1: continue
            # Theta_0 = {sum x_k amb_k : sum h_k x_k = 0}
            X=nullspace(np.array([h]))
            T0=[sum(int(x[k])*amb[k] for k in range(4))%p for x in X]
            gens=[]; cur=T0
            for i in range(7):
                gens.append([m.tolist() for m in cur]); cur=[(UC.dot(m).dot(USi))%p for m in cur]
            allv=[flat(M) for g in gens for M in g]; Bs=basis_of(allv)
            V=[[B_[k*4:(k+1)*4] for k in range(2)] for B_ in Bs]
            subs=[[coords(Bs,flat(M)) for M in g] for g in gens]
            sol,pairs=solve(V,subs,4,2)
            r=(len(Bs),len(sol),image_span(sol,pairs,4) if sol else 0)
            tot[(uc,r)]=tot.get((uc,r),0)+1
for k,v in sorted(tot.items()): print("uC",k[0],"(dimV,dimSol,span)",k[1],"count",v)
