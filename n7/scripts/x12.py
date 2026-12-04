# CHECK class-3 subcases X2 (c=2,s=4, V=C(x)S*, V_i=C(x)l_i, l_i twisted cubic) and
# X1 (c=3,s=3, l_i conic, V_i=Gamma_i(x)l_i, Gamma_i=u_C^i Gamma_0 planes, all u_C, all Gamma_0 with 7-orbit).
# Claim: for every solution alpha of Jacobi+isotropy, span of alpha(V,V) is a proper subspace of S.
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import itertools, numpy as np, sys
from jac import solve, image_span, nullspace, rank, p
from math import comb
def tens(g,a,c,s):  # theta(g (x) a) as c x s matrix
    return [[g[k]*a[j]%p for j in range(s)] for k in range(c)]
def flat(M): return [x for r in M for x in r]
def coords(basis_flat, vec):   # solve sum x_b basis_b = vec
    A=np.array(basis_flat,dtype=np.int64).T%p
    aug=np.concatenate([A,np.array(vec,dtype=np.int64).reshape(-1,1)%p],axis=1)
    ns=nullspace(aug)  # vectors with last coord -> need last = -1 normalization
    for v in ns:
        if v[-1]%p: 
            inv=pow(int(v[-1]),p-2,p); w=(-v*inv)%p; return list(w[:-1])
    raise ValueError
def basis_of(vecs):
    out=[]
    for v in vecs:
        if rank(out+[v])>len(out): out.append(v)
    return out
def run(c,s,gens_list):  # gens_list[i] = list of theta-matrices spanning theta(V_i)
    allv=[flat(M) for g in gens_list for M in g]
    B=basis_of(allv)
    V=[[B_[k*s:(k+1)*s] for k in range(c)] for B_ in B]
    subs=[[coords(B,flat(M)) for M in g] for g in gens_list]
    sol,pairs=solve(V,subs,s,c)
    return len(B),len(sol),(image_span(sol,pairs,s) if sol else 0)
mode=sys.argv[1] if __name__=="__main__" else ""
if mode=='X2':
    pts=[[1,i,comb(i,2)%p,comb(i,3)%p] for i in range(7)]
    E=[[1,0],[0,1]]
    print('X2 full:',run(2,4,[[tens(e,l,2,4) for e in E] for l in pts]))
    print('X2 control, only 3 points:',run(2,4,[[tens(e,l,2,4) for e in E] for l in pts[:3]]+[[tens(e,[0,0,0,1],2,4) for e in E]]))
if mode=='X1':
    pts=[[1,i,comb(i,2)%p] for i in range(7)]
    def jord(parts):
        n=sum(parts); M=[[0]*n for _ in range(n)]; o=0
        for a in parts:
            for i in range(a):
                M[o+i][o+i]=1
                if i+1<a: M[o+i+1][o+i]=1
            o+=a
        return M
    def mul(M,v): return [sum(M[i][j]*v[j] for j in range(len(v)))%p for i in range(len(M))]
    res={}
    for parts in [(3,),(2,1),(1,1,1)]:
        U=jord(parts)
        for pi in itertools.product(range(p),repeat=3):
            if not any(pi): continue
            if pi[[k for k in range(3) if pi[k]][0]]!=1: continue
            G0=[v for v in itertools.product(range(p),repeat=3) if sum(a*b for a,b in zip(v,pi))%p==0]
            G0=basis_of([list(v) for v in G0 if any(v)])
            orb=[G0]
            for i in range(6): orb.append([mul(U,v) for v in orb[-1]])
            keys=set(tuple(sorted(tuple(x) for x in basis_of(sorted(set(tuple(mul(np.eye(3,dtype=int).tolist(),w)) for w in o))))) for o in orb)
            r=run(3,3,[[tens(g,pts[i],3,3) for g in orb[i]] for i in range(7)])
            res.setdefault((parts,r),0); res[(parts,r)]+=1
    for k,v in sorted(res.items()): print('X1 type',k[0],'(dimV,dimSol,imageSpan)=',k[1],'count',v)
