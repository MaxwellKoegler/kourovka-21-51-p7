# Exploration for a class-2 counterexample (not a proof). Exact F_7 arithmetic; random choices seeded.
import sys, itertools, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from interp_lib import equivariant_betas, nullspace, jordan
p=7
def rref(rows,n):
    R=[];piv=[]
    for r in rows:
        r=[x%p for x in r]
        for c,pr in zip(piv,R):
            if r[c]: f=r[c]; r=[(a-f*b)%p for a,b in zip(r,pr)]
        nz=[i for i,x in enumerate(r) if x]
        if not nz: continue
        c=nz[0]; iv=pow(r[c],p-2,p); r=[x*iv%p for x in r]
        R2=[]
        for pr in R:
            if pr[c]: f=pr[c]; pr=[(a-f*b)%p for a,b in zip(pr,r)]
            R2.append(pr)
        R=R2+[r]; piv=piv+[c]
        o=sorted(range(len(piv)),key=lambda i:piv[i]); R=[R[i] for i in o]; piv=[piv[i] for i in o]
    return tuple(map(tuple,R))
class Setup:
    def __init__(s,vparts,wparts):
        s.labs,s.idx,s.pairs,s.pidx,s.basis,s.m=equivariant_betas(vparts,wparts)
        s.d=len(s.labs); _,_,D=jordan(vparts); s.D=D
        s.h=[[(D[i][j]+(i==j))%p for j in range(s.d)] for i in range(s.d)]
    def beta_val(s,B,u,v):  # B: coefficient vector over pairs*m
        out=[0]*s.m
        for a in range(s.d):
            if not u[a]: continue
            for b in range(s.d):
                if a==b or not v[b]: continue
                c=u[a]*v[b]
                if a<b: n=s.pidx[(a,b)]; sg=1
                else: n=s.pidx[(b,a)]; sg=-1
                for k in range(s.m): out[k]=(out[k]+sg*c*B[n*s.m+k])%p
        return out
    def iso_rows(s,U):  # linear conditions on coefficients x (beta = sum x_i basis_i) for U isotropic
        rows=[]
        for u,v in itertools.combinations(U,2):
            vals=[s.beta_val(b,u,v) for b in s.basis]
            for k in range(s.m): rows.append([vals[i][k] for i in range(len(s.basis))])
        return rows
    def is_iso(s,B,U): return all(not any(s.beta_val(B,u,v)) for u,v in itertools.combinations(U,2))
    def apply(s,M,v): return [sum(M[i][j]*v[j] for j in range(s.d))%p for i in range(s.d)]
    def submodules(s,dim):
        # all h-invariant subspaces of dimension dim, by adding fixed lines of quotients
        level={()}
        for k in range(dim):
            new=set()
            for U in level:
                # fixed vectors of V/U: v with Dv in U  -> solve
                Ub=list(U); n=s.d
                # space X = {v : D v in span U} ; compute via nullspace of [D | -U^T]
                Dm=[[s.D[i][j] for j in range(n)] for i in range(n)]
                cols=n+len(Ub)
                rows=[[Dm[i][j] for j in range(n)]+[(-Ub[t][i])%p for t in range(len(Ub))] for i in range(n)]
                X=[v[:n] for v in nullspace(rows,cols)]
                X=[x for x in X if any(x)]
                # lines in X modulo U
                base=rref(Ub,n); 
                Xr=[]
                for x in X:
                    if len(rref(list(base)+Xr+[x],n))>len(base)+len(Xr): Xr.append(x)
                for coef in itertools.product(range(p),repeat=len(Xr)):
                    if not any(coef): continue
                    if coef[[i for i,c in enumerate(coef) if c][0]]!=1: continue
                    v=[sum(c*x[i] for c,x in zip(coef,Xr))%p for i in range(n)]
                    new.add(rref(Ub+[v],n))
            level=new
        return level
if __name__=="__main__":
    vparts=eval(sys.argv[1]); wparts=eval(sys.argv[2]); r=int(sys.argv[3]); trials=int(sys.argv[4])
    random.seed(1); S=Setup(vparts,wparts); n=S.d
    subs=S.submodules(r); print("type",vparts,wparts,"e",len(S.basis),"#invariant r-subspaces",len(subs),flush=True)
    found=0
    for t in range(trials):
        # V0: random r-dim subspace (optionally k-invariant: add (h^7-1) images)
        V0=[[random.randrange(p) for _ in range(n)] for _ in range(r)]
        if len(rref(V0,n))<r: continue
        L=nullspace(S.iso_rows(V0),len(S.basis))
        if not L: continue
        for _ in range(5):
            x=[sum(random.randrange(p)*l[i] for l in L)%p for i in range(len(S.basis))]
            B=[sum(x[i]*S.basis[i][j] for i in range(len(S.basis)))%p for j in range(len(S.basis[0]))]
            if not any(B): continue
            inv=any(S.is_iso(B,list(U)) for U in subs)
            print("trial",t,"dimL",len(L),"invariant isotropic r-space exists:",inv,flush=True)
            if not inv: found+=1
    print("betas without invariant isotropic r-space:",found)
