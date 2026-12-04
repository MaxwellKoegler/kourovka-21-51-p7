import os
# End-to-end test of Prop A's linear-algebra claim for H=<h> cyclic:
# given V (Jordan type lam), W (type mu, dim m), r = 6-m, sample h-equivariant alternating beta:V x V->W
# for which a random (generally non-invariant) r-subspace U is isotropic; then enumerate ALL h-invariant
# r-subspaces and check that at least one is isotropic.
import sys,random,itertools
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ff import *
def hmat(parts): return madd(eye(sum(parts)),jordan(parts))
def equiv_space(lam,mu):
    d=sum(lam); m=sum(mu); hV=hmat(lam); hW=hmat(mu)
    pairs=[(a,b) for a in range(d) for b in range(a+1,d)]; idx={p:i for i,p in enumerate(pairs)}
    nv=m*len(pairs)  # unknown beta(e_a,e_b)[w] at idx*m+w
    def bvec(x,y):  # linear form (as list over unknowns) for each W-coordinate of beta(x,y)
        out=[[0]*nv for _ in range(m)]
        for a in range(d):
            if not x[a]: continue
            for b in range(d):
                if not y[b] or a==b: continue
                s= 1 if a<b else -1; k=idx[(min(a,b),max(a,b))]
                for w in range(m): out[w][k*m+w]=(out[w][k*m+w]+s*x[a]*y[b])%P
        return out
    eqs=[]
    cols=[[hV[i][j] for i in range(d)] for j in range(d)]  # h e_j
    for (a,b) in pairs:
        L=bvec(cols[a],cols[b]); k=idx[(a,b)]
        for w in range(m):
            row=L[w][:]
            for w2 in range(m):  # subtract (hW beta(e_a,e_b))_w = sum_w2 hW[w][w2]*beta_w2
                row[k*m+w2]=(row[k*m+w2]-hW[w][w2])%P
            eqs.append(row)
    return eqs,bvec,nv,d,m
def inv_subspaces(D,d,r):
    cur={()}
    for k in range(r):
        nxt=set()
        for U in cur:
            Ub=[list(u) for u in U]
            # preimage D^{-1}(U): v with Dv in U  <=> Dv in span(U)
            # solve: [D v ; -U c] = 0 -> nullspace in (v,c)
            n=d+len(Ub); rows=[]
            for i in range(d):
                rows.append([D[i][j] for j in range(d)]+[(-Ub[t][i])%P for t in range(len(Ub))])
            ns=nullspace(rows,n); pre=[v[:d] for v in ns]
            # quotient pre/U: pick complement basis
            base=rref(Ub,d)[0] if Ub else []
            comp=[]; cur_rows=list(base)
            for v in pre:
                if rank(cur_rows+[v],d)>len(cur_rows): comp.append(v); cur_rows.append(v)
            q=len(comp)
            for coef in itertools.product(range(P),repeat=q):
                if not any(coef): continue
                first=next(c for c in coef if c)
                if first!=1: continue
                v=[sum(c*x[i] for c,x in zip(coef,comp))%P for i in range(d)]
                nxt.add(tuple(map(tuple,rref(Ub+[v],d)[0])))
        cur=nxt
    return cur
def run(lam,mu,trials,seed):
    random.seed(seed)
    eqs,bvec,nv,d,m=equiv_space(lam,mu); r=6-m
    D=jordan(lam)
    invs=inv_subspaces(D,d,r)
    nzero=0; bad=0; tested=0; surj=0; isos=[]
    for t in range(trials):
        U=[[random.randrange(P) for _ in range(d)] for _ in range(r)]
        if rank(U,d)<r: continue
        rows=list(eqs)
        for a,b in itertools.combinations(range(r),2): rows+=bvec(U[a],U[b])
        ns=nullspace(rows,nv)
        if not ns: nzero+=1; continue
        coeffs=[random.randrange(P) for _ in ns]
        beta=[sum(c*v[i] for c,v in zip(coeffs,ns))%P for i in range(nv)]
        if not any(beta): nzero+=1; continue
        tested+=1
        def B(x,y):
            L=bvec(x,y); return [sum(l[i]*beta[i] for i in range(nv) if l[i])%P for l in L]
        # surjective?
        img=[B([int(i==a) for i in range(d)],[int(i==b) for i in range(d)]) for a in range(d) for b in range(a+1,d)]
        if rank(img,m)==m: surj+=1
        niso=sum(1 for Ui in invs if all(not any(B(list(Ui[a]),list(Ui[b]))) for a,b in itertools.combinations(range(r),2)))
        isos.append(niso); ok=niso>0
        if not ok: bad+=1; print('  COUNTEREXAMPLE?',lam,mu,'U=',U,'beta=',beta)
    print(f'lam={lam} mu={mu} r={r} #inv r-subspaces={len(invs)} eqspace_dim={len(nullspace(eqs,nv))} tested={tested} (surjective {surj}) beta=0 forced={nzero} failures={bad} min/max #isotropic-invariant={min(isos) if isos else None}/{max(isos) if isos else None}',flush=True)
if __name__=='__main__':
    import ast
    lam=ast.literal_eval(sys.argv[1]); mu=ast.literal_eval(sys.argv[2]); n=int(sys.argv[3])
    run(lam,mu,n,hash((tuple(lam),tuple(mu)))%1000)
