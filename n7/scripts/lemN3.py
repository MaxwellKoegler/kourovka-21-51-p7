import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cex import Setup, rref, p
vparts=eval(sys.argv[1]); wparts=eval(sys.argv[2]); r=int(sys.argv[3])
S=Setup(vparts,wparts); e=len(S.basis)
subs=S.submodules(r)
groups={}
for U in subs:
    key=tuple(map(tuple,rref(S.iso_rows(list(U)),e))) if r>1 else ()
    groups.setdefault(key,[]).append(U)
forced=len(groups.get((),[]))
bad=[len(g) for k,g in groups.items() if k!=() and len(g)%p]
random.seed(12345); direct=[]
for t in range(5):
    B=[random.randrange(p) for _ in range(len(S.pairs)*S.m)]
    # random equivariant beta = random combination of basis
    c=[random.randrange(p) for _ in range(e)]
    B=[sum(ci*b[k] for ci,b in zip(c,S.basis))%p for k in range(len(S.basis[0]))]
    direct.append(sum(1 for U in subs if S.is_iso(B,list(U)))%p)
ok = forced%p==1 and not bad and all(d==1 for d in direct) and len(subs)%p==1
print(vparts,wparts,"r",r,"e",e,"#inv",len(subs),"forced",forced,"classes",len(groups)-(1 if forced else 0),
      "bad class sizes",bad,"direct N mod7",direct,"OK" if ok else "FAIL",flush=True)
