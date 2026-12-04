# minimal exact linear algebra over F_p
P=7
def rref(rows,ncols):
    rows=[[x%P for x in r] for r in rows]; piv=[]; R=0
    for c in range(ncols):
        pr=None
        for i in range(R,len(rows)):
            if rows[i][c]: pr=i;break
        if pr is None: continue
        rows[R],rows[pr]=rows[pr],rows[R]
        inv=pow(rows[R][c],P-2,P); rows[R]=[x*inv%P for x in rows[R]]
        for i in range(len(rows)):
            if i!=R and rows[i][c]:
                f=rows[i][c]; rows[i]=[(a-f*b)%P for a,b in zip(rows[i],rows[R])]
        piv.append(c); R+=1
        if R==len(rows): break
    return rows[:R],piv
def nullspace(rows,ncols):
    R,piv=rref(rows,ncols) if rows else ([],[])
    free=[c for c in range(ncols) if c not in piv]; basis=[]
    for f in free:
        v=[0]*ncols; v[f]=1
        for i,c in enumerate(piv): v[c]=(-R[i][f])%P
        basis.append(v)
    return basis
def rank(rows,ncols): return len(rref(rows,ncols)[0]) if rows else 0
def jordan(parts):
    d=sum(parts); D=[[0]*d for _ in range(d)]; o=0
    for a in parts:
        for s in range(a-1): D[o+s+1][o+s]=1   # D x_s = x_{s+1}  (column convention: D[row][col])
        o+=a
    return D
def matvec(M,v): return [sum(M[i][j]*v[j] for j in range(len(v)))%P for i in range(len(M))]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def madd(A,B): return [[(a+b)%P for a,b in zip(r,s)] for r,s in zip(A,B)]
