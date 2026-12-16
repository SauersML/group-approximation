# Exact (mod P) check of Miller's twisted polynomial formula (arXiv:1502.05077, Lemma 3.2) straight from the diagram.
import sys,time,itertools
P=1000003
def mm(A,B): 
    Bt=list(zip(*B)); return [[sum(x*y for x,y in zip(r,c) if x)%P for c in Bt] for r in A]
def madd(A,B,s=1): return [[(x+s*y)%P for x,y in zip(r,q)] for r,q in zip(A,B)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for k in range(n):
        q=next((i for i in range(k,n) if M[i][k]),None)
        if q is None: return 0
        if q!=k: M[k],M[q]=M[q],M[k]; d=-d
        d=d*M[k][k]%P; iv=pow(M[k][k],-1,P); R=M[k]
        for i in range(k+1,n):
            c=M[i][k]*iv%P
            if c: M[i]=[(x-c*y)%P for x,y in zip(M[i],R)]
    return d%P
def orient(ps):
    n=len(ps); H=[abs(q) for q in ps]; nxt={}
    def link(x,y): nxt.setdefault(x,[]).append(y); nxt.setdefault(y,[]).append(x)
    for i in range(n):
        link((i,0,1),((i+1)%n,0,0)); link((i,H[i],1),((i+1)%n,H[(i+1)%n],0))
        for j in range(H[i]): link((i,j,0),(i,j+1,1)); link((i,j,1),(i,j+1,0))
    order=[(0,0,0)]; cur=order[0]; used=set()
    while True:
        for y in nxt[cur]:
            e=frozenset([cur,y])
            if e not in used: used.add(e); cur=y; break
        else: break
        if cur==order[0]: break
        order.append(cur)
    assert len(order)==sum(2*(h+1) for h in H),'not a knot'
    return H,{x:i for i,x in enumerate(order)},len(order)
def tmul(v,p):              # t*v in F2[t]/(1+...+t^(p-1)), v a bit mask
    v<<=1
    return v^((1<<p)-1) if v>>(p-1)&1 else v
def tinv(v,p):
    for _ in range(p-1): v=tmul(v,p)
    return v
def run(ps,p,t0,colors):
    n=len(ps); H,pos,tot=orient(ps)
    def chi(v): return (v&1)^(v>>2&1) if p>3 else (v&1)
    def mat(v):
        e=[]; w=v
        for i in range(p): e.append(-1 if chi(w) else 1); w=tmul(w,p)
        M=[[0]*p for _ in range(p)]
        for i in range(p-1): M[i][i+1]=e[i+1]%P
        M[p-1][0]=t0*e[0]%P
        return M
    def inv(M):
        R=[[0]*p for _ in range(p)]
        for i in range(p):
            for j in range(p):
                if M[i][j]: R[j][i]=pow(M[i][j],-1,P)
        return R
    I=eye(p); Z=[[0]*p for _ in range(p)]
    # generators: top arc between column i-1 and i is g_i (i=0..n-1); derivative vectors over the 4 top generators
    top=lambda i:(colors[i%n],[I if k==i%n else Z for k in range(n)])
    bottoms=[]
    for i in range(n):
        L,R=top(i),top(i+1)
        for j in range(H[i]):
            if ps[i]>0: u,v=(i,j,0),(i,j+1,1); down=(pos[v]-pos[u])%tot==1; o,un=L,R; left_top=down
            else: u,v=(i,j,1),(i,j+1,0); down=(pos[v]-pos[u])%tot==1; o,un=R,L; left_top=not down
            co,cu=o[0],un[0]; O=mat(co); 
            if left_top:   # bottom = o*u*o^-1
                cn=co^tmul(co,p)^tmul(cu,p); N=mat(cn); A=madd(I,N,-1); B=O
            else:          # bottom = o^-1*u*o
                cn=tinv(cu^co^tmul(co,p),p); Oi=inv(O); N=mat(cn); A=mm(Oi,madd(mat(cu),I,-1)); B=Oi
            new=(cn,[madd(mm(A,x),mm(B,y)) for x,y in zip(o[1],un[1])])
            if ps[i]>0: L,R=new,o
            else: L,R=o,new
        bottoms.append((L,R))
    rel=[]
    for i in range(n):
        a,b=bottoms[i][1],bottoms[(i+1)%n][0]
        if a[0]!=b[0]: return None
        rel.append([madd(x,y,-1) for x,y in zip(a[1],b[1])])
    base=colors.index(0); cols=[k for k in range(n) if k!=base]
    M=[]
    for r in rel[:-1]:
        for i in range(p): M.append([x for k in cols for x in r[k][i]])
    return det(M)
def colorings(ps,p):
    out=[]
    for c in itertools.product((0,1),repeat=4):
        if c[0]==0 and any(c) and run(ps,p,5,c) is not None: out.append(c)
    return out
def hk(p,k,t0):             # det C_k, C_k = 1+(y-1)x sum (yx)^i
    e=[-1 if i in(0,2) else 1 for i in range(p)]
    x=[[0]*p for _ in range(p)]; y=[[0]*p for _ in range(p)]
    for i in range(p-1): x[i][i+1]=1
    x[p-1][0]=t0
    v=1; s=[]
    for i in range(p): s.append(-1 if ((v&1)^(v>>2&1)) else 1); v=tmul(v,p)
    for i in range(p-1): y[i][i+1]=s[i+1]%P
    y[p-1][0]=t0*s[0]%P
    S=[[0]*p for _ in range(p)]; Q=eye(p); yx=mm(y,x)
    for _ in range(k): S=madd(S,Q); Q=mm(Q,yx)
    return det(madd(eye(p),mm(mm(madd(y,eye(p),-1),x),S)))
def fb(b,t,s=1): return (2*sum(pow(t,i,P) for i in range(2*b+1))+s*pow(t,b,P))%P
def gn(a,b,p,t): return ((4*a-6)*sum(pow(-t,i,P) for i in range(2*b+1))+pow(-t,b,P)-4*(p-4)*t*sum(pow(-t,i,P) for i in range(b))**2)%P
if __name__=='__main__':
    T=time.time()
    for n,m,p in ((3,5,5),(4,5,5),(6,5,5),(4,7,7),(5,7,7),(4,15,5),(6,11,11),(9,17,17)):
        ps=(2*n,m,-2*n-1,-m); cs=colorings(ps,p); b,a=divmod(2*n,p); k=(m-1)//2; res=[]
        for c in cs:
            r=[run(ps,p,pow(5,s,P),c)*pow(fb(b,pow(5,s,P))*gn(a,b,p,pow(5,s,P))*hk(p,k,pow(5,s,P))**2,-1,P)%P for s in (1,2,3,4)]
            res.append((c, r[0]!=0 and r[0]*r[2]%P==r[1]**2%P and r[1]*r[3]%P==r[2]**2%P))
        print(ps,'p=%d a=%d b=%d'%(p,a,b),res,'%.1fs'%(time.time()-T),flush=True)
        if time.time()-T>70: break
