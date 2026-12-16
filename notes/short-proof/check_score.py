# Test for "A group that finite matrices cannot imitate", by an AI agent that refereed it. Evidence, not a proof.
# Run: python3 check_score.py [seed] [matrix size, default 2] [number of random lists, default 12]
# The score with its rules (b), (c), (d), and Steps 1, 2 and 4 of Proposition 7, on small random lists.
import random,math,cmath,itertools,sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
d=int(sys.argv[2]) if len(sys.argv)>2 else 2
R=range(d)
def mm(a,b): return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
def st(a): return [[a[j][i].conjugate() for j in range(len(a))] for i in range(len(a[0]))]
def add(a,b,s=1): return [[x+s*y for x,y in zip(p,q)] for p,q in zip(a,b)]
def sc(s,a): return [[s*x for x in p] for p in a]
def eye(n): return [[1.0*(i==j)+0j for j in range(n)] for i in range(n)]
def ip(a,b): return sum(x.conjugate()*y for p,q in zip(a,b) for x,y in zip(p,q))/d
def n2(a): return ip(a,a).real
def L2(X): return sum(n2(x) for x in X)
def herm(): 
    a=[[complex(random.gauss(0,1),random.gauss(0,1)) for _ in R] for _ in R]; return sc(.5,add(a,st(a)))
def jacobi(A):   # hermitian eigen: returns eigenvalues, columns
    n=len(A);A=[r[:] for r in A];V=eye(n)
    for sweep in range(60):
        off=sum(abs(A[i][j])**2 for i in range(n) for j in range(i))
        if off<1e-26: break
        for p in range(n):
            for q in range(p+1,n):
                b=A[p][q]
                if abs(b)<1e-16: continue
                ph=b/abs(b); th=(A[q][q].real-A[p][p].real)/(2*abs(b))
                t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1)); c=1/math.sqrt(t*t+1); s=t*c
                for M in (A,V):
                    for r in M:
                        u,v=r[p],r[q]*ph.conjugate(); r[p]=c*u-s*v; r[q]=s*u+c*v
                rp,rq=A[p],[ph*y for y in A[q]]
                A[p]=[c*u-s*v for u,v in zip(rp,rq)]; A[q]=[s*u+c*v for u,v in zip(rp,rq)]
    return [A[i][i].real for i in range(n)],V
def fun(A,f):
    w,V=jacobi(A); return mm([[V[i][k]*f(w[k]) for k in range(len(w))] for i in range(len(w))],st(V))
B=[[[ (math.sqrt(d) if (i,j)==(a,b) else 0)+0j for j in R] for i in R] for a in R for b in R]
def vec(u): return [ip(e,u) for e in B]
def mat(v):
    m=[[0j]*d for _ in R]
    for t,(a,b) in zip(v,((a,b) for a in R for b in R)): m[a][b]+=t*math.sqrt(d)
    return m
def pieces(X):
    vs=[vec(x) for x in X]; n=d*d
    C=[[sum(v[i]*v[j].conjugate() for v in vs) for j in range(n)] for i in range(n)]
    w,V=jacobi(C)
    return [sc(math.sqrt(w[k]),mat([V[i][k] for i in range(n)])) for k in range(n) if w[k]>1e-11]
def spieces(X): # selfadjoint pieces for list of selfadjoint members: real gram
    # work in real basis of selfadjoint matrices
    H=[]
    for a in R:
        for b in R:
            m=[[0j]*d for _ in R]
            if a==b: m[a][a]=math.sqrt(d)+0j
            elif a<b: m[a][b]=m[b][a]=math.sqrt(d/2)+0j
            else: m[a][b]=1j*math.sqrt(d/2); m[b][a]=-1j*math.sqrt(d/2)
            H.append(m)
    vs=[[ip(e,x).real for e in H] for x in X]; n=d*d
    C=[[sum(v[i]*v[j] for v in vs)+0j for j in range(n)] for i in range(n)]
    w,V=jacobi(C); out=[]
    for k in range(n):
        if w[k]>1e-11:
            m=[[0j]*d for _ in R]
            for i in range(n): m=add(m,H[i],V[i][k].real)
            out.append(sc(math.sqrt(w[k]),m))
    return out
def full(k,decay=1.):
    X=[sc(decay**i,herm()) for i in range(k)]
    if random.random()<.4: X=[[[x if i==j else 0j for j,x in enumerate(r)] for i,r in enumerate(m)] for m in X] # commuting
    M=[[0j]*d for _ in R]
    for x in X: M=add(M,mm(x,x))
    top=max(jacobi(M)[0]); s=random.uniform(.3,1)/top
    X=[sc(math.sqrt(s),x) for x in X]
    X.append(fun(sc(s,M),lambda t:math.sqrt(max(0,1-t))))
    return spieces(X)
def prod(*Ls):
    out=[eye(d)]
    for L in Ls: out=[mm(a,b) for a in out for b in L]
    return out
def mix(*Ls): return [sc(1/math.sqrt(len(Ls)),u) for L in Ls for u in L]
def score(X,D):
    D=pieces(D); t=0
    for v in X:
        a=n2(v)
        for u in D: t+=a/(a+n2(u))*n2(mm(u,v))
    return t
def unitary():
    h=herm(); return fun(h,lambda t:cmath.exp(1j*t))
def refl():
    while 1:
        h=herm(); return fun(h,lambda t:1 if t>0 else -1)
worst=9;minP=9;maxslope=0
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 12):
    Y=full(random.randint(1,3),random.choice([1,.6,.3])); a=[n2(v) for v in Y]
    assert abs(sum(a)-1)<1e-8
    # Step 1
    P=0;Q4=0;tot=0
    VV=[[mm(p,q) for q in Y] for p in Y]
    n=len(Y)
    for l in range(n):
        for j in range(n):
            for i in range(n):
                for h in range(n):
                    w=n2(mm(VV[l][j],VV[i][h])); tot+=w
                    if a[i]<=a[h]+1e-12 or a[l]<=a[h]+1e-12: P+=w
                    if a[i]<=a[h]+1e-12 and a[j]<=a[l]+1e-12: Q4+=w
    assert abs(tot-1)<1e-7 and P>=.625-1e-9 and Q4>=.25-1e-9,(tot,P,Q4); minP=min(minP,P)
    # Step 2 and the size of Psi
    u=herm(); x=refl()
    psi=0
    for h in range(n):
        LL=[mm(VV[l][j],Y[i]) for l in range(n) for j in range(n) for i in range(n) if a[i]<=a[h]+1e-12 or a[l]<=a[h]+1e-12]
        assert sum(abs(ip(y,u))**2 for y in LL)<=2*a[h]*n2(u)+1e-9
        for e in B:
            m=[[0j]*d for _ in R]
            for y in LL: xy=mm(x,y); m=add(m,mm(xy,Y[h]),ip(xy,e))
            psi+=n2(m)/a[h]
    assert psi<=2+1e-9; 
    # b, c, step 4
    D=full(2,.5); D2=full(1)
    assert abs(score(Y,D)+score(D,Y)-1)<1e-7
    assert score(Y,mix(D,D2))>=(score(Y,D)+score(Y,D2))/2-1e-8
    assert score(spieces(mix(D,D2)),Y)<=(score(D,Y)+score(D2,Y))/2+1e-8
    Yx=prod(Y,[x]); assert abs(score(Y,Yx)-.5)<1e-7
    Phi=mix([unitary()],D); Z=[mm(herm(),unitary()) for _ in range(2)]
    assert score(Y,prod(Phi,Z))>=score(Y,Z)-1e-8
    q=score(Y,prod(Y,Y,Y,[x])); assert q>=.5-1e-8
    # (d)
    U=[mm(herm(),unitary()) for _ in range(3)]; U=[sc(1/math.sqrt(L2(U)),m) for m in U]
    U2=[add(m,sc(.05,herm())) for m in U]; k=max(1,math.sqrt(L2(U2))); U2=[sc(1/k,m) for m in U2]
    dist=math.sqrt(sum(n2(add(p,q,-1)) for p,q in zip(U,U2)))
    sl=abs(score(Y,U)-score(Y,U2))/dist; maxslope=max(maxslope,sl); assert sl<=2
print("score d=%d ok; least P(5/8 event)=%.4f, largest slope in (d)=%.3f"%(d,minP,maxslope))
