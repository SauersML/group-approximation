# octahedral triangulation of the sphere, G a group of diagonal sign matrices: all identities of steps 3,4 are local
import random, math, cmath, itertools
def mul(A,B):
    n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def add(A,B,b=1): return [[x+b*y for x,y in zip(r,s)] for r,s in zip(A,B)]
def sc(a,A): return [[a*x for x in r] for r in A]
def adj(A): n=len(A); return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]
def I(n): return [[complex(i==j) for j in range(n)] for i in range(n)]
def O(n): return [[0j]*n for _ in range(n)]
def nrm(A): return math.sqrt(sum(abs(x)**2 for r in A for x in r)/len(A))
def trn(A): return sum(A[i][i] for i in range(len(A)))/len(A)
def ip(A,B): return trn(mul(A,adj(B)))
def expm(A):
    R=I(len(A)); T=I(len(A))
    for k in range(1,25): T=sc(1/k,mul(T,A)); R=add(R,T)
    return R
def logm(A):
    X=add(A,I(len(A)),-1); R=O(len(A)); T=I(len(A))
    for k in range(1,60): T=mul(T,X); R=add(R,T,(-1)**(k+1)/k)
    return R
def rh(n,e):
    A=[[complex(random.gauss(0,1),random.gauss(0,1)) for _ in range(n)] for _ in range(n)]
    return sc(e/2,add(A,adj(A)))
conj=lambda Q,z: mul(mul(Q,z),adj(Q))
tiles=list(itertools.product((1,-1),repeat=3))
act=lambda g,s: tuple(a*b for a,b in zip(g,s))
flip=lambda s,k: tuple(-x if i==k else x for i,x in enumerate(s))
verts=[(k,e) for k in range(3) for e in (1,-1)]
actv=lambda g,p:(p[0],g[p[0]]*p[1])
def ring(p,s):   # tiles anticlockwise (seen from outside) from s
    k,e=p; i,j=(k+1)%3,(k+2)%3
    cyc=[(1,1),(-1,1),(-1,-1),(1,-1)]
    if e<0: cyc=cyc[::-1]
    out=[]
    for a,b in cyc:
        t=[0]*3; t[k]=e; t[i]=a; t[j]=b; out.append(tuple(t))
    m=out.index(s); return out[m:]+out[:m]
def test(name,G,chars,eps,steps=1):
    d=len(chars); w=lambda g: g[0]*g[1]*g[2]
    n1=I(d)
    va=[];
    for p in verts:
        if not any(actv(g,q)==p for g in G for q in va): va.append(p)
    sa=[ring(p,next(s for s in tiles if s[p[0]]==p[1]))[0] for p in va]
    Ga=[[g for g in G if actv(g,p)==p] for p in va]
    rep=lambda g: [[complex(chars[i](g)) if i==j else 0j for j in range(d)] for i in range(d)]
    tr=[]
    for s in tiles:
        if not any(act(g,t)==s for g in G for t in tr): tr.append(s)
    fr={t:expm(sc(1j,rh(d,0.7))) for t in tr}
    F={}
    for s in tiles:
        for g in G:
            for t in tr:
                if act(g,t)==s: F[s]=mul(rep(g),fr[t])
    def build(c0,vf):
        c={}
        for s in tiles:
            for k in range(3):
                t=flip(s,k)
                if (s,t) in c: continue
                refl=[g for g in G if act(g,s)==t]
                v=vf(s,t); m=c0[s,t]
                if refl: v=sc(.5,add(v,conj(m,v),-1))
                x=mul(expm(sc(1j,v)),m)
                for g in G: c[act(g,s),act(g,t)]=x; c[act(g,t),act(g,s)]=adj(x)
        for (s,t) in c: assert nrm(add(c[s,t],adj(c[t,s]),-1))<1e-12
        return c
    c={(s,flip(s,k)):mul(adj(F[s]),F[flip(s,k)]) for s in tiles for k in range(3)}
    c=build(c,lambda s,t: rh(d,eps))
    for it in range(steps):
        def path(p,s,t):
            R=I(d); r=ring(p,s)
            for u,v in zip(r,r[1:]+r[:1]):
                if u==t: return R
                R=mul(R,c[u,v])
        def hol(p,s):
            R=I(d); r=ring(p,s)
            for u,v in zip(r,r[1:]+r[:1]): R=mul(R,c[u,v])
            return R
        def val(z,p,s):
            for a,q in enumerate(va):
                gs=[g for g in G if actv(g,q)==p]
                if gs:
                    R=O(d)
                    for g in gs: R=add(R,conj(path(p,s,act(g,sa[a])),z[a]),w(g)/len(gs))
                    return R
        other=lambda p,s,t: next((k,s[k]) for k in range(3) if s[k]==t[k] and k!=p[0])
        def N(z):
            o=[]
            for p,s in zip(va,sa):
                R=O(d); r=ring(p,s); Q=I(d)
                for u,v in zip(r,r[1:]+r[:1]):
                    R=add(R,conj(Q,val(z,other(p,u,v),u))); Q=mul(Q,c[u,v])
                o.append(R)
            return o
        P=lambda z:[val(z,p,s) for p,s in zip(va,sa)]
        sub=lambda x,y:[add(a,b,-1) for a,b in zip(x,y)]
        L=lambda z: sub([sc(4,a) for a in z],N(z))
        IP=lambda x,y: sum(ip(a,b)/len(H) for a,b,H in zip(x,y,Ga))
        mx=lambda z:max(map(nrm,z))
        lg=lambda: [sc(-1j,logm(hol(p,s))) for p,s in zip(va,sa)]
        x=lg(); W=sum(trn(a)*d/len(H) for a,H in zip(x,Ga)).real
        if it==0:
            z=[rh(d,1) for _ in va]; E=0; seen=set()
            for s in tiles:
                for k in range(3):
                    t=flip(s,k); e=frozenset((s,t))
                    if e in seen: continue
                    orb={frozenset((act(g,s),act(g,t))) for g in G}; seen|=orb
                    p,q=[(m,s[m]) for m in range(3) if m!=k]
                    E+=len(orb)/len(G)*nrm(add(val(z,p,s),val(z,q,s),-1))**2
            Pz=P(z); y=sub(z,Pz)
            print(name,'def',round(mx(x),6),'W',W,'|Px-x|',mx(sub(P(x),x)))
            print('  PN-N',mx(sub(P(N(z)),N(z))),'P^2-P',mx(sub(P(Pz),Pz)),'energy err',abs(IP(L(z),z)-E-4*IP(y,y)),'weighted trace of Lz',abs(sum(trn(a)/len(H) for a,H in zip(L(z),Ga))))
        y=x; z=[O(d) for _ in va]; dt=0.05
        for _ in range(240):   # RK4-free: exact semigroup of the discrete flow 1-dt L
            z=sub(z,[sc(dt,a) for a in y]); y=sub(y,[sc(dt,a) for a in L(y)])
        def v(s,t):
            k=next(i for i in range(3) if s[i]!=t[i]); ps=[(m,s[m]) for m in range(3) if m!=k]
            pl=next(p for p in ps if ring(p,s)[1]==t); pr=next(p for p in ps if p!=pl)
            assert ring(pr,t)[1]==s
            return add(val(z,pl,s),val(z,pr,s),-1)
        pred=[add(a,b) for a,b in zip(x,sub([sc(4,a) for a in P(z)],N(z)))]
        c=build(c,v); x2=lg()
        print('  step',it+1,'|x|',mx(x),'|y_t0|',mx(y),'|x_new|',mx(x2),'|x_new-predicted|',mx(sub(x2,pred)))
random.seed(1)
one=lambda g:1
allg=tiles
c=[lambda g:1,lambda g:g[0],lambda g:g[1],lambda g:g[2]]
for eps in (0.02,0.002):
    test('full reflection group, d=4',allg,c,eps,2)
    test('antipodal (nonorientable, free), d=3',[(1,1,1),(-1,-1,-1)],[one]*3,eps,2)
    test('one mirror, d=2',[(1,1,1),(-1,1,1)],[one]*2,eps,2)
    test('rotations, w=1, d=1',[g for g in allg if g[0]*g[1]*g[2]==1],[lambda g:g[0]],eps,2)
    test('rotations, w=1, d=3 (no gap)',[g for g in allg if g[0]*g[1]*g[2]==1],c[1:],eps,1)
    test('trivial group, closed orientable, d=2 (no gap)',[(1,1,1)],[one]*2,eps,1)
