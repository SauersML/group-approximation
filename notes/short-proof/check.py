import random, math, time, cmath
random.seed(7); T0=time.time()
# ---------- part 1: group identities on random positions ----------
def norm(t):
    t=list(t)
    while t and t[-1]==0: t.pop()
    return tuple(t)
def hd(t): return (t[0] if t else 0, tuple(t[1:]))
def cons(i,t): return norm((i,)+tuple(t))
def star(i,j): return 2**i*(2*j+1)-1
def unstar(k):
    k+=1; i=0
    while k%2==0: k//=2; i+=1
    return i,(k-1)//2
def mu(t):
    i,r=hd(t); j,r=hd(r); return cons(star(i,j),r)
def mui(t):
    k,r=hd(t); i,j=unstar(k); return cons(i,cons(j,r))
def sig(p): return ('d' if p[0]=='a' else 'a', p[1])
def P(j,p):
    h,t=p
    if h=='d': return ('d',cons(j,t))
    k,r=hd(t)
    if k>=1: return p
    k2,r2=hd(r)
    if k2==j: return ('a',cons(0,r2))
    return ('d',cons(k2,r2))
def Pi(j,p):
    h,t=p; k,r=hd(t)
    if h=='d':
        if k==j: return ('d',r)
        return ('a',cons(0,cons(k,r)))
    if k>=1: return p
    return ('a',cons(0,cons(j,r)))
def rt(): return norm([random.choice([0,0,1,2,3,4]) for _ in range(random.randint(0,6))])
def b(t):   # a test permutation of T: swap first letters 1<->2, and swap 0,1 in second place
    i,r=hd(t); j,q=hd(r)
    i={1:2,2:1}.get(i,i)
    if i==0: j={0:1,1:0}.get(j,j)
    return cons(i,cons(j,q))
def copy(f,inP,t):
    i,r=hd(t); return cons(i,f(r)) if inP(i) else norm(t)
bad=0
for _ in range(20000):
    t=rt(); p=(random.choice('ad'),t); j=random.randint(0,4); i=random.randint(0,4)
    bad+= Pi(j,P(j,p))!=p or P(j,Pi(j,p))!=p or mui(mu(t))!=t or mu(mui(t))!=t
    for inP in (lambda n:n==0, lambda n:True):
        for inQ in (lambda n:n==0, lambda n:True, lambda n:n%2==0):
            lhs=copy(lambda u:copy(b,inQ,u),inP,t)
            rhs=mui(copy(b,lambda n:(lambda q:inP(q[0]) and inQ(q[1]))(unstar(n)),mu(t)))
            bad+= lhs!=rhs
    if i!=j:
        q=Pi(i,P(j,p))                       # p_i^{-1} p_j
        q=sig(q); q=('a',b(q[1])) if q[0]=='a' else q; q=sig(q)
        q=Pi(j,P(i,q))
        r=p
        if p[0]=='a':
            r=('a',copy(lambda u:copy(b,lambda n:n==i,u),lambda n:n==0,t))
        bad+= q!=r
print('group identity failures',bad, 'p0 fixes base', P(0,('d',()))==('d',()))
# ---------- part 2: lists, d=4, w=diag(1,1,-1,-1), x swaps the blocks ----------
d=4; R=range(d)
def mul(a,b): return [[sum(a[i][k]*b[k][j] for k in R) for j in R] for i in R]
def add(a,b,s=1): return [[a[i][j]+s*b[i][j] for j in R] for i in R]
def sc(c,a): return [[c*z for z in r] for r in a]
def adj(a): return [[a[j][i].conjugate() for j in R] for i in R]
def ip(a,b): return sum(a[i][j].conjugate()*b[i][j] for i in R for j in R)/d
def n2(a): return sum(abs(z)**2 for r in a for z in r)/d
I=[[1.0+0j if i==j else 0j for j in R] for i in R]
w=[[(1 if i<2 else -1)*I[i][j] for j in R] for i in R]
x=[[1.0+0j if (i+2)%4==j else 0j for j in R] for i in R]
basis=[]
for i in R:
    m=[[0j]*d for _ in R]; m[i][i]=math.sqrt(d)+0j; basis.append(m)
    for j in range(i+1,d):
        m=[[0j]*d for _ in R]; m[i][j]=m[j][i]=math.sqrt(d/2)+0j; basis.append(m)
        m=[[0j]*d for _ in R]; m[i][j]=1j*math.sqrt(d/2); m[j][i]=-1j*math.sqrt(d/2); basis.append(m)
nb=len(basis)
def co(m): return [ip(e,m) for e in basis]
def un(c):
    m=[[0j]*d for _ in R]
    for a,e in zip(c,basis):
        if a: m=add(m,e,a)
    return m
def Cmat(L):
    C=[[0.0]*nb for _ in range(nb)]
    for m in L:
        c=co(m)
        for i in range(nb):
            if c[i]:
                for j in range(nb): C[i][j]+=(c[i]*c[j].conjugate()).real
    return C
def jacobi(A):
    n=len(A); A=[r[:] for r in A]; V=[[float(i==j) for j in range(n)] for i in range(n)]
    for sweep in range(30):
        off=sum(A[i][j]**2 for i in range(n) for j in range(i))
        if off<1e-26: break
        for p in range(n):
            for q in range(p+1,n):
                if abs(A[p][q])<1e-16: continue
                th=(A[q][q]-A[p][p])/(2*A[p][q]); t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1))
                c=1/math.sqrt(t*t+1); s=t*c
                for k in range(n):
                    a,b_=A[k][p],A[k][q]; A[k][p]=c*a-s*b_; A[k][q]=s*a+c*b_
                for k in range(n):
                    a,b_=A[p][k],A[q][k]; A[p][k]=c*a-s*b_; A[q][k]=s*a+c*b_
                for k in range(n):
                    a,b_=V[k][p],V[k][q]; V[k][p]=c*a-s*b_; V[k][q]=s*a+c*b_
    return [(A[i][i],[V[k][i] for k in range(n)]) for i in range(n)]
def pieces(L):
    return [(a,un([math.sqrt(a)*z for z in v])) for a,v in jacobi(Cmat(L)) if a>1e-11]
def score(X,D):  # both as pieces
    return sum(a/(a+a1)*n2(mul(u,v)) for a,v in X for a1,u in D)
def sqrt_block(M):  # M = M2+M2 block diagonal, positive
    out=[[0j]*d for _ in R]
    for o in (0,2):
        a,b_,c,e=M[o][o],M[o][o+1],M[o+1][o],M[o+1][o+1]
        s=cmath.sqrt(a*e-b_*c); t=cmath.sqrt(a+e+2*s)
        out[o][o]=(a+s)/t; out[o][o+1]=b_/t; out[o+1][o]=c/t; out[o+1][o+1]=(e+s)/t
    return out
def rY(k,spread):  # random full symmetric list commuting with w
    L=[]
    for _ in range(k):
        m=[[0j]*d for _ in R]; f=math.exp(-spread*random.random())
        for o in (0,2):
            g=random.gauss
            m[o][o]=f*g(0,1)+0j; m[o+1][o+1]=f*g(0,1)+0j; z=f*complex(g(0,1),g(0,1))/1.4; m[o][o+1]=z; m[o+1][o]=z.conjugate()
        L.append(m)
    S=[[0j]*d for _ in R]
    for m in L: S=add(S,mul(m,m))
    top=max((S[o][o]+S[o+1][o+1]).real for o in (0,2))
    c=random.choice([.3,.8,1.0])/top
    L=[sc(math.sqrt(c),m) for m in L]; L.append(sqrt_block(add(I,sc(c,S),-1)))
    return L
def prod(A,B): return [mul(a,b_) for a in A for b_ in B]
def mix(*Ls):
    s=1/math.sqrt(len(Ls)); return [sc(s,m) for L in Ls for m in L]
worst=dict(full=0,b=0,eq5=0,c=1,d=0,s4=0,final=9,mmin=9)
for trial in range(5):
    Y0=rY(random.randint(1,4),random.choice([0,3]))
    Y=pieces(Y0); YL=[v for a,v in Y]
    S=[[0j]*d for _ in R]
    for v in YL: S=add(S,mul(v,v))
    worst['full']=max(worst['full'],n2(add(S,I,-1)))
    Dl=mix(YL,prod(prod(YL,[x]),YL),prod(prod(YL,YL),YL)); 
    eig=jacobi(Cmat(Dl)); D=[(a,un([math.sqrt(a)*z for z in v])) for a,v in eig if a>1e-11]
    m=score(Y,D); worst['b']=max(worst['b'],abs(m+score(D,Y)-1),abs(score(Y,Y)-.5)); worst['mmin']=min(worst['mmin'],m)
    Z=pieces(rY(2,1)); av=.5*(score(Y,Z)+m)
    worst['c']=min(worst['c'],score(Y,pieces(mix([v for a,v in Z],[v for a,v in D])))-av)
    # (d): non-hermitian perturbation is allowed, so use the regression formula through C (complex)
    # here perturb inside hermitian lists only
    DD=[v for a,v in D]; pert=[add(v,sc(.05*random.random(),un([random.gauss(0,.1) for _ in range(nb)]))) for v in DD]
    na=math.sqrt(sum(n2(v) for v in pert)); pert=[sc(1/max(1,na),v) for v in pert]
    dist=math.sqrt(sum(n2(add(u,v,-1)) for u,v in zip(DD,pert)))
    worst['d']=max(worst['d'],abs(score(Y,pieces(pert))-m)/(2*dist))
    # (5): B_h(u)=G_h(u) v_h with G_h = C_D (C_D+a_h)^{-1}; F_h likewise from Y
    def G(eigs,a): 
        M=[[0.0]*nb for _ in range(nb)]
        for l,v in eigs:
            f=max(l,0)/(max(l,0)+a)
            if f>1e-13:
                for i in range(nb):
                    fi=f*v[i]
                    for j in range(nb): M[i][j]+=fi*v[j]
        return M
    eigY=jacobi(Cmat(YL))
    phis=[[I],[mul(v,x) for v in YL],prod(YL,YL)]
    left=0.0; parts=[0,0,0]; sF=sB=0.0; s4L=0.0
    for h,(a,v) in enumerate(Y):
        GB=G(eig,a); GF=G(eigY,a)
        ap=lambda M,u:mul(un([sum(r[k]*c for k,c in enumerate(cu)) for r in M for cu in (cu0,)]),v) if False else None
        def app(M,u):
            cu=co(u); return mul(un([sum(r[k]*cu[k] for k in range(nb)) for r in M]),v)
        Fb=[app(GF,e) for e in basis]; Fv=[app(GF,u) for u in YL]
        sF+=a*sum(n2(z) for z in Fb); Bb=[app(GB,e) for e in basis]; hB=sum(n2(z) for z in Bb); sB+=a*hB
        s4=0.0
        for k,L in enumerate(phis):
            for ii,ph in enumerate(L):
                for i,u in enumerate(YL):
                    val=app(GB,mul(ph,u)); parts[k]+=n2(add(val,mul(ph,Fv[i]),-1))
                    if k==2:
                        al=Y[ii//len(YL)][0]; s4+=(a/(a+al))**2*n2(val)
                if k<2 or trial<2:
                    for e,fe in zip(basis,Fb): parts[k]+=a*n2(add(app(GB,mul(ph,e)),mul(ph,fe),-1))
        worst['s4']=max(worst['s4'],s4/(a/4*hB))
    if trial<2: worst['eq5']=max(worst['eq5'],abs(sum(parts)-3*(m-.5)))
    # exact form of Steps 3,4 when w commutes with Y: 1/4 <= 2e1+e2+2e3
    print('trial',trial,'pieces',len(Y),'m_Y(D)=%.5f'%m,'parts',['%.4f'%p for p in parts],'aF2 %.4f aB2 %.4f'%(sF,sB),'cpu %.1f'%(time.time()-T0))
    if trial<2: worst['final']=min(worst['final'],2*math.sqrt(parts[0])+math.sqrt(parts[1])+2*math.sqrt(parts[2])-.25, math.sqrt(parts[0])+math.sqrt(parts[1])-math.sqrt(sF))
    if time.time()-T0>13: break
print(worst)
# ---------- part 3: abelian multi-scale lists: Y = mixture of Haar lists on Z_2^k, k in a chain ----------
def ab(ws,step):  # ws[s]= weight of subgroup of order 2^(step*s); classes by scale
    M=len(ws); size=[2.0**(step*s) for s in range(M)]
    cum=[sum(ws[:s+1]) for s in range(M)]
    def dens(p): # list of (mass, atom size) for the scale distribution of max of p scales
        c=[q**p for q in cum]; wt=[c[0]]+[c[s]-c[s-1] for s in range(1,M)]
        at=[sum(wt[r]/size[r] for r in range(s,M)) for s in range(M)]
        cnt=[size[0]]+[size[s]-size[s-1] for s in range(1,M)]
        return at,cnt
    a,cnt=dens(1); a2,_=dens(2); a3,_=dens(3)
    D=[(cnt[s]*(a[s]+a3[s])/3,(a[s]+a3[s])/3) for s in range(M)]+[(cnt[s]*a2[s]/3,a2[s]/3) for s in range(M)]
    return sum(cnt[s]*a[s]*mu_*a[s]/(a[s]+at) for s in range(M) for mu_,at in D)
best=9
for _ in range(3000):
    M=random.randint(1,12); ws=[random.random()**random.choice([1,4]) for _ in range(M)]; t=sum(ws); ws=[q/t for q in ws]
    best=min(best,ab(ws,random.choice([1,2,8])))
print('abelian: one scale %.4f'%ab([1.0],1),'smallest found %.4f'%best,'proved lower bound %.5f'%(.5+1/432))
print('cpu',time.time()-T0)
