"""Exact checks for `seven-obstructs-mutant-pretzel-sliceness`.   python3 -S verify7.py DIR_WITH_twisted.py
1. N_a(t,T) = det[(x+T x^a) al (1+T x^(a+1))(x-1) - (1-T x^a)(x-1) al (x-T x^(a+1))] over Z[t,T], p = 7, al the word 0010111.  Exact.
2. The twisted determinant from the knot diagram = +-t^j F(t) h(t)^2, modulo 1000003, at 5 values of t, for 8 knots.  Evidence.
3. Sine coefficients c_j for every admissible (a,b), |b| <= 60: which test shows a sign change.  Exact integers."""
import sys
sys.path.insert(0,sys.argv[1])
p=7; word=[0,0,1,0,1,1,1]; al=[(-1)**c for c in word]
# ---- 1. polynomials in t,T as dict (i,j)->coef
def add(f,g,s=1):
    r=dict(f)
    for k,v in g.items():
        r[k]=r.get(k,0)+s*v
        if not r[k]: del r[k]
    return r
def mul(f,g):
    r={}
    for (a,b),v in f.items():
        for (c,d),w in g.items(): r[a+c,b+d]=r.get((a+c,b+d),0)+v*w
    return {k:v for k,v in r.items() if v}
def mat(terms):      # terms: list of (power of x, power of T, coef); x_(i,i+1)=1, x_(7,1)=t
    M=[[{} for _ in range(p)] for _ in range(p)]
    for e,k,c in terms:
        for i in range(p): j=i+e; M[i][j%p]=add(M[i][j%p],{(j//p,k):c})
    return M
def mm(A,B):
    R=[[{} for _ in range(p)] for _ in range(p)]
    for i in range(p):
        for j in range(p):
            for k in range(p):
                if A[i][k] and B[k][j]: R[i][j]=add(R[i][j],mul(A[i][k],B[k][j]))
    return R
sg=lambda M:[[{k:al[i]*v for k,v in M[i][j].items()} for j in range(p)] for i in range(p)]
def det(M):          # Laplace expansion over subsets of columns
    best={0:{(0,0):1}}
    for i in range(p):
        nxt={}
        for S,f in best.items():
            for j in range(p):
                if S>>j&1 or not M[i][j]: continue
                s=(-1)**bin(S>>(j+1)).count('1'); U=S|1<<j
                nxt[U]=add(nxt.get(U,{}),mul(f,M[i][j]),s)
        best=nxt
    return best.get((1<<p)-1,{})
def N(a):
    A=mat([(1,0,1),(a,1,1)]); B=mat([(1,0,1),(0,0,-1),(a+2,1,1),(a+1,1,-1)])
    C=mat([(1,0,1),(0,0,-1),(a+1,1,-1),(a,1,1)]); E=mat([(1,0,1),(a+1,1,-1)])
    L,R=mm(A,sg(B)),mm(C,sg(E))
    return det([[add(L[i][j],R[i][j],-1) for j in range(p)] for i in range(p)])
Ns={a:N(a) for a in range(1,6)}
print('1. sine form: M_a = sum of c * sin((k*2b + r) s), listed as (k, r): c, with N_a = -2i T^7 t^(a+3/2) M_a on |t| = 1, s = theta/2')
form={}
for a,f in Ns.items():
    g={(7-k,2*a+3-2*e):v for (e,k),v in f.items()}         # coefficient of exp(-i(..)s)
    assert all(g.get((-k,-r),0)==-v for (k,r),v in g.items()),'not antisymmetric'
    form[a]={q:v for q,v in g.items() if q>(0,0)}
    print('   a=%d'%a,dict(sorted(form[a].items(),reverse=True)))
# ---- 2. diagram
import twisted as tw
P=tw.P
def check(ps,n,m):
    b,a=divmod(2*n,p); w=next(v for v in range(1,64) if (lambda x:tw.tmul(tw.tmul(tw.tmul(x,p),p),p)^tw.tmul(x,p)^x)(v)==0)
    chi=lambda v:(v&1)^(v>>2&1)
    r=[]
    for t in (2,3,5,7,11):
        W=tw.run(ps,p,t,(0,0,w,w)); 
        def rhs(t):
            T=pow(t,b,P); tau=pow(t,m//p,P); f=0
            for (e,k),v in Ns[a].items(): f=(f+v*pow(t,e,P)*pow(T,k,P))%P
            F=f*pow((t-1)*(1+t)**2*pow(T,7,P)*pow(t,a,P),-1,P)
            h=(1+tau)**3*(1-tau)**4*pow(1+t,-1,P); return F*h*h%P
        r.append((W,rhs(t),rhs(pow(t,-1,P)),t))
    for side in (1,2):
        for j in range(-300,300):
            for s in (1,-1):
                if all((x[0]-s*x[side]*pow(x[3],j,P))%P==0 for x in r): return True
    return False
print('2. diagram against F h^2')
for n,m,s in ((1,7,1),(2,7,1),(4,7,1),(5,7,1),(6,7,1),(3,7,-1),(5,7,-1),(4,21,1)):
    ps=(2*n,m,-(2*n+s),-m); q=(2*n,m,-(2*n+s),-m)
    print('  ',ps,check(ps,s*n,m),flush=True)      # for s = -1 the knot is the mirror image of the member with n -> -n
# ---- 3. sign changes
print('3. sign changes')
def coef(a,b):
    c={}
    for (k,r),v in form[a].items():
        f=2*b*k+r
        if f<0: f,v=-f,-v
        c[f]=c.get(f,0)+v
    return {f:v for f,v in c.items() if v}
left=[];used={}
for a in range(1,6):
    for b in range(-60,61):
        if (a+b)%2: continue
        c=coef(a,b); c1=c.get(1,0)
        js=[j for j in range(1,max(c)+1,2) if abs(c.get(j+2,0)-c.get(j,0))>2*abs(c1)]
        if js: used.setdefault((a,'b>0' if b>0 else 'b<0' if b<0 else 'b=0'),[]).append(b)
        else: left.append((a,b))
print('   integral test settles:',{k:(min(v),max(v),len(v)) for k,v in used.items()})
print('   not settled by it, a != 3:',[(x,coef(*x)) for x in left if x[0]!=3])
print('   not settled by it, a = 3: b =',[x[1] for x in left if x[0]==3])
print('   a=3, b=-1:',coef(3,-1))
