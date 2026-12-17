from fractions import Fraction as F
def add(*ts):
    R={}
    for s,P in ts:
        for m,c in P.items(): R[m]=R.get(m,0)+s*c
    return {m:c for m,c in R.items() if c}
def mul(P,Q):
    R={}
    for a,c in P.items():
        for b,d in Q.items():
            m=(a[0]+b[0],a[1]+b[1],a[2]+b[2]); R[m]=R.get(m,0)+c*d
    return {m:c for m,c in R.items() if c}
def d(P,i):
    R={}
    for m,c in P.items():
        if m[i]: l=list(m); l[i]-=1; R[tuple(l)]=c*m[i]
    return R
a={(1,0,0):1}; b={(0,1,0):1}; c={(0,0,1):1}
S=add((1,a),(1,b),(1,c)); L=[S,add((1,a),(1,b)),add((1,b),(1,c)),add((1,c),(1,a))]
has=[(1,1,0,1),(1,1,1,0),(1,0,1,1)]   # which factor contains a,b,c
def diff(N,e,i):
    fs=[k for k in range(4) if has[i][k]]
    def pr(sk):
        P={(0,0,0):1}
        for k in fs:
            if k!=sk: P=mul(P,L[k])
        return P
    R=mul(d(N,i),pr(None))
    for k in fs: R=add((1,R),(-e[k],mul(N,pr(k))))
    return R,tuple(e[k]+has[i][k] for k in range(4))
def divide(N,k):   # divide by linear factor L[k] if possible (monic in its first variable)
    v=0 if has[0][k] else 1; rest=add((1,L[k]),(-1,[a,b][v])); N=dict(N); Q={}
    while N:
        m=max(N,key=lambda t:t[v])
        if m[v]==0: return None
        t=list(m); t[v]-=1; t=tuple(t); co=N[m]; Q[t]=Q.get(t,0)+co
        N=add((1,N),(-co,mul({t:1},L[k])))
    return {m:x for m,x in Q.items() if x}
def red(N,e):
    e=list(e)
    for k in range(4):
        while e[k]>0:
            q=divide(N,k)
            if q is None: break
            N=q; e[k]-=1
    return N,tuple(e)
e2=add((1,mul(a,b)),(1,mul(b,c)),(1,mul(c,a))); e3=mul(a,mul(b,c))
core=add((5,mul(S,mul(e2,e2))),(4,mul(mul(S,S),e3)),(3,mul(e2,e3)))
N=mul(mul(e3,e3),core); e=(1,2,2,2)
for i in range(3): N,e=red(*diff(N,e,i))
print("mu_3 = (4/45) * N / (S^%d (a+b)^%d (b+c)^%d (c+a)^%d), terms %d, negative %d"%(*e,len(N),sum(1 for x in N.values() if x<0)))
import math
g=0
for x in N.values(): g=math.gcd(g,int(x))
mn=[min(m[i] for m in N) for i in range(3)]; print("common factor",g,"* a^%d b^%d c^%d"%tuple(mn))
for m in sorted(N,reverse=True):
    if m[0]>=m[1]>=m[2]: print(m,int(N[m])//g,end="; ")
print()
v=lambda P,p: sum(x*F(p[0])**m[0]*F(p[1])**m[1]*F(p[2])**m[2] for m,x in P.items())
def val(p): return F(4,45)*v(N,p)/(F(sum(p))**e[0]*F(p[0]+p[1])**e[1]*F(p[1]+p[2])**e[2]*F(p[2]+p[0])**e[3])
print([str(val(p)) for p in ((1,1,1),(1,1,2),(1,2,3))])
def show(name,N,e):
    N,e=red(N,e); print(name,"terms",len(N),"negative",sum(1 for x in N.values() if x<0),e,[ (m,int(x)) for m,x in N.items() if x<0][:6])
for p in (1,2):
    P=mul({(p,0,0):1},N); show("d/da a^%d mu3"%p,*diff(P,e,0))
D=diff(N,e,0); fs=add((1,mul(a,D[0])),)   # -d/da(a^-2 mu) ~ 2 mu - a mu'
fac={(0,0,0):1}
for k in range(4):
    if has[0][k]: fac=mul(fac,L[k])
show("2mu-a mu'",add((2,mul(N,fac)),(-1,mul(a,D[0]))),D[1]); show("3mu-a mu'",add((3,mul(N,fac)),(-1,mul(a,D[0]))),D[1])
