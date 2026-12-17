import random, math
from bisect import bisect_right
# g(r) = mu_2(r,1), g(r)=g(1/r), r g'/g = eps in [-2,2] piecewise constant in log r, symmetric
class G:
    def __init__(s,knots,eps):  # knots>0 in log r, eps on intervals of log r >= 0
        s.k=[0.0]+knots; s.e=eps; s.v=[0.0]
        for i in range(1,len(s.k)): s.v.append(s.v[-1]+eps[i-1]*(s.k[i]-s.k[i-1]))
        # primitive of g on [0,r]: breakpoints all +-k
    def seg(s,l):
        i=bisect_right(s.k,l)-1; return i
    def lg(s,x):
        l=abs(x); i=s.seg(l); return s.v[i]+s.e[i]*(l-s.k[i])
    def g(s,r): return math.exp(s.lg(math.log(r)))
    def dlog(s,r):
        x=math.log(r); return s.e[s.seg(abs(x))]*(1 if x>0 else -1)
    def I(s,r): # int_0^r g
        X=math.log(r); pts=sorted([-k for k in s.k if k>0]+[k for k in s.k]); tot=0; lo=None
        pts=[p for p in pts if p<X]+[X]; prev=None
        for p in pts:
            a=prev if prev is not None else p-60; m=(a+p)/2; i=s.seg(abs(m)); e=s.e[i]*(1 if m>0 else -1)
            w=e+1; base=s.lg(p)+p
            if prev is None and w<=0: return None
            tot+= math.exp(base)*( (1-math.exp(-w*(p-a)))/w if abs(w)>1e-9 else (p-a)); prev=p
        return tot
def total(gf,T):
    s=0
    for (i,j,c) in ((T[0],T[1],T[2]),(T[0],T[2],T[1]),(T[1],T[2],T[0])):
        k=i+j; mu=lambda t: gf.g(t/c); phi=lambda t: c*gf.I(t/c)
        A=i*j-(i*j/k)**2; Ai=j-2*i*j*j/k**2+2*i*i*j*j/k**3; Aj=i-2*i*i*j/k**2+2*i*i*j*j/k**3; p=i*j/k**2
        s+=(1-6*p*p)*phi(k)+(Ai+Aj)*mu(k)+A*gf.dlog(k/c)*mu(k)/k
        for a,b in ((i,j),(j,i)):
            al=a/k; s-= al*al*(3-2*al)*phi(a)+k*al**3*mu(a)
    return s
class True2(G):
    def __init__(s): pass
    def g(s,r): return 4*r*r/(1+r)**4
    def dlog(s,r): return 2-4*r/(1+r)
    def I(s,r): return 4/3*(r/(1+r))**3
print("true mu_2, (1,1,1):",2/5*total(True2(),(1,1,1)),"linear part only; mu_3(1,1,1)=",79/270)
random.seed(1); worst=[(9,None)]; bad=0; N=200000
for _ in range(N):
    m=random.randint(0,3); kn=sorted(random.uniform(0,4) for _ in range(m))
    mode=random.random()
    eps=[random.choice((-2,2)) if mode<.7 else random.uniform(-2,2) for _ in range(m+1)]; eps[-1]=min(eps[-1],0) if random.random()<.8 else eps[-1]
    eps[-1]=min(eps[-1],0.9)
    T=[math.exp(random.uniform(-3,3)) for _ in range(3)]
    g=G(kn,eps); t=total(g,T); nrm=sum(T[a]*g.g(T[b]/T[c]) for a,b,c in((0,1,2),(1,0,2),(2,0,1)))
    r=t/nrm
    if r<0: bad+=1
    if r<worst[-1][0] or len(worst)<5: worst=sorted(worst+[(r,(kn,eps,T))],key=lambda z:z[0])[:5]
print("tests",N,"negative",bad); [print(w) for w in worst[:4]]
