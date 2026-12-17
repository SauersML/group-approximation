import random
from fractions import Fraction as F
from itertools import combinations
def solver():
    memo={}
    def subs(U):
        n=len(U)
        for m in range(1<<n): yield tuple(U[t] for t in range(n) if m>>t&1),tuple(U[t] for t in range(n) if not m>>t&1)
    def psi(T):
        T=tuple(sorted(T))
        if T in memo: return memo[T]
        n=len(T); tot=0
        for i,j in combinations(range(n),2):
            tot+=2*rA(T[i],T[j],tuple(T[t] for t in range(n) if t not in(i,j)))
        memo[T]=tot/(2*n-1); return memo[T]
    mr={}
    def rho(a,U): return F(1) if not U else F(a)/2*psi(U+(a,))
    ms={}
    def ir(k,U):
        if not U: return F(1)
        U=tuple(sorted(U)); key=(k,U)
        if key not in ms: ms[key]=-sum(rho(k,A)*ir(k,B) for A,B in subs(U) if A)
        return ms[key]
    def prod(f,g): return lambda U: sum(f(A)*g(B) for A,B in subs(U))
    def rA(a,b,U):
        k=a+b; p=prod(lambda V:rho(a,V),lambda V:rho(b,V)); q=prod(p,lambda V:ir(k,V)); q2=prod(q,q)
        m=prod(lambda V:a*rho(a,V)+b*rho(b,V),q)
        return 2*p(U)-F(2*m(U))/k+F(a*b*q2(U))/k**2
    return psi,rho,(lambda k,U:-ir(k,U)),rA
random.seed(3)
for n,N in ((2,300),(3,150),(4,25),(5,3)):
    bad=[0]*4; ex=[None]*4
    for _ in range(N):
        m=random.choice((1,3,8)); g=lambda:max(1,int(1000*2**random.uniform(-m,m)))
        U=tuple(g() for _ in range(n)); a=g(); k=a+g()
        psi,rho,s,rA=solver()
        sk,sa=s(k,U),s(a,U)
        for t,v in enumerate((psi(U),sa,sk-sa,rA(a,k-a,U))):
            if v<0:
                bad[t]+=1; ex[t]=ex[t] or (U,a,k,float(v))
    print("other blocks",n,"tests",N,"negative: psi,s_a,s_k-s_a,T:",bad,ex,flush=True)
