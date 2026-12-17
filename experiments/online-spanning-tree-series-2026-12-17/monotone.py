import random, sys
from fractions import Fraction as F
from itertools import combinations
def solver():
    memo={}
    def subs(U):
        n=len(U)
        for m in range(1<<n): yield tuple(U[t] for t in range(n) if m>>t&1),tuple(U[t] for t in range(n) if not m>>t&1)
    def f(T):
        T=tuple(sorted(T))
        if T in memo: return memo[T]
        n=len(T); tot=F(0)
        for i in range(n):
            U=T[:i]+T[i+1:]
            for A,B in subs(U):
                if A and B: tot+=F(T[i],2)*f(A+(T[i],))*f(B+(T[i],))
        for i,j in combinations(range(n),2):
            U=tuple(T[t] for t in range(n) if t not in(i,j)); a,b=T[i],T[j]; c=a+b
            if not U: q=F(4,c*c)
            else:
                q=F(4,a*b*c)*((a*a+a*b+b*b)*f(U+(c,))-a*a*f(U+(a,))-b*b*f(U+(b,)))
                for A,B in subs(U):
                    if A and B:
                        fk=f(B+(c,)); q+=f(A+(a,))*f(B+(b,))+f(A+(b,))*f(B+(a,))+f(A+(c,))*fk-2*(f(A+(a,))+f(A+(b,)))*fk
            tot+=F(a*b,2)*q
        memo[T]=tot/(2*n-1); return memo[T]
    return f
random.seed(int(sys.argv[1]))
names=["f","a f up","f/a down","f_a+f_b-f_ab","f/a^.. convex 1/a? a^2 f superadd","(a+c)^2 f/(a) up? c first","same down"]
for n,N in ((1,400),(2,250),(3,60),(4,8)):
    bad=[0]*len(names); ex=[None]*len(names)
    for _ in range(N):
        m=random.choice((1,3,8)); g=lambda:max(1,int(1000*2**random.uniform(-m,m)))
        U=tuple(g() for _ in range(n)); a=g(); d=g(); k=a+d; f=solver()
        fa,fd,fk=f(U+(a,)),f(U+(d,)),f(U+(k,)); S=sum(U)
        w=lambda t,v:F((t+S)**2)*v/t
        for t,v in enumerate((fa,k*fk-a*fa,fa/a-fk/k,fa+fd-fk,k*k*fk-a*a*fa-d*d*fd,w(k,fk)-w(a,fa),w(a,fa)-w(k,fk))):
            if v<0: bad[t]+=1; ex[t]=ex[t] or (U,a,k)
    print("others",n,"tests",N); [print("   ",names[t],"negative",bad[t],ex[t]) for t in range(len(names))]
