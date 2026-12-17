"""Formulas for the densities mu_3, mu_4 = prod d/da (prod a * f(T)) and for the dual coefficients psi_3, s_k[c,d] with real sizes."""
import sympy as sp
from itertools import combinations
def subs(U):
    n=len(U)
    for m in range(1<<n): yield tuple(U[t] for t in range(n) if m>>t&1),tuple(U[t] for t in range(n) if not m>>t&1)
memo={}
def f(T):
    T=tuple(sorted(T,key=str))
    if T in memo: return memo[T]
    n=len(T); tot=0
    for i in range(n):
        U=T[:i]+T[i+1:]
        for A,B in subs(U):
            if A and B: tot+=T[i]/2*f(A+(T[i],))*f(B+(T[i],))
    for i,j in combinations(range(n),2):
        U=tuple(T[t] for t in range(n) if t not in(i,j)); a,b=T[i],T[j]; c=a+b
        if not U: q=4/c**2
        else:
            q=4/(a*b*c)*((a*a+a*b+b*b)*f(U+(c,))-a*a*f(U+(a,))-b*b*f(U+(b,)))
            for A,B in subs(U):
                if A and B:
                    fk=f(B+(c,)); q+=f(A+(a,))*f(B+(b,))+f(A+(b,))*f(B+(a,))+f(A+(c,))*fk-2*(f(A+(a,))+f(A+(b,)))*fk
        tot+=a*b/2*q
    memo[T]=sp.factor(tot/(2*n-1)); return memo[T]
def signs(name,e,v):
    N,D=sp.fraction(sp.factor(e)); P=sp.Poly(sp.expand(N),*v); c=P.coeffs()
    print(name,"terms",len(c),"negative",sum(1 for t in c if t<0),"denominator",sp.factor(D),flush=True); return P
a,b,c,d,e,z=sp.symbols("a b c d e z",positive=True)
def mu(T):
    g=f(T)
    for t in T: g*=t
    for t in T: g=sp.factor(sp.diff(g,t))
    return g
m2=mu((a,b)); print("mu_2",m2)
m3=mu((a,b,c)); print("mu_3",m3); signs("mu_3",m3,(a,b,c))
print("mu_3 at a=b=c=1",m3.subs({a:1,b:1,c:1}),"limit c->0 of mu_3/c",sp.factor(sp.limit(m3/c,c,0)),"limit c->oo",sp.factor(sp.limit(m3*c,c,sp.oo)))
for p in (1,2,3): signs("d/da (a^%d mu_3)"%p,sp.diff(a**p*m3,a),(a,b,c))
for p in (1,2,3): signs("-d/da (a^-%d mu_3)"%p,-sp.diff(a**-p*m3,a),(a,b,c))
signs("a^2 f_3 superadditive",(a+d)**2*f((a+d,b,c))-a*a*f((a,b,c))-d*d*f((d,b,c)),(a,b,c,d))
signs("T: c f(a,b)-ab/(a+b) f(a+b,c)",c*f((a,b))-a*b/(a+b)*f((a+b,c)),(a,b,c))
signs("T4: c f(a,b,d)+d f(a,b,c)-2ab/(a+b) f(a+b,c,d)",c*f((a,b,d))+d*f((a,b,c))-2*a*b/(a+b)*f((a+b,c,d)),(a,b,c,d))
m4=mu((a,b,c,d)); signs("mu_4",m4,(a,b,c,d))
