"""Exact checks (rational matrices) of the identities for factorizations of a central cubic / quartic over a noncommutative ring."""
import random
from fractions import Fraction as F
def mul(A,B): n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def add(A,B,s=1): return [[x+s*y for x,y in zip(r,t)] for r,t in zip(A,B)]
def sc(c,n): return [[F(c) if i==j else F(0) for j in range(n)] for i in range(n)]
def inv(A):
    n=len(A); M=[r[:]+e for r,e in zip(A,sc(1,n))]
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return None
        M[i],M[p]=M[p],M[i]; d=M[i][i]; M[i]=[x/d for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0: q=M[r][i]; M[r]=[x-q*y for x,y in zip(M[r],M[i])]
    return [r[n:] for r in M]
def comp(c):                     # companion matrix of x^n - ... with low coefficients c[0..n-1]
    n=len(c); return [[F(-c[i]) if j==n-1 else F(1 if i==j+1 else 0) for j in range(n)] for i in range(n)]
rnd=random.Random(5); R=lambda n:[[F(rnd.randint(-3,3)) for _ in range(n)] for _ in range(n)]
def two(n,blocks):               # a1, a2 with f=(..)(x-a2)(x-a1), size n*blocks
    while True:
        c=[rnd.randint(-3,3) for _ in range(n)]; N=n*blocks; a=[[F(0)]*N for _ in range(N)]; C=comp(c)
        for b in range(blocks):
            for i in range(n):
                for j in range(n): a[b*n+i][b*n+j]=C[i][j]
        P=R(N); Q=inv(P)
        if Q is None: continue
        a1=a; ap=mul(mul(P,a),Q); u=add(ap,a1,-1); v=inv(u)
        if v is None: continue
        return c,a1,mul(mul(u,ap),v),N
ok3=ok4=0
for _ in range(12):
    c,a1,a2,N=two(3,rnd.choice([1,2])); s=-c[2]; t=-c[0]; e=c[1]; a3=add(sc(s,N),add(a1,a2),-1)
    C=add(mul(a1,a2),mul(a2,a1),-1); C3=mul(C,mul(C,C))
    assert mul(a3,mul(a2,a1))==sc(t,N)
    assert add(add(mul(a1,a1),mul(a1,a2)),mul(a2,a2))==add([[s*x for x in r] for r in add(a1,a2)],sc(e,N),-1)
    assert mul(C,a1)==mul(a2,C) and mul(C,a2)==mul(a3,C) and mul(C,a3)==mul(a1,C) and mul(C3,a1)==mul(a1,C3)
    assert mul(a2,mul(a1,a2))==add([[s*x for x in r] for r in mul(a2,a1)],add(mul(a2,mul(a1,a1)),sc(t,N)),-1); ok3+=C!=sc(0,N)
for _ in range(10):
    c,a1,a2,N=two(4,rnd.choice([1,2])); s=-c[3]; e=c[2]; q=-c[1]; t=c[0]; b=add(a1,a2); g=mul(a2,a1)
    d=add(mul(b,b),[[s*x for x in r] for r in b],-1)
    assert mul(d,g)==mul(g,d) and mul(d,b)==mul(b,d)
    ed=add(sc(e,N),d); assert mul(g,g)==add(mul(ed,g),sc(t,N),-1)
    assert add(mul(b,g),mul(g,b))==add(add([[s*x for x in r] for r in g],mul(ed,b)),sc(q,N),-1); ok4+=mul(b,g)!=mul(g,b)
print("cubic identities ok, noncommuting cases:",ok3,"of 12; quartic identities ok, noncommuting cases:",ok4,"of 10")
