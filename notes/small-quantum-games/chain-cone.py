"""Exact computation for the case l = 3 of the lemma in yes-no-games-without-k4-gem-domino-proof.

Four symmetries X_u, X_a, X_b, X_v in a row, neighbours commute. Data (10 numbers):
  n(s,t) = trace of {X_u=s} meet {X_v=t}   (++, +-, -+, --)
  p0     = trace of the part where X_u and X_v form noncommuting 2x2 blocks
  Ea, Eb = traces of X_a, X_b;  E1, E2, E3 = traces of X_uX_a, X_aX_b, X_bX_v
The script computes the extreme rays of the cone given by 25 linear inequalities, by the double
description method with integers and fractions, and compares them with the 28 data vectors of the
finite strategies named in the lemma. Run: python3 chain-cone.py (a few seconds, no packages)."""
from math import gcd
from itertools import product
S=(1,-1); idx={(1,1):0,(1,-1):1,(-1,1):2,(-1,-1):3}; D=10
T=[1]*5+[0]*5
def unit(i): v=[0]*D; v[i]=1; return v
Eu=[1,1,-1,-1]+[0]*6; Ev=[1,-1,1,-1]+[0]*6; Ea,Eb,E1,E2,E3=(unit(i) for i in range(5,10))
def comb(*p): return [sum(c*v[i] for c,v in p) for i in range(D)]
H=[unit(i) for i in range(5)]
for x,y,xy in ((Eu,Ea,E1),(Ea,Eb,E2),(Eb,Ev,E3)):
    for s,t in product(S,S): H.append(comb((1,T),(s,x),(t,y),(s*t,xy)))
for a,b,c in product(S,repeat=3):   # sum sigma_i E_i <= T + 2*mass(x_u x_v = abc)
    m=[0]*D
    for s,t in product(S,S):
        if s*t==a*b*c: m[idx[s,t]]=1
    H.append(comb((1,T),(2,m),(-a,E1),(-b,E2),(-c,E3)))
def norm(v):
    g=0
    for x in v: g=gcd(g,x)
    return tuple(x//g for x in v) if g else tuple(v)
dot=lambda a,b: sum(x*y for x,y in zip(a,b))
# generators: classical, and the three kinds of strategies on the noncommuting part
G=set()
for s,t,a,b in product(S,repeat=4):
    v=[0]*D; v[idx[s,t]]=1; v[5:]=[a,b,s*a,a*b,b*t]; G.add(tuple(v))
for a,b in product(S,S):
    G.add((0,0,0,0,1,a,b,0,a*b,0)); G.add((0,0,0,0,1,0,b,a,0,0)); G.add((0,0,0,0,1,a,0,0,0,b))
print("generators",len(G),"satisfy all inequalities:",all(dot(h,g)>=0 for h in H for g in G))
# double description, starting from a simplicial cone
from fractions import Fraction as F
def inv(M):
    n=len(M); A=[[F(x) for x in r]+[F(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]),None)
        if p is None: return None
        A[c],A[p]=A[p],A[c]; q=A[c][c]; A[c]=[x/q for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]: q=A[r][c]; A[r]=[x-q*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def rank(rows):
    A=[[F(x) for x in r] for r in rows]; k=0
    for c in range(D):
        p=next((r for r in range(k,len(A)) if A[r][c]),None)
        if p is None: continue
        A[k],A[p]=A[p],A[k]
        for r in range(k+1,len(A)):
            if A[r][c]: q=A[r][c]/A[k][c]; A[r]=[x-q*y for x,y in zip(A[r],A[k])]
        k+=1
    return k
B=[]
for i,h in enumerate(H):
    if rank([H[j] for j in B]+[h])==len(B)+1: B.append(i)
    if len(B)==D: break
I=inv([H[j] for j in B]); rays=[]
for c in range(D):
    col=[I[r][c] for r in range(D)]; m=1
    for x in col: m=m*x.denominator//gcd(m,x.denominator)
    rays.append(norm([int(x*m) for x in col]))
done=list(B)
for i,h in enumerate(H):
    if i in B: continue
    val={r:dot(h,r) for r in rays}; pos=[r for r in rays if val[r]>0]; neg=[r for r in rays if val[r]<0]; zero=[r for r in rays if val[r]==0]
    act={r:frozenset(j for j in done if dot(H[j],r)==0) for r in rays}; new=[]
    for p in pos:
        for q in neg:
            c=act[p]&act[q]
            if len(c)<D-2: continue
            if any(c<=act[r] for r in rays if r!=p and r!=q): continue
            new.append(norm([val[p]*y-val[q]*x for x,y in zip(p,q)]))
    rays=list(set(pos+zero+new)); done.append(i)
print("inequalities",len(H),"| extreme rays",len(rays),"| rays that are not generators:",len(set(rays)-G))
for r in sorted(set(rays)-G)[:12]: print(r)
print("generators that are extreme:",len(set(rays)&G))
assert set(rays)==G
