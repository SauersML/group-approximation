from fractions import Fraction as F
p=[1]+[0]*48
for k in range(1,49):
    for n in range(k,49): p[n]+=p[n-k]
print("sum p 1..48",sum(p[1:]),"minus degree 1:",sum(p[1:])-48)
s=F(2)
for a in (F(1,12),F(1,72),F(1613,408240),F(167371,113374080)):
    s-=a; print(float(s))
# recompute c-series and f3 independently: exact H to weight 8
import itertools
N=8
def add(P,m,c):
    P[m]=P.get(m,0)+c
    if P[m]==0: del P[m]
def mul(A,B,shift=()):
    R={}
    for a,c in A.items():
        for b,d in B.items():
            m=tuple(sorted(a+b+shift))
            if sum(m)<=N: add(R,m,c*d)
    return R
def der(P,i):
    R={}
    for m,c in P.items():
        k=m.count(i)
        if k:
            l=list(m); l.remove(i); add(R,tuple(l),c*k)
    return R
G={1:{(i,):F(2,i) for i in range(1,N+1)}}
for d in range(2,N+1):
    # degree d part of RHS, unknown part contributes -(2E-?)...: solve via numeric linearity
    b={i:{k:der(G[k],i) for k in G} for i in range(1,2*N+1)}
    def bb(i,j,t): # degree t part of b_i b_j (b from G_k has degree k-1)
        R={}
        for k in G:
            l=t+2-k
            if l in G:
                for m,c in mul(b[i][k],b[j][l]).items(): add(R,m,c)
        return R
    R={}
    for i in range(1,N+1):
        for m,c in bb(i,i,d-1).items():
            mm=tuple(sorted(m+(i,)))
            if sum(mm)<=N: add(R,mm,c*F(i,2))
    for i in range(1,N):
        for j in range(1,N-i+1):
            for (u,v,w) in ((i,j,2),(i+j,i+j,1),(i,i+j,-2),(j,i+j,-2)):
                for m,c in bb(u,v,d-2).items():
                    mm=tuple(sorted(m+(i,j)))
                    if sum(mm)<=N: add(R,mm,c*w*F(i*j,4))
    # linear term in G_d: from (1/2) i x_i b_i^2 with b_i=2/i: i x_i*(2/i)*d_i G_d = 2 d G_d ; so (1-2d)G_d = R
    G[d]={m:c/(1-2*d) for m,c in R.items()}
print([G[k].get((1,)*k) for k in range(1,7)])
print("max coeff degree>=2:",max(c for k in range(2,N+1) for c in G[k].values()))
def f3(a,b,c):
    s,q,r=a+b+c,a*b+b*c+c*a,a*b*c
    return F(4*r*(5*s*q*q+4*s*s*r+3*q*r),45*s*((a+b)*(b+c)*(c+a))**2)
for t in ((1,2,3),(1,2,4),(1,2,5),(1,3,4)): print(t,-G[3][t]==f3(*t))
for t in ((1,2),(2,5),(3,4)): print(t,-G[2][t]==F(2*t[0]*t[1],3*(t[0]+t[1])**2))
k=6; Q={}
for (u,v,w) in ((2,4,2),(6,6,1),(2,6,-2),(4,6,-2)):
    for a in G:
        for bq in G:
            for m,c in mul(der(G[a],u),der(G[bq],v)).items(): 
                if sum(m)<=2: add(Q,m,c*w)
print("Q_24 low:",{m:str(c) for m,c in Q.items()})
