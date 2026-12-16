# SL_2(Z), s of order 4. A street e at a crossing has 4 values (i, o+, i', o-) = h at y, sy, s^2 y, s^3 y.
# steps at a crossing with streets 1,2,3 in the order of r:  i_j -> o+_(j+1), i_j -> o-_(j-1), i'_j -> o-_(j+1), i'_j -> o+_(j-1)
# type = order pattern of the 4 values. Other end of the street: pattern rotated by one place (up to a shift by two).
from itertools import permutations
from fractions import Fraction as F
import sys
pats=list(permutations(range(4)))            # p[pos]=rank, pos 0:i 1:o+ 2:i' 3:o-
steps=[]
for j in range(3):
    a,b=(j+1)%3,(j-1)%3
    steps+=[((j,0),(a,1)),((j,0),(b,3)),((j,2),(a,3)),((j,2),(b,1))]
def cost(ps):   # least number of rises over all merges of three chains
    inv=[[p.index(r) for r in range(4)] for p in ps]   # inv[j][rank]=pos
    best={(0,0,0):0}
    after={}
    # placing element x (from low to high): counts rises = steps from an already placed (lower) value to x
    pre={}
    for (f,t) in steps: pre.setdefault(t,[]).append(f)
    for n in range(12):
        new={}
        for st,c in best.items():
            for j in range(3):
                if st[j]<4:
                    x=(j,inv[j][st[j]]); c2=c+sum(1 for f in pre.get(x,[]) if ps[f[0]][f[1]]<st[f[0]])
                    k=list(st);k[j]+=1;k=tuple(k)
                    if new.get(k,99)>c2:new[k]=c2
        best=new
    return best[(4,4,4)]
rot=lambda p:(p[1],p[2],p[3],p[0])
orb={};names=[]
for p in pats:
    if p in orb: continue
    q=p;n=len(names);names.append(p)
    for s in (1,-1,1,-1): orb[q]=(n,s); q=rot(q)
cols={}
for a in pats:
    for b in pats:
        for c in pats:
            v=[0]*6
            for p in (a,b,c): n,s=orb[p]; v[n]+=s
            v=tuple(v); k=cost((a,b,c))
            if v not in cols or cols[v][0]>k: cols[v]=(k,(a,b,c))
print('different balance vectors',len(cols))
# minimise average rises, sum x=1, sum x*v=0  (exact simplex, big M, Bland)
C=list(cols); m=7
A=[(1,)+v for v in C]; cst=[F(cols[v][0]) for v in C]
M=F(1000); basis=[-i-1 for i in range(m)]; Binv=[[F(int(i==j)) for j in range(m)] for i in range(m)]; xb=[F(1)]+[F(0)]*6
cb=lambda k: M if k<0 else cst[k]
it=0
while True:
    it+=1
    y=[sum(cb(basis[i])*Binv[i][j] for i in range(m)) for j in range(m)]
    ent=None
    for k,a in enumerate(A):
        if cst[k]-sum(y[j]*a[j] for j in range(m))<0: ent=k;break
    if ent is None: break
    d=[sum(Binv[i][j]*A[ent][j] for j in range(m)) for i in range(m)]
    r=[(xb[i]/d[i],basis[i],i) for i in range(m) if d[i]>0]
    # artificial variables at zero may also leave through negative pivots
    neg=[i for i in range(m) if d[i]!=0 and basis[i]<0 and xb[i]==0]
    i0=neg[0] if neg else min(r)[2]
    pv=d[i0]; Binv[i0]=[z/pv for z in Binv[i0]]; xb[i0]/=pv
    for i in range(m):
        if i!=i0 and d[i]!=0:
            q=d[i]; Binv[i]=[u-q*w for u,w in zip(Binv[i],Binv[i0])]; xb[i]-=q*xb[i0]
    basis[i0]=ent
R=sum(cb(basis[i])*xb[i] for i in range(m))
print('iterations',it,'least average rises per 12 steps',R,'ratio',R/(12-R))
print('potential (constant, six orbits):',y); print('orbit representatives (ranks of i,o+,i\',o-):',names)
for i in range(m):
    if basis[i]>=0 and xb[i]>0: print(xb[i],C[basis[i]],cols[C[basis[i]]])
