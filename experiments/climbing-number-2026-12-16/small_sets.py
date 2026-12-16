# smallest (rises)/(falls) of a function h along u and l, over all weak orders on a finite SL_2(Z)-set (exact, subset DP)
from fractions import Fraction as Fr
from math import gcd
import time,sys
def vec(N): return [(x,y) for x in range(N) for y in range(N) if gcd(gcd(x,y),N)==1]
def acts(N,proj):
    V=vec(N)
    if proj:
        U=[t for t in range(N) if gcd(t,N)==1]; rep=lambda v:min(((t*v[0])%N,(t*v[1])%N) for t in U)
    else: rep=lambda v:v
    P=sorted({rep(v) for v in V}); ix={v:i for i,v in enumerate(P)}
    return len(P),[ix[rep(((x+y)%N,y))] for x,y in P],[ix[rep((x,(x+y)%N))] for x,y in P]
def best(n,perms):
    w=[[0]*n for _ in range(n)]
    for p in perms:
        for x in range(n):
            if p[x]!=x: w[x][p[x]]+=1
    full=(1<<n)-1; lam=Fr(1)
    while True:
        a,b=lam.numerator,lam.denominator      # minimise b*up - a*down
        c=[[0]*(1<<n) for _ in range(n)]
        for y in range(n):
            cy=c[y]; d=[b*w[x][y]-a*w[y][x] for x in range(n)]
            for S in range(1,1<<n):
                lo=S&-S; cy[S]=cy[S^lo]+d[lo.bit_length()-1]
        INF=10**9; f=[INF]*(1<<n); f[0]=0; ch=[0]*(1<<n)
        for S in range(1<<n):
            R=full^S; base=f[S]
            if base==INF or not R: continue
            cost={0:0}; bits=[i for i in range(n) if R>>i&1]; items=[(0,0)]
            for i in bits:
                ci=c[i][S]; items+=[(T|1<<i,s+ci) for T,s in items]
            for T,s in items[1:]:
                if base+s<f[S|T]: f[S|T]=base+s; ch[S|T]=T
        if f[full]>=0: return lam
        S=full; cl=[]
        while S: cl.append(ch[S]); S^=ch[S]
        cl.reverse(); lev={}
        for i,T in enumerate(cl):
            for x in range(n):
                if T>>x&1: lev[x]=i
        up=sum(lev[p[x]]>lev[x] for p in perms for x in range(n)); dn=sum(lev[p[x]]<lev[x] for p in perms for x in range(n))
        lam=Fr(up,dn)
t0=time.time()
print('check, one circle of 7 steps:',best(7,[[(i+1)%7 for i in range(7)]]))
for name,N,proj in [('vectors mod 2',2,0),('vectors mod 3',3,0)]+[('lines mod %d'%N,N,1) for N in (3,4,5,6,7,8,9,11)]+[('vectors mod 4',4,0)]:
    n,u,l=acts(N,proj)
    if n>12 or time.time()-t0>14: print(name,n,'skipped'); continue
    print(name,'points',n,'min rises/falls',best(n,[u,l]),'%.1fs'%(time.time()-t0)); sys.stdout.flush()
