# Referee's own check of the one-crossing lemma, equality cases, and random G_d-sets with fixed points.
from fractions import Fraction as Fr
from itertools import product, combinations_with_replacement
from random import Random
rnd=Random(7)
def consts(d):
    k=(d-1)//2; K=d//2; c=Fr(k,7*k+4); return c,(1+c)*K/2,K
def RF(I,O):
    d=len(I); R=F=0
    for j in range(d):
        for l in range(d):
            if j!=l:
                if O[l]>I[j]: R+=1
                elif O[l]<I[j]: F+=1
    return R,F
def case(I,O,K):
    d=len(I); R,F=RF(I,O)
    if R==F==0 and all(a==b for a,b in zip(I,O)): return 1
    mi=[j for j in range(d) if I[j]<O[j]]; ze=[j for j in range(d) if I[j]==O[j]]
    if ze or R+F!=d*(d-1) or len(mi) not in (K,K+1): return 0
    rises={(j,l) for j in range(d) for l in range(d) if j!=l and O[l]>I[j]}
    for a in mi:
        for b in mi:
            if a<b:
                if ((a,b) in rises)==((b,a) in rises): return 0
                rises.discard((a,b)); rises.discard((b,a))
    return 0 if rises else 2
def test(I,O,d,c,la,K):
    R,F=RF(I,O); D=sum((a>b)-(a<b) for a,b in zip(I,O))
    v=R-c*F+la*D
    assert v>=0,(I,O,v)
    q=case(I,O,K); assert (v==0)==(q>0),(I,O,v,q)
    return v,q
def surj(w): return set(w)==set(range(max(w)+1))
for d in (3,4):
    c,la,K=consts(d); n=0; eq=[0,0,0]; lev=2*d
    # d=3: every weak order of six numbers. d=4: every weak order of eight numbers up to renaming the streets.
    if d==3:
        it=(w for w in product(range(6),repeat=6) if surj(w))
        for w in it:
            v,q=test(w[:3],w[3:],d,c,la,K); n+=1; eq[q]+=1
    else:
        # vectors of 4 streets (i,o) as a multiset, levels 0..m-1 all used
        for m in range(1,9):
            S=[(a,b) for a in range(m) for b in range(m)]
            for T in combinations_with_replacement(S,4):
                if len({x for t in T for x in t})==m:
                    v,q=test([t[0] for t in T],[t[1] for t in T],d,c,la,K); n+=1; eq[q]+=1
    print('d',d,'c',c,'checked',n,'nonequality/flat/second case',eq)
for d in (4,5,6,7):
    c,la,K=consts(d); eq=[0,0,0]; mn=None
    for t in range(9000):
        m=rnd.choice((2,3,4,6,10,40)); I=[rnd.randrange(m) for _ in range(d)]; O=[rnd.randrange(m) for _ in range(d)]
        if t%3==0:   # near the second equality case, then disturbed
            a=0;b=100; p=d-rnd.choice((K,K+1)); I=[b]*p; O=[a]*p
            pts=sorted(rnd.sample(range(1,100),2*(d-p)))
            for i in range(d-p): I.append(pts[2*i]); O.append(pts[2*i+1])
            if t%2:
                j=rnd.randrange(d); I[j]=rnd.choice(I+O)
        v,q=test(I,O,d,c,la,K); eq[q]+=1
    print('d',d,'random, nonequality/flat/second case',eq)
# random finite G_d-sets: r of order dividing d with short cycles allowed, s an involution with fixed points, h with ties
for d in (3,4,5,6):
    c,la,K=consts(d); best=None
    divs=[e for e in range(1,d+1) if d%e==0]
    for t in range(250):
        n=rnd.randrange(6,40); r=list(range(n)); i=0
        while i<n:
            e=rnd.choice([x for x in divs if x<=n-i]); 
            for a in range(e): r[i+a]=i+(a+1)%e
            i+=e
        p=list(range(n)); rnd.shuffle(p); s=list(range(n))
        for a in range(0,n-1,2):
            if rnd.random()<.8: s[p[a]]=p[a+1]; s[p[a+1]]=p[a]
        h=[rnd.randrange(rnd.choice((2,5,100))) for _ in range(n)]
        def cnt():
            R=F=0
            for x in range(n):
                y=x
                for m in range(1,d):
                    y=r[y]; w=h[s[y]]
                    R+=w>h[x]; F+=w<h[x]
            return R,F
        for step in range(12):   # crude descent
            R,F=cnt(); assert F==0 and R==0 or R>c*F,(d,R,F)
            if F and (best is None or Fr(R,F)<best): best=Fr(R,F)
            x=rnd.randrange(n); old=h[x]; h[x]=rnd.choice(h)
            R2,F2=cnt()
            if F2==0 or (F and R2*F>R*F2): h[x]=old
    print('G_%d-sets: strict inequality always, least ratio seen'%d,best,'~%.3f'%float(best),'bound',c)
