# Referee's own small towers: explicit s, r, h for d = 3, 4, 5; relations, every step counted, against the formula of the proof.
from fractions import Fraction as Fr
def build(d,N):
    K=d//2; types=[(K,K)]*N if d%2==0 else [(K,K+1),(K+1,K)]*N
    M=1
    for p,q in types: M*=p
    places=[]     # list of crossings; each a list of (street id, sign)
    val=[]        # street -> (lo,hi)
    minusfree=[];plusfree=[];main=0
    for copy in range(d):
        cur=[]
        for _ in range(M): val.append((Fr(0),Fr(1))); cur.append(len(val)-1)
        minusfree+=cur
        for p,q in types:
            by={}
            for e in cur: by.setdefault(val[e],[]).append(e)
            cur=[]
            for (a,b),L in by.items():
                assert len(L)%p==0
                w=(b-a)/(2*q+1)
                for g in range(0,len(L),p):
                    kids=[]
                    for t in range(q): val.append((a+(2*t+1)*w,a+(2*t+2)*w)); kids.append(len(val)-1)
                    places.append([(e,1) for e in L[g:g+p]]+[(e,-1) for e in kids]); cur+=kids; main+=1
        assert len(cur)==M; plusfree+=cur
    free=[(e,-1) for e in minusfree]+[(e,1) for e in plusfree]
    free.sort()   # a careless closing, on purpose
    assert len(free)==2*d*M
    for g in range(0,len(free),d): places.append(free[g:g+d])
    pt={}
    for v,L in enumerate(places):
        for j,(e,sg) in enumerate(L): assert (e,sg) not in pt; pt[e,sg]=v*d+j
    n=len(places)*d; s=[None]*n; h=[None]*n
    for e,(a,b) in enumerate(val): x,y=pt[e,1],pt[e,-1]; s[x]=y; s[y]=x; h[x]=b; h[y]=a
    r=[v*d+(j+1)%d for v in range(len(places)) for j in range(d)]
    assert sorted(s)==list(range(n)) and all(s[s[x]]==x for x in range(n))
    R=F=0; perv=[0]*len(places)
    for x in range(n):
        y=x
        for m in range(1,d):
            y=r[y]
            if h[s[y]]>h[x]: R+=1; perv[x//d]+=1
            elif h[s[y]]<h[x]: F+=1
        assert r[y]==x
    return M,main,len(places),n,R,F,sum(perv[:main])
for d,Ns in ((3,(1,2,4,7)),(4,(1,2,6)),(5,(1,2))):
    for N in Ns:
        K=d//2; k=(d-1)//2; M,main,V,n,R,F,Rm=build(d,N)
        want=d*N*(M//K)*(K*(K-1)//2) if d%2==0 else d*N*(M//K)*K*K
        print('d',d,'N',N,'M',M,'crossings',V,'of them closing',V-main,'points',n,'rises',R,'falls',F,'ratio %.4f'%(R/F),'bound %.4f'%(k/(7*k+4)),'| rises inside layers',Rm,'formula',want)
        assert Rm==want and R*(7*k+4)>k*F and V-main==2*M
