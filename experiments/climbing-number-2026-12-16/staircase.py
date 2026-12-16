# Z/2 * Z/d = <s,r>, moves s r^k (0<k<d). At a crossing of d streets: i_j = h(y_j), o_j = h(s y_j); a step goes i_j -> o_k, k != j.
# (1) local inequality  rises - c*falls + lam*sum sgn(i_j-o_j) >= 0  for all weak orders of the 2d values (d=3,4), at random for d=5..8
# (2) explicit finite sets whose ratio rises/falls tends to c = k/(7k+4), k = (d-1)//2
from fractions import Fraction as F
from random import Random
import sys
rnd=Random(1)
def const(d):
    k=(d-1)//2; c=F(k,7*k+4); K=d//2; return c,(1+c)*K/2      # lam=(1+c)*floor(d/2)/2
def val(w,d,c,lam):
    i,o=w[:d],w[d:]; up=dn=0
    for j in range(d):
        for k in range(d):
            if j!=k: up+=o[k]>i[j]; dn+=o[k]<i[j]
    return up-c*dn+lam*sum((i[j]>o[j])-(i[j]<o[j]) for j in range(d))
def weak(n):       # all weak orders of n labelled things, as level vectors
    from itertools import combinations
    def rec(rest,l,w):
        if not rest: yield tuple(w); return
        for a in range(1,len(rest)+1):
            for T in combinations(rest,a):
                for t in T: w[t]=l
                yield from rec([x for x in rest if x not in T],l+1,w)
    yield from rec(list(range(n)),0,[0]*n)
for d in (3,4):
    c,lam=const(d); D=c.denominator*2; n=0; m=None
    ci,li=int(c*D),lam*D; assert li.denominator==1; li=int(li)
    for w in (weak(2*d) if 'all' in sys.argv else ()):
        i,o=w[:d],w[d:]; up=dn=0
        for j in range(d):
            a=i[j]
            for k in range(d):
                if j!=k:
                    b=o[k]
                    if b>a: up+=1
                    elif b<a: dn+=1
        v=D*up-ci*dn+li*sum((i[j]>o[j])-(i[j]<o[j]) for j in range(d)); n+=1
        if m is None or v<m: m=v
    print('d',d,'c',c,'weak orders',n,'minimum',m) if n else None; sys.stdout.flush()
for d in (5,6,7,8):
    c,lam=const(d); m=min(val([rnd.randrange(rnd.choice((2,3,5,20))) for _ in range(2*d)],d,c,lam) for _ in range(6000)); print('d',d,'c',c,'random minimum',m)
def tower(d,n):
    V=[];st=[]
    def street(I): st.append([I,None,None]); return len(st)-1
    def crossing(pl,mi):
        v=len(V); V.append(d)
        for k,e in enumerate(pl): st[e][1]=(v,k)
        for k,e in enumerate(mi): st[e][2]=(v,len(pl)+k)
        assert len(pl)+len(mi)==d
    a=d//2; b=d-a                         # d even: a->a ; d odd: a plus -> b minus, then b plus -> a minus
    plan=[(a,b),(b,a)]*n if d%2 else [(a,a)]*n
    M=1
    for p,q in plan: M*=p
    cop=d if d%2 else 1                   # enough copies to close up
    src=[];snk=[]
    for _ in range(cop):
        I=(F(0),F(1)); lev={I:[street(I) for _ in range(M)]}; src+=lev[I]
        for p,q in plan:
            new={}
            for (x,y),es in lev.items():
                w=(y-x)/(2*q+1); subs=[(x+(2*t+1)*w,x+(2*t+2)*w) for t in range(q)]
                for J in subs: new[J]=[]
                for g in range(0,len(es),p):
                    ch=[street(J) for J in subs]
                    for J,e in zip(subs,ch): new[J].append(e)
                    crossing(es[g:g+p],ch)
            lev=new
        for es in lev.values(): snk+=es
    assert len(src)==len(snk)
    while snk:
        if d%2: crossing([snk.pop() for _ in range(a)],[src.pop() for _ in range(b)]); crossing([snk.pop() for _ in range(b)],[src.pop() for _ in range(a)])
        else: crossing([snk.pop() for _ in range(a)],[src.pop() for _ in range(a)])
    s={};h={}
    for (lo,hi),p,q in st: s[p]=q;s[q]=p;h[p]=hi;h[q]=lo
    P=[(v,k) for v in range(len(V)) for k in range(d)]; assert sorted(s)==P
    up=dn=0
    for v,k in P:
        for t in range(1,d):
            y=s[(v,(k+t)%d)]; up+=h[y]>h[(v,k)]; dn+=h[y]<h[(v,k)]
    return len(P),up,dn
for d,ns in ((3,(1,3,5,8)),(4,(1,3,6,9)),(5,(1,2,3)),(6,(1,3,5)),(7,(1,2))):
    c,_=const(d)
    for n in ns:
        N,up,dn=tower(d,n); print('d',d,'rounds',n,'points',N,'rises/falls %.4f'%(up/dn),'limit',c,'= %.4f'%c,'above limit',up>c*dn); sys.stdout.flush()
