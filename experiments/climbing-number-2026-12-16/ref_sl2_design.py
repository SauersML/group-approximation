# The family of trees and chains that shows kappa(SL_2(Z),{u,l}) <= 1/23. Exact integers; everything is invariant under translation of x.
# d = small distance: all positions are multiplied by W = 16 L^2, delta = W/(8L) = 2L, eta below.
import sys
from random import Random
from fractions import Fraction as Fr
rnd=Random(3)
def steps(P):                      # P = three places (i, o+, i', o-); the 12 steps of u = s r and l = s^-1 r^-1
    R=F=0
    for j in range(3):
        a,b=P[(j+1)%3],P[(j-1)%3]; i,_,i2,_=P[j]
        for x,y in ((i,a[1]),(i,b[3]),(i2,a[3]),(i2,b[1])): R+=y>x; F+=y<x
    return R,F
C=lambda c:(c[3],c[2],c[1],c[0]); Ee=lambda c:(c[1],c[0],c[3],c[2])     # upper end of a falling street, two ways to place it
Dd=lambda c:(c[0],c[3],c[2],c[1]); Ff=lambda c:(c[2],c[1],c[0],c[3])    # lower end, two ways
A=lambda a:(a[0],a[1],a[3],a[2]); B=lambda b:(b[2],b[0],b[1],b[3])      # the two ends of a street of a chain
def tree(L,al,x,Om,W):             # al[1..L-1] increasing; returns q[1..L+1], p[0..L], leaves, nodes
    b=L+1; a=b**al[1]; p=[x]+[x+i*a for i in range(1,L)]+[Om]; q=[None]*(L+2)
    q[1]=-Om; q[L]=x-a; q[L+1]=x
    for i in range(2,L): q[i]=p[i]-b**al[L+1-i]
    p=[W*t for t in p]; q=[None]+[W*t for t in q[1:]]; de=W//(8*L)
    leaf=[None]+[(q[i]-de,q[i+1]-2*de,p[i-1]+2*de,p[i]+de) for i in range(1,L+1)]
    node=[None]+[(q[i]-3*de//2,x*W-de-i*de//(2*L),p[i-1]+3*de//2,p[L]+(2*L+1-i)*de) for i in range(1,L)]+[leaf[L]]
    return q,p,leaf,node
def chain(q,p,cs,W,L):             # cs: leaves, ordered from high to low middle; returns True if all absorbing crossings have 12 falls
    n=len(cs); de=W//(8*L); et=Fr(de,4*n+8)
    a3=[Fr(cs[0][2]+p,2)]+[Fr(cs[t][1]+cs[t+1][2],2) for t in range(n-1)]+[Fr(cs[-1][1]+q+de,2)]
    e=[(q+t*et,q+(2*n+1-t)*et,a3[t],p+t*et) for t in range(n+1)]
    return all(steps((A(e[t]),B(e[t-1]),C(cs[t-1])))==(0,12) for t in range(1,n+1))
def run(L,G,full):
    W=16*L*L; H=sum(G)+1; Om=(L+1)**(H+3)
    def alphas(d):                 # d[1..L-1]: al[j+1]-al[j]=d[j], al[L-1]=d[L-1]+shift
        al=[None]*L; al[L-1]=d[L-1]+sum(G[:-1])
        for j in range(L-2,0,-1): al[j]=al[j+1]-d[j]
        return al
    def alltypes():
        import itertools
        for t in itertools.product(*[range(1,g+1) for g in G]): yield (None,)+t
    ntypes=1
    for g in G: ntypes*=g
    types=list(alltypes()) if full else [(None,)+tuple(rnd.randint(1,g) for g in G) for _ in range(60)]
    for d in types:
        q,p,leaf,node=tree(L,alphas(d),0,Om,W)
        assert q[1:]==sorted(q[1:]) and p==sorted(p)
        for i in range(1,L): assert steps((Dd(leaf[i]),Ee(node[i]),Ff(node[i+1])))==(1,11)
        if L==3: assert steps((Dd(leaf[1]),Dd(leaf[3]),Ff(leaf[2])))==(3,9)      # three leaves can start at one crossing
    # chains of kind i: vary d[j], j=max(1,L-i), in steps of s=1+d[1]+..+d[j-1]; p_i (or q_L) and the other d are fixed
    dens=Fr(0); lens=[]
    for i in range(1,L+1):
        j=max(1,L-i); seen=set(); nc=Fr(0)
        for d in types:
            s=1+sum(d[1:j]); key=(d[1:j],(d[j]-1)%s,d[j+1:])
            nc+=Fr(1,len(range((d[j]-1)%s+1,G[j-1]+1,s)))
            if key in seen: continue
            seen.add(key); cs=[]
            for v in range((d[j]-1)%s+1,G[j-1]+1,s):
                e=d[:j]+(v,)+d[j+1:]; al=alphas(e); a=(L+1)**al[1]
                x=-i*a if i<L else a                                         # so that p_i = 0, or q_L = 0
                q,p,leaf,_=tree(L,al,x,Om,W); cs.append((leaf[i],q[i],p[i]))
            assert len({c[1:] for c in cs})==1                                 # the same (q_i, p_i) for all trees of the chain
            cs.sort(key=lambda c:-c[0][1]); assert chain(cs[0][1],cs[0][2],[c[0] for c in cs],W,L)
        lens.append(float(len(types)/nc)); dens+=nc/len(types)
    # per tree: rises <= start + 12 closing crossings * 2 dens/3; for L=3 start at one crossing with 3 rises, else count a free root
    up=(3 if L==3 else L-1+4)+8*dens; dn=9+36 if L==3 else 11*(L-1)+12*L
    print('L',L,'G',G,'types of trees',len(types),'of',ntypes,'mean chain lengths',['%.1f'%t for t in lens],'ratio <= %.4f = 1/%.2f'%(up/dn,dn/up),'(limit for long chains and one free root per tree: %s)'%(Fr(L-1+4,11*(L-1)+12*L))); sys.stdout.flush()
if len(sys.argv)>1: run(3,(32,500),True)
else: run(2,(60,),True); run(3,(6,40),True); run(4,(3,8,40),True); run(5,(3,10,40,100),False); run(8,(3,4,5,6,7,8,9),False); run(12,(2,)*11,False)
