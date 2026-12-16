# Evidence only, not part of a proof. Tests the matrix identities and the bookkeeping of parameters in
# research/deep-trivial-root-words-commute-boundedly-proof.md for 4 x 4 matrices over Z/M. It does not test
# equality modulo Steinberg relators. Written by root-words-referee. Runs in a few seconds with python3.
import random, itertools
from math import gcd
d=4
random.seed(1)
def I(): return [[int(i==j) for j in range(d)] for i in range(d)]
def mul(A,B,M): return [[sum(A[i][k]*B[k][j] for k in range(d))%M for j in range(d)] for i in range(d)]
def val(w,M):
    P=[[x%M for x in r] for r in I()]
    for (i,j,t) in w:
        for r in range(d): P[r][j]=(P[r][j]+P[r][i]*t)%M
    return P
def inv(w): return [(i,j,-t) for (i,j,t) in reversed(w)]
def com(a,b): return a+b+inv(a)+inv(b)
def same(a,b,M): return val(a,M)==val(b,M)
cnt=0
def ok(c):
    global cnt; cnt+=1
    assert c
def h(i,j,a,b,M):
    u=pow(1+a*b,-1,M)
    return [(j,i,-b*u%M),(i,j,a%M),(j,i,b%M),(i,j,-a*u%M)]
def hdiag(i,j,a,b,M):
    c=[1%M]*d; u=(1+a*b)%M; c[i]=u; c[j]=pow(u,-1,M); return c
def inideal(t,g,M): return t%gcd(g,M)==0
# word level Gauss decomposition of 3.4; upper normal form is recomputed from the matrix
def nf(P,M,last):
    # parameters of a product over pairs k<l with pair `last` at the end
    pairs=[(k,l) for k in range(d) for l in range(k+1,d) if (k,l)!=last]
    pairs.sort(key=lambda p:p[1]-p[0]); pairs=pairs+([last] if last else [])
    par={p:0 for p in pairs}
    for diff in range(1,d):
        for (k,l) in pairs:
            if l-k==diff:
                cur=val([(a,b,par[(a,b)]) for (a,b) in pairs],M)
                par[(k,l)]=(P[k][l]-cur[k][l])%M
    w=[(a,b,par[(a,b)]) for (a,b) in pairs]
    assert val(w,M)==P
    return w
def gauss(word,q,M):
    J=q*q
    nm=[];hs=[];np=[]
    for (k,l,t) in word:
        assert inideal(t,J,M)
        if k<l:
            np=nf(val(np+[(k,l,t)],M),M,None)
        else:
            assert k==l+1; i=l
            w=nf(val(np,M),M,(i,i+1)); v,a=w[:-1],w[-1][2]
            u=(1+a*t)%M; ui=pow(u,-1,M); t1=t*ui%M; a1=a*ui%M
            v1=[]
            for (r,s,x) in v:   # X_(i+1,i)(-t') X_rs(x) X_(i+1,i)(t')
                new=[(r,s,x)]
                if r==i: new=[(i+1,s,-t1*x%M),(r,s,x)]
                if s==i+1: new=[(r,s,x),(r,i,x*t1%M)]
                for (y,z,_) in new: assert y<z and (y,z)!=(i,i+1)
                ok(same([(i+1,i,-t1),(r,s,x),(i+1,i,t1)],new,M)); v1+=new
            c=hdiag(i,i+1,a,t,M)
            v2=[(r,s,pow(c[r],-1,M)*c[s]*x%M) for (r,s,x) in v1]
            H=h(i,i+1,a,t,M)
            ok(same(v1+H,H+v2,M))
            t2=t1
            for (ii,aa,bb) in reversed(hs):
                cc=hdiag(ii,ii+1,aa,bb,M); t2=cc[i+1]*pow(cc[i],-1,M)*t2%M
            nm=nm+[(i+1,i,t2)]; hs=hs+[(i,a,t)]
            np=nf(val(v2+[(i,i+1,a1)],M),M,None)
            for z in nm+v1+v2+np: assert inideal(z[2],J,M)
    full=list(nm)
    for (i,a,b) in hs: full+=h(i,i+1,a,b,M)
    full+=np
    ok(same(full,word,M))
    return nm,hs,np
def deep(k,l,t,s_exp,q,M):
    if k<l: return [(k,l,t)]
    m=k-l; s=t//q**(2*(m-1)); assert s*q**(2*(m-1))==t and s%(q*q)==0
    w=[(l+1,l,s)]
    for r in range(l+2,k+1): w=com([(r,r-1,q*q)],w)
    ok(same(w,[(k,l,t)],M)); return w
for q,M in [(2,2**9),(2,2**4),(3,3**8),(6,2**8*3**7),(6,2**9),(4,2**15),(2,1),(12,2**5*3**9)]:
    for _ in range(60):
        r=lambda g: g*random.randrange(0,max(1,M))
        i,j,p=random.sample(range(d),3); a,b,s,t=r(q),r(q),r(q),r(q)
        ok(same([(i,j,a),(i,p,s),(j,p,t),(i,j,-a)],[(i,p,s+a*t),(j,p,t)],M))
        ok(same([(i,j,a),(p,i,s),(p,j,t),(i,j,-a)],[(p,i,s),(p,j,t-s*a)],M))
        H=h(i,j,a,b,M); c=hdiag(i,j,a,b,M); ui=pow(1+a*b,-1,M)
        ok(val(H,M)==[[c[x] if x==y else 0 for y in range(d)] for x in range(d)])
        ok(same([(i,j,a),(j,i,b)],[(j,i,b*ui)]+H+[(i,j,a*ui)],M))
        for k,l in itertools.permutations(range(d),2):
            x=r(q*q); ok(same(H+[(k,l,x)]+inv(H),[(k,l,c[k]*pow(c[l],-1,M)*x)],M))
        word=[]
        for _ in range(4):
            k,l=random.sample(range(d),2); word+=deep(k,l,r(q**(2*(d-1))),0,q,M)
        gauss(word,q,M)
        # words of value 1: w w^-1 with the inverse written through another route
        k,l=random.sample(range(d),2); x=r(q**6); y=r(q**6)
        w1=deep(k,l,x,0,q,M)+deep(k,l,y,0,q,M)+deep(k,l,-x-y,0,q,M)
        nm,hs,np=gauss(w1,q,M)
        ok(val(nm,M)==val([],M)); ok(all(z[2]%M==0 for z in np))
        tot=[1%M]*d
        for (ii,aa,bb) in hs:
            cc=hdiag(ii,ii+1,aa,bb,M); tot=[X*Y%M for X,Y in zip(tot,cc)]
        ok(tot==[1%M]*d)
print("all passed", cnt)
