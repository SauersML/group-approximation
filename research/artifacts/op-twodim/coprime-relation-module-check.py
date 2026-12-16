# Checks for the D2 / relation gap notes. Pure Python, exact arithmetic.
import sys, time
from math import gcd
t0=time.time()
# ---------- 1. coprime pairs: v = N_x - Delta(1+l N_b)u generates I = (N_x, u), tested in finite quotients of G_{p,q}
# G -> permutation groups: x = a pq-cycle type element, t any permutation such that [x^p, t x^q t^-1] = 1.
import random
def mul(f,g): return tuple(g[i] for i in f)          # left-to-right product: first f, then g
def inv(f):
    r=[0]*len(f)
    for i,j in enumerate(f): r[j]=i
    return tuple(r)
def pw(f,n):
    r=tuple(range(len(f)))
    for _ in range(n): r=mul(r,f)
    return r
def closure(gens,cap):
    e=tuple(range(len(gens[0]))); L=[e]; ix={e:0}
    for g in L:
        for s in gens:
            h=mul(g,s)
            if h not in ix:
                ix[h]=len(L); L.append(h)
                if len(L)>cap: return None
    return L,ix
def add(a,b,c=1):
    r=dict(a)
    for g,k in b.items():
        r[g]=r.get(g,0)+c*k
        if not r[g]: del r[g]
    return r
def rmul(a,b):
    r={}
    for g,k in a.items():
        for h,l in b.items():
            m=mul(g,h); r[m]=r.get(m,0)+k*l
    return {g:k for g,k in r.items() if k}
def rank_mod(rows,P):
    rows=[dict(r) for r in rows]; piv={}
    rk=0
    for r in rows:
        r={k:v%P for k,v in r.items() if v%P}
        while r:
            k=min(r)
            if k in piv:
                q=piv[k]; c=r[k]
                for kk,vv in q.items():
                    nv=(r.get(kk,0)-c*vv)%P
                    if nv: r[kk]=nv
                    else: r.pop(kk,None)
            else:
                c=pow(r[k],P-2,P); piv[k]={kk:vv*c%P for kk,vv in r.items()}; rk+=1; break
    return rk
random.seed(5); tests=0
for p,q in ((3,2),(2,3),(5,2),(3,4),(4,3)):
    done=0; tries=0
    while done<3 and tries<4000:
        tries+=1
        n=p+q+random.randint(0,2) if gcd(p,q)==1 else p*q
        # x: a p-cycle times a q-cycle on disjoint points has order pq
        perm=list(range(n)); random.shuffle(perm); c1=perm[:p]; c2=perm[p:p+q]
        x=list(range(n))
        for c in (c1,c2):
            for i,j in zip(c,c[1:]+c[:1]): x[i]=j
        x=tuple(x); t=list(range(n)); random.shuffle(t); t=tuple(t)
        a=pw(x,p); b=mul(mul(t,pw(x,q)),inv(t))
        if mul(a,b)!=mul(b,a): continue
        C=closure([x,t],400)
        if not C or len(C[0])<2*p*q: continue
        G,ix=C; e=G[0]
        Nx={}; 
        for i in range(p*q): Nx=add(Nx,{pw(x,i):1})
        Xp={}; Xq={}; Nb={}
        for i in range(p): Xp=add(Xp,{pw(x,i):1}); Nb=add(Nb,{pw(b,i):1})
        for i in range(q): Xq=add(Xq,{pw(x,i):1})
        u=add(rmul(add({e:1},{b:1},-1),Xp), rmul(rmul(add({a:1},{e:1},-1),{t:1}),Xq))
        D={}
        for i in range(q-1):
            for j in range(q-1-i): D=add(D,{mul(pw(a,i),pw(b,j)):1})
        l=next(k for k in range(q) if (k*p+1)%q==0) if q>1 else 0
        E=rmul(D,add({e:1},Nb,l)); v=add(Nx,rmul(E,u),-1)
        tr=lambda w:[{ix[mul(g,h)]:k for h,k in w.items()} for g in G]
        ok=all(rank_mod(tr(v),P)==rank_mod(tr(Nx)+tr(u),P) for P in (2,3,5,7,101))
        tests+=1; done+=1
        print("p,q",p,q,"quotient order",len(G),"same rank mod 2,3,5,7,101:",ok); assert ok
print("coprime tests",tests,f"{time.time()-t0:.1f}s")
