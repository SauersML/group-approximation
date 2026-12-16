# Conditions (A1), (A2), (A3) of arXiv:2612.00660 for the two words sigma_Gamma (k=3) and sigma_1 (k=5), n=2. Pure Python.
import time
t0=time.time()
def parse(s):
    w=[]
    for tok in s.split():
        g=tok[0]; e=int(tok[1:]) if len(tok)>1 else 1
        w+=[(g,1 if e>0 else -1)]*abs(e)
    return w
W={"Gamma":("u2 h u-1 h-1 u-1 h u2 h-2 u-1 h-1 u-1 h",3,48),"G1":("u2 h-1 u h-1 u-1 h2 u-1 h u-1 h u-1 h u h-2",5,240)}
def coset(rels,cap=600000):
    # Todd-Coxeter over the trivial subgroup, HLT with coincidences. letters 0:h 1:h^-1 2:u 3:u^-1
    T=[[None]*4]; par=[0]; inv=[1,0,3,2]; 
    def f(c):
        while par[c]!=c: par[c]=par[par[c]]; c=par[c]
        return c
    def merge(a,b):
        st=[(a,b)]
        while st:
            a,b=st.pop(); a,b=f(a),f(b)
            if a==b: continue
            if a>b: a,b=b,a
            par[b]=a
            for x in range(4):
                y=T[b][x]
                if y is not None:
                    y=f(y); T[b][x]=None
                    if T[a][x] is None: T[a][x]=y
                    else: st.append((T[a][x],y))
                    if T[y][inv[x]] is None or f(T[y][inv[x]])==a: T[y][inv[x]]=a
                    else: st.append((T[y][inv[x]],a))
    c=0
    while c<len(T):
        if f(c)==c:
            for r in rels:
                if f(c)!=c: break
                d=c
                for i,x in enumerate(r):
                    d=f(d); y=T[d][x]
                    if y is None:
                        if i==len(r)-1:
                            z=f(c); T[d][x]=z
                            if T[z][inv[x]] is None: T[z][inv[x]]=d
                            else: merge(T[z][inv[x]],d)
                            d=z
                        else:
                            T.append([None]*4); par.append(len(par)); n=len(T)-1; assert n<cap
                            T[d][x]=n; T[n][inv[x]]=d; d=n
                    else: d=f(y)
                if f(d)!=f(c): merge(d,c)
            if f(c)==c:
                for x in range(4):
                    if T[c][x] is None:
                        T.append([None]*4); par.append(len(par)); n=len(T)-1; assert n<cap
                        T[c][x]=n; T[n][inv[x]]=c
        c+=1
    live=[c for c in range(len(T)) if f(c)==c]; ix={c:i for i,c in enumerate(live)}
    return [[ix[f(T[c][x])] for x in range(4)] for c in live]
code={("h",1):0,("h",-1):1,("u",1):2,("u",-1):3}
for name,(s,k,order) in W.items():
    w=[code[x] for x in parse(s)]; m=2*k
    T=coset([w,[2,2]]); N=len(T)
    for c in range(N):
        d=c
        for x in w: d=T[d][x]
        assert d==c and T[T[c][2]][2]==c
    def order_of(x):
        d=0; j=0
        while True:
            d=T[d][x]; j+=1
            if d==0: return j
    eh=sum(1 if x==0 else -1 if x==1 else 0 for x in w); eu=sum(1 if x==2 else -1 if x==3 else 0 for x in w)
    print(name,"length",len(w),"|A| =",N,"expected",order,"order of h",order_of(0),"exponents",(eh,eu)); assert N==order and order_of(0)==m and abs(eh)==1 and eu==0
    # the lifts of sigma: N rows in Z^(2N) (edges h at c: c, edges u at c: N+c)
    rows=[]
    for c in range(N):
        r={}; d=c
        for x in w:
            if x==0: r[d]=r.get(d,0)+1; d=T[d][0]
            elif x==1: d=T[d][1]; r[d]=r.get(d,0)-1
            elif x==2: r[N+d]=r.get(N+d,0)+1; d=T[d][2]
            else: d=T[d][3]; r[N+d]=r.get(N+d,0)-1
        rows.append({a:b for a,b in r.items() if b})
    def loop(x,j):
        r={}; d=0
        for _ in range(j): r[d+N*(x//2)]=r.get(d+N*(x//2),0)+1; d=T[d][x]
        assert d==0; return r
    # exact elimination over Z: row Hermite form with the transformation tracked, column by column
    M=[(dict(r),{i:1}) for i,r in enumerate(rows)]; piv={}
    def axpy(a,b,c):
        for k_,v_ in b.items():
            n_=a.get(k_,0)+c*v_
            if n_: a[k_]=n_
            else: a.pop(k_,None)
    for col in range(2*N):
        S_=[r for r in M if col in r[0]]
        while len(S_)>1:
            S_.sort(key=lambda r:(abs(r[0][col]),len(r[0])))
            a=S_[0]
            for b in S_[1:]:
                q=b[0][col]//a[0][col]; axpy(b[0],a[0],-q); axpy(b[1],a[1],-q)
            S_=[r for r in S_ if col in r[0]]
        if S_: piv[col]=S_[0]; M=[r for r in M if r is not S_[0]]
    print("   rank of the lifts:",len(piv),"so rank H_1(C) =",2*N-(N-1)-len(piv),"| pivots other than 1:",sorted(abs(r[0][c_]) for c_,r in piv.items() if abs(r[0][c_])!=1))
    def solve(target):
        v=dict(target); co={}
        while v:
            a=min(v)
            if a not in piv or v[a]%piv[a][0][a]: return None
            q=v[a]//piv[a][0][a]; axpy(v,piv[a][0],-q); axpy(co,piv[a][1],q)
        return co
    c=solve(loop(0,m)); print("   lift of h^%d is an integral boundary:"%m,c is not None)
    chk={}
    if c is not None:
        for i,b in c.items(): axpy(chk,rows[i],b)
        assert chk==loop(0,m); print("   2-chain replayed, coefficients in",(min(c.values()),max(c.values())))
    print("   controls: h^%d at half length closed?"%(m//2),T and order_of(0)==m//2,"| u^2 bounds:",solve(loop(2,2)) is not None,"| twice h^m bounds:",solve({a:2*b for a,b in loop(0,m).items()}) is not None,f"{time.time()-t0:.1f}s")
