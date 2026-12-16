"""EVIDENCE ONLY (floating point, multiplicative weights; random complexes for d >= 6).
For a simplicial complex D on [d] in which all pairs are faces and which is not a cone, and a vertex a, estimates
M*(D-a, lk a) / 2^(d-2), where M* is the least total weight of pairs (order, signs) on [d]-{a} such that every face G of
lk(a) with every sign pattern has weight at least 1 of pairs that extend the pattern and for which
{i in G below j} + {j} is a face of D-a for all j not in G.  Compares several rules for choosing a.
Usage: python3 vertex_rule_evidence.py d seconds iterations seed    (for example 6 17 300 2)"""
import sys, itertools, math, time, functools, random
def maxl(L): L=set(L); return [g for g in L if not any(g!=h and g&h==g for h in L)]
def goodsets(verts,sub,faces,orders):
    S=set()
    for o in orders:
        g=0
        for a,f in enumerate(faces):
            b=0
            for v in o:
                if f>>v&1: b|=1<<v
                elif not sub(b|1<<v): break
            else: g|=1<<a
        S.add(g)
    return [g for g in S if not any(g!=h and g&h==g for h in S)]
def mass(n,faces,G,it):
    """upper estimate of min total number of order-directions (fractional), n coordinates"""
    k=len(faces)
    if k==0: return 0.0
    c=[2.0**(n-bin(f).count('1')) for f in faces]; cm=max(c); lw=[0.0]*k; tot=[0.0]*k
    for t in range(it):
        mx=max(lw); lam=[math.exp(x-mx) for x in lw]
        g=max(G,key=lambda g:sum(lam[a]*c[a] for a in range(k) if g>>a&1))
        for a in range(k):
            if g>>a&1: tot[a]+=c[a]; lw[a]-=.1*c[a]/cm
    return 2.0**n*it/min(tot)
def antichains(d):
    """all antichains of nonempty proper subsets of [d], exactly one per orbit, in canonical form"""
    maps = [[sum(1 << p[i] for i in range(d) if x >> i & 1) for x in range(1 << d)] for p in itertools.permutations(range(d))]
    canon = lambda A: min(tuple(sorted(m[x] for x in A)) for m in maps)
    out, cur = [], {()}
    while cur:
        nxt = set()
        for A in cur:
            for x in range(1, (1 << d) - 1):
                if all(x & y != x and x & y != y for y in A): nxt.add(canon(A + (x,)))
        out += sorted(nxt); cur = nxt
    return out

d=int(sys.argv[1]); T=float(sys.argv[2]); it=int(sys.argv[3]); rnd=random.Random(int(sys.argv[4])); t=time.time(); full=(1<<d)-1; pc=lambda x:bin(x).count('1')
pairs=[(1<<i)|(1<<j) for i in range(d) for j in range(i)]
def gen():
    if d<=5: yield from antichains(d); return
    while True:
        m=rnd.randint(2,16); lo=rnd.choice([2,3,4]); hi=rnd.choice([d-1,d-2,d-2,d-3]); yield maxl({x for x in (rnd.randrange(1,full) for _ in range(m)) if lo<=pc(x)<=hi}|set(pairs))
rules={'fewest faces':lambda A,F,a:sum(1 for x in F if x>>a&1),'2^|F| weighted faces':lambda A,F,a:sum(2**pc(x) for x in F if x>>a&1),'2^|F| facets':lambda A,F,a:sum(2**pc(x) for x in A if x>>a&1),
 'fewest facets':lambda A,F,a:sum(1 for x in A if x>>a&1),'smallest top facet':lambda A,F,a:(max(pc(x) for x in A if x>>a&1),sum(1 for x in F if x>>a&1)),'not in largest facet':lambda A,F,a:(1 if max(A,key=pc)>>a&1 else 0,sum(1 for x in F if x>>a&1)),
 'fewest faces/3^':lambda A,F,a:sum(3**-pc(x) for x in F if x>>a&1)}
stat={r:[0,0.0,None] for r in rules}; n=0; best=0
for A in gen():
    if time.time()-t>T: break
    if functools.reduce(lambda a,b:a|b,A)!=full or functools.reduce(lambda a,b:a&b,A)!=0: continue
    F=[x for x in range(1<<d) if any(x&f==x for f in A)]
    if not all(p in F for p in pairs): continue
    n+=1; sub=functools.lru_cache(None)(lambda x:any(x&f==x for f in A)); val={}
    def v(a):
        if a not in val:
            rest=[w for w in range(d) if w!=a]; lk=maxl([f&~(1<<a) for f in A if f>>a&1]); S=goodsets(rest,sub,lk,itertools.permutations(rest)); val[a]=mass(d-1,lk,S,it)/2.0**(d-2)
        return val[a]
    for r,fn in rules.items():
        a=min(range(d),key=lambda a:(fn(A,F,a),a)); x=v(a)
        if x>1.04: stat[r][0]+=1
        if x>stat[r][1]: stat[r][1]=round(x,3); stat[r][2]=(a,[''.join(str(i) for i in range(d) if f>>i&1) for f in A])
print("d",d,"2-neighbourly non-cones tested",n)
for r,s in stat.items(): print(f"  {r:24s} >1.04: {s[0]:5d}  worst {s[1]}  {s[2]}")
