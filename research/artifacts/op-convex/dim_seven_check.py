"""Tests of the text (not part of a proof).  D = complement of a facet.
A: d = 7, largest facets of 4 elements: linear maps if some 4-facet allows them, otherwise the F_4 rule.   usage: dim_seven_check.py seconds seed
B: spread case: p+1 pairwise disjoint complements, order number |s| mod (p+1)."""
import sys, random, itertools, time
def served(d,Ds,f):
    full=2**d-1; F=[full&~D for D in Ds]; face=lambda X:any(X&g==X for g in F); memo={}; got={g:set() for g in F}
    for s in itertools.product((0,1),repeat=d):
        o=tuple(f(s))[::-1]                                      # f lists from the top
        if o not in memo:
            assert sorted(o)==list(range(d)); memo[o]=[]
            for g in F:
                low=0; ok=True
                for j in o:
                    if g>>j&1: low|=1<<j
                    elif not face(low|1<<j): ok=False; break
                if ok: memo[o].append(g)
        for g in memo[o]: got[g].add(tuple(s[i] for i in range(d) if g>>i&1))
    return all(len(got[g])==2**bin(g).count('1') for g in F)
bit=lambda *v:sum(1<<x for x in v)
mul2={0:0,1:2,2:3,3:1}                                           # multiplication by lambda in F_4 = {0,1,2,3}, addition = xor
def full_vertex(Ds):
    """(N,R) list with, for each, the r such that {r,i,j} is a complement for all i,j in N"""
    S=set(Ds); out=[]
    for R in Ds:
        if bin(R).count('1')==3:
            r3=[i for i in range(7) if R>>i&1]; N=[i for i in range(7) if not R>>i&1]
            out.append((N,r3,[r for r in r3 if all(bit(r,i,j) in S for i,j in itertools.combinations(N,2))]))
    return out
def f4rule(N,R,r,rnd):
    y=[x for x in R if x!=r]
    def f(s):
        par=sum(s[i] for i in N)%2; t=0
        for k,i in enumerate(N):
            if s[i]: t^=mul2[k]
        S=[x for x in R if s[x]==par]; mid=[i for i in N if i!=N[t]]; low=[x for x in y if x not in S]
        for L in (S,mid,low): rnd.shuffle(L)
        return S+[N[t]]+mid+low+([r] if r not in S else [])
    return f
if __name__=="__main__":
    T=float(sys.argv[1]); rnd=random.Random(int(sys.argv[2])); t0=time.process_time(); d=7; cnt=[0,0,0]; bad=0; ctl=[0,0]
    trip=[bit(*c) for c in itertools.combinations(range(7),3)]
    while time.process_time()-t0<T:
        k=rnd.randrange(3); base=set()
        for r in rnd.sample(range(7),rnd.randint(1,3)):           # plant full vertices
            R=rnd.sample([x for x in range(7) if x!=r],2); base|={bit(r,*R)}|{bit(r,i,j) for i,j in itertools.combinations([x for x in range(7) if x!=r and x not in R],2)}
        base|={x for x in trip if rnd.random()<rnd.choice([0,.1,.3,.7])}
        big=[x for x in range(127) if bin(x).count('1')>=4 and not any(x&b==b for b in base)]; pick=[x for x in big if rnd.random()<rnd.choice([.1,.5,1])]
        Ds=list(base)+[x for x in pick if not any(y!=x and x&y==y for y in pick)]
        inter=127
        for D in Ds: inter&=D
        if inter: continue
        L=full_vertex(Ds); cnt[2]+=1
        if any(not r for _,_,r in L): cnt[1]+=1                    # Theorem A applies to this facet N, checked elsewhere
        for N,R,rs in L:
            if rs:
                rnd.shuffle(N); f=f4rule(N,R,rs[0],rnd); cnt[0]+=1
                if not served(7,Ds,f): bad+=1; print("BAD",N,R,rs,Ds)
                if cnt[0]%7==0:
                    g=lambda s:f(s[1:]+s[:1]); ctl[served(7,Ds,g)]+=1
                break
    print(f"A: complexes {cnt[2]}, with a facet where linear maps suffice {cnt[1]}, F_4 rule tested {cnt[0]}, failures {bad}, control rejected {ctl[0]} accepted {ctl[1]}",flush=True)
    n=b=0; t0=time.process_time()
    while time.process_time()-t0<T:
        p=rnd.choice([1,2,2]); d=rnd.randint(p*(p+1),9); V=list(range(d)); rnd.shuffle(V); M=[bit(*V[i*p:i*p+p]) for i in range(p+1)]
        Ds=list(set(M)|{bit(*c) for c in itertools.combinations(range(d),p) if rnd.random()<rnd.choice([0,.2,.6])}); n+=1
        def f(s):
            m=M[sum(s)%(p+1)]; a=[i for i in range(d) if m>>i&1]; c=[i for i in range(d) if not m>>i&1]; rnd.shuffle(c); return a+c
        if d<=8 and not served(d,Ds,f): b+=1; print("BAD spread",d,p,Ds)
    print(f"B: spread complexes {n}, failures {b}")
