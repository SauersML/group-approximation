"""Test of the codimension-two construction. D = complement of a facet. G = graph of complements of the (d-2)-element facets.
The 2^d pairs (order, signs) are built from the three-case rule and the scheme property is checked from its definition.
usage: codim_two_check.py d seconds seed"""
import sys, random, itertools, time
def rule(d,E,rnd):
    """returns (case, function s -> order listed from the TOP); s is a 0/1 tuple"""
    adj=[set() for _ in range(d)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    V=set(range(d))
    def top(*v):
        r=[x for x in V if x not in v]; rnd.shuffle(r); return list(v)+r
    for t in itertools.combinations(range(d),3):                       # case T
        if all(b in adj[a] for a,b in itertools.combinations(t,2)):
            tab={(0,0,0):(0,2),(1,0,1):(0,2),(0,1,1):(2,0),(1,1,0):(2,0)}   # classes 0,1,2 ; odd points: class 1
            def f(s,t=t):
                eps=sum(s[i] for i in V-set(t))%2; c=tab.get(tuple(s[i] for i in t),(1,1))[eps]
                return top(t[c],t[(c+1)%3])
            return "T",f
    for (t,u),(p,q) in itertools.permutations(E,2):                      # case M: tu, pq induced
        if len({t,u,p,q})==4 and not any(y in adj[x] for x in (t,u) for y in (p,q)):
            def f(s,t=t,u=u,p=p,q=q):
                if sum(s)%2==0: return top(p,q) if s[t]==s[p] else top(t,u)
                if s[t]!=s[p]: return top(t,p,q) if s[u]==s[t] else top(u,p,q)
                return top(p,t,u) if s[q]==s[t] else top(u,p,q)
            return "M",f
    t,u=E[0]; N=sorted(V-{t,u}); H=[e for e in E if t not in e and u not in e]; h={i:adj[i]-{t,u} for i in N}   # case L
    wt=lambda z:sum(z.values()); phi=None
    if not H: case="L1"; gR=lambda z:(wt(z)&1,wt(z)>>1&1); betas=[()]
    else:
        ab=[e for e in H if len(h[e[0]])>1 and len(h[e[1]])>1]
        if ab:
            case="L2"; a,b=ab[0]; a2=next(x for x in h[b] if x!=a); b2=next(x for x in h[a] if x!=b); betas=[(a,b),(a,b2),(b,a),(b,a2)]
            phi={i:1 if i in adj[t] else 2 if i in adj[u] else 3 for i in N}
        else:
            case="L3"; e=H[0]; a,b=e if len(h[e[0]])>=len(h[e[1]]) else e[::-1]; betas=[(a,b)]; phi={i:3 for i in N}; phi[a]=1; phi[b]=2
        def gR(z):
            v=0
            for i in N:
                if z[i]: v^=phi[i]
            return (v&1,v>>1)
    def f(s):
        z={i:s[i] for i in N}; w=wt(z); par=w&1; want={():(None,None),(t,):(par,None),(u,):(None,par),(t,u):gR(z)}
        for perm in itertools.permutations(itertools.product((0,1),repeat=2)):      # the bijection of Lemma 2
            if all(all(x is None or x==y for x,y in zip(want[S],r)) for S,r in zip(want,perm)): break
        else: sys.exit("no bijection")
        S=dict(zip(perm,want))[(s[t],s[u])]; be=betas[w%len(betas)]; mid=[i for i in N if i not in be]; rnd.shuffle(mid)
        return list(S)+list(be)+mid+[x for x in (t,u) if x not in S]
    return case,f
def check(d,Ds,f):
    full=2**d-1; F=[full&~D for D in Ds]; face=lambda X:any(X&g==X for g in F); got={g:set() for g in F}
    for s in itertools.product((0,1),repeat=d):
        o=f(s)[::-1]; assert sorted(o)==list(range(d))
        for g in F:
            low=0; good=True
            for j in o:
                if g>>j&1: low|=1<<j
                elif not face(low|1<<j): good=False; break
            if good: got[g].add(tuple(s[i] for i in range(d) if g>>i&1))
    return all(len(got[g])==2**bin(g).count('1') for g in F)
if __name__=="__main__":
    d=int(sys.argv[1]); T=float(sys.argv[2]); rnd=random.Random(int(sys.argv[3])); t0=time.process_time(); cnt={}; bad=tot=0; ctl=[0,0]
    while time.process_time()-t0<T:
        kind=rnd.randrange(5); prs=list(itertools.combinations(range(d),2)); pr=rnd.random()**2
        if kind==0: E=[e for e in prs if rnd.random()<pr]
        elif kind==1: side=[rnd.randrange(2) for _ in range(d)]; E=[e for e in prs if side[e[0]]!=side[e[1]] and rnd.random()<max(pr,.6)]
        elif kind==2: side=[rnd.randrange(3) for _ in range(d)]; E=[e for e in prs if side[e[0]]+side[e[1]]==1]                 # complete bipartite + isolated
        elif kind==3: side=[rnd.randrange(6) for _ in range(d)]; E=[e for e in prs if max(side[e[0]],side[e[1]])<5 and (side[e[0]]-side[e[1]])%5 in (1,4)]  # blown-up C5
        else: k=[sorted(rnd.sample(range(d),d//2))]; E=[e for e in prs if (e[0] in k[0])!=(e[1] in k[0]) and sum(x for x in e if x in k[0])>=sum(x for x in e if x not in k[0])]  # chain-like
        if not E: continue
        rnd.shuffle(E); E=[e if rnd.random()<.5 else e[::-1] for e in E]; em=[1<<a|1<<b for a,b in E]
        ind=[D for D in range(2**d) if bin(D).count('1')>=3 and not any(D&e==e for e in em) and D!=2**d-1]
        pick=ind if rnd.random()<.5 else [D for D in ind if rnd.random()<.2]
        Ds=em+[D for D in pick if not any(D!=x and D&x==x for x in pick)]               # minimal complements = facets
        used=0
        for D in Ds: used|=(2**d-1)&~D
        if used!=2**d-1: continue
        case,f=rule(d,E,rnd); ok=check(d,Ds,f); cnt[case]=cnt.get(case,0)+1
        if tot%10==0:                                                                 # control: the same orders attached to the wrong signs
            L=list(itertools.product((0,1),repeat=d)); M=L[:]; rnd.shuffle(M); m=dict(zip(L,M)); ctl[check(d,Ds,lambda s:f(m[s]))]+=1
        tot+=1
        if not ok: bad+=1; print("BAD",case,E,Ds[:8]) if bad<4 else None
    print(f"d={d} verified by case {cnt} failures {bad}; control with shuffled signs: rejected {ctl[0]}, accepted {ctl[1]}",flush=True)
