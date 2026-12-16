"""Test of the text (not part of a proof): the reductions for matroids, run as a recursion, checked against the definition.
Matroids of corank <= 3 on at most 8 elements, given by random vectors for the DUAL matroid.  usage: matroid_recursion.py seconds seed"""
import sys, random, itertools, time
from matroid_check import pair
def rank(vs,p):
    vs=[list(v) for v in vs]; r=0
    for c in range(len(vs[0]) if vs else 0):
        k=next((i for i in range(r,len(vs)) if vs[i][c]%p),None)
        if k is None: continue
        vs[r],vs[k]=vs[k],vs[r]; inv=pow(vs[r][c],-1,p); vs[r]=[x*inv%p for x in vs[r]]
        for i in range(len(vs)):
            if i!=r and vs[i][c]%p: f=vs[i][c]; vs[i]=[(x-f*y)%p for x,y in zip(vs[i],vs[r])]
        r+=1
    return r
class Q:                                                          # dual matroid by a memoised rank function on frozensets
    def __init__(s,rk): s.f=rk; s.m={}
    def __call__(s,A):
        A=frozenset(A)
        if A not in s.m: s.m[A]=s.f(A)
        return s.m[A]
def good(q,E,order):                                              # strongly good; for a basis E this is "good"
    U=[]
    for j in order:
        if j in E:
            W=set(U)|(E-{j})
            if q(W|{j})!=q(W): return False
        U.append(j)
    return True
def testord(q,V,f):
    r=q(V); V=list(V); tab=[(dict(zip(V,z)),f(dict(zip(V,z)))) for z in itertools.product((0,1),repeat=len(V))]
    for D in itertools.combinations(V,r):
        if q(D)<r: continue
        E=set(D); mem={}; seen=set()
        for s,o in tab:
            o=tuple(o)
            if o not in mem: mem[o]=good(q,E,o)
            if mem[o]: seen.add(tuple(s[i] for i in V if i not in E))
        if len(seen)<2**(len(V)-r): return False
    return True
def solve(V,q,log,wrong=False):
    """q: rank function of the dual matroid on V.  Returns a function s (dict) -> order from the top"""
    V=list(V)
    if not V: return lambda s:[]
    r=q(V); rM=lambda A:len(A)+q([v for v in V if v not in A])-r
    for e,f in itertools.permutations(V,2):                       # parallel elements of M: delete f
        if e<f and rM([e,f])==1:
            log.add("parallel"); g=solve([v for v in V if v!=f],lambda A:q(list(A)+[f])-q([f]),log,wrong)
            def h(s,e=e,f=f,g=g):
                t=dict(s); t[e]=s[f]; o=g(t); i=o.index(e)
                top=(s[e]==s[f]) or wrong             # control: e always above f
                return o[:i]+([e,f] if top else [f,e])+o[i+1:]
            return h
    X=None
    for e in V:
        if q([e])==0: X=([e],lambda s,e=e:[e],"loop"); break
    if X is None:
        for e,f in itertools.combinations(V,2):
            if q([e,f])==1: X=([e,f],lambda s,e=e,f=f:[e,f] if (s[e]+s[f])%2==0 else [f,e],"dual parallel"); break
    if X is None:
        for c in itertools.combinations(V,4):
            if q(c)==2:
                def u(s,c=c):
                    a,b,x,y=c; t=a if s[a]==s[b] else b; w=x if s[x]==s[y] else y
                    top=[t,w] if (s[a]+s[x])%2==0 else [w,t]
                    return top+[z for z in c if z not in top]
                X=(list(c),u,"four-point line"); break
    if X:
        log.add(X[2]); Y=X[0]; g=solve([v for v in V if v not in Y],lambda A:q(list(A)+Y)-q(Y),log,wrong)
        return lambda s:X[1](s)+g(s)
    d=len(V); n=d-r; assert r==3,(r,d)
    log.add("rank 3, n=%d"%n)
    if n==2: return lambda s:(lambda i:[V[i]]+[v for v in V if v!=V[i]])(sum(s[v] for v in V)%d)
    assert n>=4 or (n,d)==(3,6)
    return lambda s:(lambda t:[V[i] for i in t]+[v for i,v in enumerate(V) if i not in t])(pair(tuple(s[v] for v in V),n))
if __name__=="__main__":
    T=float(sys.argv[1]); rnd=random.Random(int(sys.argv[2])); t0=time.process_time(); n=bad=0; seen={}; ctl=[0,0]
    while time.process_time()-t0<T:
        p=rnd.choice([2,3,5,7]); r=rnd.choice([1,2,3,3,3]); d=rnd.randint(r+1,8); pool=[v for v in itertools.product(range(p),repeat=r)]
        if rnd.random()<.5: pool=rnd.sample(pool,min(len(pool),rnd.randint(3,8)))
        P=[rnd.choice(pool) for _ in range(d)]; q=Q(lambda A,P=P,p=p:rank([P[i] for i in A],p) if A else 0); V=range(d); R=q(V)
        if any(q([v for v in V if v!=e])<R for e in V) or R==0: continue      # loops of M
        log=set(); f=solve(V,q,log); n+=1
        if not testord(q,V,f): bad+=1; print("BAD",p,P)
        for x in log: seen[x]=seen.get(x,0)+1
        if "parallel" in log and n%5==0: ctl[testord(q,V,solve(V,q,set(),True))]+=1
    print("matroids",n,"failures",bad,"steps used",seen,"control (one parallel element always on top) rejected",ctl[0],"accepted",ctl[1])
