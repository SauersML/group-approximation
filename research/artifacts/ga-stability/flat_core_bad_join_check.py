# Search for bad joins (two 3-vertex induced graphs, <=1 edge each, fully joined) in graphs allowed by the theorem.
import itertools, random, time
def mk(n,edges):
    N=[0]*n
    for a,b in edges: N[a]|=1<<b; N[b]|=1<<a
    return N
def bad(N):
    n=len(N); sparse=[]
    for t in itertools.combinations(range(n),3):
        a,b,c=t
        if ((N[a]>>b)&1)+((N[a]>>c)&1)+((N[b]>>c)&1)<=1:
            sparse.append((1<<a|1<<b|1<<c, N[a]&N[b]&N[c]))
    ms=[m for m,_ in sparse]
    for m,cn in sparse:
        if bin(cn).count('1')<3: continue
        for m2 in ms:
            if m2&~cn==0: return True
    return False
def cyc(n): return n,[(i,(i+1)%n) for i in range(n)]
pages=[(1,[]),(2,[]),(2,[(0,1)]),(3,[]),(3,[(0,1)]),(3,[(0,1),(1,2)]),(3,[(0,1),(1,2),(0,2)]),
 (4,[(0,1),(1,2),(2,3)]),cyc(4),cyc(5),(5,[(i,j) for i in (0,1) for j in (2,3,4)]),
 (6,[(i,j) for i in (0,1,2) for j in (3,4,5) if (i,j)!=(2,5)])]
K33=mk(6,[(i,j) for i in (0,1,2) for j in (3,4,5)])
assert bad(K33) and not any(bad(mk(*g)) for g in pages)
def build(q,p,pg,paths):
    n=q+2*p; E=[(a,b) for a in range(n) for b in range(a+1,n) if not (a>=q and b==a+1 and (a-q)%2==0)]
    for (m,ed),J in pg:
        E+=[(n+a,n+b) for a,b in ed]+[(n+a,j) for a in range(m) for j in range(q+2*p) if J>>j&1]; n+=m
    for j,l in paths:
        a,b=q+2*j,q+2*j+1; v=[a]+list(range(n,n+l-1))+[b]; n+=l-1
        E+=list(zip(v,v[1:]))
    return mk(n,E)
random.seed(1); t0=time.process_time(); cnt=0; hits=0
while time.process_time()-t0<12:
    q=random.randint(0,2); p=random.randint(0,3); c=q+2*p
    pg=[(random.choice(pages),random.getrandbits(c) if c else 0) for _ in range(random.randint(0,3))]
    paths=[(random.randrange(p),random.randint(3,4)) for _ in range(random.randint(0,2))] if p else []
    cnt+=1
    if bad(build(q,p,pg,paths)): hits+=1; print("BAD",q,p,pg,paths)
print("graphs",cnt,"with bad join",hits)
