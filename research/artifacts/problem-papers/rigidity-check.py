# Written by the review agent ref-2v-kazhdan, 2026-12-15, for research/artifacts/problem-papers/rigidity.tex.
# Exact checks of the word identities in Lemmas 2 and 3 and Section 4 on random tables. Evidence, not a proof.
# Run: python3 rigidity-check.py [SEED]
# exact checks of the word identities; elements = tables of (p,q,a,b) prefix replacements on C^2
import random, itertools, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def ap(t,x):
    for p,q,a,b in t:
        if x[0].startswith(p) and x[1].startswith(q): return (a+x[0][len(p):], b+x[1][len(q):])
    raise ValueError("short/undefined",x)
def inv(t): return [(a,b,p,q) for p,q,a,b in t]
def part(k,root=("","")):
    L=[root]
    while len(L)<k:
        i=random.randrange(len(L)); p,q=L.pop(i)
        L+= [(p+c,q) for c in "01"] if random.random()<.5 else [(p,q+c) for c in "01"]
    return L
def valid(t):
    for side in (0,2):
        m=sum(2.0**-(len(r[side])+len(r[side+1])) for r in t)
        assert abs(m-1)<1e-12
        for r,s in itertools.combinations(t,2):
            f=lambda x,y:x.startswith(y) or y.startswith(x)
            assert not (f(r[side],s[side]) and f(r[side+1],s[side+1]))
    return t
def rel(k,inv_=False):
    P=part(k); 
    if not inv_:
        Q=part(k); random.shuffle(Q); return valid([p+q for p,q in zip(P,Q)])
    random.shuffle(P); t=[]
    while len(P)>=2:
        x,y=P.pop(),P.pop()
        if random.random()<.3: t+=[x+x,y+y]
        else: t+=[x+y,y+x]
    t+=[x+x for x in P]; return valid(t)
def words(n): return [''.join(w) for w in itertools.product("01",repeat=n)]
def const_len(t):
    lq=max(len(r[1]) for r in t); t=[(p,q+x,a,b+x) for p,q,a,b in t for x in words(lq-len(q))]
    la=max(len(r[2]) for r in t); t=[(p+x,q,a+x,b) for p,q,a,b in t for x in words(la-len(a))]
    return valid(t)
def rp(n=60): return tuple(''.join(random.choice("01") for _ in range(n)) for _ in (0,1))
def run(seq,x):
    for t in seq: x=ap(t,x)
    return x
F=valid([("0","","","0"),("1","","","1")])
n=0
for trial in range(60):
    s=rel(random.randint(2,7), inv_=random.random()<.5); r=const_len(s)
    qs=sorted({x[1] for x in r}); as_=sorted({x[2] for x in r})
    Y=valid([(c,q,"",q+c) for q in qs for c in "01"])
    H=valid([(a+c,b,a,b+c) for p,q,a,b in r for c in "01"])
    X=valid([(a+c,"",a,c) for a in as_ for c in "01"])
    for m in range(0,5):
        seq=[Y]*m+[r]+[inv(H)]*m+[X]*m+[inv(F)]*m
        for _ in range(30):
            x=rp(); i=x[0][:m]; y=ap(s,(x[0][m:],x[1])); assert run(seq,x)==(i+y[0],y[1]); n+=1
print("Lemma 2 identity ok, tests",n)
# Lemma 3 magnification: s T_i = T_i A_is ; R = first letter 0
def inR(t): return valid([("0"+p,q,"0"+a,b) for p,q,a,b in t]+[("1","","1","")])
t=[("0","","00",""),("10","","01",""),("11","","1","")]; valid(t)
n=0
for trial in range(40):
    s0=rel(random.randint(2,6),True); s=inR(s0)
    for m in range(1,4):
        for i in words(m):
            A=valid([("0"+i+p,q,"0"+i+a,b) for p,q,a,b in s0]+[("0"+w,"","0"+w,"") for w in words(m) if w!=i]+[("1","","1","")])
            ad=words(m); W=valid([("0"+w,"","0"+({i:"0"*m,"0"*m:i}.get(w,w)),"") for w in ad]+[("1","","1","")])
            T=[W]+[inv(t)]*m
            for _ in range(8):
                x=rp(); assert run(T+[s],x)==run([A]+T,x); assert run([s,s],x)==x; n+=1
                u=("0"+i+x[0],x[1]); assert run(T,u)==("0"+x[0],x[1])
print("Lemma 3 magnification ok, tests",n)
# Section 4: A, B, q_i, tau_i
def comp(rects,root=("","")):  # partition of complement of disjoint rectangles, inside root
    f=lambda x,y:x.startswith(y) or y.startswith(x)
    hit=[r for r in rects if f(r[0],root[0]) and f(r[1],root[1])]
    if not hit: return [root]
    if any(root[0].startswith(r[0]) and root[1].startswith(r[1]) for r in hit): return []
    k=0 if any(len(r[0])>len(root[0]) for r in hit) else 1
    out=[]
    for c in "01": out+=comp(rects,(root[0]+c,root[1]) if k==0 else (root[0],root[1]+c))
    return out
def ext(rows,root):
    I=comp([r[:2] for r in rows],root); O=comp([r[2:] for r in rows],root); assert I and O
    while len(I)<len(O): p,q=I.pop(0); I+=[(p+"0",q),(p+"1",q)]
    while len(O)<len(I): p,q=O.pop(0); O+=[(p+"0",q),(p+"1",q)]
    return rows+[a+b for a,b in zip(I,O)]
def exch(U,V): return valid([U+V,V+U]+[x+x for x in comp([U,V])])
D=("1",""); Dr=[D+D]; n=0; mv=0
for trial in range(60):
    S=[inR(rel(random.randint(3,7),True)) for _ in range(3)]
    A=random.choice([("00",""),("0","1"),("010","0")]); g=exch(D,A)
    B=random.choice(comp([A],("0",""))); 
    for _ in range(3): B=(B[0]+random.choice("01"),B[1]+random.choice("01"))
    for s in S:
        def one(B):
            return [r for r in s if B[0].startswith(r[0]) and B[1].startswith(r[1])]
        while not one(B): B=(B[0]+random.choice("01"),B[1]+random.choice("01"))
        if one(B)[0][:2]!=one(B)[0][2:]:
            def dis(B):
                C=ap(s,B); f=lambda x,y:x.startswith(y) or y.startswith(x); return not(f(B[0],C[0]) and f(B[1],C[1]))
            while not dis(B): B=(B[0]+random.choice("01"),B[1]+random.choice("01"))
    B=(B[0]+"0",B[1]); r=3
    ph={c:valid(ext([A+A,B+(B[0]+c,B[1])],("0",""))+Dr) for c in "01"}
    q=exch(B,D); gp=exch(B,A)
    for i in words(r):
        f=[ph[c] for c in reversed(i)]; fi=[inv(x) for x in reversed(f)]
        Bi=(B[0]+i,B[1]); qi=exch(D,Bi)
        for s in S:
            C=ap(s,B); moved=C!=B
            if moved:
                mv+=1
                ps={c:valid(ext([B+(B[0]+c,B[1]),C+(C[0]+c,C[1])],("0",""))+Dr) for c in "01"}
                h=[ps[c] for c in reversed(i)]; hi=[inv(x) for x in reversed(h)]
                tau=exch(B,C); ti=exch(Bi,(C[0]+i,C[1]))
            j=random.choice([w for w in words(r) if w!=i]); Bj=(B[0]+j,B[1]); qj=exch(D,Bj)
            pts=[rp(80) for _ in range(6)]
            for Z in (A,D,B,Bi,Bj,C): 
                e=rp(80); pts.append((Z[0]+e[0],Z[1]+e[1]))
            for x in pts:
                n+=1
                assert run(fi+[q]+f,x)==ap(qi,x)
                assert run(fi+[gp]+f,x)==run([qi,g,qi],x)
                if not moved: assert run([s,qi],x)==run([qi,s],x)
                else:
                    tj=exch(Bj,(C[0]+j,C[1]))
                    assert run(hi+[tau]+h,x)==ap(ti,x)
                    assert run([ti,s,qi],x)==run([qi,ti,s],x)
                    assert run([ti,qj],x)==run([qj,ti],x) and run([ti,tj],x)==run([tj,ti],x)
print("Section 4 identities ok, tests",n,"moved cases",mv)
