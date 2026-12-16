# reads the derivation; checks that each word follows from the one before by ONE equation (up to rotation, reversal, renaming of the six points)
import sys,re,itertools
P=list(itertools.permutations(range(1,7)))
def L(s): return tuple(sorted(tuple(sorted(map(int,x))) for x in re.findall(r'\((\d)(\d)\)',s)))
words=[]
for l in open(sys.argv[1]):
    m=re.match(r'\s+\[(\d+)\](.*)',l)
    if m: words.append((int(m[1]),tuple(L(x) for x in m[2].split())))
def third(x,y):
    # the third unknown of an equation that contains x and y, if there is one
    if x==y: return None
    if len(x)==1 and len(y)==1: return tuple(sorted(x+y)) if not set(x[0])&set(y[0]) else None
    if len(x)==1 and len(y)==2: return tuple(p for p in y if p!=x[0]) if x[0] in y else None
    if len(x)==2 and len(y)==1: return third(y,x)
    pts=set(sum(x,())); 
    if pts!=set(sum(y,())) or set(x)&set(y): return None
    return tuple(sorted(p for p in itertools.combinations(sorted(pts),2) if p not in x and p not in y))
A=[(p,) for p in itertools.combinations(range(1,7),2)]
A+=[tuple(sorted(c)) for c in itertools.combinations([a[0] for a in A],2) if not set(c[0])&set(c[1])]
def red(w):
    w=list(w); ch=True
    while ch and len(w)>1:
        ch=False
        for i in range(len(w)-1):
            if w[i]==w[i+1]: del w[i:i+2]; ch=True; break
        else:
            if w[0]==w[-1]: w=w[1:-1]; ch=True
    return tuple(w)
def ren(w,p): return tuple(tuple(sorted(tuple(sorted((p[a-1],p[b-1]))) for a,b in x)) for x in w)
def forms(w):
    # all rotations, reversals and renamings of w
    R=[u[i:]+u[:i] for u in (w,w[::-1]) for i in range(len(w))] or [w]
    return {ren(u,p) for u in R for p in P}
cost=0
for (c0,w),(c1,v) in zip(words,words[1:]):
    assert c1==c0+1; k=len(w); fv=forms(v); ok=False
    for i in range(k):
        u=w[i:]+w[:i]
        if k>1 and third(u[0],u[1]) and red((third(u[0],u[1]),)+u[2:]) in fv: ok=True;break
        for a in A:
            b=third(u[0],a)
            if b:
                t=red((a,b)+u[1:])
                if t in fv: ok=True;break
        if ok:break
    assert ok,(w,v); cost+=1
print('verified',cost,'steps from',words[0][1],'to the empty word:',words[-1][1]==())
