# Brute-force check of (K) and (N) for small finite G. Elements of G*F are reduced words: tuples of ('g',elt) and (letter,+-1).
import itertools,sys
MUL=int(sys.argv[1])
def run(name,els,mul,inv,e,A):
    def nf(w):
        out=[]
        for s in w:
            if s[0]=='g':
                if s[1]==e: continue
                if out and out[-1][0]=='g':
                    m=mul(out[-1][1],s[1]); out.pop()
                    if m!=e: out.append(('g',m))
                else: out.append(s)
            elif out and out[-1][0]==s[0] and out[-1][1]==-s[1]:
                out.pop()
            else: out.append(s)
        return tuple(out)
    def red(w):
        while True:
            v=nf(w)
            if v==w: return v
            w=v
    M=lambda *ws: red(tuple(itertools.chain(*ws)))
    I=lambda w: tuple(('g',inv(s[1])) if s[0]=='g' else (s[0],-s[1]) for s in reversed(w))
    g=lambda a:(('g',a),) if a!=e else ()
    x=(('x',1),)
    A1=[e]+list(A); As=set(A)
    marked=[(b,c) for b,c in itertools.combinations(A1,2) if mul(b,inv(c)) in As]
    T0={g(a) for a in A}
    for b in A1: T0|={M(g(b),x),I(M(g(b),x))}
    D=[[g(inv(b)),g(inv(c)),x] for b,c in marked]
    def build(m,n):
        T=set(T0)
        for i,d in enumerate(D):
            for j in range(m[i]):
                y=(('y%d_%d'%(i,j),1),)
                for u in d: T|={M(I(u),y),I(M(I(u),y))}
        for k,b in enumerate(A1):
            for j in range(n[k]):
                w=(('w%d_%d'%(k,j),1),)
                for u in [(),M(g(b),x)]: T|={M(I(u),w),I(M(I(u),w))}
        return T
    def N(T,t): return sum(1 for z in T if M(I(t),z) in T)
    m=[MUL*(i+1) for i in range(len(D))]
    T=build(m,[0]*len(A1))
    top=max(N(T,g(a)) for a in A); n=[]
    for k,b in enumerate(A1): n.append(max(0,top+1+k+1-N(T,M(g(b),x))))
    # values top+1+k+1 are distinct and exceed top
    T=build(m,n); assert () not in T and all(I(t) in T for t in T)
    TL=list(T); ok=True
    nb={s:{t for t in TL if M(I(s),t) in T} for s in TL}
    can=lambda tri:min(tuple(sorted(M(I(a),b) for b in tri)) for a in tri)
    orb={}
    for s in TL:
        for t in nb[s]:
            orb.setdefault(can(((),s,t)),len(nb[s]&nb[t]))
    mk=[can(d) for d in D]
    ok&= len(set(mk))==len(mk) and all(c in orb for c in mk)
    vals=[orb[c] for c in mk]
    bound=2*len(T0); ok&= all(m[i]<=vals[i]<=m[i]+len(T0) for i in range(len(D))) and all(v<=bound for c,v in orb.items() if c not in mk)
    for d in D:
        ns=[len(nb[M(I(d[i]),d[j])]) for i,j in ((0,1),(0,2),(1,2))]
        ok&= len(set(ns))==3
    print(name,'|T0|',len(T0),'|T|',len(T),'marked',len(D),'orbits',len(orb),'maxK unmarked',max(v for c,v in orb.items() if c not in mk),'marked K',vals,'OK' if ok else 'FAIL')
cyc=lambda n:(list(range(n)),lambda a,b:(a+b)%n,lambda a:-a%n,0)
for n,A in ((2,[1]),(3,[1,2])):
    E,mu,iv,e=cyc(n); run('Z/%d A=%s'%(n,A),E,mu,iv,e,A)
