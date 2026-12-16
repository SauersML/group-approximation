# Exact cohomology rings over Q of the 6-dimensional nilpotent Lie algebras that share an asymptotic cone (small, dense, no libraries).
import itertools
from fractions import Fraction as Fr
A={'6,3':'123 134','6,5':'123 134 254','6,10':'123 134 564','6,25':'123 135 146','6,23':'123 135 245 146',
'6,9':'123 134 235','6,24(1)':'123 134 264 165 235','6,24(-1)':'123 134 264 615 235','6,24(0)':'123 134 264 235',
'6,7':'123 134 145','6,6':'123 134 145 235','6,12':'123 134 145 265','6,11':'123 134 145 235 265','6,13':'123 134 264 145 365',
'6,18':'123 134 145 156','6,17':'123 134 145 156 236','6,15':'123 134 145 235 156 246','6,16':'123 134 145 256 436','6,14':'123 134 145 235 256 436'}
B=[list(itertools.combinations(range(1,7),k)) for k in range(7)]
def srt(m):
    if len(set(m))<len(m): return 0,()
    s=1
    for i in range(len(m)):
        for j in range(i):
            if m[j]>m[i]: s=-s
    return s,tuple(sorted(m))
def wedge(a,b):
    r={}
    for s,x in a.items():
        for t,y in b.items():
            g,k=srt(s+t)
            if g: r[k]=r.get(k,0)+g*x*y
    return {k:v for k,v in r.items() if v}
def add(a,b,c=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
class Sp:
    def __init__(s): s.b=[]
    def red(s,v):
        for p,w in s.b:
            if p in v: v=add(v,w,-v[p])
        return v
    def put(s,v):
        v=s.red(v)
        if not v: return False
        p=min(v); c=Fr(1)/v[p]; w={k:x*c for k,x in v.items()}
        s.b=[(q,add(u,w,-u[p]) if p in u else u) for q,u in s.b]+[(p,w)]; return True
def rank(vs):
    s=Sp(); return sum(s.put(v) for v in vs)
def null(imgs): # relations between the vectors imgs, as dicts index -> coefficient
    s=[]; out=[]
    for i,v in enumerate(imgs):
        c={i:Fr(1)}
        for p,w,e in s:
            if p in v: f=v[p]; v=add(v,w,-f); c=add(c,e,-f)
        if v:
            p=min(v); f=Fr(1)/v[p]; s.append((p,{k:x*f for k,x in v.items()},{k:x*f for k,x in c.items()}))
        else: out.append(c)
    return out
def fmt(v): return ' '.join('%s%s*%s'%('+' if x>0 else '-',abs(x),''.join(map(str,k)) if isinstance(k,tuple) else k) for k,x in sorted(v.items()))
def run(name):
    d1={k:{} for k in range(1,7)}
    for w in A[name].split():
        i,j,k=map(int,w); g,p=srt((i,j)); d1[k][p]=d1[k].get(p,0)-g
    def d(s):
        r={}
        for q in range(len(s)): r=add(r,wedge(wedge({s[:q]:1},d1[s[q]]),{s[q+1:]:1}),(-1)**q)
        return r
    # Jacobi identity is d(d(x))=0
    for k in range(1,7):
        r={}
        for p,c in d1[k].items(): r=add(r,d(p),c)
        assert not r,name
    H=[];Bd=[Sp()]
    for k in range(7):
        im=[{a:Fr(b) for a,b in d(s).items()} for s in B[k]]
        ker=[{B[k][i]:c for i,c in z.items()} for z in null(im)]
        t=Sp(); t.b=list(Bd[k].b); H.append([v for v in ker if t.put(v)])
        n=Sp()
        for v in im: n.put(v)
        Bd.append(n)
    m={}
    for i,j in ((1,1),(1,2),(1,3),(2,2)): m[i,j]=[Bd[i+j].red(wedge(x,y)) for x in H[i] for y in H[j]]
    print(name,'betti',[len(h) for h in H],'ranks of H1H1,H1H2,H1H3,H2H2:',[rank(v) for v in m.values()])
    L='pqrstuvw'; top=tuple(range(1,7)); cub={}
    for a,b,c in itertools.combinations_with_replacement(range(len(H[2])),3):
        x=wedge(wedge(H[2][a],H[2][b]),H[2][c]).get(top,0); mult=6//{1:6,2:2,3:1}[len({a,b,c})]
        if x: cub[L[a]+L[b]+L[c]]=Fr(x*mult,6)
    print('   H2:',', '.join('%s=[%s]'%(L[i],fmt(v)) for i,v in enumerate(H[2]))); print('   cubic form w^3/6:',fmt(cub) or '0')
    n2=len(H[2]); print('   kernel of H1xH2 (basis vectors of H1 are the first closed 1-forms):',' ; '.join(fmt({str(i//n2+0)+L[i%n2]:c for i,c in z.items()}) for z in null(m[1,2])))
for n in A: run(n)
