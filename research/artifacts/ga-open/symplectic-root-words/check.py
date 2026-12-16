# Evidence only, not part of a proof. Tests matrix values and parameters for
# research/deep-trivial-symplectic-root-words-commute-proof.md, not equality modulo relators.
# Written by symplectic-words-referee.
import random, itertools, sys
random.seed(7)
# roots of C_g as vectors; weights are (index, sign)
def setup(g):
    W=[(i,s) for i in range(g) for s in (1,-1)]
    pos={}                       # order v_1..v_g, v_g*..v_1*
    for i in range(g): pos[(i,1)]=i; pos[(i,-1)]=2*g-1-i
    roots={}
    for w in W: roots[vec(g,[w,w])]=(w,w)
    for a,b in itertools.combinations(W,2):
        if a[0]!=b[0]: roots[vec(g,[a,b])]=(a,b)
    assert len(roots)==2*g*g
    return W,pos,roots
def vec(g,ws):
    v=[0]*g
    for (i,s) in ws: v[i]+=s
    return tuple(v)
def om(a,b): return a[1] if a[0]==b[0] and a[1]==-b[1] else 0
def neg(a): return tuple(-x for x in a)
def add(a,b,i=1,j=1): return tuple(i*x+j*y for x,y in zip(a,b))
class G:
    def __init__(s,g,M,flip=False):
        s.g=g;s.M=M;s.n=2*g
        s.W,s.pos,s.roots=setup(g); s.s={}
        s.sg={r:(random.choice((1,-1)) if flip else 1) for r in s.roots}
    def I(s): return tuple(tuple(int(i==j)%s.M for j in range(s.n)) for i in range(s.n))
    def x(s,r,t):
        A=[list(row) for row in s.I()]; a,b=s.roots[r]; t=t*s.sg[r]
        terms=[(a,b)] if a==b else [(a,b),(b,a)]
        for (p,q_) in terms:                       # p (x) q_ : x -> om(q_,x) p
            c=(q_[0],-q_[1]); A[s.pos[p]][s.pos[c]]=(A[s.pos[p]][s.pos[c]]+t*om(q_,c))%s.M
        return tuple(map(tuple,A))
    def mul(s,*Ms):
        R=Ms[0]
        for B in Ms[1:]:
            BT=list(zip(*B)); R=tuple(tuple(sum(a*b for a,b in zip(r,c))%s.M for c in BT) for r in R)
        return R
    def com(s,r,a,q_,b): return s.mul(s.x(r,a),s.x(q_,b),s.x(r,-a),s.x(q_,-b))
    def positive(s,r): return next(c for c in r if c)>0
    def combos(s,r,q_): return [(i,j,add(r,q_,i,j)) for i in range(1,4) for j in range(1,4) if add(r,q_,i,j) in s.roots]
def sgn(G_,f,target):
    for c in (1,-1):
        if f(c)==target: return c
    return None
def run(g,M,flip):
    S=G(g,M,flip); Id=S.I(); R=S.roots; rnd=lambda:random.randrange(M)
    # symplectic form, homomorphism, triangularity
    for r in R:
        a,b=rnd(),rnd(); assert S.mul(S.x(r,a),S.x(r,b))==S.x(r,a+b)
        X=S.x(r,a)
        assert all(X[i][j]==0 for i in range(S.n) for j in range(S.n) if (i>j if S.positive(r) else i<j))
        J=[[0]*S.n for _ in range(S.n)]
        for w in S.W: J[S.pos[w]][S.pos[(w[0],-w[1])]]=w[1]%M
        J=tuple(map(tuple,J)); assert S.mul(tuple(zip(*X)),J,X)==J
    # Chevalley constants c_ij exist for all pairs
    C={}
    for r in R:
        for q_ in R:
            if add(r,q_)==tuple([0]*g): continue
            cb=S.combos(r,q_)
            sol=[c for c in itertools.product((-2,-1,1,2),repeat=len(cb))
                 if S.mul(Id,*[S.x(z,c[k]) for k,(i,j,z) in enumerate(cb)])==S.com(r,1,q_,1)]
            assert sol,(r,q_)
            ok=[c for c in sol if all(S.mul(Id,*[S.x(z,c[k]*a**i*b**j) for k,(i,j,z) in enumerate(cb)])==S.com(r,a,q_,b)
                 for a,b in [(rnd(),rnd()) for _ in range(3)])]
            assert ok; C[r,q_]=[(i,j,z,ok[0][k]) for k,(i,j,z) in enumerate(cb)]
    # E1, E2
    for r,(a,b) in R.items():
        for z in S.W:
            if a!=b and z[0] not in (a[0],b[0]):
                ga=vec(g,[a,(z[0],-z[1])]); de=vec(g,[z,b])
                assert [(i,j,y,abs(c)) for i,j,y,c in C[ga,de]]==[(1,1,r,1)]
                assert not {ga,de}&{r,neg(r)}
            if a==b and z[0]!=a[0]:
                ga=vec(g,[a,(z[0],-z[1])]); de=vec(g,[z,z]); ka=add(ga,de)
                assert sorted((i,j,y,abs(c)) for i,j,y,c in C[ga,de])==sorted([(1,1,ka,1),(2,1,r,1)])
                assert not {ga,de,ka}&{r,neg(r)} and C[ka,r]==[]
    # h_alpha and (3.2) on matrices; Psi closed, no +-alpha
    for al in R:
        def Dm(s_,a,b):
            ui=pow(1+a*b,-1,M)
            return S.mul(S.x(neg(al),-s_*b*ui),S.x(al,a),S.x(neg(al),s_*b),S.x(al,-a*ui)), S.mul(S.x(al,a*ui),S.x(neg(al),-s_*b),S.x(al,-a),S.x(neg(al),s_*b*ui))
        diag=lambda D: not any(D[i][j] for i in range(S.n) for j in range(S.n) if i!=j)
        prs=[(6*rnd(),6*rnd()) for _ in range(8)]+[(6,6)]
        prs=[(a,b) for a,b in prs if (1+a*b)%M and __import__('math').gcd(1+a*b,M)==1]
        sols=[s_ for s_ in (1,-1) if all(diag(Dm(s_,a,b)[0]) for a,b in prs)]
        assert len(sols)==1,(al,sols)
        S.s[al]=sols[0]; aa=sum(x*x for x in al)
        for a,b in prs:
            D,Di=Dm(sols[0],a,b); assert S.mul(D,Di)==Id; u=1+a*b
            for ga in R:
                n=2*sum(x*y for x,y in zip(al,ga))//aa; t=rnd()
                assert S.mul(D,S.x(ga,t),Di)==S.x(ga,t*pow(u,n,M))
        for ga in R:
            if ga in (al,neg(al)): continue
            Psi={add(al,ga,i,j) for i in range(-4,5) for j in range(1,5)}&set(R)
            assert ga in Psi and al not in Psi and neg(al) not in Psi and not any(neg(d) in Psi for d in Psi)
            for d in Psi:
                for d2 in Psi: assert all(z in Psi for _,_,z in S.combos(d,d2))
                for e_ in (al,neg(al)): assert all(z in Psi for _,_,z in S.combos(e_,d))
    print('ok',g,M,'random signs' if flip else 'standard')
    return S,C
if __name__=='__main__':
    for g,M,f in [(3,6**6,False),(3,6**6,True),(3,1009,True),(4,2**12,True),(5,6**5,True)]: run(g,M,f)
