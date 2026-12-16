# Evidence only, not part of a proof. Tests matrix values and parameters for
# research/deep-trivial-symplectic-root-words-commute-proof.md, not equality modulo relators.
# Written by symplectic-words-referee.
# Executable 3.4 and 3.3: words with parameters checked to be in J=(q^3), value checked by matrices.
import random
from check import *
def deep(g,q,N,flip):
    M=q**N; S,C=run(g,M,flip); R=S.roots
    J=q**3
    def e(*p): # p: list of (index,sign)
        return vec(g,list(p))
    simple=[e((i,1),(i+1,-1)) for i in range(g-1)]+[e((g-1,1),(g-1,1))]
    val=lambda w: S.mul(S.I(),*[S.x(r,t) for r,t in w])
    inv=lambda w:[(r,-t) for r,t in reversed(w)]
    com=lambda u,v:u+v+inv(u)+inv(v)
    K={}; W={}                      # W[beta](t): word for X_{-beta}(t), t in (q^K[beta])
    for a in simple: K[a]=3; W[a]=lambda t,a=a:[(neg(a),t)]
    def const(x,y,i,j): return next(c for (a,b,z,c) in C[x,y] if (a,b)==(i,j))
    def shortstep(be,ai,bp):        # E1
        c=const(neg(ai),neg(bp),1,1); assert abs(c)==1; K[be]=K[bp]+3
        W[be]=lambda t:com([(neg(ai),q**3)],W[bp](c*(t//q**3)))
    for d in range(2,g):
        for i in range(g-d): shortstep(e((i,1),(i+d,-1)),simple[i],e((i+1,1),(i+d,-1)))
    for i in range(g-2,-1,-1):
        la=e((i,1),(i,1)); ka=e((i,1),(i+1,1)); de=e((i+1,1),(i+1,1)); ai=simple[i]
        s1=const(neg(ai),neg(de),1,1); s2=const(neg(ai),neg(de),2,1); assert abs(s1)==abs(s2)==1
        K[la]=K[de]+7; K[ka]=K[la]+3
        def wl(t,ai=ai,de=de,s2=s2):
            z=(t//q**7)*s2*pow(q-1,-1,M)
            return com([(neg(ai),q**4)],W[de](z))+inv(com([(neg(ai),q**3)],W[de](q*z)))
        W[la]=wl
        def wk(t,ai=ai,de=de,la=la,s1=s1,s2=s2):
            z=s1*(t//q**3); return com([(neg(ai),q**3)],W[de](z))+W[la](-s2*q**6*z)
        W[ka]=wk
    for d in range(2,g):
        for i in range(g-d): shortstep(e((i,1),(i+d,1)),simple[i],e((i+1,1),(i+d,1)))
    pos=[r for r in R if S.positive(r)]; assert set(K)==set(pos)
    for be in pos:
        for _ in range(3):
            t=q**K[be]*random.randrange(1,q**3); w=W[be](t)
            assert all(neg(r) in simple and p%J==0 for r,p in w) and val(w)==S.x(neg(be),t)
    print('3.4 ok g',g,'q',q,'N',N,'K(g)=',max(K.values()))
    # 3.3 : Gauss algorithm on random words in X_{-alpha_i}, X_beta, with J parameters
    ht=lambda r:sum(r[k]*(g-k) for k in range(g))
    def nf(w,last=None):            # normal form from matrix value; order by height, 'last' last
        order=sorted(pos,key=ht); 
        if last: order=[r for r in order if r!=last]+[last]
        V=val(w); par={}
        for r in sorted(pos,key=ht):    # solve successively by weight = height filtration
            base=val([(x,par.get(x,0)) for x in order]); a,b=R[r]; cidx=(b[0],-b[1]); p,c=S.pos[a],S.pos[cidx]
            k=S.x(r,1)[p][c]; k=k if k==1 else -1
            par[r]=(k*(V[p][c]-base[p][c]))%M
        out=[(x,par[x]) for x in order]; assert val(out)==V and all(p%J==0 for _,p in out); return out
    for _ in range(6):
        w=[(random.choice([neg(a) for a in simple]+pos),J*random.randrange(M)) for _ in range(8)]
        nm=[];h=[];np_=nf([]) if False else [(r,0) for r in sorted(pos,key=ht)]
        for (r,t) in w:
            if r in pos: np_=nf(np_+[(r,t)]); continue
            al=neg(r); f=nf(np_,al); v,a=f[:-1],f[-1][1]; sa=S.s[al]; b=sa*t; u=1+a*b; ui=pow(u,-1,M); t1=t*ui
            H=[(r,-sa*b*ui),(al,a),(r,sa*b),(al,-a*ui)]
            v1=[]
            for (be,s_) in v:
                if s_%M==0: continue
                v1+=[(z,c*(-t1)**i*s_**j) for i,j,z,c in C[r,be]]+[(be,s_)]
            assert all(z in pos and z!=al and p%J==0 for z,p in v1)
            assert val(v+[(r,t1)])==val([(r,t1)]+v1)
            pair=lambda x,y:2*sum(p*q_ for p,q_ in zip(x,y))//sum(p*p for p in y)
            v2=[(z,p*pow(u,-pair(z,al),M)) for z,p in v1]; assert val(v1+H)==val(H+v2)
            t2=t1
            for (al2,u2,_) in reversed(h): t2=t2*pow(u2,pair(r,al2),M)
            nm.append((r,t2%M)); h.append((al,u,H)); np_=nf(v2+[(al,a*ui)])
        assert val(nm+[x for y in h for x in y[2]]+np_)==val(w) and all(p%J==0 for _,p in nm)
    print('3.3 ok')
deep(3,2,30,False); deep(3,6,26,True); deep(4,3,36,True)
