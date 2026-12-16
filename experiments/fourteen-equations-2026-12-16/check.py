"""Exact check of the fourteen equations of fourteen-equations-force-an-unknown, and of four consequences.

Elements are pairs (matrix, automorphism): the matrix is in SL_3 over F_5[x^+-1, y^+-1], stored as
dictionaries exponent -> coefficient, and the automorphism is a monomial substitution with signs,
together with a flag for the flip tau(g) = D J g^(-T) J D^(-1), D = diag(1,-1,1).
Run: python3 -S check.py   (well under a second, no packages)
"""
P=5
def padd(f,g,c=1):
    h=dict(f)
    for m,v in g.items():
        w=(h.get(m,0)+c*v)%P
        if w: h[m]=w
        else: h.pop(m,None)
    return h
def pmul(f,g):
    h={}
    for m,v in f.items():
        for n,w in g.items():
            k=(m[0]+n[0],m[1]+n[1]); h[k]=(h.get(k,0)+v*w)%P
    return {k:v for k,v in h.items() if v}
one={(0,0):1}
def I(): return [[dict(one) if i==j else {} for j in range(3)] for i in range(3)]
def mm(A,B):
    R=[[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s={}
            for k in range(3): s=padd(s,pmul(A[i][k],B[k][j]))
            R[i][j]=s
    return R
def det2(A,r,c):
    return padd(pmul(A[r[0]][c[0]],A[r[1]][c[1]]),pmul(A[r[0]][c[1]],A[r[1]][c[0]]),-1)
def inv(A):  # det 1
    R=[[None]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            r=[t for t in range(3) if t!=i]; c=[t for t in range(3) if t!=j]
            m=det2(A,r,c)
            if (i+j)%2: m={k:(-v)%P for k,v in m.items()}
            R[j][i]=m
    return R
def e(i,j,f):
    M=I(); M[i-1][j-1]=dict(f); return M
# automorphism of R: x -> cx * x^A.., y -> cy * ...   stored as ((cx,(p,q)),(cy,(r,s))), with flag tau
def rapp(phi,f):
    (cx,mx),(cy,my)=phi; h={}
    for (i,j),v in f.items():
        c=v*pow(cx,i%4,P)*pow(cy,j%4,P)%P
        k=(i*mx[0]+j*my[0], i*mx[1]+j*my[1]); h[k]=(h.get(k,0)+c)%P
    return {k:v for k,v in h.items() if v}
def rcomp(p,q): # p after q
    out=[]
    for (c,m) in q:
        f=rapp(p,{m:c}); (mm_,cc),=f.items(); out.append((cc,mm_))
    return tuple(out)
rid=((1,(1,0)),(1,(0,1)))
# tau: g -> D J g^{-T} J D^-1 with D=diag(1,-1,1)
def tau(M):
    N=inv(M); T=[[N[j][i] for j in range(3)] for i in range(3)]
    S=[[T[2-i][2-j] for j in range(3)] for i in range(3)]
    d=[1,-1,1]
    return [[{k:(v*d[i]*d[j])%P for k,v in S[i][j].items()} for j in range(3)] for i in range(3)]
def act(q,M):
    phi,t=q
    M=[[rapp(phi,M[i][j]) for j in range(3)] for i in range(3)]
    return tau(M) if t else M
def qmul(p,q): return (rcomp(p[0],q[0]),p[1]^q[1])
def rinv(phi):
    (cx,(a,b)),(cy,(c,d))=phi; D=a*d-b*c; assert D in(1,-1)
    # exponent matrix inverse
    A=((d*D,-b*D),(-c*D,a*D))
    psi=((1,A[0]),(1,A[1])); z=rcomp(phi,psi) # = signs
    psi=((pow(z[0][0],3,P),A[0]),(pow(z[1][0],3,P),A[1]))
    assert rcomp(phi,psi)==rid and rcomp(psi,phi)==rid
    return psi
def mul(g,h): return (mm(g[0],act(g[1],h[0])),qmul(g[1],h[1]))
def ginv(g):
    qi=(rinv(g[1][0]),g[1][1]); return (act(qi,inv(g[0])),qi)
E=(I(),(rid,0))
def prod(*gs):
    r=E
    for g in gs: r=mul(r,g)
    return r
def comm(g,h): return prod(g,h,ginv(g),ginv(h))
def pw(g,n): return prod(*([g]*n))
x={(1,0):1}; y={(0,1):1}
a=(e(1,2,one),(rid,0)); c=(e(3,1,x),(rid,0))
theta=((4,(0,1)),(4,(1,0)))   # x->-y, y->-x
k=(I(),(theta,1))
u=(I(),(((1,(1,0)),(1,(1,1))),0))  # x->x, y->xy
b=prod(k,a,k); d=prod(k,c,k)
assert b==(e(2,3,one),(rid,0)); assert d==(e(3,1,y),(rid,0))
Dl=prod(u,k,ginv(u),k,u)

S=Dl; Si=ginv(S)
c1=prod(S,c,Si); c2=prod(S,S,c,Si,Si); ac=comm(a,c)
rel=[('a^5',pw(a,5)),('k^2',pw(k,2)),('D^4',pw(S,4)),('(kD)^2',pw(prod(k,S),2)),
('[u,a]',comm(u,a)),('[u,b]',comm(u,b)),('[u,c]',comm(u,c)),
('d = D^-1 c^-1 D',prod(d,Si,c,S)),
('[a,[a,b]]',comm(a,comm(a,b))),
('[[a,c],a]',comm(ac,a)),('[[a,c],c]',comm(ac,c)),('[[a,c],d]',comm(ac,d)),('[[a,c],D^2 c D^-2]',comm(ac,c2)),
('u d u^-1 = [[c,a],[b,d]]',prod(u,d,ginv(u),ginv(comm(comm(c,a),comm(b,d)))))]
for n,v in rel: print(n, v==E)
print(len(rel),'equations, all true:',all(v==E for n,v in rel))
con=[('[c,d]',comm(c,d)),('c^5',pw(c,5)),('[[a,c],D c D^-1]',comm(ac,c1)),('[c,D^2 c D^-2]',comm(c,c2)),
('c_2^-1 = [[d^-1,a],u[b,c_1^-1]u^-1]',prod(c2,comm(comm(ginv(d),a),prod(u,comm(b,ginv(c1)),ginv(u)))))]
print('consequences, all true:',all(v==E for n,v in con))
print('false relations are rejected:',comm(ac,b)!=E,comm(a,b)!=E,comm(c,a)!=E)
Y=prod(ginv(u),d,u)
print('y = u^-1 d u has third row',Y[0][2],'and trivial automorphism:',Y[1]==(rid,0))
print('D^2 is not trivial:',pw(S,2)!=E)
