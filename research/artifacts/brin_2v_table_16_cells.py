"""A table with 176 cells that Brin's group 2V fills, and that forces a copy of 2V in every group that fills it.

A line  "r : c = s , c' = s'"  of TABLE lists the filled cells of one row: r*c = s, r*c' = s'.  Rows, columns and
symbols are separate sets of labels; the names only say which elements of 2V fill the table.  Products are read
from left to right.  Run:  python3 brin_2v_table_16_cells.py   (no packages needed, a few seconds).

What is checked
 1. The table is a partial Latin square, and every cell is a true product in 2V (exact arithmetic on Cantor squares).
 2. Different rows (columns, symbols) are different elements of 2V.  So 2V fills the table.
 3. The cells force the 25 relations of the presentation of 2V in M. Quick, arXiv:1901.04409, Theorem 1.2, in the form
    explained in the comments of build(), and every label is a word in the three generators.  "Force" means: derived
    from the cells by inverses, uniqueness of products and the associative law, nothing else.
"""
import itertools
K=5
GR=[(''.join(a),''.join(b)) for a in itertools.product('01',repeat=K) for b in itertools.product('01',repeat=K)]
class El:
    __slots__=('m','k')
    def __init__(s,m): s.m=m; s.k=tuple(m[g] for g in GR)
    def __eq__(s,o): return s.k==o.k
    def __hash__(s): return hash(s.k)
    def ap(s,u,v):
        if len(u)>=K and len(v)>=K:
            a,b=s.m[(u[:K],v[:K])]; return a+u[K:],b+v[K:]
        eu=[''.join(x) for x in itertools.product('01',repeat=max(0,K-len(u)))]
        ev=[''.join(x) for x in itertools.product('01',repeat=max(0,K-len(v)))]
        P=None
        for x in eu:
            for y in ev:
                a,b=s.ap(u+x,v+y)
                assert a.endswith(x) and b.endswith(y),'grid too coarse'
                q=(a[:len(a)-len(x)],b[:len(b)-len(y)])
                assert P in (None,q),'grid too coarse'
                P=q
        return P
    def __mul__(s,o): return El({g:o.ap(*s.m[g]) for g in GR})
def frompairs(ps):
    m={}
    for g in GR:
        im=g
        for (a,b),(c,d) in ps:
            if g[0].startswith(a) and g[1].startswith(b): im=(c+g[0][len(a):],d+g[1][len(b):])
        m[g]=im
    return El(m)
def swap(a,b): return frompairs([(a,b),(b,a)])
D=[(x,y) for x in ('00','01','10','11') for y in ('00','01','10','11')]
def perm(f): return frompairs([(D[i],D[f(i)]) for i in range(16)])
def add(al,d,x): return (al[0]+x,al[1]) if d==1 else (al[0],al[1]+x)
def U(d,x,i,j): return swap(add(D[i],d,str(x)),D[j])
ONE=frompairs([])
class Pres:
    """labels = elements of 2V; triples (x,y,z) mean xy=z.  'defs' introduce z, 'rels' are relations."""
    def __init__(s):
        s.id={ONE:0}; s.el=[ONE]; s.name=['1']; s.steps=[]
    def lab(s,g,n):
        if g not in s.id: s.id[g]=len(s.el); s.el.append(g); s.name.append(n)
        return s.id[g]
    def gen(s,g,n): i=s.lab(g,n); s.steps.append(('gen',i)); return i
    def mul(s,x,y,n=None):
        g=s.el[x]*s.el[y]; new=g not in s.id
        z=s.lab(g,n or '(%s*%s)'%(s.name[x],s.name[y]))
        s.steps.append(('def' if new else 'rel',x,y,z)); return z
    def ldiv(s,x,z,n):
        """y with xy=z (conjugation: y = x^-1 z)"""
        # inverse of x by inverting pieces
        inv=El(invert(s.el[x])); g=inv*s.el[z]; new=g not in s.id
        y=s.lab(g,n); s.steps.append(('def' if new else 'rel',x,y,z)); return y
    def conj(s,a,g,n): return s.ldiv(g,s.mul(a,g),n)
def invert(e):
    # e maps grid cell g to (a,b); build the inverse on the grid
    m={}
    fine={}
    for g in GR: fine[e.m[g]]=g
    for h in GR:
        # find image cell(s) related to h
        r=None
        for i in range(len(h[0])+1):
            for j in range(len(h[1])+1):
                q=(h[0][:i],h[1][:j])
                if q in fine: g=fine[q]; r=(g[0]+h[0][i:],g[1]+h[1][j:])
        if r is None:
            P=None
            L0=max(len(k[0]) for k in fine); L1=max(len(k[1]) for k in fine)
            for x in itertools.product('01',repeat=max(0,L0-K)):
                for y in itertools.product('01',repeat=max(0,L1-K)):
                    x_,y_=''.join(x),''.join(y); hh=(h[0]+x_,h[1]+y_); rr=None
                    for i in range(len(hh[0])+1):
                        for j in range(len(hh[1])+1):
                            q=(hh[0][:i],hh[1][:j])
                            if q in fine: g=fine[q]; rr=(g[0]+hh[0][i:],g[1]+hh[1][j:])
                    assert rr and rr[0].endswith(x_) and rr[1].endswith(y_)
                    qq=(rr[0][:len(rr[0])-len(x_)],rr[1][:len(rr[1])-len(y_)])
                    assert P in (None,qq); P=qq
            r=P
        m[h]=r
    return m
def build():
    P=Pres(); E=P.el
    s=P.gen(perm(lambda i:(i+1)%16),'s'); t=P.gen(perm(lambda i:{0:1,1:0}.get(i,i)),'t0')
    # ---- S_16 (Moore's presentation)
    s2=P.mul(s,s,'s2'); s4=P.mul(s2,s2,'s4'); s8=P.mul(s4,s4,'s8'); assert P.mul(s8,s8)==0
    assert P.mul(t,t)==0
    y=P.mul(t,s,'y'); y2=P.mul(y,y,'y2'); y4=P.mul(y2,y2,'y4'); y8=P.mul(y4,y4,'y8'); assert P.mul(y8,y8)==y
    T=[t]
    for j in range(1,9): T.append(P.conj(T[-1],s,'t%d'%j))
    w=P.mul(t,T[1],'r'); e=P.mul(w,t,'(0 2)'); assert P.mul(T[1],w)==e
    for j in range(2,9):
        u=P.mul(t,T[j],'u%d'%j); assert P.mul(T[j],t)==u
    a03=P.conj(e,T[2],'(0 3)')
    # ---- c, R2
    c0=ONE
    for al in [(1,0),(1,1),(2,0),(2,1)]: c0=c0*swap(D[0],add(D[al[0]],al[0],str(al[1])))
    c=P.gen(c0,'c')
    p=P.mul(P.mul(s,a03,'sp'),w,'p')
    for g in (p,T[3]):
        v=P.mul(c,g); assert P.mul(g,c)==v
    # ---- (15): T_i = (0 3)^(c^i)
    X=[a03]
    for i,(d,x) in enumerate([(1,0),(1,1),(2,0),(2,1)]):
        X.append(P.conj(X[-1],c,'U%d%d(%d,3)'%(d,x,d))); assert E[X[-1]]==U(d,x,d,3)
    Q={(1,0):X[1],(1,1):X[2],(2,0):X[3],(2,1):X[4]}
    # ---- R7, conjugated by (0 3)
    w0=P.mul(a03,c); c1=P.mul(w0,a03,"c'")
    assert P.mul(P.mul(X[1],X[2]),P.mul(X[3],X[4]))==c1
    # ---- R3
    a04=P.conj(a03,T[3],'(0 4)'); q1=P.mul(a04,e,'q1'); q2=P.mul(a04,t,'q2')
    for d,q in ((1,q1),(2,q2)):
        for x in (0,1):
            v=P.mul(Q[d,x],q); assert P.mul(q,Q[d,x])==v
    # ---- R4
    sig2=P.mul(s,T[4],'s*t4'); W={}
    for d,sg in ((1,s2),(2,sig2)):
        for x in (0,1):
            W[d,x]=P.conj(Q[d,x],sg,'U%d%d(3,5)'%(d,x)); assert E[W[d,x]]==U(d,x,3,5)
            v=P.mul(c,W[d,x]); assert P.mul(W[d,x],c)==v
    # ---- R5 with alpha=3, beta=5, gamma=2
    Y={x:P.conj(Q[1,x],T[1],'U1%d(2,3)'%x) for x in (0,1)}
    for x in (0,1):
        assert E[Y[x]]==U(1,x,2,3)
        for z in (0,1):
            l=P.mul(Q[2,z],P.mul(W[1,x],Q[2,z])); r=P.mul(Y[x],P.mul(W[2,z],Y[x])); assert l==r
    # ---- R6
    V=[P.mul(Y[x],P.mul(Q[1,x],Y[x]),'V1%d'%x) for x in (0,1)]; assert P.mul(*V)==T[1]
    Z={x:P.conj(Q[2,x],T[1],'U2%d(1,3)'%x) for x in (0,1)}
    for x in (0,1): assert E[Z[x]]==U(2,x,1,3)
    V=[P.mul(Q[2,x],P.mul(Z[x],Q[2,x]),'V2%d'%x) for x in (0,1)]; assert P.mul(*V)==T[1]
    return P

class Clo:
    def __init__(s): s.p=[]; s.R=[]; s.iv=[]; s.q=[]; s.one=s.new(); s.uni(s.one,s.iv[s.one])
    def new(s):
        a=len(s.p); s.p+=[a,a+1]; s.R+=[{},{}]; s.iv+=[a+1,a]; return a
    def f(s,a):
        while s.p[a]!=a: s.p[a]=s.p[s.p[a]]; a=s.p[a]
        return a
    def uni(s,a,b):
        st=[(a,b)]
        while st:
            a,b=st.pop(); a,b=s.f(a),s.f(b)
            if a==b: continue
            if len(s.R[a])<len(s.R[b]): a,b=b,a
            if b==s.f(s.one): a,b=b,a
            s.p[b]=a
            for y,z in s.R[b].items(): s.q.append((a,y,z))
            s.R[b]={}
            st.append((s.iv[a],s.iv[b]))
    def add(s,x,y,z): s.q.append((x,y,z))
    def run(s):
        f=s.f; iv=s.iv
        while s.q:
            x,y,z=s.q.pop(); x,y,z=f(x),f(y),f(z); o=f(s.one)
            if x==o: s.uni(y,z); continue
            if y==o: s.uni(x,z); continue
            if z==o: s.uni(y,iv[x]); continue
            X,Y,Z=f(iv[x]),f(iv[y]),f(iv[z])
            forms=((x,y,z),(y,Z,X),(Z,x,Y),(Y,X,Z),(z,Y,x),(X,z,y)); fresh=False
            for a,b,c in forms:
                d=s.R[a].get(b)
                if d is None: s.R[a][b]=c; fresh=True
                elif f(d)!=f(c): s.uni(d,c); fresh=True; s.q.append((x,y,z)); break
            else:
                if fresh:
                    for a,b,c in forms:
                        Rb,Rc=s.R[b],s.R[c]
                        if len(Rb)<=len(Rc):
                            for w,v in Rb.items():
                                u=Rc.get(w)
                                if u is not None: s.q.append((a,v,u))
                        else:
                            for w,u in Rc.items():
                                v=Rb.get(w)
                                if v is not None: s.q.append((a,v,u))
                        # inverse pair: b*b^-1=1 so c*b^-1=a is one of the forms already
    def is_(s,x,y,z):
        f=s.f; x,y,z=f(x),f(y),f(z); o=f(s.one)
        if x==o: return y==z
        if y==o: return x==z
        if z==o: return y==f(s.iv[x])
        d=s.R[x].get(y)
        if d is None: return False
        return f(d)==z

TABLE="""
1 : 1 = 1 , s = s , t0 = t0 , s4 = s4 , s8 = s8 , y2 = y2 , y4 = y4 , y8 = y8 , t1 = t1 , t3 = t3 , t4 = t4 , t6 = t6 , t8 = t8 , c = c , p = p , U10(2,3) = U10(2,3) , s^-1 = s^-1
s : 1 = s , s = s2 , t1 = y , t3 = (t2*s) , s^-1 = 1 , (t3*s)^-1 = t3
t0 : 1 = t0 , s = y , t1 = r , t2 = u2 , t5 = u5 , t7 = u7
s4 : 1 = s4 , s4 = s8
s8 : 1 = s8 , s8 = 1
y4 : 1 = y4 , y4 = y8
y8 : 1 = y8 , y8 = y
t1 : 1 = t1 , (0 2) = r , U20(1,3) = (U20(2,3)*t1) , (U10(1,3)*t1)^-1 = U10(1,3) , (U11(1,3)*t1)^-1 = U11(1,3) , (U21(2,3)*t1)^-1 = U21(2,3)
(t1*s) : t2 = s , s^-1 = t1
t2 : s = (t2*s) , t0 = u2 , t2 = 1 , (0 2) = ((0 2)*t2)^-1
t3 : t3 = 1 , ((0 3)*t3)^-1 = (0 3)
(t4*s) : t5 = s , s^-1 = t4
t5 : t0 = u5 , t5 = 1
(t6*s) : t7 = s , s^-1 = t6
t7 : t0 = u7 , t7 = 1
(0 2) : t0 = r , (0 2) = 1
u3 : t0 = t3 , t3 = t0
u4 : t0 = t4 , t4 = t0
u6 : t0 = t6 , t6 = t0
u8 : t0 = t8 , t8 = t0
(0 3) : 1 = (0 3) , t2 = ((0 2)*t2)^-1 , ((0 3)*c) = c
c : 1 = c , p = (c*p) , U20(2,3) = (U11(1,3)*c) , U21(3,5) = (c*U21(3,5)) , (c*U20(3,5))^-1 = U20(3,5)
p : 1 = p , c = (c*p)
U10(1,3) : 1 = U10(1,3) , (U10(1,3)*c) = c , (U10(1,3)*U11(1,3)) = U11(1,3) , (U10(1,3)*q1) = q1 , (U10(1,3)*s2) = s2 , (U10(1,3)*U10(2,3)) = U10(2,3)
U11(1,3) : 1 = U11(1,3) , c = (U11(1,3)*c) , (U11(1,3)*q1) = q1 , (U11(1,3)*s2) = s2 , U11(2,3) = (U11(1,3)*U11(2,3))
U20(2,3) : t1 = (U20(2,3)*t1) , U20(2,3) = 1 , (U20(2,3)*c) = c , q2 = (U20(2,3)*q2) , (U20(2,3)*(U10(3,5)*U20(2,3))) = (U10(3,5)*U20(2,3)) , (U20(2,3)*(U11(3,5)*U20(2,3))) = (U11(3,5)*U20(2,3)) , U20(1,3) = (U20(1,3)*U20(2,3))^-1
U21(2,3) : 1 = U21(2,3) , t1 = (U21(2,3)*t1) , U20(2,3) = (U20(2,3)*U21(2,3))^-1 , U21(2,3) = 1 , q2 = (U21(2,3)*q2) , (U10(3,5)*U21(2,3)) = (U21(2,3)*(U10(3,5)*U21(2,3)))
(0 4) : t0 = q2 , (0 2) = q1 , q2 = t0 , ((0 3)*t3)^-1 = t3
q2 : 1 = q2 , U20(2,3) = (U20(2,3)*q2) , U21(2,3) = (U21(2,3)*q2)
U10(3,5) : 1 = U10(3,5) , U20(2,3) = (U10(3,5)*U20(2,3)) , (c*U10(3,5)) = c , (U10(3,5)*U21(2,3)) = U21(2,3)
U11(3,5) : 1 = U11(3,5) , U20(2,3) = (U11(3,5)*U20(2,3)) , (c*U11(3,5)) = c
U20(3,5) : 1 = U20(3,5) , U11(2,3) = (U20(3,5)*U11(2,3)) , (t3*s)^-1 = (U20(2,3)*(t3*s))^-1 , (c*U20(3,5))^-1 = c^-1
U21(3,5) : c = (c*U21(3,5)) , U21(3,5) = 1 , U11(2,3) = (U21(3,5)*U11(2,3)) , (U21(3,5)*U10(2,3)) = U10(2,3) , (t3*s)^-1 = (U21(2,3)*(t3*s))^-1
U10(2,3) : 1 = U10(2,3) , (U21(3,5)*U10(2,3)) = (U21(2,3)*(U10(3,5)*U21(2,3))) , (U10(1,3)*t1)^-1 = t1
U11(2,3) : U11(2,3) = 1 , (U20(2,3)*(U11(3,5)*U20(2,3))) = (U20(3,5)*U11(2,3)) , (U21(2,3)*(U11(3,5)*U21(2,3))) = (U21(3,5)*U11(2,3)) , (U11(1,3)*t1)^-1 = t1
(U20(3,5)*U10(2,3)) : U10(2,3) = U20(3,5) , (U20(2,3)*(U10(3,5)*U20(2,3))) = U10(2,3)
(U11(3,5)*U21(2,3)) : U21(2,3) = U11(3,5) , (U21(2,3)*(U11(3,5)*U21(2,3))) = U21(2,3)
V10 : (U10(1,3)*U10(2,3)) = U10(1,3) , (U11(1,3)*t1)^-1 = (U11(1,3)*U11(2,3))
U21(1,3) : (U21(1,3)*U21(2,3)) = U21(2,3) , (U21(2,3)*t1)^-1 = t1
V20 : U20(2,3) = (U20(1,3)*U20(2,3))^-1 , (U21(1,3)*U21(2,3)) = (U21(2,3)*t1)
s2^-1 : s = s^-1 , s4 = s2 , (U10(1,3)*s2) = U10(3,5) , (U11(1,3)*s2) = U11(3,5)
y^-1 : s = t1 , t0 = s^-1 , y2 = y
y2^-1 : y2 = 1 , y4 = y2
(t3*s)^-1 : s = t4 , t3 = s^-1 , U20(2,3) = (U20(2,3)*(t3*s))^-1 , U21(2,3) = (U21(2,3)*(t3*s))^-1
(t5*s)^-1 : s = t6 , t5 = s^-1
(t7*s)^-1 : s = t8 , t7 = s^-1
c^-1 : 1 = c^-1 , c = 1 , ((0 3)*c) = U10(1,3) , (U10(1,3)*c) = U11(1,3) , (U20(2,3)*c) = U21(2,3) , (c*U10(3,5)) = U10(3,5) , (c*U11(3,5)) = U11(3,5)
sp^-1 : s = (0 3) , p = r
(c*t3)^-1 : t3 = c^-1 , c = t3
c'^-1 : ((0 3)*c) = (0 3) , (U10(1,3)*U11(1,3)) = (U20(2,3)*U21(2,3))^-1
q1^-1 : q2 = r , (U10(1,3)*q1) = U10(1,3) , (U11(1,3)*q1) = U11(1,3)
"""

def main():
    P=build(); el=list(P.el); name=list(P.name); idx=dict(P.id); inv={}
    for i in range(len(P.el)):
        g=El(invert(el[i])); assert el[i]*g==ONE and g*el[i]==ONE
        if g not in idx: idx[g]=len(el); el.append(g); name.append(name[i]+'^-1')
        inv[i]=idx[g]; inv[idx[g]]=i
    num={x:i for i,x in enumerate(name)}; assert len(num)==len(name)
    cells=[]
    for line in TABLE.strip().splitlines():
        r,rest=line.split(' : ')
        for cs in rest.split(' , '): c,s=cs.split(' = '); cells.append((num[r],num[c],num[s]))
    assert len(set(cells))==len(cells)
    for i,j in ((0,1),(0,2),(1,2)): assert len({(t[i],t[j]) for t in cells})==len(cells)
    assert all(el[r]*el[c]==el[s] for r,c,s in cells)
    print('1. partial Latin square, all cells are true products in 2V:',len(cells),'cells,',*('%d %s'%(len({t[k] for t in cells}),w) for k,w in enumerate(('rows,','columns,','symbols'))))
    for k in range(3): L=[el[i] for i in {t[k] for t in cells}]; assert len(set(L))==len(L)
    assert any(t[0]==0 for t in cells) and any(t[1]==0 for t in cells)
    print('2. different labels of one kind are different elements of 2V')
    C=Clo(); lab={}
    def L(g,k):
        if g==0 and k<2: return C.one          # row 1 and column 1 can be taken to be the identity
        if (g,k) not in lab: lab[g,k]=C.new()
        return lab[g,k]
    for t in cells: C.add(*(L(g,k) for k,g in enumerate(t)))
    E={0:C.one}
    for st in P.steps:                          # the three generators are read off from labels of the table
        if st[0]=='gen':
            g=st[1]; c=[lab[g,k] for k in (2,0,1) if (g,k) in lab]+[C.iv[lab[inv[g],k]] for k in (2,0,1) if (inv[g],k) in lab]; E[g]=c[0]
    rel=[]
    for st in P.steps:
        if st[0]=='def':                        # a name for a product, not a relation
            new=[q for q in st[1:] if q not in E]; assert len(new)==1; E[new[0]]=C.new(); C.add(*(E[q] for q in st[1:]))
        elif st[0]=='rel': rel.append(st[1:])
    C.run()
    assert all(C.is_(*(E[q] for q in t)) for t in rel)
    ok={C.f(v) for v in E.values()}|{C.f(C.iv[v]) for v in E.values()}
    assert all(C.f(v) in ok for v in lab.values())
    print('3. the cells force all',len(rel),'relations, and all',len(lab),'labels are words in the generators')
if __name__=='__main__': main()
