# Test for "A group that finite matrices cannot imitate", by an AI agent that refereed it. Evidence, not a proof.
# Run: python3 check.py
# Exact test of the relations of Section 1 and Detail A on random finite states of the lamps.
# lamp of T: tuple of positive ints, trailing 1s stripped; lamp 0t: ('0', t)
import random
random.seed(5)
def norm(t):
    t=list(t)
    while t and t[-1]==1: t.pop()
    return tuple(t)
def cons(k,t): return norm((k,)+t)
def head(t): return (t[0],t[1:]) if t else (1,())
# a program = (perm on T, indicator J on T); inverse not needed: all are built from involutions
class P:
    def __init__(s,p,J): s.p=p; s.J=J
def app(m,st):
    lit,sg=st
    if isinstance(m,tuple):          # product, right factor first
        for q in reversed(m): st=app(q,st)
        return st
    if isinstance(m,P):
        o=set();par=0
        for (r,t) in lit:
            if r=='0': o.add((r,t))
            else:
                par^=m.J(t); o.add(('T',m.p(t)))
        return (frozenset(o),sg^par)
    return m(st)
def eq(a,b,n=150):
    return all(app(a,s)==app(b,s) for s in (rnd() for _ in range(n)))
def rnd():
    l=set()
    for _ in range(random.randint(0,14)):
        t=norm(tuple(random.choice([1,1,2,2,3,4,5,6]) for _ in range(random.randint(0,5))))
        l.add((random.choice('0TTT'),t))
    return (frozenset(l),random.randint(0,1))
def sigma(st):
    # 0t<->t
    return (frozenset((('T',t) if r=='0' else ('0',t)) for r,t in st[0]),st[1])
def p(k):
    def f(st):
        o=set()
        for r,t in st[0]:
            if r=='0': o.add(('T',cons(k,t)))
            else:
                h,u=head(t)
                o.add(('0',u) if h==k else (r,t))
        return (frozenset(o),st[1])
    return f
def x(st): return (st[0]^{('0',())},st[1])
def c(st): return (st[0],st[1]^1)
one=()
zero=lambda t:0
def roomperm(q):
    def f(t):
        h,u=head(t); return cons(q(h),u)
    return P(f,zero)
z=P(lambda t:t,lambda t:1)
W=lambda i,j: roomperm(lambda h: j if h==i else i if h==j else h)
f_=roomperm(lambda h: h+1 if h%2 else h-1)
g_=roomperm(lambda h: h if h==1 else (h+1 if h%2==0 else h-1))
def circ(i,j): p_,q=i//2,j//2; return 2**p_*(2*q-1)-1
def uncirc(o):
    m=o+1;p_=0
    while m%2==0: m//=2;p_+=1
    return 2*p_,m+1
vals=[circ(2*a,2*b) for a in range(1,12) for b in range(1,1100)]
assert len(set(vals))==len(vals) and set(range(1,2000,2))<=set(vals) and all(v%2 for v in vals)
def iot(t):
    i,u=head(t)
    if i%2: 
        a,b=uncirc(i); return cons(a,cons(b,u))
    j,w=head(u)
    return cons(circ(i,j),w) if j%2==0 else t
iota=P(iot,zero)
def copy(b,inP):   # b_P directly from the definition
    def q(t):
        h,u=head(t); return cons(h,b.p(u)) if inP(h) else t
    def J(t):
        h,u=head(t); return b.J(u) if inP(h) else 0
    return P(q,J)
E=lambda k:k%2==0
first={'z':z,'W12':W(1,2),'f':f_,"f'":g_,'iota':iota}
S=dict(first); S.update({k+'_E':copy(v,E) for k,v in first.items()})
assert len(S)==10
ff=(f_,g_); ffi=(g_,f_)
for k in range(1,5): assert eq(p(k),(W(1,k),p(1),W(1,k)) if k>1 else p(1))
for n,s in S.items():
    assert eq((s,s),one),n
    sE=copy(s,E)
    assert eq((iota,f_,copy(s,E) ,f_,iota), copy(copy(s,E),E)),('iota',n)
    sinf=copy(s,lambda k:True)
    assert eq((sE,f_,sE,f_),sinf),n
    s2=(sE,)+ff+(sE,)+ffi
    assert eq(s2,copy(s,lambda k:k==2)),('s2',n)
    s1=(W(1,2),)+s2+(W(1,2),); assert eq(s1,copy(s,lambda k:k==1)),n
    if n in first:
        assert eq((f_,sE,f_),copy(s,lambda k:k%2==1))
    for k in range(1,5):
        sk=copy(s,lambda h,k=k:h==k)
        assert eq(sk,(p(k),sigma,s,sigma,p(k))),('1',n,k)
        for j in range(1,5):
            if j!=k: assert eq((p(j),sk),(sk,p(j)))
        r=(sinf,sk); assert eq((r,r),one)
        for n2,s_ in S.items():
            tk=copy(s_,lambda h,k=k:h==k); assert eq((r,tk),(tk,r),60)
    assert eq((x,s),(s,x)); assert eq((c,s),(s,c))
for m in range(0,3):
    for w,(i,j) in {0:(1,2),1:(2,4),2:(4,6)}.items():
        if m==w: assert eq((ff*m)+(W(1,2),)+(ffi*m),W(i,j)),m
for k in range(1,4):
    xk=(p(k),x,p(k)); 
    for j in range(1,4):
        zj=copy(z,lambda h,j=j:h==j)
        assert eq((zj,xk),(c,xk,zj) if j==k else (xk,zj))
z1=copy(z,lambda h:h==1);x1=(p(1),x,p(1))
assert eq((z1,x1,z1,x1),c) and not eq(c,one)
print("hotel: all relations hold")
