"""Checks for `explicit-forcing-constant-for-one-hidden-word`.
Part 1: the identities between moves, on random lamp states (exact, but only samples).
Part 2: the inequalities between the constants, in exact rational arithmetic."""
import random
from fractions import Fraction as Fr
from math import isqrt
random.seed(7)
# ---------- positions: ('a' or 'd', tuple of numbers, zeros at the end removed) ; state: (sign, frozenset of lit lamps)
def norm(t):
    t=list(t)
    while t and t[-1]==0: t.pop()
    return tuple(t)
def cut(t): return (t[0],norm(t[1:])) if t else (0,())
def glue(i,t): return norm((i,)+tuple(t))
class Move:                      # permutation f of positions with inverse g, then the sign of the lamps in J
    def __init__(s,f,g,J=None): s.f,s.g,s.J=f,g,J
    def __call__(s,st):
        e,L=st; L2=frozenset(s.f(p) for p in L)
        if s.J is not None and sum(1 for p in L2 if s.J(p))%2: e=-e
        return (e,L2)
    def inv(s):
        J=None if s.J is None else (lambda p: s.J(s.f(p)))
        return Move(s.g,s.f,J)
def word(*ms):                   # product, the right factor acts first
    def run(st):
        for m in reversed(ms): st=m(st)
        return st
    return run
idp=lambda p:p
def first(pi,pinv):              # program that permutes the first number in the half a
    h=lambda q: (lambda p: p if p[0]=='d' else ('a',glue(q(cut(p[1])[0]),cut(p[1])[1])))
    return Move(h(pi),h(pinv))
def copy(b,P):                   # b behind every first number in P
    def lift(q): 
        def r(p):
            if p[0]=='d': return p
            i,t=cut(p[1])
            if not P(i): return p
            return ('a',glue(i,q(('a',t))[1]))
        return r
    J=None if b.J is None else (lambda p: p[0]=='a' and P(cut(p[1])[0]) and b.J(('a',cut(p[1])[1])))
    return Move(lift(b.f),lift(b.g),J)
star=lambda i,j: 2**i*(2*j+1)-1
def unstar(k):
    k+=1; i=0
    while k%2==0: k//=2; i+=1
    return i,(k-1)//2
def muf(p):
    if p[0]=='d': return p
    i,t=cut(p[1]); j,t=cut(t); return ('a',glue(star(i,j),t))
def mug(p):
    if p[0]=='d': return p
    k,t=cut(p[1]); i,j=unstar(k); return ('a',glue(i,glue(j,t)))
mu=Move(muf,mug)
# T: 2i -> 2i+2, 1 -> 0, 2i+1 -> 2i-1 ; pi1: 2i -> 4i, odd numbers onto the rest in order
T=lambda k: k+2 if k%2==0 else (0 if k==1 else k-2)
Ti=lambda k: (1 if k==0 else k-2) if k%2==0 else k+2
rest=lambda i: 4*(i//3)+1+i%3
p1=lambda k: 2*k if k%2==0 else rest((k-1)//2)
p1i=lambda k: k//2 if k%4==0 else 2*(3*(k//4)+k%4-1)+1
even=lambda k:k%2==0
E1=lambda k: (k+1)&k==0                              # N*{0} = {2^i-1}
E2=lambda k: unstar(k)[1]%2==0                       # N*2N
def q2(k):                                           # involution: 2a <-> 2^a-1 for a >= 1; carries 2N onto E1
    if k%2==0: return 2**(k//2)-1 if k else 0
    return 2*(k+1).bit_length()-2 if E1(k) else k
def q3(k):                                           # involution: 4a+2 <-> 2^i(4b+1)-1, a = (i-1)*b; carries 2N onto E2
    if k%4==2:
        i,b=unstar((k-2)//4); return 2**(i+1)*(4*b+1)-1
    i,j=unstar(k)
    return 4*star(i-1,j//2)+2 if i and j%2==0 else k
assert all(q(q(k))==k for q in (q2,q3) for k in range(3000)) and all(E1(q2(k)) and E2(q3(k)) for k in range(0,3000,2)) and not any(E1(q2(k)) or E2(q3(k)) for k in range(1,3000,2))
S0={'z':Move(idp,idp,lambda p:p[0]=='a'),'T':first(T,Ti),'mu':mu,'pi1':first(p1,p1i),'pi2':first(q2,q2),'pi3':first(q3,q3)}
sig=Move(lambda p:({'a':'d','d':'a'}[p[0]],p[1]),lambda p:({'a':'d','d':'a'}[p[0]],p[1]))
def p0f(p):
    if p[0]=='d': return ('a',glue(0,p[1]))
    i,t=cut(p[1]); return ('d',t) if i==0 else p
p0=Move(p0f,p0f)
x=lambda st:(st[0],st[1]^{('d',())})
def rs():
    L=set()
    for _ in range(random.randrange(1,7)):
        L.add((random.choice('ad'),norm([random.choice([0,0,1,2,3,4,random.randrange(12)]) for _ in range(random.randrange(6))])))
    return (random.choice([1,-1]),frozenset(L))
def same(u,v,n=300): return all(u(s)==v(s) for s in (rs() for _ in range(n)))
N_=lambda k:True; O_=lambda k:k==0
fam={}                                               # s -> (move, word for s_0, word for s_infinity)
m,mi,P1,P1i,P2,P3=mu,mu.inv(),S0['pi1'],S0['pi1'].inv(),S0['pi2'],S0['pi3']
for r,b in S0.items():
    b0,bE,bN=copy(b,O_),copy(b,even),copy(b,N_)
    fam[r]=(b,[b0],[bN]); fam[r+'_0']=(b0,[mi,b0,m],[mi,P2,bE,P2,m])
    fam[r+'_E']=(bE,[mi,P1,bE,P1i,m],[mi,P3,bE,P3,m]); fam[r+'_N']=(bN,[mi,bE,m],[mi,bN,m])
assert all(T(Ti(k))==k==Ti(T(k)) and p1(p1i(k))==k==p1i(p1(k)) for k in range(5000))
for r,(b,w0,wN) in fam.items():
    assert same(word(*w0),copy(b,O_)) and same(word(*wN),copy(b,N_)),r
def g(j,bits=5):
    w=[]
    for c in format(j,f'0{bits}b'): w=([S0['T']] if c=='1' else [])+[P1]+w
    return w
inv=lambda w:[a.inv() for a in reversed(w)]
def room(b,j): return g(j)+[copy(b,O_)]+inv(g(j))
def p(j): return g(j)+[p0]+inv(g(j))
for r,(b,_,_) in fam.items():
    j,k=random.sample(range(12),2); b2=fam[random.choice(list(fam))][0]; st=[copy(b,N_)]
    assert same(word(*room(b,j)),copy(b,lambda i:i==2*j),60),('room',r)
    assert same(word(*room(b,k),*room(b2,j)),word(*room(b2,j),*room(b,k)),40),('F1',r)
    assert same(word(*st,*inv(room(b,j)),*room(b2,j)),word(*room(b2,j),*st,*inv(room(b,j))),40),('F2',r)
    assert same(word(*st,*room(b,j)),word(*room(b,j),*st),40),('F3',r)
    assert same(word(*p(j),*room(b,k)),word(*room(b,k),*p(j)),40),('F5',r)
    assert same(word(*p(j),sig,b,sig,*p(j)),word(*room(b,j)),40),('F7',r)
    assert same(word(b,x),word(x,b)),('F6',r)
c=word(sig,S0['z'],sig,x,sig,S0['z'],sig,x); assert same(c,lambda s:(-s[0],s[1]))
print('part 1: identities hold on all samples;',len(fam),'families tested (T, mu, pi1 are products of two letters each)')
# ---------- constants
S,l,bits=36,7,37; n=2**bits; K=8*bits+9; lp=8*bits+1; R=1300
lens={'F1':4*K,'F2':2*(l+2*K),'F3':2*(l+K),'F5':2*(lp+K),'F7':2*lp+3+K,'ctct':18}
assert max(lens.values())<=R
q=S*n*K*K
up=lambda v:Fr(isqrt(int(v*10**40))+1,10**20)        # upper bound for the square root of a rational number
eta=Fr(1,10**6); alpha=Fr(1,10**25); eps=Fr(8,10**60); f=up(Fr(14,3))
lam=up(Fr(5*q*n))*K*alpha; xi=f*lam
sq=up(Fr(2*S,n))
en=(1+1000)*(f*sq*((l+1)*alpha+3*q*n*up(Fr(n))*eps)+6*(K+11)*eps)
gap=2*(f*up(Fr(4,n))+xi+eta+up(eta+2*xi))
print('K',K,'lengths',lens,'q %.3g'%q); print('xi %.3g'%float(xi),' energy/alpha %.3f'%float(en/alpha),' score excess %.6f < 0.0025'%float(gap),' wY-Y %.1e'%float(K*alpha+2*eps))
assert en<=alpha and gap<Fr(1,400) and K*alpha+2*eps<Fr(1,300)
C=1+Fr(34*R)/eps; print('C %.3g'%float(C)); assert C<=10**64
print('part 2: all inequalities hold')
