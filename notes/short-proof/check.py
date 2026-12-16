# A small test for the paper by its author agent. Not a proof.
# (1) p_j = psi_j theta, psi_j from psi_0, and p_j^-1 p_i : d t -> a 0 i t, on random positions.
# (2) Section 4 with w, x and the pieces of Y taken from the Pauli matrices: the identity of Step 1, Steps 2 and 3, and the least score seen.
import random,math
random.seed(5)
sw=lambda A,B:(lambda p:(B+p[len(A):]) if p[:len(A)]==A else ((A+p[len(B):]) if p[:len(B)]==B else p))
sig=sw(('a',),('d',)); th=sw(('d',),('a',0)); psi=lambda j:sw(('d',j),('a',0)); W=lambda j:sw(('a',0),('a',j)) if j else (lambda p:p)
def p(j,q):
    if q[0]=='d': return ('d',j)+q[1:]
    if q[1]!=0: return q
    return ('a',0)+q[3:] if q[2]==j else ('d',q[2])+q[3:]
bad=0
for _ in range(20000):
    q=(random.choice('ad'),)+tuple(random.choice((0,0,0,1,2,3)) for _ in range(7)); j=random.randrange(4); i=random.choice([k for k in range(4) if k!=j])
    c=lambda q:sig(W(j)(sig(q)))
    bad+= psi(j)(th(q))!=p(j,q); bad+= c(psi(0)(c(q)))!=psi(j)(q)
    if q[0]=='d': # p_j^-1 p_i : dt -> a0it
        bad+= p(j,('a',0,i)+q[1:])!=p(i,q)
print('positions, failures:',bad)
K=5; n=1<<K; half=[g for g in range(n) if g&1==0]; x=1   # last bit = anticommutes with w
def test(a):
    aa=[0]*n
    for l in half:
        for j in half: aa[l^j]+=a[l]*a[j]
    b=[a[g]/3 for g in range(n)]
    for g in half: b[g^x]+=aa[g]/3
    for g in half:
        for i in half: b[g^i]+=aa[g]*a[i]/3
    H=[h for h in half if a[h]>0]
    q=lambda P,h:a[P]/(a[P]+a[h]); r=lambda P,h:b[P]/(b[P]+a[h])
    m=sum(a[h]*a[h]*b[P]/(a[h]+b[P]) for h in H for P in range(n))
    nF=math.sqrt(sum(a[h]**2*q(P,h)**2 for h in H for P in range(n))); nB=math.sqrt(sum(a[h]**2*r(P,h)**2 for h in H for P in range(n)))
    def part(w,shift):
        return sum(w[l]*a[h]*(r(l^shift^P,h)-q(P,h))**2*(a[P]+a[h]) for l in range(n) if w[l] for h in H for P in range(n))
    one=[1.0]+[0]*(n-1); be,ga,ka=[math.sqrt(part(*z)) for z in ((one,0),(a,x),(aa,0))]
    return m,abs(be**2+ga**2+ka**2-3*(m-.5)),(be+ga)/math.sqrt(2)-nF,nB+2*ka-.25
lo=[9]*4; hi=0
for t in range(60):
    sc=random.choice((0,1,3,8)); a=[0.0]*n
    for g in half:
        if g==0 or random.random()<.8: a[g]=math.exp(-sc*random.random()*3)
    s=sum(a); a=[y/s for y in a]; v=test(a); hi=max(hi,v[1]); lo=[min(p_,q_) for p_,q_ in zip(lo,v)]
print('least m_Y(H) %.4f; identity (hide) error %.1e; least slack Step 2 %.4f, Step 3 %.4f'%(lo[0],hi,lo[2],lo[3]))
print('constants: %.6f > .2429; 6+sqrt2=%.4f; .059/22.5=%.6f; 2/n+6sqrt(2/n)=%.6f'%(.25-1/(100*math.sqrt(2)),6+math.sqrt(2),.059/22.5,2e-8+6*math.sqrt(2e-8)))
