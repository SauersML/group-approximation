# K^- = P(2N, m, -2N+1, -m) is the mirror of the K^+ family at n = -N: test the same formula with 2n = b p + a, b negative.
import sys; sys.path.insert(0,sys.argv[1])
from twisted import *
def geo(t,e): return (1-pow(-t,e,P))*pow(1+t,-1,P)%P          # sum_{i<e} (-t)^i, any integer e
def f_any(b,t): return (2*(pow(t,2*b+1,P)-1)*pow(t-1,-1,P)+pow(t,b,P))%P
def g_any(a,b,p,t): return ((4*a-6)*geo(t,2*b+1)+pow(-t,b,P)-4*(p-4)*t*geo(t,b)**2)%P
for N,m,p in ((4,5,5),(6,5,5),(5,7,7),(9,5,5),(6,7,7)):
    if 2*N*(2*N-1)%p==0: print('skip',N,m,p); continue
    ps=(2*N,m,-2*N+1,-m); b,a=divmod(-2*N,p); k=(m-1)//2
    for c in colorings(ps,p):
        r=[]
        for s in (1,2,3,4,5):
            t=pow(5,s,P); r.append(run(ps,p,t,c)*pow(f_any(b,t)*g_any(a,b,p,t)*hk(p,k,t)**2,-1,P)%P)
        print(ps,'p=%d a=%d b=%d'%(p,a,b),c,r[0]!=0 and all(r[i]*r[i+2]%P==r[i+1]**2%P for i in range(3)),flush=True)
# proportionality of f and g (the only way f*g could be a norm): exact integer coefficients, both families
def poly_f(b): c=[2]*(2*b+1); c[b]+=1; return c
def poly_fs(c): q=[2]*(2*c+1); q[c]-=1; return q
def sq(c):
    s=[(-1)**i for i in range(c)]; r=[0]*(2*c-1)
    for i in range(c):
        for j in range(c): r[i+j]+=s[i]*s[j]
    return r
prop=lambda u,v: all(u[0]*y==v[0]*x for x,y in zip(u,v))
plus=[];minus=[]
for p in (3,5,7,11,13,17,19,23,29,31):
    for a in range(1,p-1):
        for b in range(1,9):
            g=[(4*a-6)*(-1)**i for i in range(2*b+1)]; g[b]+=(-1)**b
            for i,x in enumerate(sq(b)): g[i+1]-=4*(p-4)*x
            if prop(poly_f(b),g): plus.append((p,a,b,(b*p+a)/2))
            c=b; g=[(4*a-6)*(-1)**i for i in range(2*c+1)]; g[c]-=(-1)**c
            for i,x in enumerate(sq(c+1)): g[i]-=4*(p-4)*x
            if prop(poly_fs(c),g): minus.append((p,a,c))
print('f | g for K+ at (p,a,b,n):',plus,' for K-:',minus)
# order of 2 mod p, even but not primitive
def order(p):
    k=1;x=2%p
    while x!=1: x=x*2%p;k+=1
    return k
pr=[p for p in range(3,120) if all(p%q for q in range(2,int(p**.5)+1))]
print('even order, not primitive root:',[(p,order(p)) for p in pr if order(p)%2==0 and order(p)!=p-1]); print('odd order:',[(p,order(p)) for p in pr if order(p)%2])
