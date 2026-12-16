# Exact verification of conditions (V0)-(V6) in proof.md.  Rational arithmetic only.
# The only transcendental inputs are log2 of positive integers, enclosed by  floor(K log2 n) = bitlength(n^K)-1,
# and log2(e), enclosed by 1.44269 < log2 e < 1.44270.
# Run:  python3 -S check.py     (about a second)
from fractions import Fraction as Q
K=2**15
_c={}
def lg(n):                       # enclosure (lo,hi) of log2 n
    if n not in _c:
        L=(n**K).bit_length()-1
        _c[n]=(Q(L,K),Q(L,K)) if n&(n-1)==0 else (Q(L,K),Q(L+1,K))
    return _c[n]
Llo,Lhi=Q(144269,100000),Q(144270,100000)
def hlo(a):                      # lower bound for the binary entropy h(a), a rational in [0,1]
    p,q=a.numerator,a.denominator; r=q-p
    s=lg(q)[0]
    for z in (p,r):
        if z: s-=Q(z,q)*lg(z)[1]
    return s
s=Q(3,16)                        # sigma
b1=Q(3,8)
X=[Q(0),Q(1,7),Q(1,4),Q(1,3),Q(1,2),Q(3,5),Q(7,10),Q(4,5),Q(17,20),Q(1)]
Y=[Q(y,1000) for y in (1000,867,796,672,654,568,475,324,233,0)]
m3=Q(17,20)
def psi(x):
    if x>=1: return Q(0)
    for i in range(9):
        if x<=X[i+1]: return Y[i]+(Y[i+1]-Y[i])*(x-X[i])/(X[i+1]-X[i])
ok=True
def test(name,vals):             # vals: list of (lower bound, where)
    global ok
    m=min(vals); good=m[0]>=0; ok&=good
    pos=min([v for v in vals if v[0]>0],default=None)
    print("%-4s %3d values, all >= 0: %s; smallest nonzero lower bound %.6f at %s"%(name,len(vals),good,float(pos[0]),pos[1]))
# (V0) psi nonincreasing, psi(mu)>=1-mu
test("V0a",[(Y[i]-Y[i+1],i) for i in range(9)])
test("V0b",[(y-1+x,str(x)) for x,y in zip(X,Y)])
# (V1) G>=0 at every vertex of the arrangement in T={0<=mu<=m3, mu<=t<=(1+mu)/2}
lines=[(-x,Q(1),Q(0)) for x in X if x<=m3]+[(Q(0),Q(-1),Q(1))]      # mu=x ; t=mu
for x in X[1:]:
    lines+=[(-x/2,x/2,Q(1)),(-x/2,-x/2,Q(1))]                       # t=x(1-mu)/2 ; t=x(1+mu)/2
V=set()
for i in range(len(lines)):
    for j in range(i):
        A,B=lines[i],lines[j]; D=A[1]*B[2]-A[2]*B[1]
        if D==0: continue
        mu=(A[2]*B[0]-A[0]*B[2])/D; t=(A[0]*B[1]-A[1]*B[0])/D
        if 0<=mu<=m3 and mu<=t<=(1+mu)/2: V.add((mu,t))
def G(mu,t):
    a=(1-mu)/2; b=(1+mu)/2
    return (1+s)*hlo(a)-s-1+mu+a*psi(t/a)+b*psi(t/b)+2*(t-mu)-psi(mu)
test("V1",[(G(m,t),"mu=%s t=%s"%(m,t)) for m,t in V])
# (V2) h((1-mu)/2)-(1-mu) >= psi(mu) at the nodes >= m3
test("V2",[(hlo((1-x)/2)-1+x-y,str(x)) for x,y in zip(X,Y) if x>=m3])
# eta(b1)=sigma(log2 6 - (5/6) log2 e)
e1=s*(lg(6)[0]-Q(5,6)*Lhi)
# (V3) the same plus eta(b1) at the nodes >= 7/10
test("V3",[(hlo((1-x)/2)-1+x+e1-y,str(x)) for x,y in zip(X,Y) if x>=Q(7,10)])
# (V4),(V5): convex functions on each node interval; lower bound from tangents
def g1(m): return 10/(4+3*m)+lg(3)[0]-3+e1-psi(m)
def d1(m,sl): v=-30/(4+3*m)**2-sl; return v,v
def g2(m):
    z=2-m
    return 42/(4+m)-8+(1+s)*(lg(3)[0]-2-lg(z.numerator)[1]+lg(z.denominator)[0])+4*s-s*Lhi*(10+m)/12-psi(m)
def d2(m,sl):
    c=(1+s)/(2-m)-s/12; return -42/(4+m)**2+c*Llo-sl, -42/(4+m)**2+c*Lhi-sl      # c>0
def convex(g,d,last):
    out=[]
    for i in range(last):
        l,r=X[i],X[i+1]; sl=(Y[i+1]-Y[i])/(r-l); w="[%s,%s]"%(l,r)
        if d(l,sl)[0]>=0: out.append((g(l),w+" increasing"))
        elif d(r,sl)[1]<=0: out.append((g(r),w+" decreasing"))
        else:
            p=(l+r)/2; lo,hi=d(p,sl); q=(r-l)/2
            out.append((g(p)-q*max(abs(lo),abs(hi)),w+" tangent at midpoint"))
    return out
r4=convex(g1,d1,6); r5=convex(g2,d2,9)
test("V4",r4); test("V5",r5)
print("     tangent used on:",[w for v,w in r4+r5 if 'tan' in w])
# (V6) 8(1+c)beta/(1+c beta)^3 >= (1+sigma) log2 e at c=7/5, beta=3/8 and beta=15/26
c=Q(7,5)
test("V6",[(8*(1+c)*b/(1+c*b)**3-(1+s)*Lhi,str(b)) for b in (b1,Q(15,26))])
print("ALL CONDITIONS VERIFIED" if ok else "FAILED")
