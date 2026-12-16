# Referee's uniform symbolic check: 4x4 determinant, p and a as symbols, versus f*g.  Polynomials: dict (t,T,p,a)->int
from collections import defaultdict
from fractions import Fraction as Fr
class Q:
    def __init__(s,d=None): s.d={k:v for k,v in (d or {}).items() if v}
    def __add__(s,o):
        o=o if isinstance(o,Q) else C(o); r=defaultdict(int,s.d)
        for k,v in o.d.items(): r[k]+=v
        return Q(r)
    __radd__=__add__
    def __neg__(s): return Q({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-(o if isinstance(o,Q) else C(o)))
    def __rsub__(s,o): return C(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,Q) else C(o); r=defaultdict(int)
        for k,v in s.d.items():
            for l,w in o.d.items(): r[tuple(x+y for x,y in zip(k,l))]+=v*w
        return Q(r)
    __rmul__=__mul__
    def __pow__(s,n):
        r=C(1)
        for _ in range(n): r=r*s
        return r
def C(c): return Q({(0,0,0,0):c})
def mon(*e): return Q({tuple(e):1})
t,T,p,Asym=mon(1,0,0,0),mon(0,1,0,0),mon(0,0,1,0),mon(0,0,0,1); Ti=mon(0,-1,0,0)
# work with common denominator DEN=4(1+t)^2(1-t); every coefficient below is DEN * value
def det(M):
    if len(M)==1: return M[0][0]
    r=C(0)
    for j in range(len(M)):
        m=[row[:j]+row[j+1:] for row in M[1:]]; r=r+(M[0][j]*det(m) if j%2==0 else -(M[0][j]*det(m)))
    return r
def run(aval,sg,amax=None):
    a=Asym if aval is None else C(aval)
    # an exponent is e=(k,j): k*a+j with k in -1,0,1.  sign (-1)^e = sg^k (-1)^j.  lowside: e<=0
    val=lambda k,j: k*a+j
    sign=lambda k,j: (sg if k else 1)*(-1)**(j%2)
    c0=1-t*(p-1)                       # (1+t)^2 * c_0
    def pos(k,j):                       # is exponent >=1 ?
        if k==0: return j>=1
        if aval is not None: return k*aval+j>=1
        return k==1                     # generic a>=3: a+j>=1 for j>=-2, -a+j<=0 for j<=3
    def r2(k,j):                        # (1+t)^2 * coefficient of x^0 in x^e/(1+x)^2
        e=val(k,j)
        if pos(k,j): return -sign(k,j)*t*(c0+(p-e)*(1+t))
        return sign(k,j)*(c0-e*(1+t))
    def r1(k,j):                        # (1+t) * coeff of x^0 in x^e/(1+x)
        return -sign(k,j)*t if pos(k,j) else C(sign(k,j))
    def rm(k,j):                        # (1-t) * coeff of x^0 in x^e/(x-1)
        return -t if pos(k,j) else C(-1)
    def q2(k,j): return 4*(1-t)*r2(k,j)                                   # DEN*c(x^e/(1+x)^2)
    def q3(k,j): return (1+t)*(1+t)*rm(k,j)-(1-t*t)*r1(k,j)-2*(1-t)*r2(k,j)  # DEN*c(x^e/((1+x)^2(x-1)))
    DEN=4*(1+t)*(1+t)*(1-t)
    ph4=[(1,-1,1,Ti),(-2,0,1,C(1)),(1,1,1,T)]                 # x(N^-1-2+N)
    ph2=[(1,-1,2,Ti),(1,0,1,C(1)),(-1,0,2,C(1)),(-1,1,1,T)]   # x(xN^-1+1-x-N)
    ph3=[]
    for c,k,j,w in [(1,-1,0,Ti),(1,0,1,C(1)),(-1,0,0,C(1)),(-1,1,1,T)]:  # (x-1)(N^-1+x-1-xN)
        ph3+= [(c,k,j+1,w),(-c,k,j,w)]
    def c(ph,shift,q):
        r=C(0)
        for co,k,j,w in ph: r=r+co*w*q(k,j+shift)
        return r
    def blk(ph,q): return [[c(ph,0,q),c(ph,-1,q)],[c(ph,1,q),c(ph,0,q)]]
    b4,b2,b3=blk(ph4,q2),blk(ph2,q3),blk(ph3,q2)
    I=lambda i,j: DEN if i==j else C(0)
    M=[[None]*4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            M[i][j]=I(i,j)-2*(I(i,j)+b4[i][j]); M[i][j+2]=-2*b2[i][j]
            M[i+2][j]=2*b3[i][j]; M[i+2][j+2]=I(i,j)+2*b4[i][j]
    L=det(M)                                                  # DEN^4 * det4
    # target f*g with denominators: f=(2(tT^2-1)+(t-1)T)/(t-1); g*(1+t)^2 = (4a-6)(1+tT^2)(1+t)+sg T(1+t)^2-4(p-4)t(1-sg T)^2
    f=2*(t*T*T-1)+(t-1)*T
    g=(4*a-6)*(1+t*T*T)*(1+t)+sg*T*(1+t)*(1+t)-4*(p-4)*t*(1-sg*T)*(1-sg*T)
    # want det4 = unit * f/(t-1) * g/(1+t)^2  =>  DEN^4 det4 = unit * f*g * 4^4 (1+t)^6 (1-t)^3 *(-1)
    R=f*g*256*(1+t)**6*(1-t)**3
    hits=[]
    for cn in (Fr(1),Fr(-1),Fr(2),Fr(-2),Fr(4),Fr(-4),Fr(1,2),Fr(-1,2)):
        for i in range(-3,4):
            for j in range(-4,3):
                if (R*mon(i,j,0,0)*cn-L).d=={}: hits.append((str(cn),i,j))
    return hits
if __name__=='__main__':
    print('a generic (>=3) odd ',run(None,-1),flush=True)
    print('a generic (>=3) even',run(None,1),flush=True)
    print('a=1',run(1,-1),flush=True); print('a=2',run(2,1),flush=True)
