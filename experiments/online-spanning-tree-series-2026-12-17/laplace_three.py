from fractions import Fraction as F
from itertools import permutations
from math import factorial
import random
from fractions import Fraction as F
from itertools import permutations
from math import factorial
import random
def f3(a,b,c):
    s,q,r=a+b+c,a*b+b*c+c*a,a*b*c
    return F(4*r*(5*s*q*q+4*s*s*r+3*q*r),45*s*((a+b)*(b+c)*(c+a))**2)

quad=[(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2)]
A=[(0,0,1),(0,1,1),(1,1,2)]; B=[(1,1,1),(0,1,1),(1,1,2)]   # rays in (u,v,w), u<v<w ; A: w>u+v, B: w<u+v
def lap(R,m,p):
    t=F(0)
    for q in permutations(p):
        v=F(1)
        for ray,k in zip(R,m): v*=F(factorial(k))/F(sum(x*y for x,y in zip(ray,q)))**(k+1)
        t+=v
    return t
random.seed(1)
P=[tuple(random.randint(1,30) for _ in range(3)) for _ in range(20)]
M=[[lap(A,m,p) for m in quad]+[lap(B,m,p) for m in quad]+[f3(*p)/F(p[0]*p[1]*p[2])**2] for p in P]
n=12; r=0; piv=[]
for c in range(n):
    k=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
    if k is None: continue
    M[r],M[k]=M[k],M[r]; z=M[r][c]; M[r]=[x/z for x in M[r]]
    for i in range(len(M)):
        if i!=r and M[i][c]!=0:
            z=M[i][c]; M[i]=[x-z*y for x,y in zip(M[i],M[r])]
    piv.append(c); r+=1
print("rank",r,"consistent",all(row[n]==0 for row in M[r:]))
sol=[M[i][n] for i in range(r)]
print("A (w>u+v), in ray coordinates:",[str(x) for x in sol[:6]]); print("B (w<u+v):",[str(x) for x in sol[6:]])
# convert to u,v,w : A: w'=w-u-v (ray1), ray2 = v-u, ray3 = u ;  B: ray1 = u+v-w, ray2 = v-u, ray3 = w-v
def poly(sol,lin):
    Q={}
    for m,c in zip(quad,sol):
        idx=[i for i in range(3) for _ in range(m[i])]
        for x in range(3):
            for y in range(3):
                k=tuple(sorted((x,y))); Q[k]=Q.get(k,0)+c*lin[idx[0]][x]*lin[idx[1]][y]
    return {"uvw"[k[0]]+"uvw"[k[1]]:str(v) for k,v in Q.items() if v}
print("A:",poly(sol[:6],[(-1,-1,1),(-1,1,0),(1,0,0)])); print("B:",poly(sol[6:],[(1,1,-1),(-1,1,0),(0,-1,1)]))
