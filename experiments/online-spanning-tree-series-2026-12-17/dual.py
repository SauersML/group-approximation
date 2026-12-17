"""Phi(X) with X_i = x_i b_i^2, R_i = 1/b_i = dPhi/dX_i:
(2E-1)Phi = 1/2 sum i X_i + 1/4 sum ij X_i X_j T_ij,
T_ij = R_i R_j (2 + R_i R_j/R_k^2 - 2 (R_i+R_j)/R_k), k=i+j.  Exact, weight <= W."""
import sys
from fractions import Fraction as F
W=int(sys.argv[1])
def wt(m): return sum((i+1)*e for i,e in enumerate(m))
Z=(0,)*W
def unit(i): return tuple(1 if t==i-1 else 0 for t in range(W))
def mul(A,B,w):
    R={}
    for a,c in A.items():
        wa=wt(a)
        for b,d in B.items():
            if wa+wt(b)<=w:
                m=tuple(p+q for p,q in zip(a,b)); R[m]=R.get(m,0)+c*d
    return R
def lin(*t):
    R={}
    for s,A in t:
        for m,c in A.items(): R[m]=R.get(m,0)+s*c
    return {m:c for m,c in R.items() if c}
def inv(A,w):
    a0=A[Z]; N={m:-c/a0 for m,c in A.items() if m!=Z}; P={Z:F(1)}; S={Z:F(1)}
    while True:
        P=mul(P,N,w)
        if not P: break
        S=lin((1,S),(1,P))
    return {m:c/a0 for m,c in S.items()}
def der(P,i):
    R={}
    for m,c in P.items():
        if m[i-1]:
            l=list(m); l[i-1]-=1; R[tuple(l)]=c*m[i-1]
    return R
def cut(A,w,d=None): return {m:c for m,c in A.items() if wt(m)<=w and (d is None or sum(m)<=d)}
Phi={unit(i):F(i,2) for i in range(1,W+1)}
def Tij(R,i,j,w,d=None):
    k=i+j; Ri,Rj=cut(R[i],w,d),cut(R[j],w,d)
    if k not in R: raise SystemExit("size")
    ik=inv(cut(R[k],w,d),w); p=mul(Ri,Rj,w); q=mul(p,ik,w)
    return lin((2,p),(1,mul(q,q,w)),(-2,mul(lin((1,Ri),(1,Rj)),q,w)))
for n in range(2,W+1):
    R={i:der(Phi,i) for i in range(1,W+1)}
    S={}
    for i in range(1,W):
        for j in range(i,W-i+1):
            T=Tij(R,i,j,W-i-j,n-2); f=F(i*j,4)*(1 if i==j else 2)
            for m,c in T.items():
                if sum(m)==n-2:
                    l=list(m); l[i-1]+=1; l[j-1]+=1; l=tuple(l); S[l]=S.get(l,0)+f*c
    for m,c in S.items():
        if c: Phi[m]=c/(2*n-1)
def rep(name,A,w):
    A=cut(A,w); neg=[(c,m) for m,c in A.items() if c<0 and m!=Z]; pos=[1 for m,c in A.items() if c>0 and m!=Z]
    print(name,"const",A.get(Z,0),"pos",len(pos),"neg",len(neg),[ (str(c),m) for c,m in neg[:2]])
rep("Phi",Phi,W)
print("Phi x1^n:",[str(Phi.get((n,)+(0,)*(W-1),0)) for n in range(1,W+1)],[float(Phi.get((n,)+(0,)*(W-1),0)) for n in range(1,W+1)])
R={i:der(Phi,i) for i in range(1,W+1)}
for i in range(1,5):
    for j in range(i,5):
        k=i+j; w=W-k
        if w<2: continue
        a,b,c=cut(R[i],w),cut(R[j],w),cut(R[k],w); ik=inv(c,w)
        rep("sigma %d%d"%(i,j),lin((1,c),(-1,a),(-1,b)),w)
        rep("mu    %d%d"%(i,j),mul(mul(a,b,w),ik,w),w)
        rep("T     %d%d"%(i,j),Tij(R,i,j,w),w)
        rep("Ri/Rk %d%d"%(i,j),mul(a,ik,w),w)
        rep("Rj/Rk %d%d"%(i,j),mul(b,ik,w),w)
# back to G: x_1 = X R_1^2, G = 2 X R_1 - Phi on the line X_i = 0, i>1
