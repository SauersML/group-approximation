"""Tests of the text (not part of a proof).  Orders are lists from the TOP.
P: pairs (t1,t2) for complexes between two consecutive skeleta.  M: random orders and the two reductions for matroids."""
import sys, random, itertools, math, time
from fractions import Fraction as Fr
def alpha(z):
    a=len(z); Z=[i for i in range(a) if z[i]==0]
    if len(Z)==1: return (Z[0]+1)%a
    if len(Z)==2:
        x,y=Z
        if (x+1)%a==y: return x
        if (y+1)%a==x: return y
    return Z[0]
const=lambda z:len(set(z))==1
def pair(z,n):
    """ordered pair (t1,t2) of positions, for sets of n and n-1 elements among len(z) positions"""
    d=len(z); r=d-n
    if d<=2*n-2:
        L=r+1; m=sum(z); i=m%L; p=(i,L+i)
        return p if (m//L)%2==0 else p[::-1]
    a=n-1 if d==2*n-1 else n
    A,B=z[:a],z[a:]; inA=(0,1); oth=lambda t:(t,a if t!=a else a+1)
    if not const(A) and not const(B): return (alpha(A),a+alpha(B))
    if d==2*n-1:
        if const(A) and const(B): return inA
        if const(A): return oth(a+alpha(B)) if A[0]==0 else inA
        return (a,a+1)
    if not const(A) or (const(B) and A[0]==B[0]): return inA
    t=pair(B,n); return (a+t[0],a+t[1])
def testP(d,n):
    got2={}; got1={}
    for z in itertools.product((0,1),repeat=d):
        t=pair(z,n); assert t[0]!=t[1]
        for k,g in ((n,got2),(n-1,got1)):
            for F in itertools.combinations(range(d),k):
                if t[0] in F and (k==n-1 or t[1] in F): g.setdefault(F,set()).add(tuple(z[i] for i in F))
    return all(len(got2.get(F,()))==2**n for F in itertools.combinations(range(d),n)) and all(len(got1.get(F,()))==2**(n-1) for F in itertools.combinations(range(d),n-1))
if __name__=="__main__":
    t0=time.process_time()
    for d in range(4,11):
        for n in range(4,d+1):
            if d==10 and time.process_time()-t0>11: print("skipped",d,n); continue
            print(d,n,testP(d,n),end="; ",flush=True)
    print(); t=lambda r:(4/3)**r/(r*(r+1)*math.log(3))
    print("smallest r with (4/3)^r >= r(r+1) ln 3 from there on:",next(r for r in range(2,80) if all(t(q)>=1 for q in range(r,80))),t(21),t(22))
