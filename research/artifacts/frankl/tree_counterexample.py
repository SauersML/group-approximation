# The tree statement "2 tau(A) >= |A| - sum|d_i| for |A| <= 2^(n-1)" fails at this A in dimension 6.  Exact, by the definition of tau.
from functools import lru_cache
n=6
def arc(Y):                                   # Y a subset of Z/5: is it a set of consecutive elements?
    return any(Y=={(s+t)%5 for t in range(len(Y))} for s in range(5))
def inA(x):
    Y={i for i in range(5) if x[i]==1}
    return (len(Y) in (2,3) and arc(Y)) or (len(Y)>=4 and x[5]==1) or (len(Y)<=1 and x[5]==-1)
from itertools import product
A=frozenset(x for x in product((-1,1),repeat=n) if inA(x))
@lru_cache(None)
def tau(m,X):
    if m==0 or not X: return 0
    best=0
    for i in range(m):
        P=frozenset(x[:i]+x[i+1:] for x in X if x[i]==1); M=frozenset(x[:i]+x[i+1:] for x in X if x[i]==-1)
        S,L=(P,M) if len(P)<=len(M) else (M,P)
        best=max(best,tau(m-1,P)+tau(m-1,M)+len(S-L))
    return best
e=sum(1 for x in A for i in range(n) if x[i]==-1 and x[:i]+(1,)+x[i+1:] in A)
print("size",len(A),"antipodal",all(tuple(-t for t in x) in A for x in A),"d",[sum(x[i] for x in A) for i in range(n)])
print("inner edges",e,"boundary",n*len(A)-2*e,"tau",tau(n,A))
