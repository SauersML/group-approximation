# exact search, n = 4: is 2e(A) + k <= 2e(k) + max_i |d_i| for all A with |A| = k <= 8 ?  Also checks the sum form for every A.
from itertools import combinations
n=4; N=16
def e(A): return sum(1 for x in A for i in range(n) if not x>>i&1 and x|1<<i in A)
def d(A): return [sum(1 if x>>i&1 else -1 for x in A) for i in range(n)]
E=[e(set(range(k))) for k in range(N+1)]
bad={}; sumbad=0; first={}
for k in range(N//2+1):
    for T in combinations(range(N),k):
        A=set(T); D=[abs(t) for t in d(A)]; L=2*e(A)+k
        if L>2*E[k]+sum(D): sumbad+=1
        if L>2*E[k]+max(D):
            bad[k]=bad.get(k,0)+1; first.setdefault(k,(T,e(A),d(A),E[k]))
print("sum form violations:",sumbad); print("max form violations by k:",bad)
for k,v in first.items(): print("k",k,"A",v[0],"e(A)",v[1],"d",v[2],"e(k)",v[3])
