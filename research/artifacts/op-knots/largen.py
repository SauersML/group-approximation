"""N(1,T) is not the zero polynomial: exact test modulo the prime 2^61-1 at one T.   python3 -S largen.py p [a_from a_to [number of pairs]]
For p with 2 of odd order: one word per conjugate pair of minimal cyclic codes (the primitive idempotent), every 0 < a < p-1."""
import sys
P=(1<<61)-1; p=int(sys.argv[1]); lo,hi=(int(sys.argv[2]),int(sys.argv[3])) if len(sys.argv)>3 else (1,p-2)
def mulp(f,g):
    s=[j for j in range(p) if g[j]]; r=[0]*p
    for i in range(p):
        if f[i]:
            for j in s: r[(i+j)%p]^=1
    return r
cos=[];seen=set()
for r in range(1,p):
    if r in seen: continue
    c=[r]
    while 2*c[-1]%p!=r: c.append(2*c[-1]%p)
    seen|=set(c); cos.append(c)
blocks=[[0]+[1]*(p-1)]                 # idempotent of the even-weight code
for c in cos:
    e=[int(i in c) for i in range(p)]; new=[]
    for f in blocks:
        g=mulp(f,e); h=[x^y for x,y in zip(f,g)]; new+=[x for x in (g,h) if any(x)]
    blocks=new
assert len(blocks)==len(cos) and all(mulp(f,f)==f and sum(f)%2==0 for f in blocks)
rev=lambda f:[f[-i%p] for i in range(p)]
pairs=[]
for f in blocks:
    assert rev(f)!=f
    if rev(f) not in pairs: pairs.append(f)
def det(M):
    n=len(M); d=1
    for i in range(n):
        k=next((r for r in range(i,n) if M[r][i]),None)
        if k is None: return 0
        if k!=i: M[i],M[k]=M[k],M[i]; d=-d
        R=M[i]; d=d*R[i]%P; iv=pow(R[i],P-2,P); R=R[i+1:]
        for r in range(i+1,n):
            c=M[r][i]*iv%P
            if c: M[r][i+1:]=[(x-c*y)%P for x,y in zip(M[r][i+1:],R)]
    return d%P
T=123456789123457
def N1(a,al):
    M=[[0]*p for _ in range(p)]
    def term(i,k,j,c): M[i][(i+k+j)%p]=(M[i][(i+k+j)%p]+c*al[(i+k)%p])%P       # c * x^k al x^j
    for i in range(p):
        for k,c in ((1,1),(a,T)):
            for j,d in ((1,1),(0,-1),(a+2,T),(a+1,-T)): term(i,k,j,c*d)
        for k,c in ((1,1),(0,-1),(a+1,-T),(a,T)):
            for j,d in ((1,1),(a+1,-T)): term(i,k,j,-c*d)
    return det(M)
if len(sys.argv)>4: pairs=pairs[:int(sys.argv[4])]      # one pair is enough for the theorem
bad=[(a,q) for q,f in enumerate(pairs) for a in range(lo,hi+1) if N1(a,[(-1)**x for x in f])==0]
print('p',p,'order of 2:',len(cos[0]),'pairs of codes:',len(pairs),'word weights',[sum(f) for f in pairs],'a from',lo,'to',hi,'zero cases:',bad)
