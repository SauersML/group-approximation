import random, sys, re
src=open("monotone.py").read()
exec(src.split("random.seed")[0])
random.seed(7)
def inc(f,lo,hi,base=(),pw=1):
    n=len(lo); s=F(0)
    for m in range(1<<n):
        T=tuple(hi[t] if m>>t&1 else lo[t] for t in range(n)); p=F(1)
        for t in T: p*=t**pw
        s+=(-1)**(n-bin(m).count("1"))*p*f(T+base)
    return s
for n,r,N in ((2,0,500),(2,1,400),(2,2,120),(2,3,20),(3,0,300),(3,1,60),(4,0,20)):
    bad=0; ex=None; worst=None
    for _ in range(N):
        m=random.choice((0.7,1,3,8)); g=lambda:max(1,int(1000*2**random.uniform(-m,m)))
        lo=tuple(g() for _ in range(n)); small=random.random()<.5
        hi=tuple(a+max(1,(a//50 if small else g())) for a in lo); U=tuple(g() for _ in range(r)); f=solver()
        v=inc(f,lo,hi,U)
        if v<0: bad+=1; ex=ex or (lo,hi,U,float(v))
    print("mixed in",n,"others",r,"tests",N,"negative",bad,ex,flush=True)
