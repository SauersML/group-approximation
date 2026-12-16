# exact checks, truncated tree. entries: ints, '+' , '-'
import random, itertools
random.seed(7)
pairs=[(p,q) for p in (3,5,7) for q in range(p)]
seq=[]
for _ in range(6): random.shuffle(pairs); seq+=pairs
P=[p for p,q in seq]; Q=[q for p,q in seq]; D=len(seq)
def B(x,y,k=0):                      # x = entries from level k on
    i,j,e=y; l=0
    while l<len(x) and x[l]==0: l+=1
    if l>=len(x)-1: return x
    x=list(x); K=k+l+1; z=x[l+1]
    if x[l]==1 and z not in('+','-'): x[l+1]=(z+i+j*Q[K])%P[K]
    elif x[l]==2 and Q[K]==1 and e%2 and z in('+','-'): x[l+1]='-' if z=='+' else '+'
    return x
def R(x,r,k=0):                      # r=(m,eps) acts on the first entry
    x=list(x); z=x[0]
    if z in('+','-'):
        if r[1]%2: x[0]='-' if z=='+' else '+'
    else: x[0]=(z+r[0])%P[k]
    return x
def point(k=0):
    n=D-k; z=min(n-2,int(random.expovariate(.25)))
    return [0]*z+[random.choice([0,1,1,2,2,'+','-',random.randrange(P[k+t])]) for t in range(z,n)]
add=lambda y,z:(y[0]+z[0],y[1]+z[1],(y[2]+z[2])%2)
ok=True
for _ in range(5000):
    x=point(); y=tuple(random.randrange(-4,5) for _ in range(3)); z=tuple(random.randrange(-4,5) for _ in range(3))
    ok&= B(B(x,y),z)==B(B(x,z),y)==B(x,(y[0]+z[0],y[1]+z[1],(y[2]+z[2])%2))
print('B acts as a commutative group:',ok)
g,b,c,f=(1,0,0),(1,1,0),(0,1,0),(0,0,1)
x=[0]*D; ok=True
for t in range(1,20001):
    x=R(B(x,g),(1,0)); pr=1
    for r in range(1,7):
        pr*=P[r-1]; ok&=(all(v==0 for v in x[:r])==(t%pr==0))
print('Lemma 1 up to t=20000:',ok)
n=9; r=next(r for r in range(1,D-2) if __import__('math').prod(P[:r])>n and Q[r+1]==1)
eta=[0]*r+[2,'+']+[0]*(D-r-2); ok=True
for w in itertools.product((0,1),repeat=n):
    x=eta
    for e in w:
        if e: x=B(x,f)
        x=R(B(x,g),(1,0))
    ok&=(x[r+1]=='-')==(w[0]==1)
print('first letter read off, all words of length',n,':',ok)
# k-words: list [rho0,y1,rho1,...,yN,rhoN]
def child(W,k,d):
    p,q=P[k+1],Q[k+1]; cur=d; rho=[0,0]; out=[]; pend=False; sep=0; ys=None
    res=[(0,0)]; new=True
    for idx,t in enumerate(W):
        if idx%2==0: cur=R([cur],t,k)[0]; continue
        if cur==0:
            if new: res+=[t,(0,0)]; new=False
            else: res[-2]=add(res[-2],t)
        else:
            z=None
            if cur==1 and (t[0]+t[1]*q)%p: z=((t[0]+t[1]*q)%p,0)
            if cur==2 and q==1 and t[2]%2: z=(0,1)
            if z: res[-1]=((res[-1][0]+z[0])%p,(res[-1][1]+z[1])%2); sep+=1; new=True
    return res,cur,sep
def app(W,x,k):
    for idx,t in enumerate(W): x=R(x,t,k) if idx%2==0 else B(x,t,k)
    return x
def rand_word(kind,n):
    W=[(0,0)]
    for _ in range(n):
        if kind=='S': W+=[random.choice([b,c,f,add(b,c),add(c,f)]),(random.randrange(3),0)]
        elif kind=='c^i b':W+=[random.choice([(1,3,0),(1,2,1)]),(1,0)]
        elif kind=='ga,fga': W+=[(1,0,random.randrange(2)),(1,0)]
    return W
ok=ine=True
for _ in range(300):
    k=random.randrange(0,20); W=rand_word('S',random.randrange(1,40)); A=list(range(P[k]))+['+','-']
    ch=[child(W,k,d) for d in A]; N=len(W)//2
    ine&= sum(len(w)//2 for w,_,_ in ch)<=N and sum(sum(y[1] for y in w[1::2]) for w,_,_ in ch)==sum(y[1] for y in W[1::2])
    T=sum((y[0]+y[1]*Q[k+1])%P[k+1]==0 for y in W[1::2])
    if Q[k+1]!=1: ine&= sum(len(w)//2 for w,_,_ in ch)<=len(A)+N-T
    for (w,e,s),d in zip(ch,A):
        x=point(k+1); ok&= app(W,[d]+x,k)==[e]+app(w,x,k+1)
print('restriction formula:',ok,' inequalities (1),(2):',ine)
for kind in('S','c^i b','ga,fga'):
    n=3000; cur=[rand_word(kind,n)]; row=[]
    for k in range(0,16):
        row.append(sum(len(w)//2 for w in cur)); nxt=[]
        for w in cur:
            for d in list(range(P[k]))+['+','-']:
                v,_,_=child(w,k,d)
                if len(v)>1: nxt.append(v)
        cur=nxt
    print(kind,'syllables by level',row)
