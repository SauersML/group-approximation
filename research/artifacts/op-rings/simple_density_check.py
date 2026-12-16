"""Checks Pi(|Aut S|)*delta(S) <= 1 for finite simple groups S != A5.
Pi(n)=prod_{p|n} p/(p-1); delta(S)=density of the integers divisible by the index of a proper subgroup of S <= E(S)=sum of 1/m over
distinct indices m of maximal subgroups. Inputs: Garonzi-Margolis arXiv:2509.25118v2 (Tables 1,2,3,5, Lemmas 4.3,4.4, inequality (7)),
Dickson's list for L2(q), and the maximal subgroup tables of the GAP Character Table Library (ATLAS). Exact where marked."""
import itertools
from fractions import Fraction as F
from math import gcd, log, log2, sqrt, exp, comb, factorial
def lcm(a,b): return a*b//gcd(a,b)
def dens(A):
    A=[a for a in set(A) if not any(a%b==0 and a!=b for b in A)]; s=F(0)
    for r in range(1,len(A)+1):
        for T in itertools.combinations(A,r):
            l=1
            for t in T: l=lcm(l,t)
            s+=F((-1)**(r+1),l)
    return s
def primes_of(n):
    P=set(); d=2
    while d*d<=n:
        while n%d==0: P.add(d); n//=d
        d+=1
    if n>1: P.add(n)
    return P
def PiP(P):
    r=F(1)
    for p in P: r*=F(p,p-1)
    return r
def ppow(q):
    p=min(primes_of(q)); f=0
    while q>1: q//=p; f+=1
    return p,f
def report(name,v): print("%-10s %-14s %.4f %s"%(name,v if isinstance(v,F) and v.denominator<10**6 else '',float(v),'ok' if v<=1 else 'FAIL')); return v<=1
allok=True
print("# 1. L2(q), 7<=q<=64, exact, Dickson")
for q in range(7,65):
    if len(primes_of(q))>1: continue
    p,f=ppow(q); d=1 if p==2 else 2; o=q*(q*q-1)//d
    m={q+1,q*(q-1)//2,q*(q+1)//2}
    for e in primes_of(f) if f>1 else ():
        q0=p**(f//e)
        if q0==2: m.add(o//6); continue
        so=q0*(q0*q0-1)//(2 if (p>2 and e>2) else 1); m.add(o//so)
    if p>2 and q>3: m.add(o//12)
    if p>2 and (q*q-1)%16==0: m.add(o//24)
    if q%10 in(1,9) or (p==5) or (p==2 and f%2==0): m.add(o//60)
    if q==7: m-={21,28}            # D8, D6 lie in S4 (indices 21, 28 are multiples of 7 anyway)
    if q==9: m={6,10,15}
    m={x for x in m if x>1}
    allok&=report("L2(%d)"%q,PiP(primes_of(o*f*2))*dens(m))
print("# 2. groups with full lists of maximal indices, exact")
T={'A7':([7,15,21,35],[2,3,5,7]),'A8':([8,15,28,35,56],[2,3,5,7]),'A9':([9,36,84,120,126,280,840],[2,3,5,7]),'A10':([10,45,120,126,210,945,2520],[2,3,5,7]),
'A11':([11,55,165,330,462,2520],[2,3,5,7,11]),'A12':([12,66,220,462,495,792,2520,5775,10395,15400],[2,3,5,7,11]),
'L3(3)':([13,144,234],[2,3,13]),'L3(4)':([21,56,120,280],[2,3,5,7]),'L3(5)':([31,3100,3875,4000],[2,3,5,31]),'L4(3)':([40,117,130,2106,8424,10530],[2,3,5,13]),
'L5(2)':([31,155,64512],[2,3,5,7,31]),'U3(3)':([28,36,63],[2,3,7]),'U3(5)':([50, 126, 175, 525],[2,3,5,7]),'U4(2)':([27,36,40,45],[2,3,5]),'S6(2)':([28,36,63,120,135,315,336,960],[2,3,5,7]),
'M11':([11,12,55,66,165],[2,3,5,11]),'M12':([12,66,144,220,396,495,1320],[2,3,5,11]),'M22':([22,77,176,231,330,616,672],[2,3,5,7,11]),
'M23':([23,253,506,1288,1771,40320],[2,3,5,7,11,23]),'M24':([24,276,759,1288,1771,2024,3795,40320,1457280],[2,3,5,7,11,23])}
for k,(m,P) in T.items(): allok&=report(k,PiP(P)*dens(m))
M=max(l/m for l,m in [(7,266),(9,100),(10,100),(8,6156),(10,275),(10,2058),(15,4060),(16,1782),(9,122760),(14,276),(11,2300),(13,3510),(14,114000),(9,8835156),(16,143127000),(14,31671),(22,98280),(13,173067389),(22,306936),(30,13571955000),(43,9*10**19),(6,1600)])
w=M*float(PiP({p for p in range(2,72) if primes_of(p)=={p}})); print("other sporadic groups and Tits group: max classes/m1 =",M,"times Pi over primes <= 71:",round(w,4)); allok&=w<=1
print("# 3. A_n, 13<=n<=19: intransitive + imprimitive + (at most 22 classes of primitive groups, each of order <= 322560)")
for n in range(13,20):
    E=sum(F(1,comb(n,k)) for k in range(1,(n+1)//2))+sum(F(factorial(a)**(n//a)*factorial(n//a),factorial(n)) for a in range(2,n) if n%a==0)+F(22*322560*2,factorial(n))
    allok&=report("A%d"%n,PiP({p for p in range(2,n+1) if primes_of(p)=={p}})*E)
v=max(1.7810725*log(n)*(1+1/log(n)**2)*(1/n+10/n**2) for n in range(20,3000)); print("A_n n>=20, 1/n+10/n^2, Rosser-Schoenfeld product: max",round(v,4)); allok&=v<=1
print("# 4. Lie type of small rank: (C+log2 log2 q)/m1, Pi by Rosser-Schoenfeld, exact Pi when that is too weak")
def RS(lnN): L=log(lnN); return 1.7810725*L+2.50637/L
C={'L':dict(zip(range(2,13),[5,9,14,12,23,14,20,21,29,21,31])),'U':dict(zip(range(3,13),[8,13,10,20,11,17,16,25,16,26])),'S':{4:9,6:17,8:18,10:16,12:24},'O':{7:12,9:21,11:19},'O+':{8:22,10:20,12:31},'O-':{8:10,10:19,12:21}}
def m1(t,n,q):
    if t=='L': return (q**n-1)//(q-1)
    if t=='U': return 50 if (n,q)==(3,5) else q**3+1 if n==3 else (q+1)*(q**3+1) if n==4 else q**(2*n-2)/(q+1)
    if t=='S': return 2**(n//2-1)*(2**(n//2)-1) if q==2 else (q**n-1)//(q-1)
    return {'O+':120,'O-':119}[t] if (n,q)==(8,2) else q**(n-2)
QQ=[q for q in range(2,2000) if len(primes_of(q))==1]; hand=set(T)|{'L4(2)','S4(3)'}; left=[]
for t in C:
    for n in C[t]:
        for q in QQ:
            if (t=='O' and q%2==0) or (t=='L' and n==2 and q<67) or (t,n,q) in (('L',3,2),('U',3,2),('S',4,2),('L',4,2),('S',4,3)): continue
            if '%s%d(%d)'%(t,n,q) in hand: continue
            p,f=ppow(q); E=(7 if (t,n,q)==('L',6,2) else C[t][n]+(log2(log2(q)) if q>2 else 0))/m1(t,n,q);  # Garonzi-Margolis: L6(2) has 7 classes
            w=RS(n*n*log(q)+log(6*n*q))*E
            if w>1:
                P={2,3,p}|primes_of(f)
                for i in range(1,(2*n if t=='U' else n)+1): P|=primes_of(q**i-1)
                w2=float(PiP(P))*E; left.append(('%s%d(%d)'%(t,n,q),round(w,2),round(w2,3))); 
                if w2>1: allok=False
print("needed exact Pi (group, RS value, exact value):",left)
X={'Sz':(4,6,lambda q:q*q+1,[2**(2*k+1) for k in range(1,6)]),'G2':(11,14,lambda q:{3:351,4:416}.get(q,(q**6-1)//(q-1)),[q for q in QQ if q>2]),'2G2':(5,8,lambda q:q**3+1,[27,243]),
'3D4':(12,29,lambda q:(q+1)*(q**8+q**4+1),QQ),'F4':(19,52,lambda q:(q**4+1)*(q**12-1)//(q-1),QQ),'2F4':(9,28,lambda q:(q**6+1)*(q+1)*(q**3+1),[8,32,128,512]),'E6':(27,78,lambda q:(q**9-1)*(q**8+q**4+1)//(q-1),QQ),
'2E6':(25,82,lambda q:(q**12-1)*(q**6-q**3+1)*(q**4+1)//(q-1),QQ),'E7':(50,133,lambda q:(q**14-1)*(q**9+1)*(q**5+1)//(q-1),QQ),'E8':(166,248,lambda q:(q**30-1)*(q**12+1)*(q**10+1)*(q**6+1)//(q-1),QQ)}
for k,(c,r,m,qs) in X.items():
    w=max((c+(log2(log2(q)) if q>2 else 0))/m(q)*RS(r*log(q)+log(18*q)) for q in qs); allok&=w<=1; print(k,"max",round(w,4),end='; ')
print()
print("# 5. classical n>=13")
mx=0
for n in range(13,41):
    for q in QQ[:30]:
        k=1.5*n+14*sqrt(n)+12+(log2(log2(q)) if q>2 else 0); P=RS(n*n*log(q)+log(6*n*q)); lq=log(q)
        if n==13:
            mx=max(mx,P*(k/q**11+2.5*exp((156-169+2)*lq)),P*(k/q**11+4*exp((78-167)*lq)))
            if q%2 and q>=5: mx=max(mx,P*(2*13**5.2+13*log2(log2(q)))/q**11)
        else: mx=max(mx,P*(k/q**(n-2)+6*exp(-n*(n-13)/2*lq)))
print("max",round(mx,4)); allok&=mx<=1
o=3**36
for i in range(1,7): o*=9**i-1
o//=2; x=o; d=1
for p in sorted(primes_of(3)|set().union(*[primes_of(9**i-1) for i in range(1,7)])):
    e=0
    while x%p==0: x//=p; e+=1
    d*=e+1
w=RS(169*log(3)+log(234))*((1.5*13+14*sqrt(13)+13)/3**11+d*3**39/o); print("O13(3): |S| has",d,"divisors, value",w,x==1); allok&=w<=1
print("# 6. A5: J of the semigroup",F(87,28)-F(240,209),float(F(87,28)-F(240,209)))
s=sum(1/(2.0**a*3.0**b*5.0**c) for c in range(25) for b in range(40) for a in range(max(0,b-c),2*(b+c)+1)); print("numerically",s)
gen=[5,6,10,12,15,20,30,60]; B=200000; R={1}; fr=[1]
while fr:
    x=fr.pop()
    for g in gen:
        if x*g<=B and x*g not in R: R.add(x*g); fr.append(x*g)
form={2**a*3**b*5**c for c in range(8) for b in range(12) for a in range(max(0,b-c),2*(b+c)+1) if 2**a*3**b*5**c<=B}; print("semigroup description correct up to",B,R==form)
print("ALL OK:",allok)
