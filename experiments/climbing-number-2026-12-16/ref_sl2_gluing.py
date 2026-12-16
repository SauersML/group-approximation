# An explicit finite set with an action of SL_2(Z) and a function h, moves u = s r and l = s^-1 r^-1: the relations are checked at every
# point and every step is counted. Splittings have 1 rise and 11 falls, absorbing crossings 12 falls. (The closing is careless.)
# Trees with two leaves; the leaves are absorbed by chains; the pairs (i, i+2^k) decide which leaf goes to which chain.
import sys
from itertools import product, permutations
N=int(sys.argv[1]) if len(sys.argv)>1 else 384
H=int(sys.argv[2]) if len(sys.argv)>2 else 7
S=1<<14; de=S>>6; et=2; OM=4*S*(N+(1<<H))         # position x -> x*S, small distances de, et
W=[]; end={}; CR=[]                                 # W[e] = four values of the street e in the order y, sy, s^2 y, s^3 y
def street(w): W.append(w); return len(W)-1
def desc(c1,c2,c3,c4): return street((c4,c3,c2,c1)) # goes down along s, except for one step
# a place of a crossing: (street, k) : the point y_j is number k of the street and z y_j is number k+2
def crossing(a,b,c,tag): CR.append(((a,b,c),tag))
chainD={}; chainF={}; roots=[]
for i in range(N):
    for k in range(H):
        j=i+(1<<k); q=i*S; p=j*S-S//4; m=(i*S+S//2) if k==0 else (i*S+(S<<(k-1))-S//8)
        E=desc(-OM-2*de,m-de,m+de,OM+2*de)
        D=desc(-OM-de,q-2*de,m+2*de,p+de)
        F=desc(q-de,m-2*de,p+2*de,OM+de)
        crossing((D,3),(E,2),(F,1),'split'); roots.append(E)
        chainD.setdefault(j,[]).append(D); chainF.setdefault(i,[]).append(F)
ends=[]
for q,p,L in [(-OM,j*S-S//4,L) for j,L in sorted(chainD.items())]+[(i*S,OM,L) for i,L in sorted(chainF.items())]:
    L.sort(key=lambda e:-W[e][2]); n=len(L)
    a3=[(W[L[0]][1]+p)//2]+[(W[L[t]][2]+W[L[t+1]][1])//2 for t in range(n-1)]+[(W[L[-1]][2]+q+de)//2]
    es=[street((q+t*et,q+(2*n+1-t)*et,p+t*et,a3[t])) for t in range(n+1)]   # order a1,a2,a4,a3
    for t in range(1,n+1): crossing((es[t],0),(es[t-1],3),(L[t-1],0),'sink')
    ends+=[(es[0],0),(es[n],3)]
free=[(e,3) for e in roots]+ends
while len(free)%3: raise SystemExit('take N, H with a number of free ends divisible by 3')
def val(pl):          # rises and falls at a crossing with three places
    i=[W[e][k] for e,k in pl]; i2=[W[e][(k+2)%4] for e,k in pl]; o=[W[e][(k+1)%4] for e,k in pl]; o2=[W[e][(k+3)%4] for e,k in pl]
    R=F=0
    for j in range(3):
        for a,b in ((i[j],o[(j+1)%3]),(i[j],o2[(j-1)%3]),(i2[j],o2[(j+1)%3]),(i2[j],o[(j-1)%3])): R+=b>a; F+=b<a
    return R,F
def close(tr,tag):
    best=None
    for pm in ((0,1,2),(0,2,1)):
        for f in product((0,2),repeat=3):
            c=[(tr[x][0],(tr[x][1]+f[x])%4) for x in pm]; v=val(c)
            if best is None or v[0]<best[0][0]: best=(v,c)
    crossing(*best[1],tag)
nr=len(roots)//3*3
for g in range(0,nr,3): close(free[g:g+3],'roots')
for g in range(nr,len(free),3): close(free[g:g+3],'chain ends')
# the action
n=6*len(CR); num=[None]*(4*len(W))
for v,(pl,_) in enumerate(CR):
    for j,(e,k) in enumerate(pl):
        for eps in (0,1):
            x=4*e+(k+2*eps)%4; assert num[x] is None; num[x]=6*v+2*j+eps
assert None not in num and len(num)==n
s=[None]*n; h=[None]*n
for e,w in enumerate(W):
    for k in range(4): s[num[4*e+k]]=num[4*e+(k+1)%4]; h[num[4*e+k]]=w[k]
r=[6*(x//6)+2*((x%6//2+1)%3)+x%2 for x in range(n)]
assert sorted(s)==list(range(n)) and sorted(r)==list(range(n))
z=[s[s[x]] for x in range(n)]
assert all(z[z[x]]==x and r[r[r[x]]]==x and z[r[x]]==r[z[x]] and z[x]==x^1 for x in range(n))
si=[z[y] for y in s]                                 # s^-1 = z s
u=[s[r[x]] for x in range(n)]; l=[si[r[r[x]]] for x in range(n)]
ui=[0]*n; li=[0]*n
for x in range(n): ui[u[x]]=x; li[l[x]]=x
assert all(u[li[u[x]]]==li[u[li[x]]] for x in range(n))   # braid relation of the two shears
R=sum(h[u[x]]>h[x] for x in range(n))+sum(h[l[x]]>h[x] for x in range(n))
F=sum(h[u[x]]<h[x] for x in range(n))+sum(h[l[x]]<h[x] for x in range(n))
st={}
for pl,tag in CR:
    a=st.setdefault(tag,[0,0,0]); v=val(pl); a[0]+=1; a[1]+=v[0]; a[2]+=v[1]
print('N',N,'H',H,'points',n,'rises',R,'falls',F,'ratio %.5f = 1/%.2f'%(R/F,F/R),'above 1/23:',23*R>F)
print('crossings, rises, falls by type:',st); assert R==sum(a[1] for a in st.values())
