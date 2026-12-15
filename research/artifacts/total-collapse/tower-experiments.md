# Tower search record

Exploratory scripts and fragments, not all standalone. Some trials fail to generate. Only the standalone certificate in tower-two-gen.md is required for the proof.

## tower-cert.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
Y=[43,8,14,2,64,32,16,512,256,128,1024,2048]
assert mul(Y,Y)==I
Z=powr(mul(Y,conj(S,Y)),12)
print(Z)
D=powr(mul(S,Z),30)
v=467; f=47
assert D==[m^(v if m&f else 0) for m in I]
words="- 0210200210 0210200221 22020012100 22201022022 012022002102 012202200122 022010022200 0202021002201 1210020102202 2220102202220".split()
fs=[]
for w in words:
 A=D
 for d in w.strip("-"):
  if d=="1":assert A[10]==1024 and all(not x&1024 for i,x in enumerate(A) if i!=10)
  A=conj([S,Y,Z][int(d)],A)
 g=sum(m for m,x in zip(I,A) if m!=x);fs.append(g)
 assert A==[m^(v if m&g else 0) for m in I]
print(fs,rank(fs))
vs=[v];seen={v}
for x in vs:
 for J in S,Z:
  y=act(J,x)
  if y not in seen:vs.append(y);seen.add(y)
print(rank(vs),len(vs),[rank(vs+[m]) for m in I])
orb=[(v,f,"")];seen={(v,f)};fs=[]
for x,y,h in orb:
 if x==1 and rank(fs+[y])>len(fs):fs.append(y);print(h,y)
 if len(fs)==8:break
 for c,J in enumerate([S,Z]):
  X=act(J,x);F=sum(m for m,a in zip(I,inv(J)) if (a&y).bit_count()%2)
  if (X,F) not in seen:seen.add((X,F));orb.append((X,F,h+str(c)))
print(len(orb),len(fs))
```

## tower-full.py

```python
import random
random.seed(100)
n=126
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
Y=[43,8,14,2]+I[4:]
for i in range(1,40):Y[3*i+1],Y[3*i+3]=I[3*i+3],I[3*i+1]
for i in range(6,13):
 for j in range(17,24):Y[3*j+2]^=I[3*i+2]
Y[124]^=I[44];Y[77]^=I[123]
assert mul(Y,Y)==I
P=mul(Y,conj(S,Y));Z=powr(P,12)
print(Z[:12]);assert Z==[21,80,16,68,6,32,14]+I[7:]
D=powr(mul(S,Z),30);assert D==[m^(467 if m&47 else 0) for m in I]
fs=[]
for w in "011110010110101011 111010101110101011 0111100101010101100 1110101011010101100 01100101100101101100 01110010110101010100 011001111011010101100 011010101100101101100".split():
 A=D
 for d in w:A=conj([S,Z][int(d)],A)
 g=sum(m for m,x in zip(I,A) if x!=m);fs.append(g)
 assert A==[m^(1 if m&g else 0) for m in I]
print(fs,rank(fs))
```

## tower-search.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(10000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=comm(Z,conj(S,Z))
 for i in range(1,80):
  D=powr(M,i)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  if v in I and f in I:
   print(Y,Z,i,v,f);quit()
  break
```

## tower-search2.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(10000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,1000):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  orb=[v];seen={v}
  for w in orb:
   for J in S,Z:
    x=act(J,w)
    if x not in seen:seen.add(x);orb.append(x)
  if len(orb)>100:print(t,len(orb),Y,Z,i,v,f)
  if len(orb)==4095:quit()
  break
```

## tower-search3.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(2000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,500):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  orb=[v];seen={v}
  for w in orb:
   for J in S,Z:
    x=act(J,w)
    if x not in seen:seen.add(x);orb.append(x)
  if len(orb)>2047:print(t,len(orb),Y,Z,i,v,f)
  if len(orb)==4095:quit()
  break
```

## tower-search4.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(2000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,500):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  def trans(J):return [sum(y for x,y in zip(J,I) if m&x) for m in I]
  orb=[(v,f,"")];seen={(v,f)}; fs=[];vs=[]
  L=[(a,trans(inv(a))) for a in (S,Y,Z)]
  for v,f,h in orb:
   if len(orb)>10000:break
   if v==1 and rank(fs+[f])>len(fs):fs.append(f)
   if f==1 and rank(vs+[v])>len(vs):vs.append(v)
   if len(fs)==len(vs)==11:print(t,Y,Z,i,fs,vs,len(orb));quit()
   for c,(J,K) in enumerate(L):
    if c==1 and (v|f)&1024:continue
    x,y=act(J,v),act(K,f)
    if (x,y) not in seen:seen.add((x,y));orb.append((x,y,h+str(c)))
  break
```

## tower-search5.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(2000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,500):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  def trans(J):return [sum(y for x,y in zip(J,I) if m&x) for m in I]
  orb=[(v,f,"")];seen={(v,f)}; fs=[];vs=[]
  L=[(a,trans(inv(a))) for a in (S,Y,Z)]
  for v,f,h in orb:
   if len(orb)>50000:break
   if v==orb[0][0] and rank(fs+[f])>len(fs):fs.append(f)
   if f==orb[0][1] and rank(vs+[v])>len(vs):vs.append(v)
   if len(fs)==11:print(t,Y,Z,i,fs,vs,len(orb));quit()
   for c,(J,K) in enumerate(L):
    if c==1 and (v|f)&1024:continue
    x,y=act(J,v),act(K,f)
    if (x,y) not in seen:seen.add((x,y));orb.append((x,y,h+str(c)))
  print(t,len(orb),len(fs),len(vs));break
```

## tower-wide.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(2000):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,500):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  def trans(J):return [sum(y for x,y in zip(J,I) if m&x) for m in I]
  L=[(a,trans(inv(a))) for a in (S,Y,Z)]
  def span(v,m):
   vs=[];orb=[(v,"")];seen={v};ls=[]
   for v,h in orb:
    if rank(vs+[v])>len(vs):vs.append(v);ls.append(h)
    if len(vs)==12:return ls
    for c,pair in enumerate(L):
     if c==1 and v&1024:continue
     x=act(pair[m],v)
     if x not in seen:seen.add(x);orb.append((x,h+str(c)))
   return []
  vs=span(v,0);fs=span(f,1)
  if not vs or not fs:break
  print(t,Y,Z,i,v,f,vs,fs,flush=True)
  orb=[(v,f,"")];seen={(v,f)}; fs=[];ws=[]
  for v,f,h in orb:
   if len(orb)>250000:break
   if v==orb[0][0] and rank(fs+[f])>len(fs):fs.append(f);ws.append(h)
   if len(fs)==11:print(fs,ws,len(orb));quit()
   for c,(J,K) in enumerate(L):
    if c==1 and (v|f)&1024:continue
    x,y=act(J,v),act(K,f)
    if (x,y) not in seen:seen.add((x,y));orb.append((x,y,h+str(c)))
  break
```

## tower-x.py

```python
v=467; vs=[]; orb=[(v,"")];seen={v}
for v,h in orb:
 if rank(vs+[v])>len(vs):vs.append(v);print(h,v)
 for c,J in enumerate([S,Y,Z]):
  if c==1 and v&1024:continue
  x=act(J,v)
  if x not in seen:seen.add(x);orb.append((x,h+str(c)))
print(len(vs),len(orb))
```

## tower-y.py

```python
import random
random.seed(100)
n=12
I=[1<<i for i in range(n)]
def act(a,v):
 w=0
 while v:
  i=v&-v; v-=i; w^=a[i.bit_length()-1]
 return w
def mul(a,b): return [act(a,v) for v in b]
def powr(a,k):
 if k==0:return I
 if k%2:return mul(a,powr(a,k-1))
 return powr(mul(a,a),k//2)
S=[I[i//3*3+(i+1)%3] for i in range(n)]
def inv(a):
 l=a[:];r=I[:]
 for j,m in enumerate(I):
  k=next(i for i in range(j,n) if l[i]&m)
  for x in (l,r):x[j],x[k]=x[k],x[j]
  for k in range(n):
   if k!=j and l[k]&m:l[k]^=l[j];r[k]^=r[j]
 return r
def rank(a):
 l={}
 for i in a:
  while i:
   m=i&-i
   if m not in l:l[m]=i;break
   i^=l[m]
 return len(l)
def rk(a):return rank([x^y for x,y in zip(I,a)])
def conj(a,b):return mul(a,mul(b,inv(a)))
def comm(a,b):return mul(conj(a,b),inv(b))
for t in range(268):
 Y=I[:];Y[4],Y[6]=Y[6],Y[4];Y[7],Y[9]=Y[9],Y[7]
 l=[0,1,2,3,5]
 Y[0]^=I[1];Y[2]^=I[3]
 for _ in range(10):
  i,j=random.sample(l,2);X=I[:];X[i]^=I[j];Y=conj(X,Y)
 if t!=267:continue
 P=mul(Y,conj(S,Y));Z=powr(P,12)
 if rk(Z)==0:continue
 M=mul(S,Z)
 D=I
 for i in range(1,500):
  D=mul(M,D)
  if D==I:break
  if rk(D)!=1:continue
  v=next(x^y for x,y in zip(D,I) if x!=y);f=sum(y for x,y in zip(D,I) if x!=y)
  def trans(J):return [sum(y for x,y in zip(J,I) if m&x) for m in I]
  orb=[(v,f,"")];seen={(v,f)}; fs=[];vs=[]
  L=[(a,trans(inv(a))) for a in (S,Y,Z)]
  for v,f,h in orb:
   if len(orb)>50000:break
   if v==orb[0][0] and rank(fs+[f])>len(fs):fs.append(f);print(h,f)
   if f==orb[0][1] and rank(vs+[v])>len(vs):vs.append(v)
   if len(fs)==11:print(t,Y,Z,i,fs,vs,len(orb));break
   for c,(J,K) in enumerate(L):
    if c==1 and (v|f)&1024:continue
    x,y=act(J,v),act(K,f)
    if (x,y) not in seen:seen.add((x,y));orb.append((x,y,h+str(c)))
  print(t,len(orb),len(fs),len(vs));break
v=467; vs=[]; orb=[(v,"")];seen={v}
for v,h in orb:
 if rank(vs+[v])>len(vs):vs.append(v);print(h,v)
 for c,J in enumerate([S,Y,Z]):
  if c==1 and v&1024:continue
  x=act(J,v)
  if x not in seen:seen.add(x);orb.append((x,h+str(c)))
print(len(vs),len(orb))
```
