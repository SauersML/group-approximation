# exact checks of the group identities, with bricks as (cell, first word, second word)
import itertools
def dis(a,b):
    if a[0]!=b[0]: return True
    return any(x!=y for i in (1,2) for x,y in zip(a[i],b[i]))
def inside(a,c): return a[0]==c[0] and a[1].startswith(c[1]) and a[2].startswith(c[2])
def move(a,s):
    c,d=s
    assert dis(c,d)
    for u,v in ((c,d),(d,c)):
        if inside(a,u): return (v[0],v[1]+a[1][len(u[1]):],v[2]+a[2][len(u[2]):])
    assert dis(a,c) and dis(a,d),('not admissible',a,s)
    return a
def conj(sw,s): return (move(sw[0],s),move(sw[1],s))
def comparable(u,v): return u.startswith(v) or v.startswith(u)
def star(a,b): return a[1]==b[1] or not comparable(a[1],b[1])
W3=[''.join(t) for l in (1,2,3) for t in itertools.product('01',repeat=l)]
B=[(1,u,v) for u in W3 for v in ('','0','1')]
S=[(a,b) for a,b in itertools.combinations(B,2) if dis(a,b) and star(a,b)]
SS=set(S)|{(b,a) for a,b in S}
print('bricks',len(B),'|S| =',len(S))
flip=lambda c:'1' if c=='0' else '0'
def reduce_steps(sw):
    a,b=sw; n=0
    while max(len(a[1]),len(b[1]))>3:
        u,v=a[1],b[1]
        r=next((i for i in range(min(len(u),len(v))) if u[i]!=v[i]),None)
        if u==v or r>=2: g=((1,u[:2],''),(1,flip(u[0]),''))
        else:
            z=u if len(u)>3 else v
            g=((1,z[:3],''),(1,z[0]+flip(z[1]),'')) if r==0 else ((1,z[:3],''),(1,flip(z[0])+z[1],''))
        assert g in SS
        a,b=conj((a,b),g); n+=1
        assert star(a,b) and dis(a,b)
    assert (a,b) in SS
    return n
def copy(s,z): return tuple((1,z+a[1],a[2]) for a in s)
for t in range(1,8):
    m=max(reduce_steps(copy(s,''.join(z))) for s in S for z in itertools.product('01',repeat=t))
    print('t',t,'steps',m,'<=',t+1); assert m<=t+1
for m in range(2,9):
    assert max(reduce_steps(((1,'1'+''.join(h),''),(1,'0',''))) for h in itertools.product('01',repeat=m))<=m-2+(m<2)
chi=((1,'0',''),(1,'1','')); psi=[((1,'1'+c,''),(1,'0',c)) for c in '01']
mx=0
for s in S:
    a,b=s
    psi2=[((1,'1'+p,c),(1,'0'+p+c,'')) for p in dict.fromkeys((a[1],b[1])) for c in '01']
    for x,y in itertools.combinations(psi2,2): assert all(dis(u,v) for u in x for v in y)
    mx=max(mx,1+sum(2*reduce_steps(x)+1 for x in psi2))
    for m in (1,2,3,4):
        for h in itertools.product('01',repeat=m):
            h=''.join(h); cur=copy(s,'1'+h)
            for _ in range(m):
                for g in psi+[chi]: cur=conj(cur,g)
            for _ in range(m):
                for g in psi2+[chi]: cur=conj(cur,g)
            assert cur==((1,'1'+a[1]+h,a[2]),(1,'1'+b[1]+h,b[2])),(s,h,cur)
print('many copies formula ok for all s in S, m<=4; length of mu <=',mx)
# rooms
k=3; rooms=[''.join(z) for z in itertools.product('01',repeat=k)]
for s in S:
    for i in rooms:
        for j in rooms:
            if i==j: continue
            cur=conj(s,((1,'',''),(2,'','')))
            cur=conj(cur,((2,'',''),(1,'0'+i,''))); cur=conj(cur,((2,'',''),(1,'0'+j,'')))
            assert cur==copy(s,'0'+i)
print('rooms ok')
z='0'*(k+1); w=((1,z+'0','0'),(1,z+'1','0')); x=((1,z,'0'),(1,z,'1'))
print('w^x',conj(w,x))
