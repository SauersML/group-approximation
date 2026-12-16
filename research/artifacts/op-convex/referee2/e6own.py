# Independent E6 check (op-rings). Exact integers only.
# coweights n: stored by labels (alpha_i . n); roots and y: coefficients in simple roots; pairing = dot product.
import random, sys, time
edges = [(0,2),(2,3),(3,4),(4,5),(1,3)]          # Bourbaki E6
A = [[2 if i==j else 0 for j in range(6)] for i in range(6)]
for i,j in edges: A[i][j]=A[j][i]=-1
dot = lambda u,v: sum(a*b for a,b in zip(u,v))
def orbit(start, refl):
    seen={start}; todo=[start]
    while todo:
        v=todo.pop()
        for i in range(6):
            w=refl(v,i)
            if w not in seen: seen.add(w); todo.append(w)
    return seen
rr = lambda v,i: tuple(v[j]-(dot(v,A[i]) if j==i else 0) for j in range(6))   # on root coefficients
rl = lambda l,i: tuple(l[j]-l[i]*A[i][j] for j in range(6))                    # on labels
roots = sorted(orbit((1,0,0,0,0,0), rr))
orbs = [orbit(tuple(int(i==k) for i in range(6)), rl) for k in range(6)]
Om = sorted(set().union(*orbs))
print("roots", len(roots), "orbits", [len(o) for o in orbs], "Omega", len(Om))
assert len(roots)==72 and len(Om)==sum(map(len,orbs))==1278
assert all(tuple(-x for x in r) in set(roots) for r in roots)
def mask(v, strict):
    m=0
    for b,n in enumerate(Om):
        p=dot(v,n)
        if p>0 or (p==0 and not strict): m|=1<<b
    return m
ge={r:mask(r,False) for r in roots}
full=(1<<len(Om))-1
C=[]
for w in Om:
    m=full
    for r in roots:
        if dot(r,w)>0: m&=ge[r]
    C.append(m)
def served(y):
    neg=full&~mask(y,True); s=0
    for b,c in enumerate(C):
        if not c&neg: s|=1<<b
    return s
if __name__=="__main__":
    if len(sys.argv)>1:                       # verify a list of vectors given as a JSON file
        import json
        Y=json.load(open(sys.argv[1])); u=0
        for y in Y:
            assert len(y)==6 and all(type(t) is int for t in y); u|=served(y)
        print("vectors",len(Y),"distinct",len(set(map(tuple,Y))),"unserved",bin(full&~u).count("1")); sys.exit()
    t=time.time(); rnd=random.Random(1); pool={}
    best=0
    # greedy cover with hill climbing on the number of newly served coweights
    todo=full; chosen=[]
    while todo and time.time()-t<15:
        b,by=0,None
        for start in range(3):
            y=[rnd.randint(-12,12) for _ in range(6)]; s=served(y); v=bin(s&todo).count("1"); miss=0
            while miss<25 and time.time()-t<15:
                z=y[:]; z[rnd.randrange(6)]+=rnd.choice((-5,-3,-2,-1,1,2,3,5)); s2=served(z); v2=bin(s2&todo).count("1")
                if v2>=v: miss=0 if v2>v else miss+1; y,s,v=z,s2,v2
                else: miss+=1
            if v>b: b,by,bs=v,y,s
        if by is None: continue
        chosen.append(by); todo&=~bs
    print("own greedy:",len(chosen),"vectors, unserved left",bin(todo).count("1"),"time",round(time.time()-t,1))
    print(chosen)
