# Joins Q(n) to AK(n) for n = 1, 2, 3 by rank-2 AC moves and automorphisms of F_2, and replays each path.
# Capital letters are inverses. Run: python3 -S qn-to-akn-rank-two-paths.py (about a second).
# Best-first search on pairs of cyclic words in F_2, up to rotation, inversion, order, and Aut(F_2).
# Moves: replace r_i by the cyclic reduction of (rotation of r_i)(rotation of r_j^{+-1}). Evidence only.
import heapq, sys, time
inv=lambda w: w[::-1].swapcase()
def cyc(w):
    o=[]
    for c in w:
        if o and o[-1]==c.swapcase(): o.pop()
        else: o.append(c)
    i,j=0,len(o)-1
    while i<j and o[i]==o[j].swapcase(): i+=1; j-=1
    return "".join(o[i:j+1])
def least(w):
    if not w: return w
    d=w+w; e=inv(w); e+=e; n=len(w)
    return min(min(d[i:i+n] for i in range(n)), min(e[i:i+n] for i in range(n)))
def ap(w,m): return cyc("".join(m[c] for c in w))
def full(m):
    for k in "ab": m[k.upper()]=inv(m[k])
    return m
NI=[full({"a":p,"b":q}) for p,q in [("ab","b"),("aB","b"),("ba","b"),("Ba","b"),("a","ba"),("a","bA"),("a","ab"),("a","Ab"),("Bab","b"),("a","Aba")]]
SG=[full({"a":p,"b":q}) for p,q in [("a","b"),("A","b"),("a","B"),("A","B"),("b","a"),("B","a"),("b","A"),("B","A")]]
def canon(r,s):
    while True:
        n=len(r)+len(s)
        for m in NI:
            u,v=ap(r,m),ap(s,m)
            if len(u)+len(v)<n: r,s=u,v; break
        else: break
    return min(tuple(sorted((least(ap(r,m)),least(ap(s,m))),key=lambda w:(len(w),w))) for m in SG)
def fr(w):
    o=[]
    for c in w:
        if o and o[-1]==c.swapcase(): o.pop()
        else: o.append(c)
    return "".join(o)
def al(w): return fr("".join({"a":"b","b":"Ab","A":"B","B":"Ba"}[c] for c in w))
def Q(n):
    x="a"; W="a"
    for _ in range(n): x=al(x); W=fr(W+x)
    return cyc(inv(W)+"a"+W+"B"), cyc(inv(W)+"b"+W+inv("Ab"))
def AK(n): return "a"*n+"B"*(n+1),"abaBAB"
def search(n,cap,secs):
    t0=time.time(); st=canon(*Q(n)); goal=canon(*AK(n)); par={st:None}; h=[(len(st[0])+len(st[1]),0,st)]; k=0
    while h and time.time()-t0<secs:
        _,_,(p,q)=heapq.heappop(h)
        if (p,q)==goal:
            path=[]; c=(p,q)
            while par[c]: path.append((par[c][0],par[c][1],c)); c=par[c][0]
            return st,goal,path[::-1],len(par),time.time()-t0
        for r1,r2 in ((p,q),(q,p)):
            for e in (r2,inv(r2)):
                for i in range(len(r1)):
                    x=r1[i:]+r1[:i]
                    for j in range(len(e)):
                        y=e[j:]+e[:j]
                        if x[-1]!=y[0].swapcase() and len(x)+2*len(y)>cap: continue
                        z=cyc(x+y)
                        if not z or len(z)+len(r2)>cap+4: continue
                        c=canon(z,r2)
                        if len(c[0])+len(c[1])<=cap and c not in par: par[c]=((p,q),(x,y,r2)); k+=1; heapq.heappush(h,(len(c[0])+len(c[1]),k,c))
    return st,goal,None,len(par),time.time()-t0
for n,cap in ((1,14),(2,16),(3,18)):
    st,goal,path,m,t=search(n,cap,5)
    print("n",n,"Q",Q(n),"canon",st,"goal",goal,"states",m,f"{t:.1f}s","moves",None if path is None else len(path))
    if path:
        cur=st
        for prev,(x,y,keep),nxt in path:
            assert prev==cur
            rots=lambda w:{w[i:]+w[:i] for i in range(len(w))}
            other=[r for r in cur if x in rots(r)]; assert other and (y in rots(keep) or y in rots(inv(keep))) and sorted((least(x),least(keep)))==sorted(map(least,cur))
            print("   ",cur,"|",x,"*",y,"->",cyc(x+y),"| keep",keep,"| canon",nxt)
            assert canon(cyc(x+y),keep)==nxt; cur=nxt
        assert cur==goal; print("    replay ok")
