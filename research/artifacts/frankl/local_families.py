# Exact check of the explicit families in research/frankl-local-closure-density-bounds-proof.md
from math import comb
def test(F,n,R):
    S=set(F); assert len(S)==len(F) and 0 in S
    for a in F:
        for b in F:
            if bin(a^b).count("1")<=R and a|b not in S: return "NOT CLOSED",a,b
    d=[sum(-1 if x>>i&1 else 1 for x in F) for i in range(n)]; occ=all(any(x>>i&1 for x in F) for i in range(n))
    return "closed","rare" if min(d)>=1 and occ else "NOT RARE","size",len(F),"d",d
def famB(R):                                        # bits 0..R-1 = A, bit R = z, bits R+1..2R = B, y = first element of B
    A=(1<<R)-1; z=1<<R; sh=R+1; Bs=range(1<<R)
    return [Y<<sh for Y in Bs]+[z|Y<<sh for Y in Bs if bin(Y).count("1")>=2]+[(A^(1<<a))|z for a in range(R)]+[A|t|Y<<sh for t in (0,z) for Y in Bs if not Y&1]
def famC(q):
    m=4*q; A=(1<<m)-1; pc=lambda x:bin(x).count("1")
    return [0]+[Y<<m for Y in range(1<<m) if pc(Y)>=3*q]+[g for g in range(1<<m) if 1<=m-pc(g)<=q]+[A]+[A|Y<<m for Y in range(1<<m) if pc(Y)>=3*q+1]
def step(F,n,E,k): return [X|Y<<n for X in F if X for Y in range(1<<k)]+[Y<<n for Y in E]
for R in (2,3,4): F=famB(R); print("b R",R,len(F)==3*2**R-1,test(F,2*R+1,R))
F=famC(1); V=lambda m,k:sum(comb(m,i) for i in range(k+1)); print("c q 1 R 5",len(F)==2*V(4,1)+V(4,0)+1,test(F,8,5))
F=famB(2); print("a one step, R 2",test(step(F,5,F,5),10,2)[:4])
