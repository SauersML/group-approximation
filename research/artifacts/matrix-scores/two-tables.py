# Two 60 x 60 multiplication tables side by side: cyclic group of order 60 and A_5. Shade = position of the product in the list.
from itertools import permutations
def sign(p): return sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0
A=[p for p in permutations(range(5)) if sign(p)]
mul=lambda p,q: tuple(p[q[i]] for i in range(5))
# order: right-coset blocks of the stabiliser of the last point, so that the visible structure of the group is shown, not hidden
A.sort(key=lambda p:(p[4],p[3],p)); idx={p:i for i,p in enumerate(A)}
assert len(A)==60
T1=[[(x+y)%60 for y in range(60)] for x in range(60)]
T2=[[idx[mul(p,q)] for q in A] for p in A]
assert all(sorted(r)==list(range(60)) for r in T2)
ramp=["#cce3fd","#b6d5f8","#9dc8f7","#84b9f3","#6aabf1","#519ced","#338ced","#257de0","#2370cd","#1b64be","#1757ac","#0f4a96"]
S=5
def table(T,x0,y0):
    out=[]
    for k,c in enumerate(ramp):
        d=[]
        for i,r in enumerate(T):
            j=0
            while j<60:
                if r[j]//5==k:
                    e=j
                    while e<60 and r[e]//5==k: e+=1
                    d.append(f"M{x0+j*S} {y0+i*S}h{(e-j)*S}v{S}h-{(e-j)*S}z"); j=e
                else: j+=1
        out.append(f'<path fill="{c}" d="{"".join(d)}"/>')
    return "".join(out)
W,H=760,490; X=(50,410); Y=66; side=60*S
ink,ink2="#191919","#666666"
def bar(x,share,bound,l1,l2):
    y=Y+side+48; w=side
    s=f'<rect x="{x}" y="{y}" width="{w}" height="14" rx="4" fill="#efefef"/>'
    s+=f'<rect x="{x}" y="{y}" width="{w*share:.1f}" height="14" rx="4" fill="#257de0"/>'
    if bound<1: s+=f'<rect x="{x+w*bound-1:.1f}" y="{y-4}" width="2" height="22" fill="{ink}"/>'
    s+=f'<text x="{x}" y="{y-10}" fill="{ink2}" font-size="13">What weight 1 holds of the table (blocks of size 1)</text>'
    s+=f'<text x="{x}" y="{y+34}" fill="{ink}" font-size="14" font-weight="600">{l1}</text><text x="{x}" y="{y+53}" fill="{ink2}" font-size="13">{l2}</text>'
    return s
o=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="system-ui, -apple-system, Helvetica, Arial, sans-serif" role="img" aria-label="Two multiplication tables with 60 rows and columns. The cyclic one fits exactly at weight 1. Of the table of A5 at most 59 percent fit at weight 1.">'
o+=f'<title>Two tables of the same size: one is cheap, one is not</title><rect width="{W}" height="{H}" fill="#ffffff"/>'
for x,n,d in ((X[0],"Cyclic group, 60 elements","turning a wheel with 60 teeth"),(X[1],"A₅, 60 elements","turning an icosahedron")):
    o+=f'<text x="{x}" y="30" fill="{ink}" font-size="16" font-weight="600">{n}</text><text x="{x}" y="50" fill="{ink2}" font-size="13">{d}</text>'
o+=table(T1,X[0],Y)+table(T2,X[1],Y)
o+=bar(X[0],1,1,"All of it","")+bar(X[1],.5505,.587,"At most 59 % (black mark); best found 55 %","An exact fit needs weight 1.70 or more; 2.44 is enough")
o+='</svg>'
open("two-tables.svg","w").write(o); print(len(o))
