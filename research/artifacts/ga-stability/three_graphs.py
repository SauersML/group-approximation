# writes the picture of three small graphs (stable, not stable, unknown); pure text, no libraries
import math,sys
def poly(n,cx,cy,r,rot=-90): return [(cx+r*math.cos(math.radians(rot+360*i/n)),cy+r*math.sin(math.radians(rot+360*i/n))) for i in range(n)]
P=[]
p=poly(5,150,140,75); P.append(("Pentagon","stable","#1b7f4b",p,[(i,(i+1)%5) for i in range(5)],None))
k=[(395,75),(395,140),(395,205),(505,75),(505,140),(505,205)]
P.append(("K(3,3)","not stable","#b3261e",k,[(i,j) for i in range(3) for j in range(3,6)],None))
t=[(670,140),(830,140),(750,75),(750,120),(715,205),(785,205)]
P.append(("Paths of length 2, 2, 3","unknown","#8a6d00",t,[(0,2),(2,1),(0,3),(3,1),(0,4),(4,5),(5,1)],"abcdxy"))
o=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 300" font-family="Helvetica, Arial, sans-serif" role="img" aria-label="Three graphs: the pentagon is stable, K(3,3) is not stable, two vertices joined by paths of lengths 2, 2 and 3 are unknown">','<rect width="900" height="300" fill="#ffffff"/>']
for (name,st,col,v,e,lab),cx in zip(P,(150,450,750)):
    for a,b in e: o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="#444" stroke-width="2.5"/>'%(*v[a],*v[b]))
    for i,(x,y) in enumerate(v):
        o.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="%s" stroke="#fff" stroke-width="2"/>'%(x,y,12 if lab else 9,col))
        if lab: o.append('<text x="%.1f" y="%.1f" text-anchor="middle" font-size="14" font-weight="bold" fill="#fff">%s</text>'%(x,y+5,lab[i]))
    o.append('<text x="%d" y="252" text-anchor="middle" font-size="18" fill="#222">%s</text>'%(cx,name))
    o.append('<text x="%d" y="277" text-anchor="middle" font-size="18" font-weight="bold" fill="%s">%s</text>'%(cx,col,st))
o.append('</svg>'); open(sys.argv[1],'w').write('\n'.join(o)+'\n')
