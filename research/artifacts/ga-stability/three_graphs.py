# writes the picture of three small graphs (stable, not stable, unknown); pure text, no libraries
import math,sys
def poly(n,cx,cy,r,rot=-90): return [(cx+r*math.cos(math.radians(rot+360*i/n)),cy+r*math.sin(math.radians(rot+360*i/n))) for i in range(n)]
P=[]
def bip(cx): return [(cx-55,75),(cx-55,140),(cx-55,205),(cx+55,75),(cx+55,140),(cx+55,205)]
K=[(i,j) for i in range(3) for j in range(3,6)]
P.append(("K(3,3) without one edge","stable","#1b7f4b",bip(150),[e for e in K if e!=(2,5)],None))
P.append(("K(3,3)","not stable","#b3261e",bip(450),K,None))
P.append(("Triangular prism","unknown","#8a6d00",poly(3,750,150,88)+poly(3,750,150,36),[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],None))
o=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 300" font-family="Helvetica, Arial, sans-serif" role="img" aria-label="Three graphs with six vertices: K(3,3) without one edge is stable, K(3,3) is not stable, the triangular prism is unknown">','<rect width="900" height="300" fill="#ffffff"/>']
for (name,st,col,v,e,lab),cx in zip(P,(150,450,750)):
    for a,b in e: o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="#444" stroke-width="2.5"/>'%(*v[a],*v[b]))
    for i,(x,y) in enumerate(v):
        o.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="%s" stroke="#fff" stroke-width="2"/>'%(x,y,12 if lab else 9,col))
        if lab: o.append('<text x="%.1f" y="%.1f" text-anchor="middle" font-size="14" font-weight="bold" fill="#fff">%s</text>'%(x,y+5,lab[i]))
    o.append('<text x="%d" y="252" text-anchor="middle" font-size="18" fill="#222">%s</text>'%(cx,name))
    o.append('<text x="%d" y="277" text-anchor="middle" font-size="18" font-weight="bold" fill="%s">%s</text>'%(cx,col,st))
o.append('</svg>'); open(sys.argv[1],'w').write('\n'.join(o)+'\n')
