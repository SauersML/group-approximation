"""Draws notes/op-squarepeg/spiral.svg (no libraries). The corner parameters are rounded from spiral_germ_exact.py.
usage: python3 draw_spiral.py out.svg"""
import sys
mu = 1+5j/12; nu = (-4+3j)/5
E = lambda k,t: mu**(k+1)+t*(mu**k-mu**(k+1))            # edge of the first arm, run inwards
N = lambda k,t: nu*(mu**k+t*(mu**(k+1)-mu**k))           # edge of the second arm, run outwards
C = lambda t: 1+t*(nu-1)                                  # chord
SQ = [([E(8,.993800),E(4,.006353),C(.095872),N(4,.713396)],'#c2410c'),
      ([E(7,.650046),E(6,.742479),C(.935023),N(1,.687991)],'#1d4ed8'),
      ([E(4,.522768),E(2,.251521),C(.398592),C(.871871)],'#15803d')]
K = 13
arm = [mu**k for k in range(K,-1,-1)]; arm2 = [nu*mu**k for k in range(0,K+1)]
top = abs(mu)**K
W,H = 1180,560
out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="Helvetica,Arial,sans-serif">',
       f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
def poly(zs,f,col,w,close=False,fill='none',op=1):
    d = ' '.join('%.2f,%.2f' % f(z) for z in zs)
    out.append(f'<{"polygon" if close else "polyline"} points="{d}" fill="{fill}" fill-opacity="{op}" stroke="{col}" stroke-width="{w}" stroke-linejoin="round"/>')
def text(x,y,s,size=15,col='#222',anchor='start',weight='normal'):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{s}</text>')
def panel(cx,cy,r,depth,inner):
    s = r/2.05; f = lambda z: (cx+s*z.real, cy-s*z.imag)
    lam = mu**(-depth)
    lo = -depth
    a = [mu**k for k in range(9,lo-1,-1)]; b = [nu*mu**k for k in range(lo,10)]
    clip = f'c{depth}'
    out.append(f'<clipPath id="{clip}"><circle cx="{cx}" cy="{cy}" r="{r}"/></clipPath><g clip-path="url(#{clip})">')
    for zs,col in SQ: poly([lam*z for z in zs],f,col,1.6 if depth else 2.2,True,col,.13)
    poly(a,f,'#111',2.0); poly(b,f,'#111',2.0)
    if inner: poly([lam,lam*nu],f,'#dc2626',3.0)
    for zs,col in SQ:
        for z in zs:
            x,y = f(lam*z); out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{4 if depth==0 else 3 if depth<7 else 2}" fill="{col}"/>')
    out.append('</g>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="none" stroke="#cbd5e1" stroke-width="1.5"/>')
text(W/2,34,'A curve of finite length that swallows an odd number of squares',21,'#111','middle','bold')
for i,(depth,cap) in enumerate(((0,'cut the tip off with a chord (red):'),(5,'cut five steps later:'),(11,'cut eleven steps later:'))):
    cx = 200+390*i; panel(cx,262,178,depth,True)
    text(cx,470,cap,15,'#222','middle'); text(cx,490,'three squares hang on the chord',15,'#222','middle')
text(W/2,528,'In the limit the chord shrinks to the centre and all three squares are gone. The spiral itself has no square with its corners in this order.',15,'#222','middle')
text(W/2,549,'Every polygon has an odd number of such squares. Three are lost, so the closed curve keeps an even number.',15,'#222','middle')
out.append('</svg>')
open(sys.argv[1],'w').write('\n'.join(out))
