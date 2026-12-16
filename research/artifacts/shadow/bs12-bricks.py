n=4; u=34; h=38; x0=70; mid=250
W=x0*2+17*u; H=520
red={(0,3,5),(1,2,1),(1,3,2)}
o=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica, Arial, sans-serif">',
f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
count=0
for side in (0,1):
    off=x0+side*u
    for j in range(n):
        w=2**(n-j)*u
        y=mid-(n-j)*h if side==0 else mid+(n-j-1)*h
        for i in range(2**j):
            count+=1
            f='#d1495b' if (side,j,i) in red else ('#e8f0f7' if side==0 else '#f3efe2')
            o.append(f'<rect x="{off+i*w}" y="{y}" width="{w}" height="{h}" fill="{f}" stroke="#8fa3b5" stroke-width="1.2"/>')
assert count==2*(2**n-1)
T=mid-n*h; B=mid+n*h; r=16*u
path=[(x0,mid),(x0,T),(x0+r,T),(x0+r,mid),(x0+r+u,mid),(x0+r+u,B),(x0+u,B),(x0+u,mid),(x0,mid)]
o.append('<path d="M'+' L'.join(f'{a} {b}' for a,b in path)+' Z" fill="none" stroke="#14213d" stroke-width="4.5" stroke-linejoin="round"/>')
o.append(f'<circle cx="{x0}" cy="{mid}" r="6.5" fill="#14213d"/>')
def tx(x,y,s,a='middle',z=17,st=' font-style="italic"'): o.append(f'<text x="{x}" y="{y}" text-anchor="{a}" font-size="{z}" fill="#14213d"{st}>{s}</text>')
for j in range(n):
    tx(x0-16,mid-j*h-h/2+6,'t'); tx(x0+r-13,mid-j*h-h/2+6,'t')
    tx(x0+u+13,mid+j*h+h/2+6,'t'); tx(x0+r+u+16,mid+j*h+h/2+6,'t')
tx(x0+r/2,T-10,'a'); tx(x0+u+r/2,B+22,'a'); tx(x0+r+u/2,mid-9,'a'); tx(x0+u/2,mid+20,'a')
tx(W/2,40,'20 letters on the outside, 30 bricks inside',z=20,st=' font-weight="bold"')
tx(W/2,H-50,'Each brick is one use of the relation. Red bricks are the few places where it fails.',z=15,st='')
tx(W/2,H-26,'With 4n+4 letters the loop encloses 2(2^n - 1) bricks, so rare red bricks lie inside almost every long loop.',z=15,st='')
o.append('</svg>')
open('bs12-bricks.svg','w').write('\n'.join(o)+'\n')
