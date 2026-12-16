"""What can hide: conjugation moves the elements of a free group, but not the integers. Writes what-can-hide.svg."""
import sys
o=[]
def t(x,y,s,a='middle',e=''): o.append(f'<text x="{x}" y="{y}" text-anchor="{a}" {e}>{s}</text>')
def c(x,y,f): o.append(f'<circle cx="{x}" cy="{y}" r="7" fill="{f}" stroke="#222" stroke-width="1.3"/>')
def arc(x1,x2,y,h): o.append(f'<path d="M{x1},{y-11} Q{(x1+x2)/2},{y-h} {x2-3},{y-12}" fill="none" stroke="#b3402a" stroke-width="2" marker-end="url(#m)"/>')
def loop(x,y): o.append(f'<path d="M{x-6},{y-10} C{x-26},{y-52} {x+26},{y-52} {x+7},{y-11}" fill="none" stroke="#777" stroke-width="2" marker-end="url(#g)"/>')
W,H=900,300
o.append(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica, Arial, sans-serif" font-size="15" fill="#222" role="img" aria-label="Left: conjugation by a moves b to a b a^-1 and on, so the free group is seen moving itself. Right: conjugation by 1 leaves every integer where it is, so nothing is seen">')
o.append('<defs>'+''.join(f'<marker id="{i}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="{f}"/></marker>' for i,f in (('m','#b3402a'),('g','#777')))+'</defs>')
o.append(f'<rect width="{W}" height="{H}" fill="#fff"/><line x1="450" y1="24" x2="450" y2="{H-24}" stroke="#bbb"/>')
t(225,36,'The piece is a free group with letters a, b',e='font-weight="bold"')
t(675,36,'The piece is the integers',e='font-weight="bold"')
t(225,62,'a moves the piece:  g  goes to  a g a⁻¹')
t(675,62,'1 moves the piece:  n  goes to  1 + n − 1')
y=165
xs=[60,170,280,390]
for x,l in zip(xs,['b','a b a⁻¹','a² b a⁻²','a³ b a⁻³']): c(x,y,'#9ec0de'); t(x,y+30,l)
for p,q in zip(xs,xs[1:]): arc(p,q,y,52)
xs=[515,595,675,755,835]
for x,l in zip(xs,['−2','−1','0','1','2']): c(x,y,'#e4e4e4'); loop(x,y); t(x,y+30,l)
t(225,240,'Every element except 1 moves something.'); t(225,262,'Finite models can show these movements.')
t(675,240,'No element moves anything.'); t(675,262,'This window shows nothing, and some can hide.')
o.append('</svg>')
open(sys.argv[1],'w').write('\n'.join(o)+'\n')
