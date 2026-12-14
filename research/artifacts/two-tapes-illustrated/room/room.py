"""Stdlib SVG. If installed, rsvg-convert also renders PDF and PNG."""
from pathlib import Path
import shutil,subprocess
ink,teal,amber='#192f40','#00746e','#b35c00'
D=[('A',teal,1,0),('B',amber,1,-1)]

def svg():
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="930" height="345" viewBox="0 0 930 345">','<rect width="100%" height="100%" fill="white"/>']
    add=out.append
    for c in [ink,teal,amber]:
        add(f'<defs><marker id="m{c[1:]}" orient="auto" refX="3.0" refY="2" markerWidth="4" markerHeight="4"><path fill="{c}" d="M0 0 L4 2 L0 4Z"/></marker></defs>')
    def line(p,q,c=ink,w=2,arrow=False,dash='none'):
        end=f'url(#m{c[1:]})' if arrow else 'none'
        add(f'<line x1="{p[0]}" y1="{p[1]}" x2="{q[0]}" y2="{q[1]}" stroke="{c}" stroke-width="{w}" marker-end="{end}" stroke-dasharray="{dash}"/>')
    def text(x,y,t,c=ink,s=22,b=700):
        add(f'<text x="{x}" y="{y}" fill="{c}" font-family="Arial, sans-serif" font-size="{s}" font-weight="{b}" text-anchor="middle">{t}</text>')
    text(202,29,'Both switches fix z'); text(700,29,'Keep the xy-plane')
    line((399,186),(463,186),ink,3,True); text(431,166,'Drop z',ink,20,400)
    def ob(x,y): return 202+100*x+57*y,186+27*x-48*y
    def top(x,y): return 700+105*x,188-105*y
    for f in [ob,top]:
        a=1.23
        corners=' '.join('%g,%g'%f(i,j) for i,j in [(-a,-a),(a,-a),(a,a),(-a,a)])
        add(f'<polygon points="{corners}" fill="#eef7f6" stroke="#83aba8" stroke-width="1.6"/>')
        for i in [-1,-.5,0,.5,1]:
            for p,q in [(f(i,-a),f(i,a)),(f(-a,i),f(a,i))]:
                line(p,q,'#93afaf' if i==0 else '#cbdedc',1.6 if i==0 else 1)
        if f is ob:
            line((202,186),(202,260),dash='6 5'); line((202,260),(202,318))
            line((202,186),(202,55),ink,2.7,True);text(219,67,'z')
        for name,c,x,y in D:
            for sign in [-1,1]: line(f(0,0),f(sign*x,sign*y),c,4.4,True)
        cx,cy=f(0,0); add(f'<circle cx="{cx}" cy="{cy}" r="4.2" fill="{ink}"/>')
    text(340,231,'A',teal); text(258,300,'B',amber)
    for x,y,t,c in [(521,195,'(−1, 0)',teal),(873,195,'(1, 0)',teal),(521,90,'(−1, 1)',amber),(873,301,'(1, −1)',amber)]: text(x,y,t,c,20,400)
    text(778,175,'A',teal); text(792,256,'B',amber)
    return '\n'.join(out+['</svg>',''])

if __name__=='__main__':
    path=Path(__file__).resolve().with_suffix('.svg'); path.write_text(svg(),encoding='utf8')
    if shutil.which('rsvg-convert'):
        for fmt in ('pdf','png'):
            subprocess.run(['rsvg-convert','-f',fmt,'-o',str(path.with_suffix('.'+fmt)),str(path)],check=True)
