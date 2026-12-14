"""Stdlib PDF generator. Optional PNG generation with pdftoppm."""
from pathlib import Path
from shutil import which
from subprocess import run
INK, TEAL, WHITE = '152835','075561','FFFFFF'
PALE, STRONG = ('8BC8C5','FFE2A9'),('08777A','F3A02D')
TRACK = ('1100','01')

def moves(x,y):
    yield x,y
    for _ in range(3): x,y=x[1:], x[0]+y
    yield x,y
    x=str(1-int(x[0]))+x[1:]
    yield x,y
    for _ in range(3): x,y=y[0]+x,y[1:]
    yield x,y

def cell(x,y):
    w,h=2**-len(x),2**-len(y)
    return int(x or '0',2)*w,int(y or '0',2)*h,w,h

def parts(k):
    for i in range(16):
        original=f'{i:04b}'
        bits=list(moves(original,''))[k]
        palette=STRONG if original[:3]==TRACK[0][:3] else PALE
        yield cell(*bits),palette[i%2]

def rgb(c): return ' '.join('%.4f'%(v/255) for v in bytes.fromhex(c))

class Page:
    def __init__(self,w,h):
        self.w=w; self.h=h; self.content=[]
        self.rect(0,0,w,h,WHITE)
    def draw(self,points,c,l):
        mode=f'RG {l} w' if l else 'rg'
        self.content.append(f'{rgb(c)} {mode} {points} '+('S' if l else 'f'))
    def rect(self,x,y,w,h,c,l=0): self.draw(f'{x} {y} {w} {h} re',c,l)
    def path(self,p,c,l=0):
        self.draw(' '.join(f'{x} {y} '+('l' if i else 'm') for i,(x,y) in enumerate(p)),c,l)
    def text(self,x,y,t,size=11,c=INK):
        # Base 14 Helvetica Bold metrics, centred at x, baseline y.
        metrics={**dict.fromkeys('0123456789easv',556),**dict.fromkeys('TFnphudbgo',611),
                 **dict.fromkeys(' iIl',278),**dict.fromkeys('ft',333),'S':667,'U':722,'r':389,'m':889}
        w=sum(metrics[a] for a in t)*size/1000
        self.content.append(f'BT /B {size} Tf {rgb(c)} rg {x-w/2} {y} Td ({t}) Tj ET')
    def arrow(self,x,y,X,Y):
        length=((X-x)**2+(Y-y)**2)**.5
        u,v=(X-x)/length,(Y-y)/length
        a,b=X-u*8,Y-v*8
        self.path([(x,y),(a,b)],INK,2)
        self.path([(X,Y),(a-4*v,b+4*u),(a+4*v,b-4*u)],INK)
    def save(self,f):
        commands='\n'.join(self.content)+'\n'
        objs=['<< /Type /Catalog /Pages 2 0 R >>',
              '<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
              f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {self.w} {self.h}] /Resources << /Font << /B 4 0 R >> >> /Contents 5 0 R >>',
              '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >>',
              f'<< /Length {len(commands)} >>\nstream\n{commands}endstream']
        doc='%PDF-1.4\n'; offsets=[]
        for i,obj in enumerate(objs,1):
            offsets.append(len(doc)); doc+=f'{i} 0 obj\n{obj}\nendobj\n'
        xref=len(doc); doc+=f'xref\n0 {len(objs)+1}\n0000000000 65535 f \n'
        doc+=''.join(f'{o:010d} 00000 n \n' for o in offsets)
        doc+=f'trailer\n<< /Size {len(objs)+1} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n'
        f.write_bytes(doc.encode('ascii'))
        if which('pdftoppm'):
            run(['pdftoppm','-png','-singlefile','-scale-to','1536',str(f),str(f.with_suffix(''))],check=True)

def panel(p,x,y,s,k):
    def screen(r):
        a,b,w,h=r
        return x+s*a,y+s*b,s*w,s*h
    for r,c in parts(k): p.rect(*screen(r),c)
    for j in range(1,8):
        d=s*j/8
        p.path([(x+d,y),(x+d,y+s)] if k in (0,3) else [(x,y+d),(x+s,y+d)],WHITE,1.7)
    focus=screen(cell(*list(moves(*TRACK))[k]))
    p.rect(*focus,WHITE,3)
    p.rect(*focus,INK,1.6)

def labels(p,x,y,k,size):
    for j,(word,bits) in enumerate(zip(('Top','Spare'),list(moves(*TRACK))[k])):
        p.text(x-2.05*size,y,word,size)
        for i,b in enumerate(bits):
            target=j==0 and i==len(bits)-1
            color=TEAL if i<3 and (j==1)==(k in (1,2)) else INK
            a=x+size*(.2+i*.77)
            if color==TEAL and not target: p.rect(a-.39*size,y-.19*size,.78*size,1.08*size,"D4EFEB")
            if target:
                p.rect(a-.4*size,y-.19*size,.8*size,1.08*size,STRONG[0]); color=WHITE
            p.text(a,y,b,size,color)
        y-=size*1.38

def main():
    p=Page(440,459)
    for k,(x,y) in enumerate(((4,247),(276,247),(276,57),(4,57))):
        panel(p,x,y,160,k)
        labels(p,x+80,444 if k<2 else 28,k,13)
        for j in range(8):
            code=f'{j:03b}'
            focus=code==('110' if k in (0,3) else '011')
            if k in (0,3):
                a,b=x+20*j+10,y+164 if k==0 else y-11
            else:
                a,b=x-13,y+20*j+6.5
            if focus: p.rect(a-9,b-2,18,11,TEAL)
            p.text(a,b,code,9.5,WHITE if focus else INK)
    p.arrow(173,317,246,317); p.text(209.5,327,'3 transfers',12)
    p.arrow(246,135,173,135); p.text(209.5,145,'Undo all 3',12)
    p.arrow(356,244,356,220); p.text(314,228,'Flip first bit',12)
    p.save(Path(__file__).with_name('tape.pdf'))

if __name__=='__main__': main()
