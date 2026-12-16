"""Draws notes/op-squarepeg/coil.svg (no libraries): the coil r = t^(-1/2) (1 + A cos 4t) and squares inscribed in it.
The squares are found by sliding a small square with three corners on three chosen turns until the fourth corner meets the coil.
usage: python3 draw_coil.py out.svg"""
import cmath, math, sys
A = 0.13; P = 2*math.pi
R = lambda t: t**-0.5*(1+A*math.cos(4*t))
L = lambda t: math.log(R(t))
C = (1, 1j, -1, -1j)

def solve(x, ns, g):
    base = cmath.rect(R(x+P*ns[0]), x)
    def res(v):
        z = [base*(1+v[0]+C[k]*complex(v[1], v[2])) for k in range(4)]
        u = [x+cmath.phase(z[k]*cmath.exp(-1j*x))+P*ns[k] for k in range(4)]
        return [math.log(abs(z[k]))-L(u[k]) for k in range(4)], z, u
    v = list(g)
    for _ in range(40):
        f = res(v)[0]; J = []
        for j in range(3):
            w = v[:]; w[j] += 1e-7; h = res(w)[0]; J.append([(h[k]-f[k])/1e-7 for k in range(3)])
        M = [[J[j][k] for j in range(3)] for k in range(3)]
        det = lambda m: m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
        D = det(M); s = []
        for j in range(3):
            B = [r[:] for r in M]
            for k in range(3): B[k][j] = f[k]
            s.append(det(B)/D)
        v = [v[j]-s[j] for j in range(3)]
        if max(map(abs, s)) < 1e-14: break
    f, z, u = res(v)
    return f[3], v, z, u

def squares(ns, n0, n1, step=0.04):
    g = [0, 0, 0]; prev = None; out = []; x = P*n0
    while x < P*n1:
        try: E, g, z, u = solve(x, ns, g)
        except (ZeroDivisionError, ValueError): return out
        if prev is not None and prev*E < 0:
            lo, hi, h = x-step, x, g
            for _ in range(55):
                mid = (lo+hi)/2; Em, h, z, u = solve(mid, ns, h)
                if Em*prev > 0: lo = mid
                else: hi = mid
            err = max(abs(z[k]-cmath.rect(R(u[k]), u[k])) for k in range(4))
            if err < 1e-12 and min(u) > P*2: out.append((z, u, err))
        prev = E; x += step
    return out

if __name__ == '__main__':
    fam = squares((0,2,5,2), 4, 12.5)
    pick = []
    for z, u, err in fam:                       # one square every 1.37 turns, so that they do not cover each other
        if not pick or u[0]-pick[-1][1][0] > 1.37*P: pick.append((z, u, err))
    print(len(fam), 'squares found,', len(pick), 'drawn, largest corner error %.0e' % max(q[2] for q in pick))
    W = 760; cx = cy = W/2; f = 0.48*W/R(P*3)
    xy = lambda z: '%.1f,%.1f' % (cx+f*z.real, cy-f*z.imag)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {W+44}" font-family="Helvetica,Arial,sans-serif">',
           f'<rect width="{W}" height="{W+44}" fill="#fff"/>']
    for a, b, w, col in ((3, 14, 1.1, '#34495e'), (14, 30, 0.7, '#5d6d7e'), (30, 60, 0.45, '#85929e')):
        n = int((b-a)*150)
        pts = ' '.join(xy(cmath.rect(R(P*(a+(b-a)*i/n)), P*(a+(b-a)*i/n))) for i in range(n+1))
        out.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="{w}"/>')
    cols = ('#c0392b', '#d35400', '#b7950b', '#1e8449', '#2471a3', '#7d3c98', '#c2185b')
    for m, (z, u, err) in enumerate(pick):
        c = cols[m % len(cols)]
        out.append(f'<polygon points="{" ".join(map(xy, z))}" fill="{c}" fill-opacity="0.28" stroke="{c}" stroke-width="1.8"/>')
        for q in z: out.append('<circle cx="%s" cy="%s" r="3" fill="%s"/>' % (*xy(q).split(','), c))
    out.append(f'<text x="{W/2}" y="{W+26}" font-size="15" fill="#222" text-anchor="middle">A coil whose turns have four petals, and some of the squares on it. All corners lie on the coil.</text>')
    out.append(f'<text x="{cx}" y="{cy-4}" font-size="12" fill="#555" text-anchor="middle">the coil goes on</text><text x="{cx}" y="{cy+11}" font-size="12" fill="#555" text-anchor="middle">into the centre</text>')
    out.append('</svg>')
    open(sys.argv[1], 'w').write('\n'.join(out))
