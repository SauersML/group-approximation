"""Numerical sanity check: rectangles on tight coils with non-monotone radius.
arm z(t)=sqrt(g(t)) e^{it}; family (m,rho) of rectangles with diagonal angle psi and corners 0,1,2 on chosen sheets;
E = |z3|^2 - g(u3); look for a sign change in psi, refine, and print the four corners' distances to the arm."""
import cmath, math
def make(a,amp):
    # radius oscillates inside a turn; adjacent turns do not meet as long as g(t+2pi)<g(t)
    g=lambda t: t**(-a)*(1+amp*t**(-.8)*math.sin(3*t)+amp*t**(-.8)*math.cos(4*t+1))
    return g
def family(g,psi,o,w,rho=None):
    """o = offsets (o0,o1,o2,o3) including whole turns; corners m+c_k rho e^{i psi}, c=(1,w,-1,-w)"""
    c=(1,w,-1,-w); e=cmath.exp(1j*psi)
    r=[math.sqrt(g(psi+o[k])) for k in range(3)]; u=[psi+o[k] for k in range(3)]
    th=cmath.phase(w)
    for it in range(200):
        R=(r[0]+r[2])/2; p=(r[0]-r[2])/2; 
        # |rho + m conj(c_k e)| = r_k : solve exactly for m,rho by Newton on 3 eqs
        if it==0: m=p*e; rho=R
        for _ in range(8):
            z=[m+c[k]*rho*e for k in range(3)]
            f=[abs(z[k])-r[k] for k in range(3)]
            n=[z[k]/abs(z[k]) for k in range(3)]
            A=[[n[k].real,n[k].imag,(n[k].conjugate()*c[k]*e).real] for k in range(3)]
            d=det(A); s=[]
            for j in range(3):
                B=[row[:] for row in A]
                for k in range(3): B[k][j]=f[k]
                s.append(det(B)/d)
            m-=complex(s[0],s[1]); rho-=s[2]
            if max(map(abs,s))<1e-16: break
        z=[m+c[k]*rho*e for k in range(4)]
        nu=[psi+o[k]+cmath.phase(z[k]/(c[k]*e)) for k in range(4)]
        dr=max(abs(nu[k]-u[k]) for k in range(3)); u=nu[:3]; r=[math.sqrt(g(u[k])) for k in range(3)]
        if dr<1e-14: break
    return m,rho,z,nu
def det(A): return A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
def E(g,psi,o,w):
    m,rho,z,u=family(g,psi,o,w); return abs(z[3])**2-g(u[3]),m,rho,z,u

import sys,time
T0=time.time()
for a,amp,th,n in ((.5,0,math.pi/2,2),(.5,.3,math.pi/2,2),(.5,1.0,math.pi/2,2),(.5,1.0,1.0,2),(1.0,.3,math.pi/2,2)):
    g=make(a,amp); st=40.0
    simple=all(g(st+.05*i+2*math.pi)<g(st+.05*i) for i in range(4000)); mono=all(g(st+.05*i+.05)<g(st+.05*i) for i in range(4000))
    w=cmath.exp(1j*th); found=False
    for n in range(1,9):
        o=(0,th+2*math.pi*n,2*math.pi*(2*n+1)+math.pi,math.pi+th+2*math.pi*n)
        psi=st;prev=None;h=.5
        while psi<400 and not found:
            e=E(g,psi,o,w)[0]
            if prev is not None and prev*e<0:
                lo,hi,fl=psi-h,psi,prev
                for _ in range(50):
                    mid=(lo+hi)/2; fm=E(g,mid,o,w)[0]
                    if fm*fl>0: lo=mid
                    else: hi=mid
                ee,m,rho,z,u=E(g,lo,o,w)
                err=max(abs(z[k]-math.sqrt(g(u[k]))*cmath.exp(1j*u[k])) for k in range(4))
                print('g~t^-%.1f amp %.1f simple %s monotone %s tau %.3f n=%d: psi=%.3f |m|/rho=%.4f rho=%.4f corner error %.1e'%(a,amp,simple,mono,th,n,lo,abs(m)/rho,rho,err),flush=True); found=True
            prev=e; psi+=h
        if found: break
    if not found: print('none',a,amp,th,flush=True)
