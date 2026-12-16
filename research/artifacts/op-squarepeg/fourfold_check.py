"""Small rectangles that slide along four neighbouring strands of a coil r = t^(-a)(1+amp cos(q t)) (q = 4: fourfold turns).
Corners 0,1,2 on strands n0,n1,n2 (Newton), E = L_{n3}(arg z3) - log|z3|. A sign change of E gives an inscribed rectangle."""
import cmath, math, sys
def run(a,amp,q,tau,ns,x0,turns,step=0.05):
    L=lambda t: -a*math.log(t)+math.log(1+amp*math.cos(q*t))
    w=cmath.exp(1j*tau); c=(1,w,-1,-w)
    def solve(x,g):
        base=cmath.exp(L(x+2*math.pi*ns[0])+1j*x); mu,d1,d2=g
        def res(v):
            z=[base*(1+v[0]+c[k]*complex(v[1],v[2])) for k in range(4)]
            u=[x+cmath.phase(z[k]*cmath.exp(-1j*x)) for k in range(4)]
            return [math.log(abs(z[k]))-L(u[k]+2*math.pi*ns[k]) for k in range(4)],z,u
        v=[mu,d1,d2]
        for it in range(30):
            f,z,u=res(v); J=[]
            for j in range(3):
                vv=v[:]; vv[j]+=1e-7; ff=res(vv)[0]; J.append([(ff[k]-f[k])/1e-7 for k in range(3)])
            A=[[J[j][k] for j in range(3)] for k in range(3)]
            det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
            D=det(A); s=[]
            for j in range(3):
                B=[r[:] for r in A]
                for k in range(3): B[k][j]=f[k]
                s.append(det(B)/D)
            v=[v[j]-s[j] for j in range(3)]
            if max(map(abs,s))<1e-14: break
        f,z,u=res(v); return -f[3],v,z,u
    g=[0,0,0]; prev=None; x=x0; out=[]
    while x<x0+2*math.pi*turns:
        E,g,z,u=solve(x,g)
        if prev is not None and prev*E<0:
            lo,hi,fl,gg=x-step,x,prev,g
            for _ in range(60):
                mid=(lo+hi)/2; Em,gg,z,u=solve(mid,gg)
                if Em*fl>0: lo=mid
                else: hi=mid
            err=max(abs(z[k]-cmath.exp(L(u[k]+2*math.pi*ns[k])+1j*u[k])) for k in range(4))
            out.append((lo,abs(z[0]-z[1])/abs(z[0]),abs(z[1]-z[2])/abs(z[0]),err))
        prev=E; x+=step
    return out
for amp,q,tau in ((0,4,math.pi/2),(.05,4,math.pi/2),(.05,4,1.0)):
    for ns in ((0,4,9,4),(0,3,8,4)):
        r=run(.5,amp,q,tau,ns,2*math.pi*12,14,.2)
        print('amp',amp,'q',q,'tau %.3f'%tau,'strands',ns,'crossings:',len(r),['turn %.2f sides/r %.4f %.4f err %.0e'%(t[0]/2/math.pi,*t[1:]) for t in r[:3]],flush=True)
