# exact check of all constants of the proof
from fractions import Fraction as F
from math import isqrt,log10,comb
def lg(x):
    x=F(x); f=lambda k: len(str(k))-1+log10(int(str(k)[:15].ljust(15,'0'))/1e14)
    return f(x.numerator)-f(x.denominator)
def up(x):  # rational upper bound for a square root
    x=F(x); s=10**60; return F(isqrt(x.numerator*s*s//x.denominator)+1,s)
eps=F(1,10**440); U=1100*eps; A1=2000*U; D=125; AD=89**(D-1)*A1; dl=700*AD
print('delta = 10^%.2f'%lg(dl))
m=120;N=2**m;q=10**34;S=comb(42,2);n=2**27-1;eta=F(1,8*n*n);al=F(1,10**91)
k0=5*m*dl; eB=10*m*N*dl
E1=2*eB+4*N*N*k0+2*N*k0; om=E1+6*m*dl+2*q*N*k0
rho=F(64*m+5,2**60)+2*up(F(S,q))*(2*m+5); KL=(2*m-3)+(q-1)*(N-1)*(2*m+5)
print('rho %.4g  omega 10^%.2f  K 10^%.3f'%(float(rho),lg(om),lg(KL)))
dist=3*KL*al; print('dist/eta',float(dist/eta)); assert dist<=eta/2
fac=57*(rho*al+om)+62*dl
En=3*up(S)*fac*(1+up(1/eta)); print('energy/alpha',float(En/al)); assert En<=al
assert dist+eta+up(eta+2*dist)<F(1,n)
upper=F(2,n)+6*up(F(2,n)); print('upper excess',float(upper))
e1=F(1,10**6); assert 59*al+60*dl<e1 and 5*dl<e1 and 3*dl+30*eps<e1
low=(F(17677,100000)-7*e1)**2/27; print('lower excess',float(low)); assert low>F(1,1000)>upper
eta2=F(1,10**900); assert 4*90*eta2<=eps**2
print('all constants fit')
