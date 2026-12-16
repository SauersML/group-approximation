/* Evidence only (floating point).  Random closings of the spiral germ of op-squarepeg-spiral-loses-odd-count, followed by a random
   descent on the number of cyclic squares without a corner on the small chord at the tip.  See notes/op-squarepeg/square-peg.md.
   cc -O2 -o closing_search closing_search.c -lm
   ./closing_search mu_re mu_im nu_re nu_im M seed cpu_seconds side      e.g.  1 0.4166666667 -0.8 0.6 45 1 5 1
   M = number of edges of each arm; side = 1 or 0: the closing polygon goes round 0 on one side or the other.
   Output: number of descents, histogram "squares at the end : how often", best closing polygon.  Odd numbers mean that a square has a
   corner on the chord at the tip (such squares are not counted). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <time.h>
typedef double complex C;
#define MX 200
static C P[MX],D[MX]; static int n,skip,nc0; // edges; skip=plug; closing edges index>=nc0
static double cr(C a,C b){return creal(a)*cimag(b)-cimag(a)*creal(b);}
static double U(double a,double b){return a+(b-a)*drand48();}
static int inter(C p,C d,C r,C s){double q=cr(d,s);if(fabs(q)<1e-15)return 0;double t=cr(r-p,s)/q,u=cr(r-p,d)/q;return t>=-1e-7&&t<=1+1e-7&&u>=-1e-7&&u<=1+1e-7;}
static int simple(void){for(int j=nc0;j<n;j++)for(int i=0;i<j;i++){int adj=(j==i+1)||(i==0&&j==n-1);
  if(adj){C a=(j==i+1)?D[i]:D[j],b=(j==i+1)?D[j]:D[i];C c=(-a)*conj(b);if(fabs(carg(c))<0.03)return 0;continue;}
  if(inter(P[i],D[i],P[j],D[j]))return 0;}return 1;}
static int out;static int list[400][4];static double lt[400][4];static int lo[400],sg[400];
static int count(int lim,int all){int res=0;
 for(int i0=0;i0<n;i0++){if(i0==skip)continue;for(int i2=i0;i2<n;i2++){if(i2==skip)continue;for(int s=1;s>=-1;s-=2){C o=s*I;
  C a=D[i0]*(1+o),b=D[i2]*(1-o),k=P[i0]*(1+o)+P[i2]*(1-o),a_=D[i0]*(1-o),b_=D[i2]*(1+o),k_=P[i0]*(1-o)+P[i2]*(1+o);
  static double L[MX][3];static int Lx[MX];int nl=0;
  for(int i1=i0;i1<=i2;i1++){if(i1==skip)continue;C c=D[i1];L[nl][0]=cr(c,a);L[nl][1]=cr(c,b);L[nl][2]=-cr(c,k-2*P[i1]);
    // cheap range test over t0,t2 in [0,1]
    double lo_=fmin(0,L[nl][0])+fmin(0,L[nl][1]),hi=fmax(0,L[nl][0])+fmax(0,L[nl][1]);if(L[nl][2]<lo_||L[nl][2]>hi)continue;Lx[nl++]=i1;}
  if(!nl)continue;
  for(int i3=i2;i3<n;i3++){if(i3==skip||(!all&&i3<nc0))continue;C c=D[i3];double m21=cr(c,a_),m22=cr(c,b_),r2=-cr(c,k_-2*P[i3]);
   if(r2<fmin(0,m21)+fmin(0,m22)||r2>fmax(0,m21)+fmax(0,m22))continue;
   for(int l=0;l<nl;l++){int i1=Lx[l];if((i0==i1&&i1==i2)||(i1==i2&&i2==i3))continue;double det=L[l][0]*m22-L[l][1]*m21;if(fabs(det)<1e-15)continue;
    double t0=(L[l][2]*m22-L[l][1]*r2)/det;if(t0<0||t0>1)continue;double t2=(L[l][0]*r2-L[l][2]*m21)/det;if(t2<0||t2>1)continue;
    C z1=(k+a*t0+b*t2)/2-P[i1],z3=(k_+a_*t0+b_*t2)/2-P[i3];double t1=creal(z1*conj(D[i1]))/creal(D[i1]*conj(D[i1])),t3=creal(z3*conj(D[i3]))/creal(D[i3]*conj(D[i3]));
    if(t1<0||t1>1||t3<0||t3>1)continue;if((i0==i1&&t0>=t1)||(i1==i2&&t1>=t2)||(i2==i3&&t2>=t3))continue;
    if(res<400){list[res][0]=i0;list[res][1]=i1;list[res][2]=i2;list[res][3]=i3;lt[res][0]=t0;lt[res][1]=t1;lt[res][2]=t2;lt[res][3]=t3;lo[res]=s;int kk=(i0<skip)+(i1<skip)+(i2<skip)+(i3<skip);sg[res]=(det>0?1:-1)*(kk&1?-1:1);}
    if(++res>=lim)return res;}}}}}
 return res;}
static C mu,nu;static int M;
static void build(C*c,int m){C v[MX];v[0]=1;for(int i=1;i<=M;i++)v[i]=v[i-1]/mu;n=0;
 for(int i=0;i<M;i++){P[n]=v[i];D[n++]=v[i+1]-v[i];}skip=n;P[n]=v[M];D[n++]=(nu-1)*v[M];
 for(int i=M-1;i>=0;i--){P[n]=nu*v[i+1];D[n++]=nu*(v[i]-v[i+1]);}nc0=n;C q=nu;for(int i=0;i<m;i++){P[n]=q;D[n++]=c[i]-q;q=c[i];}P[n]=q;D[n++]=1-q;}


int main(int ac,char**av){mu=atof(av[1])+I*atof(av[2]);nu=atof(av[3])+I*atof(av[4]);M=atoi(av[5]);srand48(atoi(av[6]));double T=atof(av[7]);clock_t t0=clock();
 long runs=0;int hist[60]={0},best=99,bm=0;C bc[8];int side=ac>8?atoi(av[8]):1;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){int m=2+(int)U(0,4.99);C c[8];int w=side;double a0=carg(nu);double an[8];
  for(int i=0;i<m;i++)an[i]=w?U(0,a0):U(a0,2*M_PI);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if((an[i]>an[j])!=w){double x=an[i];an[i]=an[j];an[j]=x;}
  double R=exp(U(0,.8));for(int i=0;i<m;i++)c[i]=R*exp(U(-.3,.3))*cexp(I*an[i]);
  build(c,m);if(!simple())continue;int cur=count(50,0);if(cur&1)continue;
  double st=.3;for(int it=0;it<1500&&cur>0;it++){C d[8];for(int i=0;i<m;i++)d[i]=c[i];int i=(int)U(0,m-1e-9);double e=st*exp(-U(0,3));d[i]+=e*cabs(c[i])*(U(-1,1)+I*U(-1,1));build(d,m);if(!simple())continue;int q=count(cur+1,0);if(q<=cur&&!(q&1)){cur=q;c[i]=d[i];}}
  runs++;hist[cur<59?cur:59]++;if(cur<best){best=cur;bm=m;for(int i=0;i<m;i++)bc[i]=c[i];}if(cur==0)break;}
 printf("om=%.3f runs %ld hist",carg(nu),runs);for(int i=0;i<60;i++)if(hist[i])printf(" %d:%d",i,hist[i]);
 printf("  best %d:",best);for(int i=0;i<bm;i++)printf(" %.3f%+.3fi",creal(bc[i]),cimag(bc[i]));printf("\n");}
