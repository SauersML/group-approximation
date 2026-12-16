#include <stdio.h>
#include <stdlib.h>
#include <math.h>
/* inviscid KP: u_n' = N_{n-1}u_{n-1}^2 - N_n u_n u_{n+1}; N_n=L^n. data u_0=1. */
#define M 1000
static double N[M],u[M],k1[M],k2[M],k3[M],k4[M],w[M],mx[M];
int S;
static int n_front_done(void){/* front has passed shell S+margin */ int m=S+40; return m<M-3 && N[m]*u[m]>N[S]*u[S]*0.5;}
static void rhs(double*x,double*d,int hi){for(int n=0;n<=hi;n++){d[n]=(n?N[n-1]*x[n-1]*x[n-1]:0)-N[n]*x[n]*x[n+1];}}
int main(int c,char**v){double L=atof(v[1]);S=atoi(v[2]);double cfl=atof(v[3]);
 for(int n=0;n<M;n++)N[n]=pow(L,n),u[n]=0,mx[n]=0;u[0]=1;
 int hi=3;long st=0;double t=0;int stop=0;
 while(!stop&&st<3000000){double m=0;for(int n=0;n<=hi;n++){double q=N[n]*u[n];if(q>m)m=q;}
  double h=cfl/m;
  rhs(u,k1,hi);for(int n=0;n<=hi;n++)w[n]=u[n]+h/2*k1[n];w[hi+1]=0;
  rhs(w,k2,hi);for(int n=0;n<=hi;n++)w[n]=u[n]+h/2*k2[n];
  rhs(w,k3,hi);for(int n=0;n<=hi;n++)w[n]=u[n]+h*k3[n];
  rhs(w,k4,hi);for(int n=0;n<=hi;n++){u[n]+=h/6*(k1[n]+2*k2[n]+2*k3[n]+k4[n]);if(u[n]>mx[n])mx[n]=u[n];}
  t+=h;st++;
  while(u[hi]>1e-40&&hi<M-3)hi++;
  if(n_front_done())stop=1; if(hi>=M-3)stop=2;}
 printf("L=%g steps=%ld t=%g stop=%d hi=%d\n",L,st,t,stop,hi);
 double lL=log(L);
 for(int n=S/4;n<S;n+=(S/8>0?S/8:1)){int d=S/16>0?S/16:1;double g=-log(mx[n]/mx[n-d])/(d*lL);printf(" n=%d mx=%.5g gam_loc=%.5f u=%.5g ratio=%.4f\n",n,mx[n],g,u[n],mx[n]/u[n]);}
 double E=0,F=0;for(int n=0;n<=S;n++){E+=u[n]*u[n];if(n>S-10/lL*0.1-3)F+=u[n]*u[n];}printf(" E=%g\n",E);
}
