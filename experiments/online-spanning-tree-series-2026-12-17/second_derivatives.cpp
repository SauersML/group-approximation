// optimal path from x0 by forward-backward iteration, then Riccati for h = -Hess G along it.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef double D; typedef vector<D> V;
int K,M; // sizes 1..K carry mass; b,h defined up to 2K by extrapolation
D th(const V&b,int i,int j){return b[i]+b[j]-b[i+j];}
void ext(V&b){for(int m=K+1;m<=2*K;m++)b[m]=b[K]*K/m;}
V Lx(const V&x,const V&b){V r(K+1,0);for(int l=1;l<=K;l++){D s=0;for(int j=1;j<=K;j++)s+=j*x[j]*(b[j]-b[l+j]);r[l]=l*x[l]*(b[l]+s);
  for(int i=1;i<l;i++)r[l]-=0.5*i*(l-i)*x[i]*x[l-i]*th(b,i,l-i);}return r;}
D Q(const V&b,int k,int j){D t=th(b,k,j);return t*t-b[k]*b[k]-b[j]*b[j];}
V Lb(const V&x,const V&b){V r(2*K+1,0);for(int k=1;k<=K;k++){D s=0;for(int j=1;j<=K;j++)s+=j*x[j]*Q(b,k,j);r[k]=b[k]-0.5*k*b[k]*b[k]-0.5*k*s;}return r;}
typedef vector<V> Mx;
void exh(Mx&h){for(int l=1;l<=K;l++)for(int m=K+1;m<=2*K;m++)h[m][l]=h[l][m]=h[K][l]*(D(m)*(K+l)*(K+l))/(D(K)*(m+l)*(m+l));}
Mx Lh(const V&x,const V&b,const Mx&h){Mx C(K+1,V(K+1,0)),r(2*K+1,V(2*K+1,0));D g=1;for(int i=1;i<=K;i++)g-=i*x[i];
 for(int k=1;k<=K;k++)for(int l=1;l<=K;l++){D s=k*b[k]*h[k][l];for(int j=1;j<=K;j++)s+=k*j*x[j]*(h[k][l]*(b[j]-b[k+j])+h[j][l]*(b[k]-b[k+j])-h[k+j][l]*th(b,k,j));C[k][l]=s;}
 Mx q(K+1,V(K+1,0));for(int k=1;k<=K;k++)for(int i=1;i<=K;i++){D a=g*i*x[i]*h[i][k];for(int l=1;l<=k;l++)q[k][l]+=a*h[i][l];}
 for(int i=1;i<=K;i++)for(int j=i;j<=K;j++){D w=(i==j?0.5:1.0)*i*j*x[i]*x[j];if(w<1e-15)continue;V d(K+1);for(int k=1;k<=K;k++)d[k]=h[i][k]+h[j][k]-h[i+j][k];
  for(int k=1;k<=K;k++)for(int l=1;l<=k;l++)q[k][l]+=w*d[k]*d[l];}
 for(int k=1;k<=K;k++)for(int l=1;l<=k;l++)r[k][l]=r[l][k]=h[k][l]+0.5*k*l*Q(b,k,l)-C[k][l]-C[l][k]+q[k][l];return r;}
int main(int c,char**v){K=atoi(v[1]);int N=atoi(v[2]);int tests=atoi(v[3]);mt19937_64 rng(5);uniform_real_distribution<D>U(0,1);D T=7,dt=T/N;
 for(int t=0;t<tests;t++){V x0(K+1,0);D tot=t==0?1:(t<4?1:U(rng));if(t==0)x0[1]=1;else{int r=1+rng()%4;V w(r);D s=0;for(auto&a:w){a=-log(U(rng));s+=a;}for(auto&a:w){int l=1+int((K/2)*pow(U(rng),2));x0[l]+=a/s*tot/l;}}
  vector<V> X(N+1,x0),B(N+1,V(2*K+1,0));for(auto&b:B)for(int k=1;k<=2*K;k++)b[k]=2.0/k;
  D err=1;int it=0;for(;it<200&&err>1e-12;it++){for(int n=0;n<N;n++){V k1=Lx(X[n],B[n]),y=X[n];for(int l=1;l<=K;l++)y[l]-=dt*k1[l];V k2=Lx(y,B[n+1]);V z=X[n];for(int l=1;l<=K;l++)z[l]=max(0.0,z[l]-dt/2*(k1[l]+k2[l]));X[n+1]=z;}
   err=0;V b(2*K+1,0);for(int k=1;k<=2*K;k++)b[k]=2.0/k;for(int n=N;n>=0;n--){if(n<N){V k1=Lb(X[n+1],b),y=b;for(int k=1;k<=K;k++)y[k]+=dt*k1[k];ext(y);V k2=Lb(X[n],y);for(int k=1;k<=K;k++)b[k]+=dt/2*(k1[k]+k2[k]);ext(b);}
    for(int k=1;k<=K;k++)err=max(err,fabs(b[k]-B[n][k])*k);B[n]=b;}}
  Mx h(2*K+1,V(2*K+1,0));for(int k=1;k<=K;k++)for(int l=1;l<=K;l++)h[k][l]=2.0/3*k*l/D((k+l)*(k+l));exh(h);
  D gmin=1,hmax=0,m0=1e9,mup=1e9,mdn=1e9,msub=1e9,msub1=1e9;int si=0,sj=0,sk=0;int R=K/2;
  for(int n=N;n>=0;n--){if(n<N){Mx k1=Lh(X[n+1],B[n+1],h),y=h;for(int k=1;k<=K;k++)for(int l=1;l<=K;l++)y[k][l]+=dt*k1[k][l];exh(y);Mx k2=Lh(X[n],B[n],y);for(int k=1;k<=K;k++)for(int l=1;l<=K;l++)h[k][l]+=dt/2*(k1[k][l]+k2[k][l]);exh(h);}
   for(int k=1;k<=R;k++)for(int l=1;l<=R;l++){hmax=max(hmax,h[k][l]);m0=min(m0,h[k][l]);if(k<R){mup=min(mup,((k+1)*h[k+1][l]-k*h[k][l])/h[k][l]);mdn=min(mdn,(h[k][l]/k-h[k+1][l]/(k+1))/h[k][l]*k);}
     for(int i=1;i<=k&&i+k<=R;i++){D d=(h[i][l]+h[k][l]-h[i+k][l])/h[i+k][l];if(d<msub){msub=d;si=i;sj=k;sk=l;}if(l==1)msub1=min(msub1,d);}}}
  D G=0;/*G=H(x,b)*/{const V&b=B[0];for(int i=1;i<=K;i++){G+=0.5*i*x0[i]*b[i]*b[i];for(int j=1;j<=K;j++)G+=0.25*i*j*x0[i]*x0[j]*Q(b,i,j);}}
  printf("test %d it %d err %.1e G %.6f B1 %.4f B2 %.4f hmax %.3f hmin %.4f up %.4f down %.4f sub %.4f (%d,%d;%d) sub1 %.4f h11 %.4f |",t,it,err,G,B[0][1],2*B[0][2],hmax,m0,mup,mdn,msub,si,sj,sk,msub1,h[1][1]);for(int l=1;l<=K;l++)if(x0[l]>0)printf(" y%d=%.2f",l,l*x0[l]);puts("");fflush(stdout);}
}
