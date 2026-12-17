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
 for(int t=0;t<tests;t++){V x0(K+1,0);D tot=t==0?1:(t<4?1:U(rng));if(c>4){int d=atoi(v[4]);D y=c>5?atof(v[5]):1;x0[d]=y/d;}else if(t==0)x0[1]=1;else{int r=1+rng()%4;V w(r);D s=0;for(auto&a:w){a=-log(U(rng));s+=a;}for(auto&a:w){int l=1+int((K/2)*pow(U(rng),2));x0[l]+=a/s*tot/l;}}
  vector<V> X(N+1,x0),B(N+1,V(2*K+1,0));for(auto&b:B)for(int k=1;k<=2*K;k++)b[k]=2.0/k;
  D err=1;int it=0;for(;it<200&&err>1e-12;it++){for(int n=0;n<N;n++){V k1=Lx(X[n],B[n]),y=X[n];for(int l=1;l<=K;l++)y[l]-=dt*k1[l];V k2=Lx(y,B[n+1]);V z=X[n];for(int l=1;l<=K;l++)z[l]=max(0.0,z[l]-dt/2*(k1[l]+k2[l]));X[n+1]=z;}
   err=0;V b(2*K+1,0);for(int k=1;k<=2*K;k++)b[k]=2.0/k;for(int n=N;n>=0;n--){if(n<N){V k1=Lb(X[n+1],b),y=b;for(int k=1;k<=K;k++)y[k]+=dt*k1[k];ext(y);V k2=Lb(X[n],y);for(int k=1;k<=K;k++)b[k]+=dt/2*(k1[k]+k2[k]);ext(b);}
    for(int k=1;k<=K;k++)err=max(err,fabs(b[k]-B[n][k])*k);B[n]=b;}}

  {D G=0;const V&b=B[0];for(int i=1;i<=K;i++){G+=0.5*i*x0[i]*b[i]*b[i];for(int j=1;j<=K;j++)G+=0.25*i*j*x0[i]*x0[j]*Q(b,i,j);}printf("G %.5f",G);for(int l=1;l<=K;l++)if(x0[l]>0)printf(" y%d=%.2f",l,l*x0[l]);puts("");}
  D lams[]={0.7,0.8,0.9,1.0,1.2,1.5,2,3,4};
  for(D lam:lams){D worst=1e9;int wn=0;
   for(int n=0;n<=N;n+=max(1,N/40)){const V&x=X[n];const V&b=B[n];D g=1;for(int i=1;i<=K;i++)g-=i*x[i];
    auto P=[&](int i,int j){return lam*i*j/D((i+j)*(i+j));};
    Mx A(K+1,V(K+1,0));
    // q_a = sum_l P(a,l) z_l ; bilinear pieces, symmetrised later
    for(int i=1;i<=K;i++)for(int l=1;l<=K;l++){D v=2*i*b[i]*P(i,l);for(int j=1;j<=K;j++){D y=j*x[j];if(y<1e-14)continue;int k=i+j;v+=2*i*y*((b[i]-b[k])*P(j,l)+(b[j]-b[k])*P(i,l)-th(b,i,j)*P(k,l));}
      A[i][l]+=v/2;A[l][i]+=v/2;A[i][l]-=P(i,l)+0.5*i*l*Q(b,i,l);}
    for(int i=1;i<=K;i++){D y=i*x[i];if(y<1e-14)continue;for(int l=1;l<=K;l++)for(int m=1;m<=K;m++)A[l][m]-=g*y*P(i,l)*P(i,m);
      for(int j=1;j<=K;j++){D w=0.5*y*j*x[j];if(w<1e-14)continue;for(int l=1;l<=K;l++){D d=P(i,l)+P(j,l)-P(i+j,l);for(int m=1;m<=K;m++)A[l][m]-=w*d*(P(i,m)+P(j,m)-P(i+j,m));}}}
    // smallest eigenvalue by Jacobi on K x K
    int k=K;vector<V> S(k,V(k));for(int i=0;i<k;i++)for(int j=0;j<k;j++)S[i][j]=(A[i+1][j+1]+A[j+1][i+1])/2;
    for(int sw=0;sw<12;sw++)for(int p=0;p<k;p++)for(int q=p+1;q<k;q++){D a=S[p][q];if(fabs(a)<1e-16)continue;D t=(S[q][q]-S[p][p])/(2*a);t=(t>=0?1:-1)/(fabs(t)+sqrt(t*t+1));D c=1/sqrt(t*t+1),s=t*c;
      for(int r=0;r<k;r++){D u=S[r][p],v=S[r][q];S[r][p]=c*u-s*v;S[r][q]=s*u+c*v;}for(int r=0;r<k;r++){D u=S[p][r],v=S[q][r];S[p][r]=c*u-s*v;S[q][r]=s*u+c*v;}}
    D mn=1e9;for(int i=0;i<k;i++)mn=min(mn,S[i][i]);if(mn<worst){worst=mn;wn=n;}}
   printf("  lam %.1f min eig %.3e at step %d |",lam,worst,wn);}
  puts("");fflush(stdout);}
}
