// exact count of labelings with exactly the sources {x,y} (source = local minimum of the order)
// usage: peaks A B torus(0/1) ; A*B <= 25. memory 4*2^(A*B) bytes (float) if AB>22 else 8*2^(AB)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef double R;
static int A,B,T,N; static unsigned nb[25]; static double *g; static float *gf; static int useF;
static double val(unsigned s){return useF?gf[s]:g[s];}
// number of orders in which every vertex outside 'free' has an earlier neighbour, scaled by 1/N!
static double cnt(unsigned fr){
  unsigned full=(N==32)?~0u:((1u<<N)-1);
  for(unsigned s=full;;s--){
    double t;
    if(s==full)t=1; else{ t=0; int c=0; unsigned r=full&~s; while(r){int v=__builtin_ctz(r); r&=r-1; c++; if((fr>>v&1)||(nb[v]&s)) t+=val(s|1u<<v);} t/=c; }
    if(useF)gf[s]=(float)t; else g[s]=t;
    if(!s)break;
  }
  return val(0);
}
static int dist(int u,int v){int a=abs(u/B-v/B),b=abs(u%B-v%B); if(T){if(A-a<a)a=A-a; if(B-b<b)b=B-b;} return a+b;}
int main(int c,char**v){A=atoi(v[1]);B=atoi(v[2]);T=atoi(v[3]);N=A*B;useF=N>22;
  if(useF)gf=malloc(sizeof(float)<<N);else g=malloc(sizeof(double)<<N);
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(dist(i,j)==1)nb[i]|=1u<<j;
  double z1[25],Z1=0; double S[64]={0},M[64]={0}; int C[64]={0};
  if(T){ z1[0]=cnt(1); for(int i=1;i<N;i++)z1[i]=z1[0]; } else for(int i=0;i<N;i++)z1[i]=cnt(1u<<i);
  for(int i=0;i<N;i++)Z1+=z1[i];
  double Z2=0,best=0;int bx=0,by=0;
  if(T){ for(int j=1;j<N;j++){int a=j/B,b=j%B; if(a>A-a||b>B-b)continue; if(A==B&&a>b)continue; int d=dist(0,j); if(d<2)continue;
      double z=cnt(1u|1u<<j)-2*z1[0]; printf("w=(%d,%d) d=%d  Z(0,w)/Z(0)=%.4f\n",a,b,d,z/z1[0]);fflush(stdout);} return 0; }
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){int d=dist(i,j); if(d<2)continue; double z=cnt(1u<<i|1u<<j)-z1[i]-z1[j]; S[d]+=z;C[d]++; if(z>M[d])M[d]=z; Z2+=z; if(z>best){best=z;bx=i;by=j;}}
  double m1=0;int mx=0;for(int i=0;i<N;i++)if(z1[i]>m1){m1=z1[i];mx=i;}
  printf("%dx%d  Z2/Z1=%.3f  max Z(x)at(%d,%d)  max Z(x,y)/max Z(x)=%.3f at (%d,%d),(%d,%d)\n",A,B,Z2/Z1,mx/B,mx%B,best/m1,bx/B,bx%B,by/B,by%B);
  for(int d=2;d<64;d++)if(C[d])printf(" d=%2d pairs=%3d  P2(d)=%.4f  mean Z/maxZ1=%.3f  max=%.3f\n",d,C[d],S[d]/Z2,S[d]/C[d]/m1,M[d]/m1);
}
