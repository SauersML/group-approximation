// Annealing for the subcube form: is 2^(avg inner degree) <= M_r(A), 2^r >= |A| ?
// and for |A| = 2^r: |A| - (e(k)-e(A)) <= M_r(A).
// args: n k r seed seconds mode (mode 0: ratio, 1: power-of-two margin)
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#define PC __builtin_popcountll
static int n,k,r,N; static int in[1024]; static int pos[1024], lst[1024];
static int *cnt; static int nsub; static int fr[512], nf; static int *idx; // idx[f*N+x]
static uint64_t s; static uint64_t rnd(void){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static int hist[2048]; static int mx;
static void add(int x,int v){ for(int f=0;f<nf;f++){int c=idx[f*N+x]; hist[cnt[c]]--; cnt[c]+=v; hist[cnt[c]]++; if(cnt[c]>mx) mx=cnt[c];} while(hist[mx]==0) mx--; }
static int deg(int x){int d=0;for(int i=0;i<n;i++) d+=in[x^(1<<i)]; return d;}
int main(int c,char**v){
  n=atoi(v[1]);k=atoi(v[2]);r=atoi(v[3]);s=88172645463325252ULL*(2*atoi(v[4])+1);double T=atof(v[5]);int mode=atoi(v[6]);N=1<<n;
  for(int f=0;f<N;f++) if(PC(f)==r) fr[nf++]=f;
  idx=malloc(sizeof(int)*nf*N); cnt=calloc((size_t)nf*N,sizeof(int));
  for(int f=0;f<nf;f++) for(int x=0;x<N;x++) idx[f*N+x]=f*N+(x&~fr[f]);
  nsub=nf*N; hist[0]=nsub;
  long ek=0; for(int i=0;i<k;i++) ek+=PC(i);
  double best=1e9; clock_t t0=clock(); int runs=0; long bad=0; int beste=0,bestm=0; int bl[1024];
  while((clock()-t0)<T*CLOCKS_PER_SEC){ runs++;
    for(int x=0;x<N;x++) if(in[x]){add(x,-1);in[x]=0;}
    int e=0; int m=0;
    int start=rnd()%3;
    while(m<k){int x; if(start==0||m==0) x=rnd()%N; else {x=lst[rnd()%m]^(1<<(rnd()%n)); if(start==2&&rnd()%4==0) x^=1<<(rnd()%n);} if(!in[x]){e+=deg(x);in[x]=1;lst[m++]=x;add(x,1);} }
    double cur= mode? mx-k+ek-e : mx/pow(2.0,2.0*e/k); double sc=mode?1.0:0.15;
    long L=20000+rnd()%60000;
    for(long it=0;it<L;it++){ double tt=sc*(0.02+1.2*(1-(double)it/L));
      int j=rnd()%k,x=lst[j],y=(rnd()%3)?lst[rnd()%k]^(1<<(rnd()%n)):(int)(rnd()%N); if(in[y]) continue;
      int e2=e-deg(x); in[x]=0; e2+=deg(y); in[y]=1; add(x,-1); add(y,1);
      double nw= mode? mx-k+ek-e2 : mx/pow(2.0,2.0*e2/k);
      if(nw<=cur||exp((cur-nw)/tt)*18446744073709551615.0>rnd()){cur=nw;e=e2;lst[j]=y; if(cur<best-1e-9){best=cur;beste=e;bestm=mx;for(int i=0;i<k;i++)bl[i]=lst[i];}}
      else {in[y]=0;in[x]=1;add(y,-1);add(x,1);}
    } }
  printf("n=%d k=%d r=%d mode=%d runs=%d best=%.4f e=%d (max %ld) M=%d set",n,k,r,mode,runs,best,beste,ek,bestm);
  if(best<(mode?0:0.99999)) for(int i=0;i<k;i++) printf(" %d",bl[i]); puts(""); return 0; }
