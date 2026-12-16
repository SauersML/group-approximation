// Exhaustive check on Q_4 and Q_5 (up to symmetry of one half).
// For each A: k, e, M_r = largest part of A in an r-dimensional subcube.
// T1: 2e/k <= log2 M_r for all r with 2^r >= k.
// T2: k = 2^r: k - (e(k)-e) <= M_r.
// T3: half-cube form: k <= 2^(n-1): 2e/k <= log2 M_{n-1}.
// Table: L5(k,m) = least boundary with max |d_l| = m.
#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#include <stdlib.h>
#define PC __builtin_popcount
static int ek[65];
static uint32_t sub[6][100]; static int ns[6];
static void subs(int n){
  int N=1<<n; for(int r=0;r<=n;r++) ns[r]=0;
  for(int f=0;f<N;f++){ // f = free directions
    int r=PC(f);
    for(int b=0;b<N;b++) if(!(b&f)){
      uint32_t s=0; for(int x=0;x<N;x++) if((x&~f)==b) s|=1u<<x;
      sub[r][ns[r]++]=s; } } }
static uint8_t e4[65536]; static uint8_t seen[65536];
static uint32_t M[4]={0xAAAA,0xCCCC,0xF0F0,0xFF00};
static int edges4(uint32_t a){int e=0;for(int i=0;i<4;i++) e+=PC((a>>(1<<i))&a&~M[i]&0xFFFF); return e;}
static int perm4[384][16]; static int np;
static void group(void){
  int p[4]; for(p[0]=0;p[0]<4;p[0]++)for(p[1]=0;p[1]<4;p[1]++)for(p[2]=0;p[2]<4;p[2]++)for(p[3]=0;p[3]<4;p[3]++){
    if((1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3])!=15) continue;
    for(int t=0;t<16;t++){ for(int x=0;x<16;x++){int y=0;for(int i=0;i<4;i++) if(x>>i&1) y|=1<<p[i]; perm4[np][x]=y^t;} np++; } } }
static double w1[33][6]; static int a2[33]; static int L5[33][33]; static uint32_t wit[33][33];
int main(void){
  ek[0]=0; for(int k=1;k<=64;k++) ek[k]=ek[k-1]+PC(k-1);
  for(int a=0;a<65536;a++) e4[a]=edges4(a);
  group(); subs(5);
  for(int k=0;k<33;k++){a2[k]=99;for(int r=0;r<6;r++) w1[k][r]=9; for(int m=0;m<33;m++) L5[k][m]=999;}
  double p2[33][81]; for(int k=1;k<33;k++) for(int e=0;e<81;e++) p2[k][e]=pow(2.0,2.0*e/k);
  uint32_t V[5]={0xAAAAAAAAu,0xCCCCCCCCu,0xF0F0F0F0u,0xFF00FF00u,0xFFFF0000u};
  int reps=0;
  for(uint32_t c=0;c<65536;c++){ if(seen[c]) continue; reps++;
    for(int g=0;g<np;g++){uint32_t y=0;for(int x=0;x<16;x++) if(c>>x&1) y|=1u<<perm4[g][x]; seen[y]=1;}
    int kc=PC(c);
    for(uint32_t d=0;d<65536;d++){ int k=kc+PC(d); if(k<1||PC(d)<kc) continue;
      int e=e4[c]+e4[d]+PC(c&d); uint32_t A=c|d<<16;
      int m=0; for(int l=0;l<5;l++){int q=abs(k-2*PC(A&V[l])); if(q>m) m=q;}
      int b=5*k-2*e; if(b<L5[k][m]){L5[k][m]=b;wit[k][m]=A;}
      if(k>16) continue;
      for(int r=0;r<5;r++) if((1<<r)>=k){
        int best=0; for(int s=0;s<ns[r];s++){int t=PC(A&sub[r][s]); if(t>best) best=t;}
        double z=best/p2[k][e]; if(z<w1[k][r]) w1[k][r]=z;
        if((1<<r)==k){int v=best-k+ek[k]-e; if(v<a2[k]) a2[k]=v;}
      } } }
  printf("classes of halves %d\n",reps);
  for(int k=1;k<=16;k++){printf("k=%d least M_r/2^(avg deg):",k);for(int r=0;r<5;r++) if((1<<r)>=k) printf(" r%d %.4f",r,w1[k][r]); if(a2[k]<99) printf("  power of two margin %d",a2[k]); puts("");}
  puts("L5 table: k; m:boundary, with b(k)+k-m in brackets");
  for(int k=1;k<=16;k++){printf("%d;",k);for(int m=0;m<=k;m++) if(L5[k][m]<999) printf(" %d:%d(%d)",m,L5[k][m],5*k-2*ek[k]+k-m); puts("");}
  return 0; }
