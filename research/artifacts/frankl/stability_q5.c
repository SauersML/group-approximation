// Exhaustive on Q_5: for |A| = 2^r, the least loss e(k)-e(A) for each value of x = min_S |A \ S| (S of dimension r),
// and for each value of the distance min over ALL subcubes C of |A sym-diff C|.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#define PC __builtin_popcount
static int ek[65]; static uint32_t sub[6][100]; static int ns[6];
static void subs(int n){ int N=1<<n; for(int f=0;f<N;f++){ int r=PC(f); for(int b=0;b<N;b++) if(!(b&f)){ uint32_t s=0; for(int x=0;x<N;x++) if((x&~f)==b) s|=1u<<x; sub[r][ns[r]++]=s; } } }
static uint8_t e4[65536],seen[65536]; static uint32_t M[4]={0xAAAA,0xCCCC,0xF0F0,0xFF00};
static int edges4(uint32_t a){int e=0;for(int i=0;i<4;i++) e+=PC((a>>(1<<i))&a&~M[i]&0xFFFF); return e;}
static int perm4[384][16],np;
static void group(void){ int p[4]; for(p[0]=0;p[0]<4;p[0]++)for(p[1]=0;p[1]<4;p[1]++)for(p[2]=0;p[2]<4;p[2]++)for(p[3]=0;p[3]<4;p[3]++){ if((1<<p[0]|1<<p[1]|1<<p[2]|1<<p[3])!=15) continue; for(int t=0;t<16;t++){ for(int x=0;x<16;x++){int y=0;for(int i=0;i<4;i++) if(x>>i&1) y|=1<<p[i]; perm4[np][x]=y^t;} np++; } } }
static int lx[6][33],ld[6][33];
int main(void){ for(int k=1;k<=64;k++) ek[k]=ek[k-1]+PC(k-1); for(int a=0;a<65536;a++) e4[a]=edges4(a); group(); subs(5);
  for(int r=0;r<6;r++)for(int x=0;x<33;x++) lx[r][x]=ld[r][x]=999;
  for(uint32_t c=0;c<65536;c++){ if(seen[c]) continue; for(int g=0;g<np;g++){uint32_t y=0;for(int x=0;x<16;x++) if(c>>x&1) y|=1u<<perm4[g][x]; seen[y]=1;}
    int kc=PC(c); for(uint32_t d=0;d<65536;d++){ int k=kc+PC(d); if(PC(d)<kc||(k&(k-1))||k<4||k>16) continue; int r=__builtin_ctz(k); int e=e4[c]+e4[d]+PC(c&d),l=ek[k]-e; uint32_t A=c|d<<16;
      int best=0; for(int s=0;s<ns[r];s++){int z=PC(A&sub[r][s]); if(z>best)best=z;} if(l<lx[r][k-best]) lx[r][k-best]=l;
      if(l<=k/2){ int dm=99; for(int q=0;q<=5;q++) for(int s=0;s<ns[q];s++){int z=PC(A^sub[q][s]); if(z<dm)dm=z;} if(l<ld[r][dm]) ld[r][dm]=l; } } }
  for(int r=2;r<5;r++){ int k=1<<r; printf("k=%d  x: least loss |",k); for(int x=0;x<=k;x++) if(lx[r][x]<999) printf(" %d:%d",x,lx[r][x]); printf("\n   distance to all subcubes: least loss (only losses <= k/2) |"); for(int x=0;x<=k;x++) if(ld[r][x]<999) printf(" %d:%d",x,ld[r][x]); puts(""); }
  return 0; }
