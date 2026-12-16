#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u; static int n,N; static u full,hi[6];
static u s=88172645463325252ULL; static inline u R(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
#define P __builtin_popcountll
static inline int val(u A){int e=0;for(int i=0;i<n;i++){int sh=1<<i;u up=A&hi[i],lo=A&~hi[i]&full;e+=P((up>>sh)^lo)+abs(P(up)-P(lo));}return e;}
static int nuc(u A){int c=0;for(int x=0;x<N;x++)c+=(A>>x&1)&&!(A>>(N-1-x)&1);return c;}
static int bseg(int k){u A=k==64?~0ULL:((1ULL<<k)-1);int e=0;for(int i=0;i<n;i++)e+=P(((A&hi[i])>>(1<<i))^(A&~hi[i]));return e;}
int main(){static const u H[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL};
 for(n=3;n<=6;n++){N=1<<n;full=N==64?~0ULL:(1ULL<<N)-1;for(int i=0;i<n;i++)hi[i]=H[i]&full;
  for(int k=1;k<=N/2;k++){int bst=1<<20;u ba=0;
   if(n<=4){for(u A=0;A<=full;A++)if(P(A)==k){int v=val(A);if(v<bst){bst=v;ba=A;}}}
   else for(int r=0;r<(n==5?200:120);r++){u A=0;while(P(A)<k)A|=1ULL<<(R()%N);int v=val(A);double T=4;
     for(int it=0;it<(n==5?400:1200);it++,T*=(n==5?.988:.996)){int x,y;do x=R()%N;while(!(A>>x&1));do y=R()%N;while(A>>y&1);
      u C=(A^(1ULL<<x))|(1ULL<<y);int w=val(C);if(w<=v||(R()%1000000)/1e6<__builtin_exp((v-w)/T)){A=C;v=w;}if(v<bst){bst=v;ba=A;}}}
   int g=k+bseg(k);printf("n%d k=%d b=%.4f I+B=%.4f g=%.4f nu=%.4f%s\n",n,k,(double)k/N,bst*2./N,g*2./N,(double)nuc(ba)*2/N,bst<g?" <<BELOW g":bst>g?" (above)":"");fflush(stdout);}
 }}
