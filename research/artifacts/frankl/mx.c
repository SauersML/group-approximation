// slack(A) = e(k) - e(A) - min_i min(|A_i^+|,|A_i^-|)   (claimed >=0 for |A|<=2^(n-1))
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u; static int n,N; static u full,hi[6];
static u s=88172645463325252ULL; static inline u R(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
#define P __builtin_popcountll
static inline int val(u A,int k){int e=0,mu=1<<20;for(int i=0;i<n;i++){int sh=1<<i;u up=(A&hi[i])>>sh,lo=A&~hi[i];e+=P(up&lo);int a=P(up),b=P(lo);if(a<mu)mu=a;if(b<mu)mu=b;}return e+mu;}
int main(){static const u H[6]={0xAAAAAAAAAAAAAAAAULL,0xCCCCCCCCCCCCCCCCULL,0xF0F0F0F0F0F0F0F0ULL,0xFF00FF00FF00FF00ULL,0xFFFF0000FFFF0000ULL,0xFFFFFFFF00000000ULL};
 int ek[66];ek[0]=0;for(int j=0;j<65;j++)ek[j+1]=ek[j]+P((u)j);
 for(n=2;n<=6;n++){N=1<<n;full=N==64?~0ULL:(1ULL<<N)-1;for(int i=0;i<n;i++)hi[i]=H[i]&full;
  int worst=1<<20;long eq=0;printf("n=%d slack by k:",n);
  for(int k=1;k<=N/2;k++){int best=-1;
   if(n<=4){for(u A=0;A<=full;A++)if(P(A)==k){int v=val(A,k);if(v>best)best=v;}}
   else for(int r=0;r<(n==5?200:150);r++){u A=0;while(P(A)<k)A|=1ULL<<(R()%N);int v=val(A,k);double T=3;
     for(int it=0;it<(n==5?400:1500);it++,T*=(n==5?.988:.997)){int x,y;do x=R()%N;while(!(A>>x&1));do y=R()%N;while(A>>y&1);
      u C=(A^(1ULL<<x))|(1ULL<<y);int w=val(C,k);if(w>=v||(R()%1000000)/1e6<__builtin_exp((w-v)/T)){A=C;v=w;}if(v>best)best=v;}}
   int sl=ek[k]-best;printf(" %d",sl);if(sl<worst)worst=sl;}
  printf("  | min slack %d\n",worst);fflush(stdout);}
}
