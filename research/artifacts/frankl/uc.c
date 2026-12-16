// all union-closed families containing 0 on [n], n<=5 : by size k, min of I+sum|d_i| (normalised), and the max number T of outside sets covering a member
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u; static int n,N,ord[32],no; static u hi[5],full; static long cnt; static int mn[33],mxT[33]; static u ar[33];
#define P __builtin_popcount
static void leaf(u A){cnt++;int e=0,B=0,k=P(A);for(int i=0;i<n;i++){int sh=1<<i;u up=(A&hi[i])>>sh,lo=A&~hi[i];e+=P(up^lo);B+=abs(P(up)-P(lo));}
 if(e+B<mn[k]){mn[k]=e+B;ar[k]=A;}
 u T=0;for(int i=0;i<n;i++)T|=(A&~hi[i])<<(1<<i);int t=P(T&~A&full);if(t>mxT[k])mxT[k]=t;}
static int fam[32];
static void go(int i,u A,int m){if(i==no){leaf(A);return;}int s=ord[i];go(i+1,A,m);for(int j=0;j<m;j++)if(!(A>>(s|fam[j])&1)&&(s|fam[j])!=s)return;fam[m]=s;go(i+1,A|1u<<s,m+1);}
int main(){static const u H[5]={0xAAAAAAAAu,0xCCCCCCCCu,0xF0F0F0F0u,0xFF00FF00u,0xFFFF0000u};
 for(n=3;n<=5;n++){N=1<<n;full=N==32?~0u:(1u<<N)-1;for(int i=0;i<n;i++)hi[i]=H[i]&full;no=0;for(int c=n;c>=1;c--)for(int s=1;s<N;s++)if(P(s)==c)ord[no++]=s;
  for(int k=0;k<33;k++){mn[k]=1<<20;mxT[k]=-1;}cnt=0;go(0,1u,0);printf("n=%d families=%ld\n",n,cnt);
  for(int k=N/8;k<=N/2+1;k++)if(mn[k]<1<<20)printf("  k=%d beta=%.4f min(I+sum|d|)=%.4f  maxT/2^n=%.4f  arg=%08x\n",k,(double)k/N,mn[k]*2./N,(double)mxT[k]/N,ar[k]);fflush(stdout);}
}
