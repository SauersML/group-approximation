// exhaustive n<=4: largest |F| with F closed under unions of pairs at distance <=R and every element in < half (or <= half) of the members
#include <stdio.h>
#include <stdlib.h>
#define P __builtin_popcount
int main(){for(int n=2;n<=4;n++){int N=1<<n;for(int R=1;R<=n;R++){int bs=0,be=0;unsigned as=0;int hist[17]={0};
 for(unsigned A=1;A<(1u<<N)&&A;A++){int k=P(A);int ok=1,mx=-99;for(int i=0;i<n;i++){int d=0;for(int x=0;x<N;x++)if(A>>x&1)d+=(x>>i&1)?1:-1;if(d>mx)mx=d;}
  if(mx>0)continue; for(int x=0;x<N&&ok;x++)if(A>>x&1)for(int y=x+1;y<N&&ok;y++)if((A>>y&1)&&P(x^y)<=R&&!(A>>(x|y)&1))ok=0;
  if(!ok)continue; if(mx<0){hist[k]++;if(k>bs){bs=k;as=A;}} else if(k>be)be=k;}
 printf("n=%d R=%d max strict %d (density %.4f) ex %x ; max with <= half %d ; strict counts by k:",n,R,bs,bs/(double)N,as,be);for(int k=1;k<=N;k++)printf(" %d",hist[k]);puts("");}}}
