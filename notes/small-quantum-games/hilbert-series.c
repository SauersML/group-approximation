/* Dimensions, degree by degree, of the algebra F_p<x_1..x_n>/(x_i^2, [x_i, sum_j c_ij x_j]) for a graph with random
   weights c_ij modulo p = 2147483629. See research/five-yes-no-questions-do-not-need-infinity.md, section Attempts.
   Build: cc -O3 -o hilb hilbert-series.c
   K_5:   ./hilb 5 5 1000 1 01 02 03 04 12 13 14 23 24 34
   gem:   ./hilb 5 5 1000 1 01 02 03 04 12 23 34 */
/* Hilbert series of B = F_p<x_1..x_n>/(x_i^2, [x_i, sum_j c_ij x_j]) for a graph with random edge weights c_ij mod p.
   Usage: hilb n maxdeg maxdim seed edges...   (edges as "01 02 12", weight random; "01=5" fixed weight) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint32_t u32; typedef uint64_t u64;
static const u64 P=2147483629ULL; /* prime below 2^31 */
static u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
static u64 st; static u64 rnd(void){st^=st<<13;st^=st>>7;st^=st<<17;return st%(P-1)+1;}
int main(int c,char**v){
  int n=atoi(v[1]),D=atoi(v[2]);long M=atol(v[3]);st=88172645463325252ULL+7919ULL*strtoull(v[4],0,10);for(int i=0;i<20;i++)rnd();
  static u64 C[12][12];for(int i=5;i<c;i++){int a=v[i][0]-'0',b=v[i][1]-'0';u64 w=v[i][2]=='='?strtoull(v[i]+3,0,10):rnd();C[a][b]=C[b][a]=w;}
  int nr=2*n;static u64 R[24][12][12];memset(R,0,sizeof R);
  for(int i=0;i<n;i++){R[i][i][i]=1;for(int j=0;j<n;j++)if(j!=i){R[n+i][i][j]=C[i][j];R[n+i][j][i]=(P-C[i][j])%P;}}
  /* m: table of a*x_i for a in basis of A_{k-1}: rows (a*n+i), cols dim A_k */
  long d0=1,d1=n;u32*m=calloc((size_t)n*n,4);for(int i=0;i<n;i++)m[i*n+i]=1;
  printf("1 %d",n);fflush(stdout);
  for(int k=2;k<=D;k++){
    long cols=d1*n,rows=d0*nr;u32**piv=calloc(cols,sizeof(u32*));u64*row=malloc(cols*8);long rk=0;
    for(long a=0;a<d0;a++)for(int r=0;r<nr;r++){
      memset(row,0,cols*8);
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(R[r][i][j]){u32*q=m+(a*n+i)*d1;u64 f=R[r][i][j];for(long b=0;b<d1;b++)if(q[b])row[b*n+j]=(row[b*n+j]+f*q[b])%P;}
      for(long s=0;s<cols;s++)if(row[s]){
        if(piv[s]){u64 f=P-row[s];u32*q=piv[s];for(long t=s;t<cols;t++)if(q[t])row[t]=(row[t]+f*q[t])%P;}
        else{u64 iv=pw(row[s],P-2);u32*q=malloc(cols*4);for(long t=0;t<cols;t++)q[t]=t<s?0:row[t]*iv%P;piv[s]=q;rk++;break;}
      }}
    long d2=cols-rk;printf(" %ld",d2);fflush(stdout);
    if(d2==0||d2>M){printf(d2?" (stopped)":" (zero)");break;}
    /* back substitution, from the last pivot upwards */
    for(long s=cols-1;s>=0;s--)if(piv[s])for(long t=s+1;t<cols;t++)if(piv[s][t]&&piv[t]){u64 f=P-piv[s][t];u32*q=piv[t],*o=piv[s];for(long z=t;z<cols;z++)if(q[z])o[z]=(o[z]+f*q[z])%P;}
    long*np=malloc(d2*sizeof(long));long e=0;for(long s=0;s<cols;s++)if(!piv[s])np[e++]=s;
    u32*m2=calloc((size_t)cols*d2,4);for(long s=0;s<cols;s++)for(long b=0;b<d2;b++){if(piv[s])m2[s*d2+b]=(P-piv[s][np[b]])%P;else m2[s*d2+b]=np[b]==s;}
    for(long s=0;s<cols;s++)free(piv[s]);free(piv);free(row);free(np);free(m);m=m2;d0=d1;d1=d2;
  }
  printf("\n");return 0;}
