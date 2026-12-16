/* Best capture of a group table by one neuron = by a network of any width (averaging over translations).
   Maximise (1/n^2) sum_{x,y} S(x,y,z) a(x) b(y) c(z) / (1-1/n), mean |a|^3 = mean |b|^3 = mean |c|^3 = 1, real or complex a,b,c.
   Alternating maximisation from random starts: gives lower bounds for the maximum. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <complex.h>
typedef double complex cd;
#define P 60
typedef unsigned char u8;
static u8 g[1200][P]; static int n,deg; static int *mi; /* mi[x*n+y]=index of (xy)^-1 */
static int find(u8*p){for(int i=0;i<n;i++)if(!memcmp(g[i],p,deg))return i;return -1;}
static void gen(int d,int k,int gs[][P]){deg=d;n=1;for(int i=0;i<d;i++)g[0][i]=i;
 for(int i=0;i<n;i++)for(int j=0;j<k;j++){u8 p[P];for(int t=0;t<d;t++)p[t]=gs[j][g[i][t]];if(find(p)<0){memcpy(g[n],p,d);n++;}}
 mi=realloc(mi,sizeof(int)*n*n);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){u8 p[P],q[P];for(int t=0;t<d;t++)p[t]=g[x][g[y][t]];for(int t=0;t<d;t++)q[p[t]]=t;mi[x*n+y]=find(q);}}
static void psl(int p){static int G[2][P];for(int i=0;i<p;i++){G[0][i]=(i+1)%p;int v=p;for(int j=1;j<p;j++)if(i*j%p==p-1)v=j;G[1][i]=i?v:p;}G[0][p]=p;G[1][p]=0;gen(p+1,2,G);}
static int order(int i){u8 p[P];int o=1;memcpy(p,g[i],deg);for(;;){int id=1;for(int t=0;t<deg;t++)id&=p[t]==t;if(id)return o;for(int t=0;t<deg;t++)p[t]=g[i][p[t]];o++;}}
static double share(cd*a,int D,double*chi){double s=0,e=0;static int ord[1200],inv[1200];for(int i=0;i<n;i++)ord[i]=order(i),inv[i]=mi[i*n];
 for(int x=0;x<n;x++){e+=creal(a[x]*conj(a[x]));int*m=mi+x*n;for(int y=0;y<n;y++)s+=creal(a[x]*conj(a[inv[y]]))*chi[ord[m[y]]];}return s*D/n/e;}
static double rnd(){return sqrt(-2*log((rand()+1.)/(RAND_MAX+2.)))*cos(6.283185307*rand()/RAND_MAX);}

static double norm(cd*h,cd*a){double s=0;for(int i=0;i<n;i++)s+=pow(cabs(h[i]),1.5);double N=pow(s/n,2./3),u=pow(s/n,-1./3);
 for(int i=0;i<n;i++){double r=cabs(h[i]);a[i]=r>0?conj(h[i])/sqrt(r)*u:0;}return N*n;}
static cd r0(int cx){return rnd()+(cx?I*rnd():0);}
typedef struct{const char*nm;int d;double x[16];}Chi; /* real-valued (sums of) irreducible characters by element order; d = dimension of one irrep */
static void run(const char*nm,int D,int starts,int it,int nc,Chi*ch){for(int cx=0;cx<2;cx++){cd a[1200],b[1200],c[1200],h[1200],A0[1200];double best=0;srand(7);int hit=0;double vals[1000];
 for(int s=0;s<starts;s++){for(int i=0;i<n;i++)h[i]=r0(cx);norm(h,b);for(int i=0;i<n;i++)h[i]=r0(cx);norm(h,c);double v=0,o=-1;
  for(int t=0;t<it&&v-o>1e-10;t++){o=v;cd sb=0,sc=0,sa=0;for(int i=0;i<n;i++)sb+=b[i],sc+=c[i];
   for(int x=0;x<n;x++){cd q=0;int*m=mi+x*n;for(int y=0;y<n;y++)q+=b[y]*c[m[y]];h[x]=q-sb*sc/n;}norm(h,a);
   for(int i=0;i<n;i++)sa+=a[i],h[i]=0;
   for(int x=0;x<n;x++){int*m=mi+x*n;for(int y=0;y<n;y++)h[y]+=a[x]*c[m[y]];}for(int y=0;y<n;y++)h[y]-=sa*sc/n;norm(h,b);
   sb=0;for(int i=0;i<n;i++)sb+=b[i],h[i]=0;
   for(int x=0;x<n;x++){int*m=mi+x*n;for(int y=0;y<n;y++)h[m[y]]+=a[x]*b[y];}for(int y=0;y<n;y++)h[y]-=sa*sb/n;v=norm(h,c)/n/(double)n/(1-1./n);}
  vals[s]=v;if(v>best){best=v;memcpy(A0,a,sizeof A0);}}
 for(int s=0;s<starts;s++)hit+=vals[s]>best-1e-4;
 printf("%-10s n=%4d D=%d %s starts=%3d best=%.4f reached by %3d; theorem: at most %.4f; energy of the best neuron:",nm,n,D,cx?"complex":"real   ",starts,best,hit,(n/(n-1.))/sqrt(D));
 for(int i=0;i<nc;i++){double q=share(A0,ch[i].d,ch[i].x);if(q>.0005)printf(" %s: %.3f",ch[i].nm,q);}puts("");fflush(stdout);}}
/* self-test of the characters: the sum of all shares of a random function is 1 */
static void test(int nc,Chi*ch){cd a[1200];for(int i=0;i<n;i++)a[i]=rnd();double s=0,e=0,t=0;for(int i=0;i<n;i++)t+=creal(a[i]),e+=creal(a[i])*creal(a[i]);s=t*t/n/e;for(int i=0;i<nc;i++)s+=share(a,ch[i].d,ch[i].x);printf("shares of a random function add to %.6f\n",s);}
int main(){clock_t t0=clock();static int G[2][P];
 for(int i=0;i<60;i++)G[0][i]=(i+1)%60;gen(60,1,G);run("Z_60",1,40,400,0,0);
 {int A[2][P]={{1,2,3,4,0},{1,2,0,3,4}};Chi x[]={{"3+3'",3,{0,6,-2,0,0,1}},{"4",4,{0,4,0,1,0,-1}},{"5",5,{0,5,1,-1,0,0}}};gen(5,2,A);test(3,x);run("A_5",3,300,1000,3,x);}
 {Chi x[]={{"3+3bar",3,{0,6,-2,0,2,0,0,-1}},{"6",6,{0,6,2,0,0,0,0,-1}},{"7",7,{0,7,-1,1,-1,0,0,0}},{"8",8,{0,8,0,-1,0,0,0,1}}};psl(7);test(4,x);run("PSL_2(7)",3,150,1500,4,x);}
 {int C[2][P]={{1,2,3,4,0,5},{0,1,2,4,5,3}};Chi x[]={{"5+5'",5,{0,10,2,1,-2,0}},{"8+8'",8,{0,16,0,-2,0,1}},{"9",9,{0,9,1,0,1,-1}},{"10",10,{0,10,-2,1,0,0}}};gen(6,2,C);test(4,x);run("A_6",5,60,1000,4,x);}
 {Chi x[]={{"5+5bar",5,{0,10,2,-2,0,0,2,0,0,0,0,-1}},{"10a",10,{0,10,-2,1,0,0,1,0,0,0,0,-1}},{"10b",10,{0,10,2,1,0,0,-1,0,0,0,0,-1}},{"11",11,{0,11,-1,-1,0,1,-1}},{"12+12'",12,{0,24,0,0,0,-1,0,0,0,0,0,2}}};psl(11);test(5,x);run("PSL_2(11)",5,24,1000,5,x);}
 printf("%.1f s\n",(double)(clock()-t0)/CLOCKS_PER_SEC);}
