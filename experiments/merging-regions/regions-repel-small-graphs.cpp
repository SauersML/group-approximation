// Regions merge on a small graph; do large regions at two places repel each other? From single vertices, by uniformization (only positive terms are added).
// C(x) is the region of x, "sep" means: in different regions. Checked for all pairs a, b, at the times T:
//  sets      P(X in C(a), Y in C(b), sep) <= P(X in C(a)) P(Y in C(b)) for all disjoint vertex sets X, Y with at least two vertices
//  sets+     the same with P(Y in C(b), sep) on the right
//  sizes     P(|C(a)| >= k, |C(b)| >= l, sep) <= P(|C(a)| >= k) P(|C(b)| >= l)
//  unions    the same for random events "C(a) contains one of three random sets"; unions+ with "sep" on the right
//  three     P(X, Y, Z in three different regions) <= P(X together) P(Y together) P(Z together), disjoint sets with at least two vertices
// usage: regions-repel n 0 1 mode          all connected graphs with n vertices up to isomorphism
//        regions-repel n count seed mode   random connected graphs
// mode, the rate for two adjacent regions A, B (a, b vertices, c edges between them): 0: 1,  1: c,  2: 2/(a+b),  3: 1/(ab),  4: random in [0.02,2.02],
//  5: random, 0.02 or 2,  6: 2c/(a+b),  7: 1/c,  8: max(a,b),  9: random monotone: the maximum of random numbers over random pairs of sets contained in (A,B)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <algorithm>
#include <random>
#include <numeric>
using namespace std;
typedef vector<int> P;
int n; vector<pair<int,int>> E; mt19937_64 rng(7);
double T[7]={0.05,0.1,0.2,0.4,0.8,1.6,3.0};
bool conn(unsigned g){ vector<int> nb(n,0); for(size_t i=0;i<E.size();i++) if(g>>i&1){nb[E[i].first]|=1<<E[i].second; nb[E[i].second]|=1<<E[i].first;}
  int s=1,o=0; while(s!=o){o=s; for(int x=0;x<n;x++) if(s>>x&1) s|=nb[x];} return s==(1<<n)-1; }
struct Low{ double r=1e9; unsigned g=0; double t=0; int x=0,y=0,z=0; long bad=0,all=0; void up(double q,unsigned h,double s,int a,int b,int c=0){ all++; if(q<-1e-9) bad++; if(q<r){r=q;g=h;t=s;x=a;y=b;z=c;} } };
Low sets,setp,sizes,uni,unip,three;
int mode=0; map<pair<int,int>,double> rate; vector<pair<pair<int,int>,double>> mono; double rnd(){ return (rng()%1000000)/1e6; }
double rt(int A,int B,vector<int>&nb){ if(A>B) swap(A,B); auto it=rate.find({A,B}); if(it!=rate.end()) return it->second; int c=0; for(int x=0;x<n;x++) if(A>>x&1) c+=__builtin_popcount(nb[x]&B); int a=__builtin_popcount(A),b=__builtin_popcount(B); double r=1;
  if(mode==1) r=c; if(mode==2) r=2.0/(a+b); if(mode==3) r=1.0/(a*b); if(mode==4) r=0.02+2*rnd(); if(mode==5) r=rnd()<0.5?0.02:2; if(mode==6) r=c/(double)(a+b)*2; if(mode==7) r=1.0/c; if(mode==8) r=max(a,b);
  if(mode==9){ r=0; for(auto&q:mono){ int u=q.first.first,v=q.first.second; if(((A&u)==u&&(B&v)==v)||((A&v)==v&&(B&u)==u)) r=max(r,q.second); } }
  rate[{A,B}]=r; return r; }
void run(unsigned g){ rate.clear(); mono.clear(); if(mode==9){ for(size_t i=0;i<E.size();i++) if(g>>i&1) mono.push_back({{1<<E[i].first,1<<E[i].second},0.1+rnd()}); for(int k=0;k<8;k++){ int a=rng()%(1<<n),b=rng()%(1<<n)&~a; if(a&&b) mono.push_back({{a,b},(k<4?1.5:6)*rnd()}); } }
  int F=1<<n; vector<int> nb(n,0),N(F,0);
  for(size_t i=0;i<E.size();i++) if(g>>i&1){nb[E[i].first]|=1<<E[i].second; nb[E[i].second]|=1<<E[i].first;}
  for(int m=1;m<F;m++) for(int x=0;x<n;x++) if(m>>x&1) N[m]|=nb[x];
  P s0; for(int x=0;x<n;x++) s0.push_back(1<<x);
  vector<P> st{ s0 }; map<P,int> num; num[s0]=0; vector<vector<int>> mv; vector<vector<double>> mr; double La=0;
  for(size_t i=0;i<st.size();i++){ P s=st[i]; mv.push_back({}); mr.push_back({}); double tot=0;
    for(size_t a=0;a<s.size();a++) for(size_t b=a+1;b<s.size();b++) if(N[s[a]]&s[b]){ P r; for(size_t c=0;c<s.size();c++) if(c!=a&&c!=b) r.push_back(s[c]); r.push_back(s[a]|s[b]); sort(r.begin(),r.end());
      auto it=num.find(r); int k; if(it==num.end()){k=st.size(); num[r]=k; st.push_back(r);} else k=it->second; mv[i].push_back(k); double q=rt(s[a],s[b],nb); mr[i].push_back(q); tot+=q;} La=max(La,tot); }
  size_t S=st.size(); vector<double> p(S,0),k1(S),k2(S),q(S); p[0]=1; double t=0,h=0.05;
  for(double tt:T){
    int steps=int((tt-t)/h+0.5); for(int c=0;c<steps;c++){ k1=p; fill(q.begin(),q.end(),0.0); double w=exp(-La*h); for(int k=0;k<60;k++){ for(size_t i=0;i<S;i++) q[i]+=w*k1[i]; fill(k2.begin(),k2.end(),0.0); for(size_t i=0;i<S;i++){ double f=k1[i]/La,tot=0; for(size_t j=0;j<mv[i].size();j++){ k2[mv[i][j]]+=f*mr[i][j]; tot+=mr[i][j]; } k2[i]+=k1[i]*(1-tot/La); } swap(k1,k2); w*=La*h/(k+1); } p=q; }
    t=tt; vector<double> o(F,0),w(F*(size_t)F,0); for(size_t i=0;i<S;i++) for(int A:st[i]){ o[A]+=p[i]; for(int B:st[i]) if(A!=B) w[A*(size_t)F+B]+=p[i]; }
    vector<double> one=o,two=w;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){
      for(int k=2;k<n;k++) for(int l=2;k+l<=n;l++){ double f=0,e=0,H=0; for(int A=1;A<F;A++){ int c=__builtin_popcount(A); if((A>>a&1)&&c>=k) f+=o[A]; if((A>>b&1)&&c>=l) e+=o[A]; }
        for(int A=1;A<F;A++) if((A>>a&1)&&!(A>>b&1)&&__builtin_popcount(A)>=k) for(int B=1;B<F;B++) if(!(A&B)&&(B>>b&1)&&__builtin_popcount(B)>=l) H+=w[A*(size_t)F+B];
        if(f*e>0) sizes.up(1-H/(f*e),g,t,1<<a|k<<8,1<<b|l<<8); }
      for(int rep=0;rep<6;rep++){ int x=rep&1?a:b,v=rep&1?b:a,ga[3],gb[3]; for(int c=0;c<3;c++){ ga[c]=((rng()&rng())&(F-1)&~(1<<v))|1<<x; gb[c]=((rng()&rng())&(F-1)&~(1<<x))|1<<v; }
        auto in=[&](int A,int*G){ return (A&G[0])==G[0]||(A&G[1])==G[1]||(A&G[2])==G[2]; };
        double f=0,e=0,es=0,H=0; for(int A=1;A<F;A++) if(o[A]>0){ if((A>>x&1)&&in(A,ga)) f+=o[A]; if((A>>v&1)&&in(A,gb)){ e+=o[A]; if(!(A>>x&1)) es+=o[A]; } }
        for(int A=1;A<F;A++) if(o[A]>0&&(A>>x&1)&&!(A>>v&1)&&in(A,ga)) for(int B=1;B<F;B++) if(!(A&B)&&o[B]>0&&(B>>v&1)&&in(B,gb)) H+=w[A*(size_t)F+B];
        if(f*e>0) uni.up(1-H/(f*e),g,t,ga[0]|ga[1]<<8|ga[2]<<16,gb[0]|gb[1]<<8|gb[2]<<16); if(f*es>1e-14) unip.up(1-H/(f*es),g,t,ga[0]|ga[1]<<8|ga[2]<<16,gb[0]|gb[1]<<8|gb[2]<<16); } }
    for(int x=0;x<n;x++) for(int m=0;m<F;m++) if(!(m>>x&1)) one[m]+=one[m|1<<x];
    for(int x=0;x<n;x++) for(int m=0;m<F;m++) if(!(m>>x&1)) for(int B=0;B<F;B++) two[m*(size_t)F+B]+=two[(m|1<<x)*(size_t)F+B];
    for(int x=0;x<n;x++) for(int A=0;A<F;A++) for(int m=0;m<F;m++) if(!(m>>x&1)) two[A*(size_t)F+m]+=two[A*(size_t)F+(m|1<<x)];
    for(int X=1;X<F;X++) if(__builtin_popcount(X)>=2) for(int Y=1;Y<F;Y++) if(!(X&Y)&&__builtin_popcount(Y)>=2){ double H=two[X*(size_t)F+Y]; if(X<Y) sets.up(1-H/(one[X]*one[Y]),g,t,X,Y);
      for(int a=0;a<n;a++) if(X>>a&1){ double es=one[Y]-one[Y|1<<a]; if(one[X]*es>1e-13) setp.up(1-H/(one[X]*es),g,t,X,Y,1<<a); } }
    if(n>=6) { map<P,double> tri; for(size_t i=0;i<S;i++){ P&s=st[i]; for(size_t a=0;a<s.size();a++) if(__builtin_popcount(s[a])>=2) for(size_t b=a+1;b<s.size();b++) if(__builtin_popcount(s[b])>=2) for(size_t c=b+1;c<s.size();c++) if(__builtin_popcount(s[c])>=2) tri[{s[a],s[b],s[c]}]+=p[i]; }
      for(int X=1;X<F;X++) if(__builtin_popcount(X)>=2) for(int Y=X+1;Y<F;Y++) if(!(X&Y)&&__builtin_popcount(Y)>=2) for(int Z=Y+1;Z<F;Z++) if(!(Z&(X|Y))&&__builtin_popcount(Z)>=2){ double H=0; for(auto&u:tri){ int in=0; for(int A:u.first){ if((A&X)==X) in|=1; if((A&Y)==Y) in|=2; if((A&Z)==Z) in|=4; } if(in==7) H+=u.second; } three.up(1-H/(one[X]*one[Y]*one[Z]),g,t,X,Y,Z); } }
  }
}
void show(const char*s,Low&b){ if(!b.all) return; printf("  %s: comparisons %ld, violations %ld, lowest 1 - left/right %.2e at t %.2f, sets (hex) %x %x %x, edges",s,b.all,b.bad,b.r,b.t,b.x,b.y,b.z); for(size_t i=0;i<E.size();i++) if(b.g>>i&1) printf(" %d%d",E[i].first,E[i].second); printf("\n"); }
int main(int c,char**v){
  n=atoi(v[1]); if(c>4) mode=atoi(v[4]); long cnt=atol(v[2]); for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) E.push_back({a,b});
  size_t m=E.size(); long graphs=0;
  if(cnt==0){ vector<char> done(1u<<m,0); vector<vector<int>> pm; vector<int> q(n); iota(q.begin(),q.end(),0); vector<vector<int>> id(n,vector<int>(n,0)); for(size_t i=0;i<m;i++) id[E[i].first][E[i].second]=id[E[i].second][E[i].first]=i;
    do{ vector<int> r(m); for(size_t i=0;i<m;i++) r[i]=id[q[E[i].first]][q[E[i].second]]; pm.push_back(r);}while(next_permutation(q.begin(),q.end()));
    for(unsigned g=0;g<(1u<<m);g++) if(!done[g]&&conn(g)){ for(auto&r:pm){ unsigned h=0; for(size_t i=0;i<m;i++) if(g>>i&1) h|=1u<<r[i]; done[h]=1; } run(g); graphs++; } }
  else { rng.seed(atol(v[3])); while(graphs<cnt){ double d=0.15+0.8*(rng()%1000)/1000.0; unsigned g=0; for(size_t i=0;i<m;i++) if((rng()%100000)/100000.0<d) g|=1u<<i; if(conn(g)){ run(g); graphs++; } } }
  printf("mode %d n %d, %ld graphs%s\n",mode,n,graphs,cnt?", random":", all"); show("sets",sets); show("sets+",setp); show("sizes",sizes); show("unions",uni); show("unions+",unip); show("three",three);
}
