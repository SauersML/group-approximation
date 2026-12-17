// Rate 1 on graphs with n vertices (by uniformization). For disjoint vertex sets X, Y (at least two vertices each):
// ratio = P(X in one region, Y in another) / (P(X together) P(Y together)); also three pairs in three regions.
// usage: bk n 0          all connected graphs up to isomorphism
//        bk n count seed  random connected graphs
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <algorithm>
#include <random>
#include <numeric>
#include <string>
using namespace std;
typedef vector<int> P;
int n; vector<pair<int,int>> E;
bool conn(unsigned g){ vector<int> nb(n,0); for(size_t i=0;i<E.size();i++) if(g>>i&1){nb[E[i].first]|=1<<E[i].second; nb[E[i].second]|=1<<E[i].first;}
  int s=1,o=0; while(s!=o){o=s; for(int x=0;x<n;x++) if(s>>x&1) s|=nb[x];} return s==(1<<n)-1; }
double T[7]={0.05,0.1,0.2,0.4,0.8,1.6,3.0};
struct Best{ double r=0; unsigned g=0; double t=0; int x=0,y=0,z=0; void up(double q,unsigned h,double s,int a,int b,int c=0){ if(q>r){r=q;g=h;t=s;x=a;y=b;z=c;} } };
Best b22,ball,b3; long viol=0,tests=0;
void run(unsigned g){
  int F=1<<n; vector<int> nb(n,0),N(F,0);
  for(size_t i=0;i<E.size();i++) if(g>>i&1){nb[E[i].first]|=1<<E[i].second; nb[E[i].second]|=1<<E[i].first;}
  for(int m=1;m<F;m++) for(int x=0;x<n;x++) if(m>>x&1) N[m]|=nb[x];
  P s0; for(int x=0;x<n;x++) s0.push_back(1<<x);
  vector<P> st{ s0 }; map<P,int> num; num[s0]=0; vector<vector<int>> mv;
  for(size_t i=0;i<st.size();i++){ P s=st[i]; mv.push_back({});
    for(size_t a=0;a<s.size();a++) for(size_t b=a+1;b<s.size();b++) if(N[s[a]]&s[b]){ P r; for(size_t c=0;c<s.size();c++) if(c!=a&&c!=b) r.push_back(s[c]); r.push_back(s[a]|s[b]); sort(r.begin(),r.end());
      auto it=num.find(r); int k; if(it==num.end()){k=st.size(); num[r]=k; st.push_back(r);} else k=it->second; mv[i].push_back(k);} }
  size_t S=st.size(); vector<double> p(S,0),k1(S),k2(S),q(S); p[0]=1;
  // uniformization: only positive terms are added, so small probabilities have a small relative error, too
  double t=0,h=0.05,La=n*(n-1)/2.0;
  for(double tt:T){
    int steps=int((tt-t)/h+0.5); for(int c=0;c<steps;c++){ k1=p; fill(q.begin(),q.end(),0.0); double w=exp(-La*h); for(int k=0;k<60;k++){ for(size_t i=0;i<S;i++) q[i]+=w*k1[i]; fill(k2.begin(),k2.end(),0.0); for(size_t i=0;i<S;i++){ double f=k1[i]/La; for(int j:mv[i]) k2[j]+=f; k2[i]+=k1[i]*(1-mv[i].size()/La); } swap(k1,k2); w*=La*h/(k+1); } p=q; }
    t=tt;
    vector<double> one(F,0),two(F*(size_t)F,0);
    for(size_t i=0;i<S;i++) for(int A:st[i]){ one[A]+=p[i]; for(int B:st[i]) if(A!=B) two[A*(size_t)F+B]+=p[i]; }
    for(int x=0;x<n;x++) for(int m=0;m<F;m++) if(!(m>>x&1)) one[m]+=one[m|1<<x];
    for(int x=0;x<n;x++) for(int m=0;m<F;m++) if(!(m>>x&1)) for(int B=0;B<F;B++) two[m*(size_t)F+B]+=two[(m|1<<x)*(size_t)F+B];
    for(int x=0;x<n;x++) for(int A=0;A<F;A++) for(int m=0;m<F;m++) if(!(m>>x&1)) two[A*(size_t)F+m]+=two[A*(size_t)F+(m|1<<x)];
    for(int X=1;X<F;X++) if(__builtin_popcount(X)>=2) for(int Y=X+1;Y<F;Y++) if(!(X&Y)&&__builtin_popcount(Y)>=2){
      double r=two[X*(size_t)F+Y]/(one[X]*one[Y]); tests++; if(r>1+1e-9) viol++;
      ball.up(r,g,t,X,Y); if(__builtin_popcount(X)==2&&__builtin_popcount(Y)==2) b22.up(r,g,t,X,Y); }
    if(n>=6) for(int X=1;X<F;X++) if(__builtin_popcount(X)==2) for(int Y=X+1;Y<F;Y++) if(!(X&Y)&&__builtin_popcount(Y)==2) for(int Z=Y+1;Z<F;Z++) if(!(Z&(X|Y))&&__builtin_popcount(Z)==2){
      double w=0; for(size_t i=0;i<S;i++){ int a=0,b=0,c=0; for(int A:st[i]){ if((A&X)==X)a=A; if((A&Y)==Y)b=A; if((A&Z)==Z)c=A; } if(a&&b&&c&&a!=b&&b!=c&&a!=c) w+=p[i]; }
      double r=w/(one[X]*one[Y]*one[Z]); b3.up(r,g,t,X,Y,Z); }
  }
}
void show(const char*s,Best&b){ printf("%s max ratio %.9f at t %.2f, sets",s,b.r,b.t); for(int m:{b.x,b.y,b.z}) if(m){ printf(" {"); for(int x=0;x<n;x++) if(m>>x&1) printf("%d",x); printf("}"); } printf(", edges"); for(size_t i=0;i<E.size();i++) if(b.g>>i&1) printf(" %d%d",E[i].first,E[i].second); printf("\n"); }
int main(int c,char**v){
  n=atoi(v[1]); long cnt=atol(v[2]); for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) E.push_back({a,b});
  size_t m=E.size(); long graphs=0;
  if(cnt==0){ vector<char> done(1u<<m,0); vector<vector<int>> pm; vector<int> q(n); iota(q.begin(),q.end(),0); vector<vector<int>> id(n,vector<int>(n,0)); for(size_t i=0;i<m;i++) id[E[i].first][E[i].second]=id[E[i].second][E[i].first]=i;
    do{ vector<int> r(m); for(size_t i=0;i<m;i++) r[i]=id[q[E[i].first]][q[E[i].second]]; pm.push_back(r);}while(next_permutation(q.begin(),q.end()));
    for(unsigned g=0;g<(1u<<m);g++) if(!done[g]&&conn(g)){ for(auto&r:pm){ unsigned h=0; for(size_t i=0;i<m;i++) if(g>>i&1) h|=1u<<r[i]; done[h]=1; } run(g); graphs++; } }
  else { mt19937_64 rng(atol(v[3])); while(graphs<cnt){ double d=0.15+0.8*(rng()%1000)/1000.0; unsigned g=0; for(size_t i=0;i<m;i++) if((rng()%100000)/100000.0<d) g|=1u<<i; if(conn(g)){ run(g); graphs++; } } }
  printf("n %d graphs %ld comparisons %ld ratio above 1: %ld\n",n,graphs,tests,viol); show("two pairs",b22); show("two sets",ball); if(n>=6) show("three pairs",b3);
}
