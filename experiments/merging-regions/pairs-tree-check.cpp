// Full rate-1 process on: tree (root a, K children, then d children each, depth l), all leaves joined to x, levels > l0 joined to z1, z2.
// z1, z2 merge at the fixed time s. A(r) = "by time r the regions of a and x were adjacent (or merged) while neither held a z".
// Claims checked: exp(-2 Lam(r)) * GW(r) <= P(A(r)) <= first moment; E(r) = P(region of a touches a hub region by r) <= first moment.
// Checks sections 2 to 4 of bk-inequality-fails-for-merging-regions-at-rate-one-proof on small trees.
// usage: pairs-tree-check K d l l0 s r runs seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <numeric>
#include <algorithm>
using namespace std;
int main(int c,char**v){ int K=atoi(v[1]),d=atoi(v[2]),l=atoi(v[3]),l0=atoi(v[4]); double s=atof(v[5]),r=atof(v[6]); long R=atol(v[7]); mt19937_64 g(atol(v[8]));
  vector<vector<int>> nb(1); vector<int> lev(1,0); vector<int> cur{0};
  auto add=[&](int p){ int q=nb.size(); nb.push_back({p}); nb[p].push_back(q); lev.push_back(lev[p]+1); return q; };
  for(int i=1;i<=l;i++){ vector<int> nx; for(int p:cur) for(int k=0;k<(i==1?K:d);k++) nx.push_back(add(p)); cur=nx; }
  int T=nb.size(),x=T,z1=T+1,z2=T+2,n=T+3; nb.resize(n); auto join=[&](int p,int q){ nb[p].push_back(q); nb[q].push_back(p); };
  for(int q:cur) join(q,x); for(int i=0;i<T;i++) if(lev[i]>l0){ join(i,z1); join(i,z2); }
  exponential_distribution<double> ex(1); long hitA=0,hitE=0;
  for(long run=0;run<R;run++){ vector<int> lab(n); iota(lab.begin(),lab.end(),0); vector<vector<int>> mem(n); for(int i=0;i<n;i++) mem[i]={i}; double t=0; bool zz=false,A=false,E=false;
    auto merge=[&](int p,int q){ if(p==q) return; for(int i:mem[q]){ lab[i]=p; mem[p].push_back(i);} mem[q].clear(); };
    while(true){ vector<pair<int,int>> pr; for(int i=0;i<n;i++) for(int j:nb[i]) if(lab[i]<lab[j]) pr.push_back({lab[i],lab[j]}); sort(pr.begin(),pr.end()); pr.erase(unique(pr.begin(),pr.end()),pr.end());
      int la=lab[0],lx=lab[x],h1=lab[z1],h2=lab[z2]; bool ha=la==h1||la==h2,hx=lx==h1||lx==h2;
      auto adj=[&](int p,int q){ if(p>q) swap(p,q); return p==q||binary_search(pr.begin(),pr.end(),make_pair(p,q)); };
      if(!ha&&!hx&&adj(la,lx)) A=true; if(adj(la,h1)||adj(la,h2)) E=true;
      if(pr.empty()) break; double w=ex(g)/pr.size(); double stop=zz?r:min(s,r); if(t+w>stop){ if(!zz&&s<r){ t=s; merge(lab[z1],lab[z2]); zz=true; continue; } break; }
      t+=w; auto e=pr[g()%pr.size()]; merge(e.first,e.second); }
    hitA+=A; hitE+=E; }
  auto Lam=[&](double q){ return q<s?2*q:2*s+(q-s); }; int N=20000; double Jr=0,p=1-exp(-r); for(int i=0;i<N;i++){ double q=(i+.5)*r/N; Jr+=exp(-q-Lam(q))*r/N; }
  double th=1; for(int i=0;i<l-1;i++) th=1-pow(1-Jr*th,d); double GW=1-pow(1-Jr*th,K);
  double paths=K*pow(d,l-1), up=0; for(int i=1;i<=l+1;i++){ double w=1; for(int j=1;j<=l+1;j++) if(j!=i){ bool leafedge=j==l+1; double m; if(j<i) m=j>l0?Jr:p; else m=leafedge?p:(j-1>l0?Jr:p); w*=m; } up+=paths*w; }
  double upE=0; if(l0>=1){ double P0=K*pow(d,l0-1); upE=P0*(pow(p,l0)+l0*pow(p,l0-1)); }
  double a=hitA/(double)R,e=hitE/(double)R; printf("K %d d %d l %d l0 %d s %.2f r %.2f n %d: %.4f <= P(A) = %.4f (+-%.4f) <= %.4f ;  P(E) = %.4f <= %.4f\n",K,d,l,l0,s,r,n,exp(-2*Lam(r))*GW,a,sqrt(a*(1-a)/R),up,e,upE); }
