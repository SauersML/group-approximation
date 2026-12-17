// Random discrete Morse functions on a closed triangulated 4-manifold. Input: n, then n lines of 5 pairs "neighbour perm".
// down: free faces from the top (small c3); up: from the bottom (small c1). Prints the best critical vectors (1,c1,c2,c3,1).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <random>
#include <chrono>
#include <algorithm>
#include <numeric>
#include <string>
using namespace std;
static mt19937_64 rng;
static int R(int n){ return (int)(rng()%n); }
int n; vector<array<int,5>> nb; vector<array<array<int,5>,5>> pm;
static vector<vector<int>> cls; // class of every subset (mask) per pent, by size
static int cnt[6];
static vector<vector<int>> bd[5]; // bd[k][x]: boundary (k-1)-faces of the k-face x with multiplicity ; bd[4]: pents
static vector<vector<int>> co[5]; // co[k][x]: (k+1)-faces containing the k-face x with multiplicity
static void setup(){
  for(int k=1;k<=4;k++){ vector<int> par(n*32); iota(par.begin(),par.end(),0); auto f=[&](int x){ while(par[x]!=x){par[x]=par[par[x]];x=par[x];} return x; };
    for(int p=0;p<n;p++)for(int m=0;m<32;m++) if(__builtin_popcount(m)==k) for(int fa=0;fa<5;fa++) if(!(m>>fa&1)){ int q=nb[p][fa],w=0; for(int i=0;i<5;i++) if(m>>i&1) w|=1<<pm[p][fa][i]; int a=f(p*32+m),b=f(q*32+w); if(a!=b) par[a]=b; }
    map<int,int> id; if(cls.empty()) cls.assign(n,vector<int>(32,-1)); for(int p=0;p<n;p++)for(int m=0;m<32;m++) if(__builtin_popcount(m)==k){ int r=f(p*32+m); auto it=id.find(r); if(it==id.end()) it=id.emplace(r,(int)id.size()).first; cls[p][m]=it->second; } cnt[k]=id.size(); }
  cnt[5]=n;
  for(int k=1;k<=4;k++){ int N=cnt[k+1]; bd[k].assign(N,{}); vector<bool> done(N,false); for(int p=0;p<n;p++)for(int m=0;m<32;m++) if(__builtin_popcount(m)==k+1){ int x= k==4?p:cls[p][m]; if(done[x]) continue; done[x]=true; for(int i=0;i<5;i++) if(m>>i&1) bd[k][x].push_back(cls[p][m&~(1<<i)]); }
    co[k-1].assign(cnt[k],{}); for(int x=0;x<N;x++) for(int y:bd[k][x]) co[k-1][y].push_back(x); } }
// generic: cells "big" with faces "small"; remove pairs (small free in exactly one remaining big), big critical when stuck. returns number of critical big cells; marks used small ones
static int collapse(const vector<vector<int>>&B,const vector<vector<int>>&Cb,vector<char>&big,vector<char>&small){
  int left=0; for(char b:big) left+=b; vector<int> deg(small.size(),0); for(size_t x=0;x<big.size();x++) if(big[x]) for(int y:B[x]) deg[y]++;
  vector<int> q; for(size_t y=0;y<small.size();y++) if(small[y]&&deg[y]==1) q.push_back(y); int crit=0; vector<int> all; for(size_t x=0;x<big.size();x++) if(big[x]) all.push_back(x); shuffle(all.begin(),all.end(),rng); size_t ap=0;
  auto kill=[&](int x){ big[x]=0; left--; for(int y:B[x]) if(--deg[y]==1&&small[y]) q.push_back(y); };
  while(left){ if(!q.empty()){ int i=R(q.size()); int y=q[i]; q[i]=q.back(); q.pop_back(); if(!small[y]||deg[y]!=1) continue; int x=-1; for(int z:Cb[y]) if(big[z]){x=z;break;} small[y]=0; kill(x); }
    else { while(!big[all[ap]]) ap++; crit++; kill(all[ap]); } }
  return crit; }
// upward: small cells become known through a big cell with exactly one unknown incidence
static int expand(const vector<vector<int>>&B,const vector<vector<int>>&Cb,vector<char>&big,vector<char>&small){
  int left=0; for(char b:small) left+=b; vector<int> unk(big.size(),0); for(size_t x=0;x<big.size();x++) if(big[x]) for(int y:B[x]) unk[x]+=small[y];
  vector<int> q; for(size_t x=0;x<big.size();x++) if(big[x]&&unk[x]==1) q.push_back(x); int crit=0; vector<int> all; for(size_t y=0;y<small.size();y++) if(small[y]) all.push_back(y); shuffle(all.begin(),all.end(),rng); size_t ap=0;
  auto learn=[&](int y){ small[y]=0; left--; for(int x:Cb[y]) if(--unk[x]==1&&big[x]) q.push_back(x); };
  while(left){ if(!q.empty()){ int i=R(q.size()); int x=q[i]; q[i]=q.back(); q.pop_back(); if(!big[x]||unk[x]!=1) continue; int y=-1; for(int z:B[x]) if(small[z]){y=z;break;} big[x]=0; learn(y); }
    else { while(!small[all[ap]]) ap++; crit++; learn(all[ap]); } }
  return crit; }
static array<int,3> down(){ vector<char> t4(n,1),t3(cnt[4],1),t2(cnt[3],1),t1(cnt[2],1); int root=R(n); t4[root]=0; vector<int> st={root};
  while(!st.empty()){ int i=R(st.size()); int p=st[i]; vector<int> fs; for(int f=0;f<5;f++) if(t4[nb[p][f]]) fs.push_back(f); if(fs.empty()){ st[i]=st.back(); st.pop_back(); continue; } int f=fs[R(fs.size())]; t4[nb[p][f]]=0; t3[cls[p][31&~(1<<f)]]=0; st.push_back(nb[p][f]); }
  int c3=collapse(bd[3],co[2],t3,t2); int c2=collapse(bd[2],co[1],t2,t1); int e=0; for(char x:t1) e+=x; return {e-cnt[1]+1,c2,c3}; }
static array<int,3> up(){ vector<char> t4(n,1),t3(cnt[4],1),t2(cnt[3],1),t1(cnt[2],1); vector<int> uf(cnt[1]); iota(uf.begin(),uf.end(),0); auto f=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;}; vector<int> es(cnt[2]); iota(es.begin(),es.end(),0); shuffle(es.begin(),es.end(),rng); for(int e:es){ int a=f(bd[1][e][0]),b=f(bd[1][e][1]); if(a!=b){uf[a]=b;t1[e]=0;} }
  int c1=expand(bd[2],co[1],t2,t1); int c2=expand(bd[3],co[2],t3,t2); int e=0; for(char x:t3) e+=x; return {c1,c2,e-n+1}; }
int main(int c,char**v){ double T=atof(v[1]); rng.seed(c>2?atoll(v[2]):1); if(scanf("%d",&n)!=1) return 1; nb.resize(n); pm.resize(n); for(int p=0;p<n;p++)for(int f=0;f<5;f++){ char s[8]; if(scanf("%d %7s",&nb[p][f],s)!=2) return 1; for(int i=0;i<5;i++) pm[p][f][i]=s[i]-'0'; }
  setup(); printf("faces %d %d %d %d %d euler %d\n",cnt[1],cnt[2],cnt[3],cnt[4],n,cnt[1]-cnt[2]+cnt[3]-cnt[4]+n);
  map<array<int,3>,long> H[2]; long runs=0; auto t0=chrono::steady_clock::now(); while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ H[0][down()]++; H[1][up()]++; runs++; }
  for(int z=0;z<2;z++){ printf("%s runs %ld:",z?"up":"down",runs); vector<pair<int,array<int,3>>> L; for(auto&h:H[z]) L.push_back({h.first[0]+h.first[1]+h.first[2],h.first}); sort(L.begin(),L.end()); for(size_t i=0;i<L.size()&&i<6;i++) printf(" (1,%d,%d,%d,1)x%ld",L[i].second[0],L[i].second[1],L[i].second[2],H[z][L[i].second]); int m1=1e9,m3=1e9; for(auto&h:H[z]){ m1=min(m1,h.first[0]); m3=min(m3,h.first[2]); } printf(" ; least c1 %d, least c3 %d\n",m1,m3); } }
