// Least cost found for rewriting the word (12)(23)(12)(13) to the empty word with the equations of one picture.
// Words are cyclic, up to reversal and up to Sym(6).  argv: list (A or B), longest word allowed.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef vector<int> V; typedef pair<int,int> P2;
int main(int c,char**v){ char mode=v[1][0]; size_t LM=atoi(v[2]);
 vector<P2> pr; for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pr.push_back({i,j});
 typedef vector<P2> L; vector<L> let; for(auto p:pr)let.push_back({p});
 auto dj=[&](P2 a,P2 b){return a.first!=b.first&&a.first!=b.second&&a.second!=b.first&&a.second!=b.second;};
 for(auto a:pr)for(auto b:pr)if(a<b&&dj(a,b)){ if(mode=='B')let.push_back({a,b}); else for(auto d:pr)if(b<d&&dj(a,d)&&dj(b,d))let.push_back({a,b,d});}
 int n=let.size(); map<L,int> id; for(int i=0;i<n;i++)id[let[i]]=i;
 vector<string> act; int s[6]={0,1,2,3,4,5}; do{ string t(n,0); for(int i=0;i<n;i++){L m=let[i];for(auto&p:m){int a=s[p.first],b=s[p.second];p={min(a,b),max(a,b)};}sort(m.begin(),m.end());t[i]=(char)id[m];}act.push_back(t);}while(next_permutation(s,s+6));
 vector<V> eq; if(mode=='B'){ for(int i=15;i<n;i++)eq.push_back({id[{let[i][0]}],id[{let[i][1]}],i});
   for(int i=15;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){set<int>S;for(int q:{i,j,k})for(auto p:let[q]){S.insert(p.first);S.insert(p.second);} set<P2>Q;for(int q:{i,j,k})for(auto p:let[q])Q.insert(p); if(S.size()==4&&Q.size()==6)eq.push_back({i,j,k});}}
 else { for(int i=15;i<n;i++)eq.push_back({id[{let[i][0]}],id[{let[i][1]}],id[{let[i][2]}],i}); for(int t=0;t<15;t++){V e={t};for(int i=15;i<n;i++)for(auto p:let[i])if(p==let[t][0])e.push_back(i);eq.push_back(e);} }
 printf("%c letters %d equations %zu\n",mode,n,eq.size());
 struct R{string l,r;int c;}; vector<vector<R>> rules(n); set<pair<string,string>> have;
 auto add=[&](string l,string r,int k){ if(have.insert({l,r}).second)rules[(int)l[0]].push_back({l,r,k});};
 for(auto e:eq){ sort(e.begin(),e.end()); do{ string w; for(int x:e)w+=(char)x; int k=w.size(); int cost=k==3?1:2; for(int a=1;a<k;a++){string l=w.substr(0,a),r=w.substr(a);reverse(r.begin(),r.end());add(l,r,cost);} }while(next_permutation(e.begin(),e.end())); if(e.size()==4)for(int x:e)for(int y:e)if(x!=y)add(string()+(char)x+(char)y,string()+(char)y+(char)x,1);}
 if(mode=='A'){ } 
 auto red=[&](string w){ bool ch=true; while(ch&&w.size()>1){ch=false; for(size_t i=0;i+1<w.size();i++)if(w[i]==w[i+1]){w.erase(i,2);ch=true;break;} if(!ch&&w.size()>1&&w[0]==w.back()){w=w.substr(1,w.size()-2);ch=true;}} return w;};
 auto canon=[&](const string&w){ size_t k=w.size(); if(!k)return w; string best(k,127),t(k,0); for(int rv=0;rv<2;rv++)for(size_t r=0;r<k;r++){ string u(k,0); for(size_t i=0;i<k;i++)u[i]=rv?w[(r+k-i)%k]:w[(r+i)%k]; for(auto&a:act){ size_t i=0; int cmp=0; for(;i<k;i++){char x=a[(int)u[i]]; t[i]=x; if(!cmp){ if(x>best[i]){cmp=1;break;} if(x<best[i])cmp=-1; } } if(cmp==-1)best=t; } } return best;};
 unordered_map<string,int> D; unordered_map<string,string> from; vector<vector<string>> Q(400);
 auto T=[&](int a,int b){return (char)id[{P2(a,b)}];}; string st; st+=T(0,1);st+=T(1,2);st+=T(0,1);st+=T(0,2); if(c>3){st="";st+=T(0,1);st+=T(2,3);st+=T(0,1);st+=T(2,3);}
 string s0=canon(st); D[s0]=0; Q[0].push_back(s0); set<string> done; unordered_map<string,string> cc;
 for(int d=0;d<400;d++)for(size_t q=0;q<Q[d].size();q++){ string w=Q[d][q]; if(done.count(w))continue; done.insert(w); if(w.empty()){ printf("least cost found %d, words of length <= %zu, states %zu\n",d,LM,D.size()); string x=w; vector<string> path; while(1){path.push_back(x); if(x==s0)break; x=from[x];} for(int i=path.size()-1;i>=0;i--){ printf("  [%d]",D[path[i]]); for(char ch:path[i]){printf(" ");for(auto p:let[(int)ch])printf("(%d%d)",p.first+1,p.second+1);} puts("");} return 0; }
   size_t k=w.size(); for(size_t r=0;r<k;r++){ string u=w.substr(r)+w.substr(0,r); for(auto&R:rules[(int)u[0]]) if(R.l.size()<=k&&u.compare(0,R.l.size(),R.l)==0){ string x=red(R.r+u.substr(R.l.size())); if(x.size()>LM)continue; string y=canon(x); int nd=d+R.c; auto it=D.find(y); if(it==D.end()||it->second>nd){D[y]=nd;from[y]=w;Q[nd].push_back(y);} } } }
 printf("not found, states %zu\n",D.size()); }
