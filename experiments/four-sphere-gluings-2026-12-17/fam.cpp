// Search: closed 4-manifolds built from two copies of (pants x pants), six bars and five caps T^2 x D^2.
// Wanted: (1) every cap polygon closes with trivial monodromy, turning numbers 2 or 3 (units of pi)
//         after merging across crossed bars; (2) all one-handles of the decomposition that starts with
//         the caps cancel by a percolation of geometric incidences.
// usage: perc SEED SECONDS TRIES
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <random>
#include <chrono>
#include <algorithm>
#include <numeric>
#include <map>
using namespace std;
typedef array<int,2> V;
static mt19937_64 rng;
static int R(int n){ return (int)(rng()%n); }
static int det(V a,V b){ return a[0]*b[1]-a[1]*b[0]; }
static int other(int h){ int s=h/3,r=h%3,a=s/6,t=(s/3)%2,i=s%3; return t==0? 3*(a*6+3+r)+i : 3*(a*6+r)+i; }
static int slotOf(int h){ int s=h/3,r=h%3,a=s/6,t=(s/3)%2,i=s%3; return t==0? a*9+i*3+r : a*9+r*3+i; }

struct Bar{ int s,s2; bool cross; int pi[3]; int u,p,q,u2,p2,q2; int eps; };
struct Conf{ Bar b[6]; int mate[36],edge[36],eps[18],k[18]; int cap[36]; V own[36],nb[36]; int nc; vector<vector<int>> poly; /*outgoing halves*/ int r[12]; };

// all shear sequences of length n that close with turning number r, entries bounded
static map<pair<int,int>,vector<vector<int>>> fans;
static void buildFans(int maxn,int B){
  for(int n=2;n<=maxn;n++){
    vector<int> k(n,-B);
    int bd = n<=5? B : (n==6?2:(n==7?2:1));
    fill(k.begin(),k.end(),-bd);
    while(true){
      int S=accumulate(k.begin(),k.end(),0)+3*n;
      if(S>0 && S%6==0 && S/6<=3){
        int r=S/6; V a={0,-1},b={1,0}; // a=v_prev,b=v ; det(a,b)=1
        V a0=a,b0=b; bool ok=true;
        for(int i=0;i<n;i++){ V c={-k[i]*b[0]-a[0],-k[i]*b[1]-a[1]}; a=b;b=c; if(abs(b[0])>50||abs(b[1])>50){ok=false;break;} }
        int sg=(r%2)?-1:1;
        if(ok && a[0]==sg*a0[0]&&a[1]==sg*a0[1]&&b[0]==sg*b0[0]&&b[1]==sg*b0[1]) fans[{n,r}].push_back(k);
      }
      int i=0; while(i<n && k[i]==bd){k[i]=-bd;i++;} if(i==n)break; k[i]++;
    }
  }
}

static bool buildComb(Conf&C,int ncross){
  int perm[12]; iota(perm,perm+12,0); shuffle(perm,perm+12,rng);
  int e=0;
  for(int i=0;i<6;i++){
    Bar&b=C.b[i]; b.s=perm[2*i]; b.s2=perm[2*i+1]; b.cross=i<ncross; b.eps=1;
    int c[3]={0,1,2}; shuffle(c,c+3,rng);
    if(!b.cross){ for(int x=0;x<3;x++){ b.pi[x]=c[x]; int h=3*b.s+x,g=3*b.s2+c[x]; C.mate[h]=g;C.mate[g]=h;C.edge[h]=C.edge[g]=e++; } }
    else{ int d[3]={0,1,2}; shuffle(d,d+3,rng); b.u=c[0];b.p=c[1];b.q=c[2];b.u2=d[0];b.p2=d[1];b.q2=d[2];
      auto m=[&](int h,int g){C.mate[h]=g;C.mate[g]=h;C.edge[h]=C.edge[g]=e++;};
      m(3*b.s+b.u,3*b.s2+b.u2); m(3*b.s+b.p,3*b.s+b.q); m(3*b.s2+b.p2,3*b.s2+b.q2); }
  }
  for(int h=0;h<36;h++) if(C.mate[h]==other(h)) return false;
  fill(C.cap,C.cap+36,-1); C.poly.clear(); C.nc=0;
  for(int h=0;h<36;h++) if(C.cap[h]<0){ vector<int> P; int g=h; do{ P.push_back(g); C.cap[g]=C.nc; C.cap[C.mate[g]]=C.nc; g=other(C.mate[g]); }while(g!=h); C.poly.push_back(P); C.nc++; if(C.nc>7) return false; }
  return C.nc>=5;
}

static bool vectorsOK(Conf&C){
  for(int j=0;j<C.nc;j++){
    auto&P=C.poly[j]; int h=P[0]; C.own[h]={1,0}; C.nb[h]={0,1};
    for(size_t i=0;i<P.size();i++){
      h=P[i]; int g=C.mate[h],e=C.edge[h],ep=C.eps[e],k=C.k[e];
      C.own[g]={ep*C.own[h][0],ep*C.own[h][1]};
      C.nb[g]={ep*(k*C.own[h][0]-C.nb[h][0]),ep*(k*C.own[h][1]-C.nb[h][1])};
      int o=other(g); V a=C.nb[g],b=C.own[g];
      if(o==P[0]){ if(a!=V{1,0}||b!=V{0,1}) return false; }
      else { C.own[o]=a; C.nb[o]=b; }
    }
  }
  return true;
}

typedef vector<int> W; // letters +-(g+1)
static W inv(const W&a){ W b(a.rbegin(),a.rend()); for(int&x:b) x=-x; return b; }
static W mul(const W&a,const W&b){ W c=a; for(int x:b){ if(!c.empty()&&c.back()==-x) c.pop_back(); else c.push_back(x);} return c; }
static W pw(const W&a,int n){ W c; W b=n<0?inv(a):a; for(int i=0;i<abs(n);i++) c=mul(c,b); return c; }
static W cyc(W a){ size_t i=0,j=a.size(); while(j-i>=2&&a[i]==-a[j-1]){i++;j--;} return W(a.begin()+i,a.begin()+j); }

struct TC{ // coset enumeration over the trivial subgroup
  int n; vector<vector<int>> t; vector<int> p; int alive; vector<pair<int,int>> q; int lim; bool full;
  int col(int x){ return x>0?2*(x-1):2*(-x-1)+1; }
  int rep(int x){ while(p[x]!=x){p[x]=p[p[x]];x=p[x];} return x; }
  int fresh(){ if((int)t.size()>=lim){full=true;return -1;} t.push_back(vector<int>(2*n,-1)); p.push_back(p.size()); alive++; return t.size()-1; }
  void set(int a,int c,int b){ int d=t[a][c]; if(d>=0) q.push_back({d,b}); else t[a][c]=b; int e=t[b][c^1]; if(e>=0) q.push_back({e,a}); else t[b][c^1]=a; }
  void work(){ while(!q.empty()){ int a=rep(q.back().first),b=rep(q.back().second); q.pop_back(); if(a==b) continue; if(a>b) swap(a,b); p[b]=a; alive--;
      for(int c=0;c<2*n;c++){ int d=t[b][c]; if(d<0) continue; t[b][c]=-1; if(t[d][c^1]==b) t[d][c^1]=-1; int a2=rep(a),d2=rep(d); set(a2,c,d2); } } }
  void scan(int a,const W&w,bool fill){ while(true){ a=rep(a); int f=a,i=0,L=w.size(); while(i<L&&t[f][col(w[i])]>=0){ f=rep(t[f][col(w[i])]); i++; } if(i==L){ if(f!=a){q.push_back({f,a});work();} return; }
      int b=a,j=L-1; while(j>=i&&t[b][col(-w[j])]>=0){ b=rep(t[b][col(-w[j])]); j--; } if(j<i){ if(f!=b){q.push_back({f,b});work();} return; }
      if(j==i){ set(f,col(w[i]),b); work(); return; } if(!fill) return; int c=fresh(); if(c<0) return; set(f,col(w[i]),c); work(); } }
  int run(int N,const vector<W>&R,int L){ n=N;lim=L;full=false;alive=0;t.clear();p.clear();q.clear(); fresh();
    for(size_t a=0;a<t.size();a++){ if(rep(a)!=(int)a) continue; for(auto&w:R){ if(rep(a)!=(int)a) break; scan(a,w,true); if(full) return -1; }
      if(rep(a)==(int)a) for(int c=0;c<2*n;c++) if(t[a][c]<0){ int x=fresh(); if(x<0) return -1; set(a,c,x); work(); if(rep(a)!=(int)a) break; }
      if(alive==1&&a>0) { bool ok=true; for(int c=0;c<2*n;c++) if(t[0][c]<0) ok=false; if(ok){ for(auto&w:R) scan(0,w,true); if(alive==1) return 1; } } }
    return alive; } };

static int rankMod(vector<vector<long>> m,int nc,long P){ int r=0; for(int c=0;c<nc&&r<(int)m.size();c++){ int s=-1; for(size_t i=r;i<m.size();i++) if(((m[i][c]%P)+P)%P){s=i;break;} if(s<0) continue; swap(m[r],m[s]); long v=((m[r][c]%P)+P)%P,iv=1; for(long e=P-2,b=v;e;e>>=1,b=b*b%P) if(e&1) iv=iv*b%P; if(P==2) iv=1; for(auto&x:m[r]) x=((x%P)+P)%P*iv%P; for(size_t i=0;i<m.size();i++) if((int)i!=r){ long f=((m[i][c]%P)+P)%P; if(f) for(int d=0;d<nc;d++) m[i][d]=(((m[i][d]-f*m[r][d])%P)+P)%P; } r++; } return r; }

static int simplify(vector<W>&R,int N,size_t maxTotal){ // Tietze: remove a generator that occurs exactly once in some relator
  vector<bool> live(N+1,true); int n=N;
  while(true){ long bestc=1L<<60; int bi=-1,bx=0; vector<long> tot(N+1,0); size_t T=0; for(auto&w:R){ T+=w.size(); for(int x:w) tot[abs(x)]++; }
    for(size_t i=0;i<R.size();i++){ map<int,int> c; for(int x:R[i]) c[abs(x)]++; for(auto&p:c) if(p.second==1){ long cost=(tot[p.first]-1)*((long)R[i].size()-2)-(long)R[i].size(); if(cost<bestc){bestc=cost;bi=i;bx=p.first;} } }
    if(bi<0||(long)T+bestc>(long)maxTotal) break;
    W w=R[bi]; size_t a=0; while(abs(w[a])!=bx) a++; W rest(w.begin()+a+1,w.end()); rest.insert(rest.end(),w.begin(),w.begin()+a); W val=w[a]>0?inv(rest):rest; W vin=inv(val);
    vector<W> S; for(size_t i=0;i<R.size();i++) if((int)i!=bi){ W o; for(int x:R[i]){ if(x==bx) o=mul(o,val); else if(x==-bx) o=mul(o,vin); else { if(!o.empty()&&o.back()==-x) o.pop_back(); else o.push_back(x);} } o=cyc(o); if(!o.empty()) S.push_back(o); }
    sort(S.begin(),S.end(),[](const W&a,const W&b){return a.size()!=b.size()?a.size()<b.size():a<b;}); S.erase(unique(S.begin(),S.end()),S.end()); R=S; live[bx]=false; n--; }
  vector<int> id(N+1,0); int k=0; for(int i=1;i<=N;i++) if(live[i]) id[i]=++k; for(auto&w:R) for(int&x:w) x= x>0?id[x]:-id[-x]; return n; }

struct Fin{ string name; vector<vector<int>> el; vector<vector<short>> mu; vector<int> in; vector<int> reps;
  Fin(string nm,vector<vector<int>> g):name(nm){ int d=g[0].size(); vector<int> e(d); iota(e.begin(),e.end(),0); map<vector<int>,int> ix; ix[e]=0; el.push_back(e); auto pr=[&](const vector<int>&a,const vector<int>&b){ vector<int> c(d); for(int i=0;i<d;i++) c[i]=b[a[i]]; return c; };
    for(size_t i=0;i<el.size();i++) for(auto&x:g){ auto y=pr(el[i],x); if(!ix.count(y)){ ix[y]=el.size(); el.push_back(y);} } int n=el.size(); mu.assign(n,vector<short>(n)); in.assign(n,0); for(int i=0;i<n;i++)for(int j=0;j<n;j++){ mu[i][j]=ix[pr(el[i],el[j])]; if(mu[i][j]==0) in[i]=j; }
    vector<bool> s(n,false); for(int i=0;i<n;i++) if(!s[i]){ reps.push_back(i); for(int j=0;j<n;j++) s[mu[mu[in[j]][i]][j]]=true; } }
  bool quotient(const vector<W>&R,int n){ int G=el.size(); vector<int> v(n,0); vector<vector<const W*>> at(n+1); for(auto&w:R){ int m=0; for(int x:w) m=max(m,abs(x)); at[m].push_back(&w);} return rec(at,v,0,n,G,true); }
  bool rec(vector<vector<const W*>>&at,vector<int>&v,int i,int n,int G,bool triv){ if(i==n) return !triv; int cnt= triv?reps.size():G; for(int c=0;c<cnt;c++){ v[i]= triv?reps[c]:c; bool ok=true; for(auto w:at[i+1]){ int a=0; for(int x:*w) a=mu[a][x>0?v[x-1]:in[v[-x-1]]]; if(a){ok=false;break;} } if(ok&&rec(at,v,i+1,n,G,triv&&v[i]==0)) return true; } return false; } };

static void selftest(){ TC T; auto show=[&](const char*n,int N,vector<W> R,int L){ int o=T.run(N,R,L); vector<W> S=R; int m=simplify(S,N,2000); int o2=m?T.run(m,S,L):1; printf("self-test %s: order %d, after simplifying %d generators, order %d\n",n,o,m,o2); };
  show("A5 (60)",2,{{1,1},{2,2,2},{1,2,1,2,1,2,1,2,1,2}},5000); show("binary icosahedral (120)",2,{{1,1,1,1,1,-2,-1,-2,-1},{2,2,2,-2,-1,-2,-1}},20000);
  show("trivial AK(2)",2,{{1,1,-2,-2,-2},{1,2,1,-2,-1,-2}},50000); show("Higman 3 trivial",3,{{1,2,-1,-2,-2},{2,3,-2,-3,-3},{3,1,-3,-1,-1}},100000); show("Q8 (8)",2,{{1,1,-2,-2},{1,2,-1,2}},500); }
static Fin*A5,*L7;
static void setupFinite(){ A5=new Fin("A5",{{1,2,3,4,0},{1,2,0,3,4}}); L7=new Fin("PSL(2,7)",{{1,2,3,4,5,6,0},{0,2,1,6,4,5,3}}); printf("%s %zu, %s %zu\n",A5->name.c_str(),A5->el.size(),L7->name.c_str(),L7->el.size()); }

// wide family: 1 to 3 crossed bars with psi in SL2(Z), 5 to 7 caps
static long nComb=0,nClass=0,nConf=0,cH=0,nTry=0,cT=0,cFin=0,cA5=0,cL7=0,cUnk=0,cWide=0,cLong=0; static map<int,int> orders,gens; static map<string,long> okBy,trBy; static int LIM=30000,TRIES=4; static int CT=0;
static vector<pair<int,int>> PSI[6]; // per bar: list of (which twist, exponent)
static W cuffW(int piece,int type,int i){ int g=piece*4+type*2; if(i<2) return {g+i+1}; return {-(g+2),-(g+1)}; }
static W fib(int s){ return cuffW(s/6,(s/3)%2,s%3); }
static W cuf(int s,int r){ return cuffW(s/6,1-(s/3)%2,r); }
static int odd3(int a,int b,int c){ return !((b==(a+1)%3)&&(c==(b+1)%3)); }
static W sub2(const W&w,const W&a,const W&b){ W o; for(int x:w) o=mul(o, abs(x)==1?(x>0?a:inv(a)):(x>0?b:inv(b))); return o; }
// images of al (letter 1) and be (letter 2) under the product of twists; both twists fix [al,be]
static void psiImages(int i,W&a,W&b){ a={1};b={2}; for(auto&t:PSI[i]){ W a1={1},b1={2}; if(t.first==0) b1=mul({2},pw({1},t.second)); else a1=mul({1},pw({2},t.second)); W na=sub2(a,a1,b1),nb=sub2(b,a1,b1); a=na;b=nb; } }
// generators: 1..8 pieces, 9..13 bars without the tree bar, then one letter be for every crossed bar
static int present(Conf&C,vector<W>&R,const vector<array<int,2>>&ell){
  R.clear(); for(int a=0;a<2;a++)for(int i=0;i<2;i++)for(int j=0;j<2;j++){ W x=cuffW(a,0,i),y=cuffW(a,1,j); R.push_back(mul(mul(x,y),mul(inv(x),inv(y)))); }
  W L[36]; int g=8; int nb=13;
  for(int i=0;i<6;i++){ Bar&b=C.b[i]; W t; if(i!=CT) t={++g}; W ti=inv(t); int e=b.eps; W f=fib(b.s),f2=fib(b.s2);
    R.push_back(mul(mul(f,t),mul(pw(f2,-e),ti)));
    if(!b.cross){ W gr[3]; if(e==1&&!odd3(b.pi[0],b.pi[1],b.pi[2])) gr[2]=cuf(b.s2,b.pi[1]); if(e==-1&&odd3(b.pi[0],b.pi[1],b.pi[2])) gr[2]=inv(cuf(b.s2,b.pi[1]));
      for(int r=0;r<3;r++){ W y=mul(mul(gr[r],mul(pw(cuf(b.s2,b.pi[r]),-e),pw(f2,e*C.k[C.edge[3*b.s+r]]))),inv(gr[r])); R.push_back(mul(inv(cuf(b.s,r)),mul(mul(t,y),ti))); L[3*b.s+r]=mul(t,gr[r]); L[C.mate[3*b.s+r]]=inv(L[3*b.s+r]); }
    } else { W A=cuf(b.s,b.p),B={++nb}; int k=C.k[C.edge[3*b.s+b.p]],k2=C.k[C.edge[3*b.s2+b.p2]]; W pa,pb; psiImages(i,pa,pb); W Pa=sub2(pa,A,B),Pb=sub2(pb,A,B);
      auto con=[&](const W&w){ return mul(mul(t,w),ti); };
      R.push_back(mul(mul(f,B),mul(inv(f),inv(B))));
      R.push_back(mul(inv(cuf(b.s,b.q)),mul(mul(mul(B,inv(A)),inv(B)),pw(f,k))));
      W X2=pw(Pb,e); // x'_{p'} = psi(be^e), x'_{q'} = psi(al) x'_{p'}^-1 psi(al)^-1 f'^{k'}
      R.push_back(mul(inv(con(cuf(b.s2,b.p2))),X2));
      R.push_back(mul(inv(con(cuf(b.s2,b.q2))),mul(mul(mul(Pa,inv(X2)),inv(Pa)),pw(f,e*k2))));
      L[3*b.s+b.p]=inv(B); L[3*b.s+b.q]=B; L[3*b.s2+b.p2]=mul(mul(ti,inv(Pa)),t); L[3*b.s2+b.q2]=mul(mul(ti,Pa),t);
      W g1= odd3(b.u,b.p,b.q)?inv(A):W(), g2; if(e==1) g2= odd3(b.u2,b.p2,b.q2)?inv(Pb):W(); else g2= odd3(b.u2,b.p2,b.q2)?W():inv(Pb);
      L[3*b.s+b.u]=mul(mul(g1,inv(g2)),t); L[3*b.s2+b.u2]=inv(L[3*b.s+b.u]); }
  }
  for(int j=0;j<C.nc;j++){ W w; for(int h:C.poly[j]) w=mul(w,L[h]); int h=C.poly[j][0]; w=mul(w,mul(pw(fib(h/3),ell[j][0]),pw(cuf(h/3,h%3),ell[j][1]))); R.push_back(w); }
  vector<W> S; for(auto&w:R){ W c=cyc(w); if(!c.empty()) S.push_back(c); } sort(S.begin(),S.end(),[](const W&a,const W&b){return a.size()<b.size();}); R=S; return nb; }
static bool h1zero(const vector<W>&R,int N){ vector<vector<long>> m; for(auto&w:R){ vector<long> r(N,0); for(int x:w) r[abs(x)-1]+= x>0?1:-1; m.push_back(r);} for(long P:{2L,3L,5L,7L,11L,13L,17L,19L,23L}) if(rankMod(m,N,P)<N) return false; return true; }
static void printBars(Conf&C,const vector<array<int,2>>&ell){
  for(int i=0;i<6;i++){ Bar&b=C.b[i]; if(!b.cross) printf("  bar %d %d %d%d%d e%d k%d,%d,%d\n",b.s,b.s2,b.pi[0],b.pi[1],b.pi[2],b.eps,C.k[C.edge[3*b.s]],C.k[C.edge[3*b.s+1]],C.k[C.edge[3*b.s+2]]);
    else { printf("  crossed %d:%d%d%d %d:%d%d%d e%d k%d,%d,%d psi",b.s,b.u,b.p,b.q,b.s2,b.u2,b.p2,b.q2,b.eps,C.k[C.edge[3*b.s+b.u]],C.k[C.edge[3*b.s+b.p]],C.k[C.edge[3*b.s2+b.p2]]); for(auto&t:PSI[i]) printf("%c%d",t.first?'b':'a',t.second); printf("\n"); } }
  printf("  caps"); for(int j=0;j<C.nc;j++) printf(" %d:%d:r%d:%d,%d",C.poly[j][0],(int)C.poly[j].size(),C.r[j],ell[j][0],ell[j][1]); printf("\n"); }
static string kind(Conf&C){ int nx=0; for(int i=0;i<6;i++) nx+=C.b[i].cross; return "x"+to_string(nx)+"c"+to_string(C.nc); }
static int foundN=0;
static void tryConf(Conf&C){ nConf++;
  for(int y=0;y<3;y++){ for(int i=0;i<6;i++){ PSI[i].clear(); if(C.b[i].cross){ int n= y==0?0:1+R(3); int w=R(2); for(int z=0;z<n;z++){ int x=1+R(2); PSI[i].push_back({w,R(2)?x:-x}); w^=1; } } }
    vector<array<int,2>> ell(C.nc,{0,0}); vector<W> Rl; int N=present(C,Rl,ell);
    for(int z=0;z<TRIES;z++){ if(z) for(auto&l:ell) l={(int)(rng()%3)-1,(int)(rng()%3)-1}; present(C,Rl,ell); if(!h1zero(Rl,N)) continue; cH++; okBy[kind(C)]++;
      vector<W> S=Rl; int n=simplify(S,N,3000); gens[n]++; nTry++; int o=1; size_t len=0; for(auto&w:S) len+=w.size(); if(len>6000){cLong++;continue;}
      if(n>0){ if(n<=4){ if(A5->quotient(S,n)){cA5++;continue;} if(n<=3&&L7->quotient(S,n)){cL7++;continue;} } else cWide++; TC T; o=T.run(n,S,LIM); }
      if(o==1){ cT++; trBy[kind(C)]++; if(++foundN<=400){ printf("CONF trivial gens %d\n",n); printBars(C,ell); fflush(stdout);} }
      else if(o>1){ cFin++; orders[o]++; }
      else { cUnk++; if(cUnk<=2){ printf("CONF unknown gens %d\n",n); printBars(C,ell); fflush(stdout);} if(cUnk%997==1){ printf("UNKNOWN gens %d, %zu relators, length %zu:",n,S.size(),len); for(size_t i=0;i<S.size()&&i<5;i++){ printf(" "); for(int x:S[i]) printf("%c",x>0?'a'+x-1:'A'-x-1); } printf("\n"); fflush(stdout);} } } } }
static void assignK(Conf&C,int j,int*sum,int*left,long&budget){
  if(budget<=0) return;
  if(j==C.nc){ if(!vectorsOK(C)) return; budget--; tryConf(C); return; }
  auto&P=C.poly[j]; auto it=fans.find({(int)P.size(),C.r[j]}); if(it==fans.end()) return;
  auto&F=it->second; if(F.empty()) return; int off=R(F.size());
  for(size_t z=0;z<F.size()&&budget>0;z++){ auto&k=F[(z+off)%F.size()];
    int s2[6],l2[6]; copy(sum,sum+6,s2); copy(left,left+6,l2); bool ok=true;
    for(size_t i=0;i<P.size();i++){ int e=C.edge[P[i]]; C.k[e]=k[i]; s2[e/3]+=k[i]; l2[e/3]--; }
    for(int b=0;b<6;b++) if((l2[b]==0&&s2[b]!=0)||abs(s2[b])>3*l2[b]) ok=false;
    if(ok) assignK(C,j+1,s2,l2,budget); } }
static bool buildTempl(Conf&C,int&nx){
  int a=R(2),ty=R(2),q3=R(3),p=(q3+1)%3,q=(q3+2)%3; nx=1+R(3); int is[3]={0,1,2}; shuffle(is,is+3,rng);
  vector<int> freeS; for(int s=0;s<12;s++) freeS.push_back(s); auto take=[&](int s){ auto it=find(freeS.begin(),freeS.end(),s); if(it==freeS.end()) return false; freeS.erase(it); return true; };
  int sp=a*6+(1-ty)*3+p,sq=a*6+(1-ty)*3+q; take(sp); take(sq); vector<Bar> cr,od; Bar z; z.cross=false; z.eps=1; z.s=sp; z.s2=sq; for(int x=0;x<3;x++) z.pi[x]=x; if(nx==1&&R(2)){ int u=(is[0]+1)%3,w=(is[0]+2)%3; z.pi[u]=w; z.pi[w]=u; } od.push_back(z);
  for(int m=0;m<nx;m++){ int s=a*6+ty*3+is[m]; if(!take(s)) { nx=m; break; } Bar b; b.cross=true; b.eps=1; b.s=s; b.u=q3; b.p=p; b.q=q; if(R(2)) swap(b.p,b.q); int o=freeS[R(freeS.size())]; take(o); b.s2=o; int d[3]={0,1,2}; shuffle(d,d+3,rng); b.u2=d[0]; b.p2=d[1]; b.q2=d[2]; cr.push_back(b); }
  if(cr.empty()) return false; shuffle(freeS.begin(),freeS.end(),rng); for(size_t i=0;i+1<freeS.size();i+=2){ Bar b; b.cross=false; b.eps=1; b.s=freeS[i]; b.s2=freeS[i+1]; int d[3]={0,1,2}; shuffle(d,d+3,rng); for(int x=0;x<3;x++) b.pi[x]=d[x]; od.push_back(b); }
  nx=cr.size(); int e=0,i=0; auto m=[&](int h,int g){C.mate[h]=g;C.mate[g]=h;C.edge[h]=C.edge[g]=e++;};
  for(auto&b:cr){ C.b[i++]=b; m(3*b.s+b.u,3*b.s2+b.u2); m(3*b.s+b.p,3*b.s+b.q); m(3*b.s2+b.p2,3*b.s2+b.q2); }
  for(auto&b:od){ C.b[i++]=b; for(int x=0;x<3;x++) m(3*b.s+x,3*b.s2+b.pi[x]); } if(i!=6) return false;
  for(int h=0;h<36;h++) if(C.mate[h]==other(h)) return false;
  fill(C.cap,C.cap+36,-1); C.poly.clear(); C.nc=0; for(int h=0;h<36;h++) if(C.cap[h]<0){ vector<int> P; int g=h; do{ P.push_back(g); C.cap[g]=C.nc; C.cap[C.mate[g]]=C.nc; g=other(C.mate[g]); }while(g!=h); C.poly.push_back(P); C.nc++; if(C.nc>7) return false; }
  for(int j=0;j<nx;j++){ Bar&b=C.b[j]; if(C.poly[C.cap[3*b.s+b.p]].size()!=2&&C.poly[C.cap[3*b.s2+b.p2]].size()!=2) return false; } return C.nc>=5; }
int main(int c,char**v){
  rng.seed(atoll(v[1])); double T=atof(v[2]); TRIES=atoi(v[3]); LIM=atoi(v[4]); auto t0=chrono::steady_clock::now(); setupFinite(); selftest(); buildFans(8,3);
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){
    Conf C; int nx; if(!buildTempl(C,nx)) continue; int nc=C.nc; if(nc!=nx+3&&nc!=nx+4) continue; if(nc<5) continue;
    vector<int> uf(nc); iota(uf.begin(),uf.end(),0); auto fd=[&](int x){while(uf[x]!=x)x=uf[x];return x;}; bool ok=true;
    for(int i=0;i<nx;i++){ Bar&b=C.b[i]; int x=fd(C.cap[3*b.s+b.p]),y=fd(C.cap[3*b.s2+b.p2]); if(x==y){ok=false;break;} uf[x]=y; }
    if(!ok) continue; for(auto&P:C.poly) if(P.size()<2||P.size()>8) ok=false; if(!ok) continue;
    CT=-1; for(int i=0;i<6;i++) if(C.b[i].s/6!=C.b[i].s2/6){CT=i;break;} if(CT<0) continue; nComb++;
    vector<int> r(nc,1); vector<vector<int>> good;
    while(true){ int s=accumulate(r.begin(),r.end(),0); if(s==9){ vector<int> S(nc,0); for(int j=0;j<nc;j++) S[fd(j)]+=r[j]; bool g=true; for(int j=0;j<nc;j++){ if(fd(j)==j&&(S[j]<2||S[j]>3)) g=false; if(!fans.count({(int)C.poly[j].size(),r[j]})) g=false; } if(g) good.push_back(r); } int i=0; while(i<nc&&r[i]==3){r[i]=1;i++;} if(i==nc)break; r[i]++; }
    if(good.empty()) continue; nClass++; shuffle(good.begin(),good.end(),rng);
    for(size_t gi=0;gi<good.size()&&gi<4;gi++){ copy(good[gi].begin(),good[gi].end(),C.r);
      for(int m0=R(64),m=0;m<64;m++){ int mm=(m+m0)%64; for(int i=0;i<6;i++){ C.b[i].eps=(mm>>i&1)?-1:1; for(int z=0;z<3;z++) C.eps[3*i+z]=C.b[i].eps; if(C.b[i].cross) C.eps[3*i+1]=C.eps[3*i+2]=1; }
        bool sg=true; for(int j=0;j<nc;j++){ int x=1; for(int h:C.poly[j]) x*=-C.eps[C.edge[h]]; if(x!=((C.r[j]%2)?-1:1)) sg=false; } if(!sg) continue;
        int sum[6]={0,0,0,0,0,0},left[6]={3,3,3,3,3,3}; long budget=6; assignK(C,0,sum,left,budget); break; } }
  }
  printf("done: types %ld, with turning numbers %ld, gluings %ld, H1=0 %ld: trivial %ld, finite %ld, onto A5 %ld, onto PSL(2,7) %ld, unknown %ld, too long %ld, more than 4 generators %ld\n",nComb,nClass,nConf,cH,cT,cFin,cA5,cL7,cUnk,cLong,cWide);
  for(auto&o:okBy) printf(" %s: H1=0 %ld, trivial %ld\n",o.first.c_str(),o.second,trBy[o.first]); for(auto&o:orders) printf(" order %d: %d\n",o.first,o.second); for(auto&g:gens) printf(" %d generators: %d\n",g.first,g.second);
}
