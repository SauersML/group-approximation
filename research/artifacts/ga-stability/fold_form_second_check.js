// complex matrices {n,m,re,im}
function M(n,m){return{n,m,re:new Float64Array(n*m),im:new Float64Array(n*m)}}
function id(n){const a=M(n,n);for(let i=0;i<n;i++)a.re[i*n+i]=1;return a}
function mul(a,b){const c=M(a.n,b.m);for(let i=0;i<a.n;i++)for(let k=0;k<a.m;k++){const x=a.re[i*a.m+k],y=a.im[i*a.m+k];if(x===0&&y===0)continue;for(let j=0;j<b.m;j++){const u=b.re[k*b.m+j],w=b.im[k*b.m+j];c.re[i*b.m+j]+=x*u-y*w;c.im[i*b.m+j]+=x*w+y*u}}return c}
function lin(s,a,t,b){const c=M(a.n,a.m);for(let i=0;i<c.re.length;i++){c.re[i]=s*a.re[i]+t*b.re[i];c.im[i]=s*a.im[i]+t*b.im[i]}return c}
const add=(a,b)=>lin(1,a,1,b),sub=(a,b)=>lin(1,a,-1,b),sc=(s,a)=>lin(s,a,0,a);
function I(s,a){const c=M(a.n,a.m);for(let i=0;i<c.re.length;i++){c.re[i]=-s*a.im[i];c.im[i]=s*a.re[i]}return c} // i*s*a
function adj(a){const c=M(a.m,a.n);for(let i=0;i<a.n;i++)for(let j=0;j<a.m;j++){c.re[j*a.n+i]=a.re[i*a.m+j];c.im[j*a.n+i]=-a.im[i*a.m+j]}return c}
function ip(a,b){let s=0;for(let i=0;i<a.re.length;i++)s+=a.re[i]*b.re[i]+a.im[i]*b.im[i];return s}
const nrm=a=>Math.sqrt(ip(a,a));
const con=(a,x,b)=>mul(mul(a,x),b);
function dsum(...L){let n=L.reduce((s,a)=>s+a.n,0),c=M(n,n),o=0;for(const a of L){for(let i=0;i<a.n;i++)for(let j=0;j<a.n;j++){c.re[(o+i)*n+o+j]=a.re[i*a.n+j];c.im[(o+i)*n+o+j]=a.im[i*a.n+j]}o+=a.n}return c}
function kron(a,b){const c=M(a.n*b.n,a.m*b.m);for(let i=0;i<a.n;i++)for(let j=0;j<a.m;j++)for(let k=0;k<b.n;k++)for(let l=0;l<b.m;l++)c.re[(i*b.n+k)*c.m+j*b.m+l]=a.re[i*a.m+j]*b.re[k*b.m+l];return c}
let sd=12345;function rnd(){sd=(sd*1103515245+12345)%2147483648;return sd/2147483648}
const gs=()=>Math.sqrt(-2*Math.log(rnd()+1e-12))*Math.cos(6.283185307*rnd());
// real symmetric Jacobi
function eig(A,n){const V=new Float64Array(n*n);for(let i=0;i<n;i++)V[i*n+i]=1;A=Float64Array.from(A);for(let sw=0;sw<30;sw++){let off=0,dg=0;for(let i=0;i<n;i++){dg+=A[i*n+i]**2;for(let j=i+1;j<n;j++)off+=A[i*n+j]**2}if(off<1e-26*(dg+1e-300))break;for(let p=0;p<n;p++)for(let q=p+1;q<n;q++){const g=A[p*n+q];if(Math.abs(g)<1e-18)continue;const th=(A[q*n+q]-A[p*n+p])/(2*g),t=(th>=0?1:-1)/(Math.abs(th)+Math.sqrt(th*th+1)),c=1/Math.sqrt(t*t+1),s=t*c;for(let k=0;k<n;k++){const x=A[k*n+p],y=A[k*n+q];A[k*n+p]=c*x-s*y;A[k*n+q]=s*x+c*y}for(let k=0;k<n;k++){const x=A[p*n+k],y=A[q*n+k];A[p*n+k]=c*x-s*y;A[q*n+k]=s*x+c*y}for(let k=0;k<n;k++){const x=V[k*n+p],y=V[k*n+q];V[k*n+p]=c*x-s*y;V[k*n+q]=s*x+c*y}}}
 const o=[...Array(n).keys()].sort((a,b)=>A[a*n+a]-A[b*n+b]);return{w:o.map(i=>A[i*n+i]),v:o.map(i=>{const u=new Float64Array(n);for(let k=0;k<n;k++)u[k]=V[k*n+i];return u})}}
// z_{s,f}, m=2
const X=M(2,2);X.re[0]=1;X.re[3]=-1;const Y=M(2,2);Y.re[1]=Y.re[2]=1;const E=id(2);const k3=(a,b,c)=>kron(a,kron(b,c));
function cutW(a){const ix=[0,3,5,6],c=M(4,4);for(let i=0;i<4;i++)for(let j=0;j<4;j++)c.re[i*4+j]=a.re[ix[i]*8+ix[j]];
 for(const i of ix)for(let j=0;j<8;j++)if(!ix.includes(j)&&Math.abs(a.re[i*8+j])>1e-12)throw"W not invariant";return c}
function Z(s,f,t){return[cutW(k3(X,E,E)),sc(s,id(4)),cutW(add(sc(Math.cos(f),k3(X,E,X)),sc(Math.sin(f),k3(Y,Y,E)))),cutW(add(sc(Math.cos(t),k3(X,X,E)),sc(Math.sin(t),k3(Y,E,Y))))]}
function randRefl(d,k){ // reflection with -1 space of dim k (k=1): 1-2pp*
 const u=M(d,1);for(let i=0;i<d;i++){u.re[i]=gs();u.im[i]=gs()}const n=nrm(u);return sub(id(d),sc(2/(n*n),mul(u,adj(u))))}
function Rind(d,sg){const r1=sc(sg[0],randRefl(d)),r2=sc(sg[1],randRefl(d)),r3=sc(sg[2],randRefl(d));const sw=kron(Y,id(d));
 const s1=dsum(r1,r1),s2=dsum(r2,r2),s3=dsum(r3,con(r2,r3,r2));const x1=sw,x0=mul(s1,x1),x2=mul(x1,s2),x3=mul(x2,s3);return{x:[x0,x1,x2,x3],a:kron(X,id(d))}}
function chk(x){let e=0;const n=x[0].n;for(let j=0;j<x.length;j++){e+=nrm(sub(mul(x[j],x[j]),id(n)))+nrm(sub(x[j],adj(x[j])));if(j+1<x.length)e+=nrm(sub(mul(x[j],x[j+1]),mul(x[j+1],x[j])))}return e}
function commut(x){const n=x[0].n,N=n*n,B=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++){const h=M(n,n);if(i==j)h.re[i*n+i]=1;else h.re[i*n+j]=h.re[j*n+i]=Math.SQRT1_2;B.push(h);if(i!=j){const g=M(n,n);g.im[i*n+j]=Math.SQRT1_2;g.im[j*n+i]=-Math.SQRT1_2;B.push(g)}}
 const L=B.map(b=>x.map(q=>sub(mul(q,b),mul(b,q))));const A=new Float64Array(N*N);for(let i=0;i<N;i++)for(let j=i;j<N;j++){let s=0;for(let k=0;k<x.length;k++)s+=ip(L[i][k],L[j][k]);A[i*N+j]=A[j*N+i]=s}return eig(A,N).w}
// block calculus: v=[v1,v2], blocks k x 4
const T=(r,z,j,g)=>con(r[j],g,z[j]);
function Fb(r,z,j,g){const a=T(r,z,j,g),b=T(r,z,j+1,g),c=T(r,z,j,b);return sc(.25,add(sub(sub(g,a),b),c))}
function Kbasis(r,z){const k=r[0].n,N=2*k*4*2;const vecs=[];const zero=M(k,4);const L=[];
 for(let i=0;i<N;i++){const v=[M(k,4),M(k,4)];const b=i>>1,w=b<k*4?0:1,e=b%(k*4);if(i&1)v[w].im[e]=1;else v[w].re[e]=1;const f=[zero,v[0],v[1],zero];
  const out=[add(v[0],T(r,z,1,v[0])),add(v[1],T(r,z,2,v[1]))];for(let j=0;j<3;j++)out.push(Fb(r,z,j,sub(f[j],f[j+1])));L.push(out)}
 const A=new Float64Array(N*N);for(let i=0;i<N;i++)for(let j=i;j<N;j++){let s=0;for(let q=0;q<5;q++)s+=ip(L[i][q],L[j][q]);A[i*N+j]=A[j*N+i]=s}
 const e=eig(A,N),B=[];for(let i=0;i<N;i++)if(e.w[i]<1e-9){const v=[M(k,4),M(k,4)];for(let q=0;q<N;q++){const b=q>>1,w=b<k*4?0:1,c=b%(k*4);if(q&1)v[w].im[c]=e.v[i][q];else v[w].re[c]=e.v[i][q]}B.push(v)}
 return B}
function dimPred(r,z){const tr=a=>{let s=0;for(let i=0;i<a.n;i++)s+=a.re[i*a.n+i];return s};const k=r[0].n;let d=0;
 for(const j of[1,2])d+=(4*k-tr(r[j])*tr(z[j]))/2;
 for(const j of[0,1,2])d-=(4*k-tr(r[j])*tr(z[j])-tr(r[j+1])*tr(z[j+1])+tr(mul(r[j],r[j+1]))*tr(mul(z[j],z[j+1])))/4;return 2*d}
function aprime(R,z,v){const r=R.x,zero=M(r[0].n,4),f=[zero,v[0],v[1],zero];const a=[];for(let j=0;j<3;j++){const g=add(sc(.5,f[j]),sc(.25,add(f[j+1],T(r,z,j,f[j+1]))));
  const e=nrm(sub(f[j],sub(g,T(r,z,j,g))))+nrm(sub(f[j+1],sub(g,T(r,z,j+1,g))));if(e>1e-7)throw"g_j wrong "+e;a.push(I(-1,mul(R.a,g)))}return a}
function Qmat(R,z,B){const n=B.length,A=new Float64Array(n*n);const ap=B.map(v=>aprime(R,z,v));for(let i=0;i<n;i++)for(let j=0;j<n;j++)A[i*n+j]=2*(ip(sub(ap[i][1],ap[i][0]),B[j][0])+ip(sub(ap[i][2],ap[i][1]),B[j][1]));return A}
function expi(v){let t=id(v.n),s=id(v.n);for(let k=1;k<30;k++){t=I(1/k,mul(t,v));s=add(s,t)}return s}
function logi(U){const e=sub(U,id(U.n));let p=e,s=e;for(let k=2;k<12;k++){p=mul(p,e);s=lin(1,s,(k%2?1:-1)/k,p)}return I(-1,s)}
function full(b,k){const n=k+b.m,c=M(n,n);for(let i=0;i<k;i++)for(let j=0;j<b.m;j++){const x=b.re[i*b.m+j],y=b.im[i*b.m+j];c.re[i*n+k+j]=x;c.im[i*n+k+j]=y;c.re[(k+j)*n+i]=x;c.im[(k+j)*n+i]=-y}return c}
function Gdirect(R,z,v,p){const k=R.a.n,TT=R.x.map((x,j)=>dsum(x,z[j])),a=dsum(R.a,M(4,4));let q=TT.slice();for(const j of[1,2])q[j]=mul(expi(sc(p,full(v[j-1],k))),TT[j]);let s=0;for(let j=0;j<3;j++){const u=mul(q[j],q[j+1]);s+=ip(a,logi(mul(u,u)))}return s}
function sig(w){return`+${w.filter(x=>x>1e-7).length} -${w.filter(x=>x<-1e-7).length} 0:${w.filter(x=>Math.abs(x)<=1e-7).length} min|.|=${Math.min(...w.map(Math.abs)).toExponential(2)}`}
const t=1.0;
function angles(x){const u=mul(x[0],x[3]);const h=sc(.5,add(u,adj(u)));const n=h.n,A=new Float64Array(4*n*n);for(let i=0;i<n;i++)for(let j=0;j<n;j++){A[i*2*n+j]=A[(i+n)*2*n+j+n]=h.re[i*n+j];A[i*2*n+j+n]=-h.im[i*n+j];A[(i+n)*2*n+j]=h.im[i*n+j]}return eig(A,2*n).w.filter((_,i)=>i%4==0).map(c=>Math.acos(Math.max(-1,Math.min(1,c))).toFixed(3))}
const good={1:[],'-1':[]};
for(const s of[1,-1])for(const f of[0,.4,Math.PI/4,Math.PI/2]){const z=Z(s,f,t);const w=commut(z);console.log('z',s,f.toFixed(2),'err',chk(z).toExponential(1),'commutant dim',w.filter(x=>x<1e-9).length,'angles',angles(z).join(' '))}
for(const[d,sg]of[[2,[1,1,1]],[2,[1,1,1]],[3,[1,1,1]],[3,[1,1,-1]],[3,[-1,1,1]],[3,[1,-1,1]]]){const R=Rind(d,sg);const w=commut(R.x);console.log('r dim',2*d,sg.join(),'err',chk(R.x).toExponential(1),'second commutant ev',w[1].toFixed(4),'angles',angles(R.x).join(' '));
 for(const s of[1,-1]){const row=[];for(const f of[0,.4,Math.PI/4,1.2,Math.PI/2]){const z=Z(s,f,t),B=Kbasis(R.x,z);const pd=Math.round(dimPred(R.x,z));if(!B.length){row.push('K=0 pred '+pd);continue}const A=Qmat(R,z,B);let asym=0;const n=B.length;for(let i=0;i<n;i++)for(let j=0;j<n;j++)asym=Math.max(asym,Math.abs(A[i*n+j]-A[j*n+i]));
   // independent check of (2.1) on a random vector
   const c=B.map(()=>gs());const v=[M(2*d,4),M(2*d,4)];B.forEach((b,i)=>{v[0]=lin(1,v[0],c[i],b[0]);v[1]=lin(1,v[1],c[i],b[1])});let q=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)q+=c[i]*c[j]*A[i*n+j];const p=2e-3,qd=(Gdirect(R,z,v,p)+Gdirect(R,z,v,-p))/(2*p*p);
   const e=eig(A,n);row.push(sig(e.w)+` dim ${n}/${pd} asym ${asym.toExponential(0)} Q ${q.toFixed(4)} vs ${qd.toFixed(4)}`);
   if(f==Math.PI/4&&e.w[0]<-1e-7&&e.w[n-1]>1e-7){const u=[0,1].map(h=>{let s=M(2*d,4);for(let i=0;i<n;i++)s=lin(1,s,e.v[n-1][i]/Math.sqrt(e.w[n-1])+e.v[0][i]/Math.sqrt(-e.w[0]),B[i][h]);return s});const l=Math.hypot(nrm(u[0]),nrm(u[1]));good[s].push({R,v:u.map(x=>sc(1/l,x))})}}
  console.log('  s',s);row.forEach(x=>console.log('     ',x))}}
// folding
function fold(L,s,p,useNull=true){const z=Z(s,Math.PI/4,t);const TT=[0,1,2,3].map(j=>dsum(...L.map(o=>o.R.x[j]),z[j]));const D=TT[0].n;let q=TT.slice();
 for(const j of[1,2]){const k=M(D,D);let o=0;for(const l of L){const b=l.v[j-1];for(let i=0;i<b.n;i++)for(let c=0;c<4;c++){const x=b.re[i*4+c],y=b.im[i*4+c],C=D-4+c;k.re[(o+i)*D+C]=x;k.im[(o+i)*D+C]=y;k.re[C*D+o+i]=x;k.im[C*D+o+i]=-y}o+=b.n}q[j]=mul(expi(sc(p,k)),TT[j])}
 const H=[];for(let i=0;i<D;i++)for(let j=i;j<D;j++){const h=M(D,D);if(i==j)h.re[i*D+i]=1;else h.re[i*D+j]=h.re[j*D+i]=Math.SQRT1_2;H.push(h);if(i!=j){const g=M(D,D);g.im[i*D+j]=Math.SQRT1_2;g.im[j*D+i]=-Math.SQRT1_2;H.push(g)}}
 const start=q.slice();let res;const cm=(a,b)=>sub(mul(a,b),mul(b,a));
 for(let it=0;it<8;it++){const r=[0,1,2].map(j=>cm(q[j],q[j+1]));res=Math.hypot(...r.map(nrm));if(res<1e-12)break;const J=[],dl=[];for(const j of[1,2])for(const h of H){const d=sc(.5,sub(h,con(q[j],h,q[j])));const dq=I(1,mul(d,q[j]));J.push([j,cm(q[j-1],dq),cm(dq,q[j+1])]);dl.push(d)}
  const n=J.length,A=new Float64Array(n*(n+1));const get=(e,b)=>b==e[0]-1?e[1]:b==e[0]?e[2]:null;for(let i=0;i<n;i++){for(let j=i;j<n;j++){let s=0;for(let b=0;b<3;b++){const x=get(J[i],b),y=get(J[j],b);if(x&&y)s+=ip(x,y)}A[i*(n+1)+j]=A[j*(n+1)+i]=s}A[i*(n+1)+i]+=1e-9;let s=0;for(let b=0;b<3;b++){const x=get(J[i],b);if(x)s-=ip(x,r[b])}A[i*(n+1)+n]=s}
  const W=n+1;for(let c=0;c<n;c++){let pv=c;for(let i=c+1;i<n;i++)if(Math.abs(A[i*W+c])>Math.abs(A[pv*W+c]))pv=i;if(pv!=c)for(let k=c;k<W;k++){const x=A[c*W+k];A[c*W+k]=A[pv*W+k];A[pv*W+k]=x}for(let i=c+1;i<n;i++){const m=A[i*W+c]/A[c*W+c];if(m)for(let k=c;k<W;k++)A[i*W+k]-=m*A[c*W+k]}}
  const x=new Float64Array(n);for(let i=n-1;i>=0;i--){let s=A[i*W+n];for(let k=i+1;k<n;k++)s-=A[i*W+k]*x[k];x[i]=s/A[i*W+i]}
  const hs=H.length;for(const j of[1,2]){let d=M(D,D);for(let i=0;i<hs;i++)d=lin(1,d,x[(j-1)*hs+i],dl[(j-1)*hs+i]);q[j]=mul(expi(d),q[j])}}
 const w=commut(q);console.log('fold s',s,'pieces',L.map(l=>l.R.a.n).join('+'),'D',D,'p',p,'residual',res.toExponential(1),'dist to T',Math.hypot(...q.map((a,j)=>nrm(sub(a,TT[j])))).toFixed(4),'correction',Math.hypot(...q.map((a,j)=>nrm(sub(a,start[j])))).toExponential(2),'chk',chk(q).toExponential(1),'commutant ev',w[0].toExponential(1),w[1].toExponential(2))}
for(const s of[1,-1]){console.log('good for s',s,good[s].length);if(good[s].length){fold(good[s].slice(0,1),s,.05);fold(good[s].slice(0,1),s,.025)}if(good[s].length>1){fold(good[s].slice(0,2),s,.05);fold(good[s].slice(0,2),s,.025)}}
