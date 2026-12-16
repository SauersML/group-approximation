// numerical test of the path heat flow with fixed ends, and of the rotation step
let seed=12345; function rnd(){seed=(seed*1103515245+12345)%2147483648; return seed/2147483648;}
function gs(){return Math.sqrt(-2*Math.log(rnd()+1e-12))*Math.cos(2*Math.PI*rnd());}
const Z=d=>({d,r:new Float64Array(d*d),i:new Float64Array(d*d)});
const I=d=>{const m=Z(d);for(let a=0;a<d;a++)m.r[a*d+a]=1;return m;};
function mul(A,B){const d=A.d,C=Z(d);for(let a=0;a<d;a++)for(let k=0;k<d;k++){const x=A.r[a*d+k],y=A.i[a*d+k];if(x===0&&y===0)continue;for(let b=0;b<d;b++){const u=B.r[k*d+b],v=B.i[k*d+b];C.r[a*d+b]+=x*u-y*v;C.i[a*d+b]+=x*v+y*u;}}return C;}
function lin(...t){const d=t[0][1].d,C=Z(d);for(const [c,A] of t)for(let n=0;n<d*d;n++){C.r[n]+=c*A.r[n];C.i[n]+=c*A.i[n];}return C;}
function itimes(A,c){const C=Z(A.d);for(let n=0;n<A.r.length;n++){C.r[n]=-c*A.i[n];C.i[n]=c*A.r[n];}return C;}
function adj(A){const d=A.d,C=Z(d);for(let a=0;a<d;a++)for(let b=0;b<d;b++){C.r[a*d+b]=A.r[b*d+a];C.i[a*d+b]=-A.i[b*d+a];}return C;}
function n2(A){let s=0;for(let n=0;n<A.r.length;n++)s+=A.r[n]**2+A.i[n]**2;return Math.sqrt(s/A.d);}
function op(A){const d=A.d;let P=mul(adj(A),A),l=0;let t=n2(P);if(t===0)return 0;let sc=1;for(let k=0;k<12;k++){const q=n2(P);l+=Math.log(q)*sc;P=lin([1/q,P]);P=mul(P,P);sc/=2;}l+=Math.log(n2(P)*1)*sc;return Math.exp(l/2);}
function ip(A,B){let s=0;for(let n=0;n<A.r.length;n++)s+=A.r[n]*B.r[n]+A.i[n]*B.i[n];return s/A.d;}
function herm(d){const A=Z(d);for(let a=0;a<d;a++)for(let b=a;b<d;b++){const x=gs(),y=a===b?0:gs();A.r[a*d+b]=x;A.i[a*d+b]=y;A.r[b*d+a]=x;A.i[b*d+a]=-y;}return A;}
function inv(A){const d=A.d,M=lin([1,A]),R=I(d);const sw=(X,p,q)=>{for(let b=0;b<d;b++)for(const f of['r','i']){const t=X[f][p*d+b];X[f][p*d+b]=X[f][q*d+b];X[f][q*d+b]=t;}};
 for(let c=0;c<d;c++){let p=c,best=-1;for(let a=c;a<d;a++){const v=M.r[a*d+c]**2+M.i[a*d+c]**2;if(v>best){best=v;p=a;}}if(p!==c){sw(M,p,c);sw(R,p,c);}
 const x=M.r[c*d+c]/best,y=-M.i[c*d+c]/best;for(const X of[M,R])for(let b=0;b<d;b++){const u=X.r[c*d+b],v=X.i[c*d+b];X.r[c*d+b]=u*x-v*y;X.i[c*d+b]=u*y+v*x;}
 for(let a=0;a<d;a++)if(a!==c){const p=M.r[a*d+c],q=M.i[a*d+c];for(const X of[M,R])for(let b=0;b<d;b++){const u=X.r[c*d+b],v=X.i[c*d+b];X.r[a*d+b]-=u*p-v*q;X.i[a*d+b]-=u*q+v*p;}}}return R;}
function sgn(H){let X=H;for(let k=0;k<60;k++){const Y=lin([.5,X],[.5,inv(X)]);const e=n2(lin([1,X],[-1,Y]));X=Y;if(e<1e-15)break;}return lin([.5,X],[.5,adj(X)]);}
function expi(A){let k=0,q=n2(A)*Math.sqrt(A.d);while(q>0.5){q/=2;k++;}const B=itimes(A,2**-k);let S=I(A.d),t=I(A.d);for(let n=1;n<22;n++){t=lin([1/n,mul(t,B)]);S=lin([1,S],[1,t]);}for(;k>0;k--)S=mul(S,S);return S;}
function logX(h){// -i log h, h near 1, via atanh series
 const d=h.d,one=I(d),W=mul(lin([1,h],[-1,one]),inv(lin([1,h],[1,one])));const W2=mul(W,W);let t=W,S=Z(d);for(let n=0;n<60;n++){S=lin([1,S],[2/(2*n+1),t]);t=mul(t,W2);}const X=itimes(S,-1);return lin([.5,X],[.5,adj(X)]);}
const con=(T,x)=>mul(mul(T,x),T);
const comm=(A,B)=>lin([1,mul(A,B)],[-1,mul(B,A)]);
function F(T,S,z){return lin([.25,z],[-.25,con(T,z)],[-.25,con(S,z)],[.125,con(T,con(S,z))],[.125,con(S,con(T,z))]);}
function Lap(T,z){const m=z.length-1,f=z.map((x,j)=>F(T[j],T[j+1],x));return z.map((x,j)=>{const nb=[];if(j>0)nb.push(f[j-1]);if(j<m)nb.push(f[j+1]);const s=lin(...nb.map(y=>[1,y]));return lin([2*nb.length,x],[-2,F(T[j],T[j+1],s)]);});}
function defs(T){let a=0,b=0;for(let j=0;j+1<T.length;j++){const c=comm(T[j],T[j+1]);a=Math.max(a,op(c));b=Math.max(b,n2(c));}return[a,b];}
// smallest value of sum_j ||T_j x - s x T_j||^2 on unit x (trace 0 if s=1), by power iteration
function gap(T,s,only){const d=T[0].d,J=only||T.map((_,j)=>j),n=J.length;let x=Z(d);for(let k=0;k<d*d;k++){x.r[k]=gs();x.i[k]=gs();}let mu=0;for(let k=0;k<1500;k++){if(s===1){let a=0,b=0;for(let q=0;q<d;q++){a+=x.r[q*d+q]/d;b+=x.i[q*d+q]/d;}for(let q=0;q<d;q++){x.r[q*d+q]-=a;x.i[q*d+q]-=b;}}x=lin([1/n2(x),x]);const y=lin([2*n,x],...J.map(j=>[2*s,con(T[j],x)]));mu=ip(x,y);x=y;}return 4*n-mu;}
function randPath(m,d){const T=[sgn(herm(d))];for(let j=0;j<=m;j++){const H=herm(d);T.push(sgn(lin([1,H],[1,con(T[j],H)])));}return T;}
function perturb(T,e){return T.map(t=>{const u=expi(lin([e,herm(t.d)]));return mul(mul(u,t),adj(u));});}
const mx=(z,f)=>Math.max(...z.map(f));
function step(T,t0){const m=T.length-2;const X=[];for(let j=0;j<=m;j++){const p=mul(T[j],T[j+1]);X.push(logX(mul(p,p)));}
 let y=X,z=X.map(x=>Z(x.d));const dt=.5;let maxo=0;const n=Math.round(t0/dt);
 for(let k=0;k<n;k++){let t=y,Y=y,ZZ=y.map(a=>lin([dt,a]));for(let q=1;q<26;q++){t=Lap(T,t).map(a=>lin([-dt/q,a]));Y=Y.map((a,j)=>lin([1,a],[1,t[j]]));ZZ=ZZ.map((a,j)=>lin([1,a],[dt/(q+1),t[j]]));}
  z=z.map((a,j)=>lin([1,a],[1,ZZ[j]]));y=Y;maxo=Math.max(maxo,mx(y,op)/mx(X,op));}
 const res=mx(z,()=>0)||0;const Lz=Lap(T,z);const lin_err=mx(Lz.map((a,j)=>lin([1,a],[-1,X[j]],[1,y[j]])),n2);
 const e31=mx(z.map((a,j)=>lin([1,a],[-1,F(T[j],T[j+1],a)])),n2);
 const N=T.slice();for(let j=1;j<=m;j++){const u=lin([1,z[j-1]],[-1,z[j]]);const v=lin([.5,u],[-.5,con(T[j],u)]);const w=mul(expi(v),T[j]);N[j]=w;}
 let nl=0;for(let j=0;j<=m;j++){const p=mul(N[j],N[j+1]);nl=Math.max(nl,n2(lin([1,logX(mul(p,p))],[-1,y[j]])));}
 const refl=mx(N,w=>Math.max(n2(lin([1,w],[-1,adj(w)])),n2(lin([1,mul(w,w)],[-1,I(w.d)]))));
 return{N,X2:mx(X,n2),Xo:mx(X,op),y2:mx(y,n2),nl,e31,lin_err,refl,contr:maxo,z2:mx(z,n2)};}
const f=x=>x.toExponential(2);
function run(name,T,t0,steps){console.log(`\n== ${name}  d=${T[0].d} m=${T.length-2} t0=${t0}  def=${f(defs(T)[0])}  gapsum(s=1)=${f(gap(T,1))} gapsum(s=-1)=${f(gap(T,-1))}`);const T0=T;
 for(let k=0;k<steps;k++){const r=step(T,t0);T=r.N;const D=defs(T);console.log(`step ${k+1}: |X|2=${f(r.X2)} |y_t0|2=${f(r.y2)} |z|2=${f(r.z2)} |(1-F)z|2=${f(r.e31)} |X'-y|2=${f(r.nl)} ratio/|X|oo|X|2=${f(r.nl/(r.X2*r.Xo+1e-300))} sup contraction=${r.contr.toFixed(4)} refl err=${f(r.refl)} -> def=${f(D[0])}`);}
 const m=T.length-2;console.log(`ends moved: ${f(n2(lin([1,T[0]],[-1,T0[0]])))} ${f(n2(lin([1,T[m+1]],[-1,T0[m+1]])))}; total inner change ${f(mx(T.map((a,j)=>lin([1,a],[-1,T0[j]])),op))}`);return T;}
module.exports={};
const part=process.argv[2];
function good(m,d,min){for(let k=0;k<60;k++){const T=randPath(m,d);const a=gap(T,1),b=gap(T,-1);if(Math.min(a,b)>min)return T;}throw 'none';}
if(part==='A'){
 let T=good(2,3,.25);run('near a representation, eps 3e-2',perturb(T,3e-2),60,4);run('same representation, eps 3e-3',perturb(T,3e-3),60,3);
 T=good(2,5,.12);run('m=2, d=5',perturb(T,1e-2),80,4);
 T=good(3,4,.12);run('m=3, d=4',perturb(T,1e-2),100,4);
 // control: no gap for s=-1; angles of reflections in the plane, ends not equal up to sign
 const R=a=>{const M=Z(2);M.r[0]=Math.cos(a);M.r[3]=-Math.cos(a);M.r[1]=M.r[2]=Math.sin(a);return M;};
 run('CONTROL without anticommutator gap',[R(0),R(.002),R(.013),R(.02)],60,3);
}
if(part==='B'){// rotation step: T = A+A (gap 0), e = 2-dim isotypic part of (T_0,T_2), L = C^4 x C^2
 const m=2;let A;for(;;){A=randPath(2,3);const W=mul(A[0],A[2]);let tr=W.r[0]+W.r[4]+W.r[8];if(Math.min(gap(A,1),gap(A,-1))>.25&&Math.abs(tr)<2.5&&Math.abs(Math.abs(tr)-1)>.3)break;}
 const ds=(X,Y)=>{const p=X.d,q=Y.d,M=Z(p+q);for(let a=0;a<p;a++)for(let b=0;b<p;b++){M.r[a*(p+q)+b]=X.r[a*p+b];M.i[a*(p+q)+b]=X.i[a*p+b];}for(let a=0;a<q;a++)for(let b=0;b<q;b++){M.r[(a+p)*(p+q)+b+p]=Y.r[a*q+b];M.i[(a+p)*(p+q)+b+p]=Y.i[a*q+b];}return M;};
 const u=expi(herm(6));let T=A.map(a=>mul(mul(u,ds(a,a)),adj(u)));
 // choose inner mirrors slightly perturbed, keep T_0,T_2 so that e commutes exactly
 const eps=+process.argv[3]||1e-4;{const p=perturb(T,eps);T=[T[0],p[1],T[2],p[3]];}
 // e: spectral projection of c=(W+W^*)/2, whose eigenvalues are +-1 (one-dim. part) and cos (two-dim. part)
 const W=mul(T[0],T[2]),c=lin([.5,W],[.5,adj(W)]);const c2=mul(c,c);// e=(1-c^2)/(1-cos^2)
 let tr=0;for(let a=0;a<6;a++)tr+=c2.r[a*7];const cos2=(tr-2)/4;const e=lin([1/(1-cos2),I(6)],[-1/(1-cos2),c2]);
 console.log('e projection err',f(n2(lin([1,mul(e,e)],[-1,e]))),'commutes',f(n2(comm(e,T[0]))),f(n2(comm(e,T[2]))),'trace',(()=>{let t=0;for(let a=0;a<6;a++)t+=e.r[a*7];return t.toFixed(6)})());
 // orthonormal basis b (6x4) of range e by Gram-Schmidt of columns
 const B=[];for(let q=0;q<6&&B.length<4;q++){let v=[];for(let a=0;a<6;a++)v.push([e.r[a*6+q],e.i[a*6+q]]);for(let rep=0;rep<2;rep++)for(const w of B){let x=0,y=0;for(let a=0;a<6;a++){x+=w[a][0]*v[a][0]+w[a][1]*v[a][1];y+=w[a][0]*v[a][1]-w[a][1]*v[a][0];}v=v.map((p,a)=>[p[0]-w[a][0]*x+w[a][1]*y,p[1]-w[a][0]*y-w[a][1]*x]);}const n=Math.sqrt(v.reduce((s,p)=>s+p[0]**2+p[1]**2,0));if(n>1e-6)B.push(v.map(p=>[p[0]/n,p[1]/n]));}
 const compress=M=>{const D=Z(4);for(let p=0;p<4;p++)for(let q=0;q<4;q++)for(let a=0;a<6;a++)for(let b=0;b<6;b++){const x=B[p][a][0],y=-B[p][a][1],g=M.r[a*6+b],h=M.i[a*6+b],s=B[q][b][0],t=B[q][b][1];const k=x*g-y*h,l=x*h+y*g;D.r[p*4+q]+=k*s-l*t;D.i[p*4+q]+=k*t+l*s;}return D;};
 const D0=compress(T[0]),D2=compress(T[2]);const s0=ds(D0,D0),s2=ds(D2,D2),s1=Z(8);for(let a=0;a<4;a++){s1.r[a*8+a+4]=1;s1.r[(a+4)*8+a]=1;}
 let s3,g1,g2;for(let k=0;k<80;k++){const H=herm(8);s3=sgn(lin([1,H],[1,con(s2,H)]));g1=gap([s0,s2,s3],1);g2=gap([s0,s2,s3],-1);if(Math.min(g1,g2)>.03)break;}
 console.log('gapsum of (s0,s2,s3) on L:',f(g1),f(g2));
 const V=Z(14);// v0-v0^*
 for(let p=0;p<4;p++)for(let a=0;a<6;a++){const x=B[p][a][0],y=B[p][a][1];V.r[(6+p)*14+a]=x;V.i[(6+p)*14+a]=-y;V.r[a*14+6+p]=-x;V.i[a*14+6+p]=-y;}
 const R=expi(itimes(V,-Math.PI/4));// exp(i*(-i)(pi/4)V)
 const s=[s0,s1,s2,s3],Tp=T.map((t,j)=>ds(t,s[j]));console.log('gapsum of T+s before rotation',f(gap(Tp,1)),f(gap(Tp,-1)));
 console.log('R commutes with T0+s0, T2+s2:',f(n2(comm(R,Tp[0]))),f(n2(comm(R,Tp[2]))));
 Tp[1]=mul(mul(R,Tp[1]),adj(R));console.log('def T, def T+:',f(defs(T)[0]),f(defs(Tp)[0]));
 run('after the rotation, then the flow',Tp,+process.argv[4]||300,3);
}
