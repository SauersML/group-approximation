// Evidence for the folding step. Reflections r_i. Start: direct sum of rigid triples rho_t in dimension 3 (r1r2r3 has eigenvalues -e^{it} twice, -e^{-2it} once),
// with or without one copy of the character (-1,-1,-1). Look for a nearby triple with the SAME product u that is irreducible.
// Matrices are {r,i}: Float64Array, row major. Gauss-Newton with minimal norm steps (Tikhonov 1e-13).
let seed=+process.argv[2]||1; const rnd=()=>{seed=(seed*48271)%2147483647;return seed/2147483647}, g=()=>Math.sqrt(-2*Math.log(rnd()))*Math.cos(2*Math.PI*rnd());
const Z=n=>({n,r:new Float64Array(n*n),i:new Float64Array(n*n)}), I=n=>{const A=Z(n);for(let k=0;k<n;k++)A.r[k*n+k]=1;return A};
const mul=(A,B)=>{const n=A.n,C=Z(n);for(let a=0;a<n;a++)for(let k=0;k<n;k++){const x=A.r[a*n+k],y=A.i[a*n+k];if(x||y)for(let b=0;b<n;b++){const p=B.r[k*n+b],q=B.i[k*n+b];C.r[a*n+b]+=x*p-y*q;C.i[a*n+b]+=x*q+y*p}}return C};
const adj=A=>{const n=A.n,C=Z(n);for(let a=0;a<n;a++)for(let b=0;b<n;b++){C.r[a*n+b]=A.r[b*n+a];C.i[a*n+b]=-A.i[b*n+a]}return C};
const lin=(A,s,B,t)=>{const C=Z(A.n);for(let k=0;k<C.r.length;k++){C.r[k]=s*A.r[k]+t*B.r[k];C.i[k]=s*A.i[k]+t*B.i[k]}return C}, nrm=A=>{let s=0;for(let k=0;k<A.r.length;k++)s+=A.r[k]**2+A.i[k]**2;return Math.sqrt(s)};
const tI=A=>{const C=Z(A.n);for(let k=0;k<A.r.length;k++){C.r[k]=-A.i[k];C.i[k]=A.r[k]}return C};
const ex=H=>{let m=0;while(nrm(H)/2**m>.1)m++;const X=tI(lin(H,2**-m,H,0));let S=I(H.n),T=I(H.n);for(let k=1;k<14;k++){T=lin(mul(T,X),1/k,T,0);S=lin(S,1,T,1)}while(m--)S=mul(S,S);return S};
const conj=(V,A)=>mul(mul(V,A),adj(V));
function triple(phi){const c=Math.cos(phi/2),a=Math.sqrt(1-c*c),gr=c*Math.cos(phi/2),gi=-c*Math.sin(phi/2),yr=(c-c*gr)/a,yi=-c*gi/a;
 const e=[[[1,0],[0,0],[0,0]],[[c,0],[a,0],[0,0]],[[gr,gi],[yr,yi],[Math.sqrt(1-gr*gr-gi*gi-yr*yr-yi*yi),0]]];
 return e.map(v=>{const R=I(3);for(let x=0;x<3;x++)for(let y=0;y<3;y++){R.r[x*3+y]-=2*(v[x][0]*v[y][0]+v[x][1]*v[y][1]);R.i[x*3+y]-=2*(v[x][1]*v[y][0]-v[x][0]*v[y][1])}return R})}
const sum=L=>{const n=L.reduce((s,a)=>s+a.n,0),M=Z(n);let k=0;for(const a of L){for(let x=0;x<a.n;x++)for(let y=0;y<a.n;y++){M.r[(k+x)*n+k+y]=a.r[x*a.n+y];M.i[(k+x)*n+k+y]=a.i[x*a.n+y]}k+=a.n}return M};
function solve(M,b){const n=b.length;for(let c=0;c<n;c++){let p=c;for(let r=c;r<n;r++)if(Math.abs(M[r][c])>Math.abs(M[p][c]))p=r;[M[c],M[p]]=[M[p],M[c]];[b[c],b[p]]=[b[p],b[c]];for(let r=c+1;r<n;r++){const f=M[r][c]/M[c][c];if(f){for(let k=c;k<n;k++)M[r][k]-=f*M[c][k];b[r]-=f*b[c]}}}for(let c=n-1;c>=0;c--){for(let k=c+1;k<n;k++)b[c]-=M[c][k]*b[k];b[c]/=M[c][c]}return b}
function eig(A){const n=A.length;for(let s=0;s<14;s++){let o=0;for(let p=0;p<n;p++)for(let q=p+1;q<n;q++){const h=A[p][q];o+=h*h;if(Math.abs(h)<1e-16)continue;const th=(A[q][q]-A[p][p])/(2*h),t=(th>=0?1:-1)/(Math.abs(th)+Math.sqrt(th*th+1)),c=1/Math.sqrt(t*t+1),z=t*c;for(let k=0;k<n;k++){const x=A[k][p],y=A[k][q];A[k][p]=c*x-z*y;A[k][q]=z*x+c*y}for(let k=0;k<n;k++){const x=A[p][k],y=A[q][k];A[p][k]=c*x-z*y;A[q][k]=z*x+c*y}}if(o<1e-24)break}return A.map((r,i)=>r[i]).sort((a,b)=>a-b)}
function basis(n){const L=[];for(let a=0;a<n;a++)for(let b=a;b<n;b++){const E=Z(n);E.r[a*n+b]=E.r[b*n+a]=a==b?1:Math.SQRT1_2;L.push(E);if(a<b){const F=Z(n);F.i[a*n+b]=Math.SQRT1_2;F.i[b*n+a]=-Math.SQRT1_2;L.push(F)}}return L}
function commutant(R){const n=R[0].n,B=basis(n),V=B.map(b=>R.flatMap(r=>{const c=lin(mul(b,r),1,mul(r,b),-1);return[...c.r,...c.i]}));return eig(V.map(v=>V.map(w=>{let s=0;for(let k=0;k<v.length;k++)s+=v[k]*w[k];return s}))).slice(0,5).map(x=>Math.sqrt(Math.max(x,0)).toFixed(5))}
function run(ts,extra,eps){const T=ts.map(t=>triple(Math.PI+t)),m1=lin(I(1),-1,I(1),0),R=[0,1,2].map(i=>sum([...T.map(t=>t[i]),...(extra?[m1]:[])])),n=R[0].n,u=mul(mul(R[0],R[1]),R[2]),B=basis(n);
 const rh=()=>{let H=Z(n);for(const b of B)H=lin(H,1,b,g());return lin(H,eps/nrm(H),H,0)};let S=R.map(r=>conj(ex(rh()),r)),k,e;
 for(k=0;k<60;k++){const E=lin(mul(mul(S[0],S[1]),S[2]),1,u,-1);e=nrm(E);if(e<1e-12)break;const d=(X,M)=>tI(lin(mul(X,M),1,mul(M,X),-1)),s12=mul(S[1],S[2]),s01=mul(S[0],S[1]);
  const J=[];for(const b of B)J.push(mul(d(b,S[0]),s12));for(const b of B)J.push(mul(mul(S[0],d(b,S[1])),S[2]));for(const b of B)J.push(mul(s01,d(b,S[2])));
  const m=2*n*n,rows=J.map(j=>[...j.r,...j.i]),M=Array.from({length:m},(_,a)=>{const r=new Float64Array(m);for(const j of rows){const f=j[a];if(f)for(let c=0;c<m;c++)r[c]+=f*j[c]}r[a]+=1e-13;return r}),y=solve(M,[...E.r,...E.i].map(x=>-x));
  const x=rows.map(j=>{let s=0;for(let c=0;c<m;c++)s+=j[c]*y[c];return s}),nx=Math.hypot(...x),f=Math.min(1,.3/nx);
  S=S.map((r,i)=>{let H=Z(n);B.forEach((b,j)=>{H=lin(H,1,b,f*x[i*B.length+j])});return conj(ex(H),r)})}
 console.log("t="+ts,extra?"with character":"without       ","dim",n,"steps",k,"error",e.toExponential(1),"moved (HS)",Math.max(...S.map((s,i)=>nrm(lin(s,1,R[i],-1)))).toFixed(3),"commutant singular values",commutant(S).join(" "))}
for(const ts of [[.5,.9]])for(const x of [true,false])run(ts,x,.25);
