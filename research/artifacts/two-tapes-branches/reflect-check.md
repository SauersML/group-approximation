# Independent audit: reflected paths and mixture transfer

**Verdict.** I find no error in §3 of `quantum-race.md`. Here is a finite-error version and two stress tests. This is an audit of the channel implication, not verification of the group presentation or charts.

Use the note's notation. Write $S=S_Y$, $D=S_{Y^3}$, $T=S_Z$, $M=(S+T)/2$ and

$$\delta_k=U_k(Y,Y)-U_k(Y,Y^3),\qquad \gamma_k=\tfrac12[U_k(Y,Y)+U_k(Y,Z)]-U_k(Y,(Y+Z)/2).$$

Both differences are nonnegative at each scale, though $U_k(Y,Y)$ need not be $1/2$. Only the reciprocal-symmetric average has that value. Thus (4) and (8) force both errors to vanish at every fixed positive rational, by division by its fixed positive mass.

## Reflected path bound

For every $k>1$ I obtain

$$p_k=\sum_{x\ge ka}\tau(E_aE_x)\le\sqrt2\,(k^{-1/2}+2\sqrt{\delta_k}).\tag{A}$$

Choose spectral entries $v_i=v_i^*$ with $\|v_i\|_2^2=x_i$; they are scaled, not unit vectors. The adjoint channel has Choi state $JSJ$ for $J(u)=u^*$, and the fixed vectors of this conjugation on each invariant eigenspace form a real Hilbert space whose complexification is the eigenspace.

For the ordered calculation of the Jensen remainder use $F_0=f_c(S_0),F_j=f_c(S_j)$ and $B_j=F_0V_j-V_jF_j$. In $\sum B_j(S_j+c)B_j^*$ the four terms sum to

$$F_0(S_0+c)F_0-F_0S_0-S_0F_0+\sum V_jg_c(S_j)V_j^*.$$

There is no interchange of any $V_j$ and $F_j$. With $V_{lj}=L_{v_l v_j}$ we have both $\sum VV^*=I$ and $\sum V^*W_aV=W_a$ (left and right multiplication commute). Weighting by $W_a$, tracing and retaining $S$ rather than $cI$ in the remainder gives, for $u_{lji}=v_l v_j v_i$,

$$\sum_{a,l,j,i}\|W_a^{1/2}(f_{ka}(D)-f_{ka}(x_i))u_{lji}\|_2^2\le\delta_k.$$

In the opposite description truncate the **leftmost** entry. For $S_{\le a}=\sum_{x_l\le a}|v_l\rangle\langle v_l|$ the frame operator of all $u_{lji}$ with $x_l\le a$ is

$$\sum_{j,i}R_{v_jv_i} S_{\le a}R_{v_jv_i}^*\le aI.$$

Indeed $R_bR_b^*=R_{b^*b}$ and $\sum_{ji}(v_jv_i)^*v_jv_i=I$. Sandwich by $W_a^{1/2}f_{ka}(D)$ and its adjoint, then sum traces. The squared norm of the truncated filtered family is at most $\sum_a a\operatorname{Tr} W_a f_{ka}(D)^2\le 1/(4k)$ by scalar calculus, $\sum W_a=I$ and $\operatorname{Tr}D=1$. No step uses $[W_a,D]=0$. Restrict also to $x_i\ge ka$ and compare the families by the direct-sum triangle inequality. Since $f_{ka}(x_i)\ge1/2$, the unfiltered restricted squared mass is at most $(k^{-1/2}+2\sqrt{\delta_k})^2$.

Now $\|W_a^{1/2}u\|_2^2=\tau(u^*uE_a)=\sum_{x_h=a}\|u v_h\|_2^2$. For non-Hermitian entries this last formula would naturally involve $v_h^*$, not $v_h$. Thus the probability of $x_l\le x_h,\ x_i\ge kx_h$ under the four-entry law is bounded as above. The law has mass one by the Kraus identities and is reversal invariant by taking the adjoint. Its individual weights can be written

$$\|v_l v_j v_i v_h\|_2^2=\tau((v_i v_h^2 v_i)(v_j v_l^2 v_j)).$$

Only cyclicity is used. Requiring both $x_i\ge kx_h$ and $x_j\ge kx_l$ gives mass $\tau(P^2)$ for $P=\sum_{x_i\ge kx_h}v_i v_h^2 v_i$. This is at least $\tau(P)^2=p_k^2$. Reversal preserves both conditions jointly and interchanges the two endpoint comparisons, so at least half the mass has $x_l\le x_h$ (ties help). This proves (A). Swapping $a,x$ in $\tau(E_aE_x)$ costs nothing. The mass outside $1/K\le x/a\le K$ is at most $2p_K$.

## Finite-scale gap transfer

With $c=sa$ retain $cI$ in the mixture remainder. The two Kraus weights are $1/2$ after squaring. The squared triangle inequality through $f_c(M)$ gives

$$\sum_a a\|W_a^{1/2}(f_{sa}(S)-f_{sa}(T))\|_{\rm HS}^2\le 4\gamma_s/s.\tag{B}$$

Take $r=\sum_{s\in F}b_s f_s$ as in the note with relative error $\epsilon\in(0,1)$ on $[1/K,K]$ and $0\le r\le\sqrt{\cdot}$ everywhere. Such sums are one-sided globally: on each subinterval $[u,v]$ use $f_v(t)$ times $2(\sqrt v-\sqrt u)/\pi$; the omitted tails below the first endpoint $u_0$ and above the last $v_0$ together cost at most $2(\sqrt{u_0}+K/\sqrt{v_0})/\pi$ on the compact range. Refine inside fixed rational endpoints. Define

$$e=(1-\epsilon)^2(1-2p_K)_+,\qquad h=2\sum_{s\in F} b_s\sqrt{\gamma_s/s}.$$

Then

$$\|S-T\|_1\le 2\left[\sqrt{1-e}+h+\sqrt{1-(\sqrt e-h)_+^2}\right].\tag{C}$$

Indeed, in the notation of §3, $f_s(B/a)=f_{sa}(B)$, so (B) and Minkowski give $\|\mathcal R(S)-\mathcal R(T)\|\le h$. Also $\|\mathcal R(S)\|^2\ge e$ because for $\Pi_x$ the spectral projector of $S$,

$$x\operatorname{Tr}(W_a\Pi_x)=\sum_{i:x_i=x}\tau(v_i^*v_i E_a)=\tau(E_x E_a).$$

There is no multiplicity or extra factor of $d$ here. For any state $B$, writing $A=\sqrt B$, $C_a=\sqrt a\,r(B/a)$, the scalar estimate $(A-C_a)^2\le A^2-C_a^2$ holds by joint calculus of **these two functions of $B$**. Its weighted trace with $W_a$ bounds the residual at that index by cyclicity; no operator monotonicity of squaring is applied to noncommuting operators. Summing yields $\|\mathcal V(B)-\mathcal R(B)\|^2\le 1-\|\mathcal R(B)\|^2$. Now $\|\mathcal R(T)\|\ge(\sqrt e-h)_+$, and $\|\mathcal V(S)-\mathcal V(T)\|=\|\sqrt S-\sqrt T\|_{\rm HS}$ exactly. The triangle inequality and factoring $S-T=\sqrt S(\sqrt S-\sqrt T)+(\sqrt S-\sqrt T)\sqrt T$ prove (C). First fix rational $K$, $\epsilon,F$ and take sequence limits, then let $K$ grow and $\epsilon$ shrink. Large coefficients and tiny fixed atom weights pose no problem in this order.

## Counterexample attempts

* **Noncommuting effects.** Take Pauli matrices $X,Z$, $F_1=(I+Z)/4$, $F_2=(I+X)/3$, $F_3=I-F_1-F_2$, and $v_i=\sqrt{F_i}\otimes\sigma_i$ with three distinct orthogonal Hermitian Pauli matrices. The $F_i$ are positive rank one ($F_3$ has eigenvalues $0,5/6$), the $v_i$ are orthogonal, and the scales are $1/4,1/3,5/12$. The effects $F_i\otimes I$ do not commute, and even $W_{1/4}$ fails to preserve the $1/3$ eigenspace of $S$. At $k=3/2$ the only qualifying pair is $(i,h)=(3,1)$. Here $P=\sqrt{F_3}F_1\sqrt{F_3}\otimes I$ has nonzero eigenvalue $\operatorname{Tr}_2(F_3 F_1)=1/12$ with multiplicity two (ordinary matrix trace). Thus $p=1/24$ and the joint event has mass $1/288=2p^2$, not $p^2$; all endpoints tie. This refutes independence but is consistent with the lower bound. The check is algebraic.
* **Disjoint supports on many scales.** There is a counterexample to dropping the self-race/tightness input, even if all mixture gaps vanish uniformly in scale. In sufficiently many qubits take two disjoint sets of orthogonal Hermitian Pauli strings, each grouped into blocks $r=1,\ldots,n$ of $2^r$ strings. In either set scale each entry in block $r$ by $\sqrt{x_r}$ with $x_r=2^{-r}/n$. These give self-adjoint bistochastic $Y,Z$, scalar effects $I/n$ at each scale, and orthogonal Choi supports, so $\|S-T\|_1=2$. The mixture halves each eigenvalue and doubles its multiplicity. Consequently

  $$\gamma_k=n^{-2}\sum_{r,s=1}^n \frac{z_{rs}}{(1+z_{rs})(2+z_{rs})},\qquad z_{rs}=2^{s-r}/k.$$

  Each summand is at most $\min(z_{rs},1/z_{rs})$, giving $\gamma_k\le 4/n$ by two geometric sums. Yet $p_K\to 1/2$ for every fixed $K>1$, so (A) forbids (4). This example tests the necessity of local scale control rather than contradicting §3.
* **Other shortcuts rejected.** A scalar spectral coupling through the intermediate product would generally insert noncommuting spectral projections and $W_a$ into the same trace, with no manifest positivity. Likewise small $W_a$-weighted error for a single resolvent does not directly propagate to powers by ordinary telescoping: a left factor can move the error into the measured subspace. Neither shortcut is used. The proof works with positive frame sums and a fixed finite linear combination of shifted resolvents.

I see no need to assume that $Z$ is self-adjoint, that its own spectrum is tight, or that dimensions, multiplicities or scale counts are bounded.
