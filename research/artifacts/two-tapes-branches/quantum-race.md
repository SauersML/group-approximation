# A quantum spectral race: reflected Kraus paths and a multiscale Jensen defect

**Proposed proof for adversarial review.** This is a positive result for general bistochastic channels. If correct, in combination with the cooling and charts of `quantum-cool.md` and §§1–2 of `two-tapes-atom-game.md`, it would exclude regular-trace unitary microstates of ordinary Brin $2V$. The conclusion is unexpectedly strong; check independently. No permutation or dimension bound is used.

Use many charts, finitely many at each precision. The row and column sets are convex. The atom sizes are Choi eigenvalues, but coupled via input effects, not independent size-biased samples. Replace pointwise refinement by Jensen monotonicity for left composition, and apply its near-equality statement on a length-four reflected Kraus path. This localizes scales enough to recover full Choi trace norm closeness. In the group application all side charts have a common reader, so we need no prediction composition lemma.

## 1. Payoff

Use $\tau=\operatorname{Tr}_d/d$, $\mathcal H=L^2(M_d,\tau)$, and $\operatorname{Tr}$ the ordinary trace on operators on $\mathcal H$. Write $L_v,R_v$ for left and right multiplication. Let $X=(X_i)$ have $\sum_i X_i^*X_i=\sum_i X_iX_i^*=I$. Its normalized Choi state is $S_X=\sum_i |X_i\rangle\langle X_i|$ of trace one. A product $YX$ has entries $Y_jX_i$; channel action is $\Phi_X(v)=\sum X_i v X_i^*$. A convex combination means mixture of states (concatenate lists scaled by square roots). All formulas depend only on states. In particular

$$S_{YX}=\sum_j L_{Y_j}S_X L_{Y_j}^*=\sum_i R_{X_i}S_Y R_{X_i}^*.$$

Both maps on states are bistochastic. For an input effect $e$, $\operatorname{Tr} R_e S_X=\tau(e)$.

Choose a spectral Kraus list $X_i=\sqrt{x_i}u_i$, where $u_i$ are orthonormal eigenvectors of $S_X$ with eigenvalues $x_i>0$. Its scale POVM on the input is

$$E_x^X=\sum_{i:x_i=x}X_i^*X_i.$$

It is intrinsic. Its trace is the size-biased eigenvalue law. Define $f_c(t)=t/(c+t)$ and $g_c(t)=tf_c(t)$ for $c>0$. For $k>0$ define

$$U_k(A,D)=\sum_{a,d}\tau(E_a^A E_d^D)\frac{d}{ka+d}=\sum_a\operatorname{Tr} W_a g_{ka}(S_D),\qquad W_a=R_{E_a^A}.$$

The coupling is a probability law even when effects do not commute. Average $U_k$ over any fixed probability law on the positive rationals giving positive weight to each and invariant under $k\mapsto1/k$; call this $U$. Then $U(A,D)+U(D,A)=1$. Simultaneous unitary conjugation preserves $U$.

Each $g_c(t)=t-c+c^2/(c+t)$ is operator convex. Consequently $U$ is convex in the second variable and concave in the first. For any bistochastic $Z$,

$$U_k(A,ZD)\le U_k(A,D).\tag{1}$$

Indeed the left multiplication map on states is unital and its trace adjoint fixes every $W_a$. For an exact defect formula suppose $S_0=\sum_j V_j S_j V_j^*$, $\sum_j V_j V_j^*=I$ on $\mathcal H$. Then

$$\sum_j V_j g_c(S_j) V_j^*-g_c(S_0)=\sum_j B_j(S_j+cI)B_j^*,\quad B_j=f_c(S_0)V_j-V_j f_c(S_j).\tag{2}$$

Expand using $f_c(t)(t+c)=t$. For (1) take $V_j=L_{Z_j}$, $S_j=S_D$. For mixtures take scalar $V_j=\sqrt{p_j}I$. A vanishing averaged Jensen gap forces a vanishing gap at each fixed rational $k$.

## 2. Uniform continuity even for small atoms

For fixed $A,k$ and $S=BB^*$ with $B$ any rectangular factor (e.g. a padded Kraus list viewed as columns), set $F(S)=\sum_a\operatorname{Tr} W_a g_{ka}(S)$. The derivative with respect to $S$ is represented by

$$G=I-\sum_a h_a(S)W_a h_a(S)=I-C,\qquad h_a(t)=ka/(ka+t).$$

This follows by differentiating the inverse. Although we lack a uniform operator norm bound on $C$, we have $\|C B\|_{\rm HS}^2\le8\operatorname{Tr} S$ (ordinary HS). Take a unit eigenvector $v$ with eigenvalue $x>0$. Then $\|1_{S\le x} C v\|\le2$. Indeed $h_a(y)=1-\int_0^y ka/(ka+t)^2\,dt$. The constant term after projection has norm at most one by $\sum W_a=I$. For $0<t<x$ the integrand projects by $1_{t\le S\le x}$ the vector $\sum_a h_a(x)ka/(ka+t)^2 W_a v$, of norm at most $1/x$ since each coefficient lies in $[0,1/x]$. Integrate. Now sum squared matrix entries of $C$ weighted by the column eigenvalue. Entries above that eigenvalue in row scale are bounded in total by the opposite triangle by Hermitian symmetry and swapping the weights. This proves the bound, including zero eigenvalues. Hence $\|GB\|_{\rm HS}\le(1+\sqrt8)\|B\|_{\rm HS}$. Interpolate factors linearly between two norm-one lists:

$$|U(A,D)-U(A,D_1)|\le 2(1+\sqrt8)\,\|B_D-B_{D_1}\|_{\rm HS}.\tag{3}$$

The interpolation need not preserve marginals. Taking positive square roots as factors gives continuity on each finite-dimensional state space, also in the first argument by symmetry. List HS distance uses normalized matrix HS on entries.

## 3. Rigidity of a self-race

Consider any sequence of bistochastic channels $Y$ self-adjoint as maps for the tracial inner product. Equivalently $S=S_Y$ is invariant under $v\mapsto v^*$ on $\mathcal H$. Choose a Hermitian spectral Kraus list $(v_i)$: each eigenspace has a real orthonormal basis for this conjugation, and we scale by the square roots of eigenvalues $x_i$. Write $E_a=E_a^Y$, $W_a=R_{E_a}$. Suppose

$$U(Y,Y^3)\ge\tfrac12-o(1).\tag{4}$$

### Reflected paths force comparable local scales

The laws $\tau(E_a E_x)$ have tight scale ratios:

$$\lim_{K\to\infty}\limsup\sum_{x\ge K a}\tau(E_a E_x)=0,\tag{5}$$

and likewise with $a,x$ interchanged by trace symmetry. The outer limit may use integers. The inner limit superior is along the given sequence.

Set $D=S_{Y^3}$. Apply (2) to the left multipliers $L_{v_l v_j}$ with the input states all $S$. By (1),(4) the defect tends to zero at each fixed positive rational $k$. Discard the nonnegative $kaI$ part of $S+kaI$ in (2), then use the spectral list for $S$. This gives

$$\sum_{a,i,j,l}\left\|W_a^{1/2}\big(f_{ka}(D)-f_{ka}(x_i)I\big)|v_l v_j v_i\rangle\right\|^2=o_k(1).\tag{6}$$

Here vectors are matrices and the norm is on $\mathcal H$. For each $a$ the sum of outer products of $|v_l v_j v_i\rangle$ with $x_l\le a$ is at most $a I$: start from the corresponding spectral truncation of $S$ and apply the unital right-multiplication map for $Y^2$. Consequently

$$\sum_{a,i,j,l:x_l\le a}\|W_a^{1/2} f_{ka}(D)|v_l v_j v_i\rangle\|^2\le\sum_a a\operatorname{Tr} W_a f_{ka}(D)^2\le1/(4k),$$

since $f_c(t)^2\le t/(4c)$ and $\sum_a W_a=I$. Restrict further to $x_i\ge ka$ so $f_{ka}(x_i)\ge1/2$. By (6) and triangle inequality in the sum of squares,

$$\sum_{a,i,j,l:x_i\ge ka,\ x_l\le a}\|W_a^{1/2}|v_l v_j v_i\rangle\|^2\le1/k+o_k(1).\tag{7}$$

The full law before restriction is the length-four path with weights $\|v_l v_j v_i v_h\|_2^2$, summed over $h$ of scale $a$, because $v_h$ is Hermitian. It is invariant under reversal. Set

$$P=\sum_{h,i:x_i\ge kx_h}v_i v_h^2 v_i,\qquad p=\tau(P)=\sum_{x\ge ka}\tau(E_a E_x).$$

The weight of paths with both $x_i\ge kx_h$ and $x_j\ge kx_l$ is $\tau(P^2)\ge p^2$, by cyclicity. At least half of it has $x_l\le x_h$ by reversal. This is a subevent in (7). Thus $\limsup p\le\sqrt{2/k}$, proving (5). No independence of the steps is used.

### From mixture defects to trace distance

Let $Z$ be any other bistochastic channel, $T=S_Z$, $M=(S+T)/2$. Suppose in addition to (4) that the mixture Jensen gap at the first argument $Y$ tends to zero:

$$\tfrac12[U(Y,Y)+U(Y,Z)]-U(Y,(Y+Z)/2)=o(1).\tag{8}$$

Then

$$\|S-T\|_1=o(1).\tag{9}$$

Indeed (2) for the mixture, keeping just $kaI$ and using triangle inequality through $f_{ka}(M)$, gives, for every fixed rational $k>0$,

$$\sum_a a\|W_a^{1/2}(f_{ka}(S)-f_{ka}(T))\|_{\rm HS}^2=o_k(1).\tag{10}$$

For any $K>1$, $\epsilon>0$ there is a finite positive linear combination $r(t)=\sum b_k f_k(t)$ at rational $k$ with $0\le r(t)\le\sqrt t$ everywhere and $r(t)\ge(1-\epsilon)\sqrt t$ on $[1/K,K]$. Use

$$\sqrt t=\pi^{-1}\int_0^\infty f_s(t)s^{-1/2}\,ds,$$

truncate to a compact interval with positive rational endpoints and take lower sums with right endpoint for $f_s$. Uniform approximation on the displayed compact follows from uniform tail bounds and continuity.

For any state $B$ consider two vectors in the direct sum of HS spaces indexed by $a$:

$$\mathcal V(B)=(W_a^{1/2}\sqrt B)_a,\qquad \mathcal R(B)=(W_a^{1/2}\sqrt a\,r(B/a))_a.$$

The first has norm one, the second at most one, and $\|\mathcal V(B)-\mathcal R(B)\|^2\le1-\|\mathcal R(B)\|^2$ by scalar functional calculus under the weighted trace. By (5), $\liminf\|\mathcal R(S)\|^2$ can be made arbitrarily close to one: the weights of the $x$-eigenvalues in the squared norm of $\mathcal V(S)$ at index $a$ are exactly $\tau(E_a E_x)$. By (10), for this fixed $r$, $\|\mathcal R(S)-\mathcal R(T)\|\to0$. Hence both reconstructed vectors have nearly full norm; triangle inequality gives $\|\sqrt S-\sqrt T\|_{\rm HS}=\|\mathcal V(S)-\mathcal V(T)\|\to0$. This implies (9) by Schatten Cauchy–Schwarz. No tightness hypothesis on $Z$ is required.

## 4. Minimax and the reader

Use the two sets of good **self-adjoint** bistochastic channels in `quantum-cool.md`, i.e. require in addition invariance of Choi state under $v\mapsto v^*$. They are compact convex nonempty: the squared energy is linear on Choi states, and identity qualifies. Self-adjoint targets approximated by good lists can always be approximated by good self-adjoint lists by averaging with the adjoint, with the same list error after duplicating and scaling the target as well.

By continuous convex-concave minimax and antisymmetry, for one orientation $(\mathcal A,\mathcal B)$ there is a **single** $X\in\mathcal A$ with $U(X,D)\ge1/2$ for every $D\in\mathcal B$. Reverse orientation and use the column strategy if the value is less than half.

Take $n+1$ charts indexed $0,1,\ldots,n$ as in the cooling note, for each orientation. Take $n\to\infty$ sufficiently slowly, by first fixing $n$, taking restoration distance sufficiently small, then requiring sufficiently precise microstates. More explicitly, on a hypothetical sequence choose a subsequence for each increasing $n$ so that for both orientations all products of at most three sibling labels (repetitions permitted) pull back to within $1/n$ in list norm of good lists for the other half, and all single siblings have reader commutator norm at most $1/n$ in the zeroth chart. The constants for finitely many charts may depend arbitrarily on $n$. This follows by exactly the same comparisons as for four charts: disjoint images of the opposite carrier, maximum over all distinct chart pairs, then a fixed cooling length for the chosen tolerance. Mixtures of these products inherit the same errors by concatenation and convexity. No hypothesis of independence from $X$ is needed.

Write $X_i=p_i X$ for $1\le i\le n$ (conjugation), $Y=n^{-1}\sum X_i$ as a channel mixture. In the zeroth chart put $Q=p_0 V$ for a good self-adjoint probe $V$ with a reader gap, for instance $(B,B^*)/\sqrt2$ with $B$ lifting the opposite mark. This is good by disjoint supports for small defect. The reader is $H=p_0 H_0$, where $H_0$ lifts its inverter. The mark and inverter identities give $\|[H,Q]\|_{\rm list}=\sqrt2+o(1)$ in regular trace models; $\|[H,Y]\|_{\rm list}=o(1)$ by the single sibling estimates. Here the list commutator norm is the square root of the sum of normalized squared HS norms over entries and is intrinsic to the channel.

For each of the following **self-adjoint channel targets**

$$D=Y^3,\quad Y^2,\quad Y Q Y,$$

we have $U(Y,D)\ge1/2-o(1)$. Indeed replace $Y$ in the target by the mixture omitting $X_i$ and renormalizing. The list error is $O(n^{-1/2})$: compare coefficients in the direct sum and telescope at most three bistochastic factors. The modified target is still self-adjoint, and its pullback by $p_i$ is approximable by a good self-adjoint channel in $\mathcal B$ as above. By minimax, invariance and (3), $U(X_i,D)\ge1/2-o(1)$ uniformly. Average and use concavity in the first slot. The same conclusion holds for the target $(Y^2+YQY)/2$ by the **same approximation argument**, not by convexity in the second slot.

This gives (4), and with $Z=QY$, (1) gives

$$1/2-o(1)\le U(Y,(Y^2+YQY)/2)\le U(Y,(Y+Z)/2)\le[U(Y,Y)+U(Y,Z)]/2\le1/2.$$

In particular (8) holds. Thus $\|S_Y-S_{QY}\|_1=o(1)$. But squared list commutator with $H$ is the expectation of $(L_H-R_H)^*(L_H-R_H)$, of norm at most four, in the Choi state. It must therefore vanish for $QY$ too. This contradicts

$$\|[H,QY]\|_{\rm list}\ge\|[H,Q]\|_{\rm list}-\|[H,Y]\|_{\rm list},$$

by the product rule and list isometries. This closes the reader transfer.

## Failed shortcuts and checks

* A pointwise coupling under which product atom sizes always decrease fails even for unital mixtures: equalizing two unequal probabilities increases some upper tails of the size-biased law. The input-effect coupling gives a convex inequality for left composition only; one cannot silently permute factors. The palindromic test $YQY$ avoids that.
* A single race scale does not directly give trace norm rigidity: the Jensen terms weight scales relative to the local distribution. Widely separated scales can hide a displacement. The shifted kernels and reflected four-step path force tightness before reconstructing square roots.
* Averaging charts in the second slot using convexity would yield the wrong direction. Test the entire leave-one-out mixture after pullback by convexity of the good sets, then use concavity in the first slot. One does not require uniformly short charts as $n$ grows.
* The probe $(I,B)/\sqrt2$ itself need not be self-adjoint; symmetrize with its adjoint, or use the pair above. Unlike the side products, the intermediate $Z=QY$ need not be self-adjoint; it is never used as a minimax opponent.
