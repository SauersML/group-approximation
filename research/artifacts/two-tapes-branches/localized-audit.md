# Audit: one test, one scale, one Jensen defect

**Verdict.** I find no gap in either version of `one-scale.md`, conditional on the preceding smoothing estimates in `two-tapes-choi-game.md`. The single-defect version works directly. A dimension-free bound **linear in the square root of the Jensen defect** follows by localizing with the modulus of the commutator instead of its square and testing against that same modulus in the last Cauchy–Schwarz inequality. This audit concerns the channel argument and its interface with §§3–5 and minimax, not a certification of the entire group theorem.

## Finite estimate

Let $Y$ be a bistochastic channel self-adjoint for the tracial inner product, and $H,B$ arbitrary unitaries. Use the conventions of §§2,4: normalized matrix HS norm, ordinary operator HS norm on $\mathcal H=L^2(M_d,\tau)$, and square-summed free indices. Put

$$Q=(B,B^*)/\sqrt2,\quad D_*=(Y^3+Y^2+YQY)/3,\quad \Delta=1/2-U_1(Y,D_*),$$
$$e=|[H,Y]|,\qquad b=|[B,Y]|,\qquad K=HB-BH,\qquad m=\|K\|_2.$$

Then $\Delta\ge0$ and

$$\boxed{m\le16\sqrt6\,\sqrt\Delta+(8+24\sqrt2)e+(8+16\sqrt2)b.}$$

In particular if both list commutators vanish, $\Delta\ge m^2/1536$. The constants are not optimized. The exponent cannot exceed $1/2$ even with $e=b=0$: take $Y=\mathrm{Id}$, $H$ swapping two coordinates and $B=\operatorname{diag}(e^{it},e^{-it})$. Then $m=2|\sin t|$ and the Choi eigenvalues of $D_*$ are $1-q,q$ with $q=\sin^2(t)/3$ (directions $I$ and $\operatorname{diag}(1,-1)$). Thus $\Delta=1/2-g_1(1-q)-g_1(q)=O(t^2)$.

### Extract both parts of one remainder

Write $S=S_Y$, $D=S_{D_*}$, $v_i=\sqrt{x_i}u_i$ a Hermitian spectral list with $x_i>0$. Such a list exists since $S$ commutes with the conjugation $v\mapsto v^*$. Set $a=x_h$ in each term indexed by $h$ and put

$$F_h(T)=\sqrt a\,R_{v_h}f_a(T),\quad F_h=F_h(S),\qquad A_h(z)=F_h(D)L_z-L_zF_h.$$

Let $r_0,r_+,r_-,t$ be the aggregate HS norms of $A_h(z)$ with unscaled lists $z=v_l,v_l B,v_l B^*,v_l v_j$, respectively. Let $s$ be the aggregate vector norm of

$$R_{v_h}(f_a(D)-f_a(x_i)I)w_{lji},\qquad w_{lji}=v_l v_j v_i.$$

Then

$$r_0^2+(r_+^2+r_-^2)/2+t^2+s^2\le3\Delta.\tag{1}$$

Indeed $D_*=ZY$ for $Z=(Y+YQ+Y^2)/3$. The difference between $U_1(Y,Y)$ and $U_1(Y,ZY)$ is exactly the remainder (2) of §4 traced against the weights and summed, since the trace adjoint of left composition fixes right multipliers. Split $S+aI$ in that remainder. The $aI$ term yields all four $A$ families since $\sum_{h:x_h=a}R_{v_h}^*R_{v_h}=W_a$ and right multiplication commutes with left multiplication. In the $S$ term use $S=\sum_i|v_i\rangle\langle v_i|$ and retain only the $Y^2$ family. The same $D$ occurs everywhere. Neither $S$ nor $D$ need commute with the weights.

For $r=\|[F,L_B]\|_{\rm HS}$ (summed over $h$), subtract $A_h(v_l)L_B$ from $A_h(v_l B)$ and use $\sum_l L_{v_l}^*L_{v_l}=I$ to get $r\le r_0+r_+$. Likewise $r\le r_0+r_-$ since commutation with a unitary and its inverse has the same HS cost. Therefore

$$r+s+t\le r_0+\sqrt{(r_+^2+r_-^2)/2}+s+t\le\sqrt{12\Delta}.\tag{2}$$

### Localization

Take $C=|K|=(K^*K)^{1/2}$, so $\|C\|_\infty\le2$ and $\|C\|_2=m$. The unitary $W=(HB)^*BH$ satisfies $C=|I-W|$. In an eigenbasis of $W$ the scalar inequality $\big||1-z|-|1-y|\big|\le |z-y|$ gives $\|[C,V]\|_2\le\|[W,V]\|_2$ for every matrix $V$. Thus

$$c:=|[C,Y^2]|\le2|[C,Y]|\le2|[W,Y]|\le4(e+b).\tag{3}$$

This is an HS inequality, not an operator-Lipschitz claim. The adjoints in $W$ cost the same as the unitaries.

The columns of $F$ in the spectral basis are $F_h u_i=\sqrt{ax_i}(a+x_i)^{-1}v_i v_h$ and zero on the kernel. Each coefficient is at most $1/2$. Both aggregate matrix marginals of these columns are therefore at most $I/4$, and $\|(L_H-R_H)F\|_{\rm HS}\le |[H,Y^2]|/2\le e$. As $[L_H-R_H,L_B]=L_K$ and $\|L_H-R_H\|\le2$,

$$\|L_C F\|_{\rm HS}=\|L_K F\|_{\rm HS}\le2e+2r.$$

Here replace $L_B F$ by $F L_B$ at cost $r$ before applying $L_H-R_H$. For $z=v_l v_j$, unitality permits appending $L_z$ on the right in the summed HS norm, and trace preservation permits prepending it on the left. Thus

$$\|L_C F(D)\|_{\rm HS}=\|(L_C F_h(D)L_z)_{h,l,j}\|_{\rm HS}\le2t+c/2+2e+2r.\tag{4}$$

Indeed the replacement via $A_h(z)$ costs $2t$; commuting $C$ through $z$ on columns of $F$ costs at most $c/2$ by their marginal bound. No such marginal bound on $F(D)$ is used.

### Reflection and the quantitative last step

For fixed $h$, the frame operator of $w_{lji}$ restricted to $x_l\le a$ is at most $aI$: it is the image of the corresponding spectral truncation of $S$ under the unital right-composition map for $Y^2$. Hence on this restriction the aggregate norm of $L_C R_{v_h}f_a(D)w_{lji}$ is bounded by (4), by taking the trace against the frame. Applying $L_C$ to the vectors defining $s$ costs at most $2s$. Restrict also to $x_i\ge a$ so $f_a(x_i)\ge1/2$. We get

$$\|(C v_l v_j v_i v_h)_{x_i\ge x_h,\,x_l\le x_h}\|\le2(2s+2t+c/2+2e+2r).$$

Move $C$ past $v_l v_j$ for a further cost at most $c$, by discarding restrictions in the error and appending the bistochastic list $Y^2$. Write $M=4(s+t+e+r)+2c$ for the resulting upper bound. On the event $x_i\ge x_h,\ x_j\ge x_l$, reversal preserves both the event and the weights $\|v_l v_j C v_i v_h\|_2^2$. At least half the weight has $x_l\le x_h$, so with $P=\sum_{x_i\ge x_h}v_i v_h^2 v_i$,

$$\|C^{1/2}PC^{1/2}\|_2^2=\tau(CPCP)\le2M^2.$$

Testing this positive matrix against $C$ gives $\tau(C^2P)\le m\sqrt2 M$. For the opposite bound write $w=v_i v_h$. The arrays $\|Cw\|_2^2$ and $\|wC\|_2^2$ are interchanged by swapping $i,h$, each sums to $m^2$, and their total absolute difference is at most $2mc$ by Cauchy–Schwarz on the difference of squares. Their sums over $x_i\ge x_h$ therefore differ by at most $2mc$ and together are at least $m^2$. The first such sum is $\tau(C^2P)$. Thus $m^2/2-mc\le m\sqrt2 M$. For $m>0$ divide and use (2),(3); $m=0$ is automatic. This proves the boxed estimate.

## Interface checks and failed attacks

* **Which mark?** In §3 call the original mark $B_0$ and write $B=p_0 B_0 p_0^{-1}$ for its literal conjugate, so $Q=(B,B^*)/\sqrt2$. Both $H_0$ and $B_0$ lie in the same support subgroup $D$. For $j\ne0$ conjugation into the $j$ chart takes each into $A$ by the two nesting inclusions and disjointness. Express each as a fixed $A$-word after fixing $n,k$ and use whole-list word comparison at cost $C_{n,k}(\sqrt\delta+\delta)$. Request both bounds $\le1/n$ for both orientations before minimax. They pass to the channel mixture and the spectral list by the state expectation formula for squared commutators. Also $m=|[H,Q]|$ exactly. No deduction from near commutation with the channel map to near commutation with its Kraus list is needed.
* **Chart precision and repair.** Conditional on §2, the constants before choosing $k$ are uniform: each interior factor first has energy $\le\kappa^k\alpha+C\delta$, then only the fixed $q_i^{-1}q_j$ is used for transfer. Outer smoothing acts as the opposite literal power up to drift. Products have length at most three, and the loss inequality follows from positivity of the trace of the product of the two marginal deficits. The completion Lipschitz constant follows from $r^2+r^4/\eta\le 1/\eta$ with $r^2=1-\eta$ here. Doubling applies to the whole target and approximation, not to each word; conjugation equivariance controls energy. A finite target mixture suffices. The later $C_{n,k}$ for reader and mark does not enter the contraction choice.
* **Leave-one-out direction.** Convexity in the second variable gives no lower bound on the mixed payoff from individual lower bounds. Apply §3 directly to $D_*$ after omitting chart $i$ from every occurrence of $Y$; $Q$ uses the available chart 0. The three summands are self-adjoint channels. The single-factor list distance is $d_n=\sqrt{2-2\sqrt{1-1/n}}$, so telescoping gives target distance $\le3d_n$. The omitted target can be doubled and padded for the separate comparison with the repaired list without affecting its channel. Minimax, conjugation invariance, (3) of §5 and first-slot concavity give explicitly $0\le\Delta\le2(1+\sqrt8)(3d_n+1/n)$. Thus $m=O(n^{-1/4})$ on the selected models, contradicting mark separation. The alternative split proof also works: $YM=(Y^2+YQY)/2$ with $M=(Y+QY)/2$; $M$ itself is never required as an admissible opponent.
* **Tiny eigenvalues and degeneracies.** At $k=1$ antisymmetry follows by swapping the two effects under the trace. The derivative estimate of §5 survives without averaging: for eigenvalue $x>0$ the integrated coefficient $h_a(x)a/(a+t)^2$ is at most $1/x$, so the projected column has norm at most two. Hermitian symmetry pays for the other triangle with the larger eigenvalue weight. Interpolation uses fixed first argument, so no differentiation of spectral effects through crossings occurs. The bound applies to arbitrary factor lists of norm one; intermediate states need not have the required marginals. Kernel columns of $F$ vanish but are included in HS norms after multiplication. No division by a smallest atom occurs in the final constants.
* **Noncommuting weights and cancellation.** Discarding all but one Kraus family would be invalid in a signed difference of payoffs, but (1) splits into nonnegative squared norms after weighting. The two families compared to extract $r$ have the same output $D$ and matched left factor $v_l$ after removing scalar coefficients. One cannot cancel an individual $v_l$; summing squares is essential. The truncated frame bound concerns the unscaled triple products, not a spectral truncation of the mixed output. Applying the measured row and $L_C$ after taking that bound needs no commutation with the frame.
* **Reflection under localization.** Reversing products with the localizer at the outside would not preserve weights exactly. Moving it to the center and separately comparing the two-index marginals avoids this problem. The original choice $C=K^*K$ also works for convergence: its commutator costs at most $4|[K,Y]|$ (Hermitian Kraus list) and $\|L_C F\|_{\rm HS}\le2\|L_K F\|_{\rm HS}$. But the original lower estimate via $\tau(CP)^2$ alone loses a power of $m$. The modulus and dual test above recover it. Neither step asserts tight scale ratios or trace-distance rigidity for general probes.
