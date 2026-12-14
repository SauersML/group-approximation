# Independent adversarial audit: one scale, one defect

I checked `two-tapes-choi-game.md` (SHA-256 prefix `54cab236bfc4`) with `one-scale.md` (`4c0bdf4e5d3f`), specifically the latter's **last**, single-defect version. I did not use any other review. I found no falsifying step in this combination. Below are a direct two-state continuity proof and a quantitative check of the one-defect implication. Neither requires simultaneous rates or the multiscale theorem. This is a mathematical check, not formal or external validation. Inputs taken as known: simplicity and finite presentability of ordinary Brin $2V$, and standard finite-dimensional minimax.

## 1. Payoff and signs

Use normalized trace $\tau$ on matrices and ordinary trace $\mathrm{Tr}$ on operators on $\mathcal H=L^2(M_d,\tau)$. The Choi state $S_X=\sum_i |X_i\rangle\langle X_i|$ of a bistochastic list has trace one. In normalized matrix units its entries are the channel coefficients reshuffled and scaled by $1/d$, so the state and channel determine one another. The two marginal constraints are linear. The adjoint channel corresponds to conjugating the state by the antiunitary $v\mapsto v^*$. Thus a self-adjoint channel admits Hermitian spectral Kraus matrices: take a real orthonormal basis of the fixed real form in each eigenspace and multiply by square roots of eigenvalues.

Write $X_i$ for spectral Kraus matrices with eigenvalues $x_i>0$; $E_a^X=\sum_{x_i=a}X_i^*X_i$ is unchanged under basis changes and the effects sum to $I$. With $W_a=R_{E_a^X}$, $f_a(t)=t/(a+t)$ and $g_a(t)=t f_a(t)$,

$$U(X,D)=\sum_a\mathrm{Tr}\,W_a g_a(S_D)=\sum_{a,b}\tau(E_a^X E_b^D)\frac b{a+b}.$$

Indeed $\langle v,R_e v\rangle=\tau(ev^*v)$. No joint spectral resolution of the effects is needed: each scalar trace of a product is nonnegative by sandwiching, and symmetric by cyclicity. The weights sum to one. Hence $U(X,D)+U(D,X)=1$, and simultaneous unitary conjugation preserves $U$.

For $T=\sum_z V_z S_z V_z^*$, $\sum V_z V_z^*=I$, write $K_{a,z}=f_a(T)V_z-V_z f_a(S_z)$. Expansion gives

$$\sum_z K_{a,z}(S_z+aI)K_{a,z}^*=\sum_z V_z g_a(S_z)V_z^*-g_a(T).$$

The two cross terms each give $-g_a(T)$ after summation; the first square gives $+g_a(T)$. Scalar $V_z=\sqrt{p_z}I$ proves convexity in the **second** argument after weighting; antisymmetry proves concavity in the first. For a bistochastic left factor $Z$ take $V_z=L_z$ and $S_z=S_D$; then $T=S_{ZD}$, and $\sum V_z^*W_a V_z=W_a$ by commutation of left and right multipliers and $\sum z^*z=I$. Thus $U(X,ZD)\le U(X,D)$. The deficit $1/2-U(Y,ZY)$ is nonnegative. This would not establish an arbitrary **right** composition bound. Neither $W_a$ nor its square root need commute with the states or their functions.

### Direct stability without derivatives

For fixed first player put $S=BB^*, T=DD^*$ for two trace-one states with factors padded to a common column space. Let $h_a(t)=a/(a+t)$ and $C=\sum_a h_a(T)W_a h_a(S)$. Since $g_a(t)=t-a+a^2/(t+a)$, the inverse difference identity gives exactly

$$\sum_a\mathrm{Tr}\,W_a(g_a(S)-g_a(T))=\mathrm{Tr}(I-C)(S-T)=-\mathrm{Tr}\,C(S-T).$$

The order $T,W_a,S$ follows by cycling the trace. For unit $Sv=xv$, $x>0$, we have $\|1_{T\le x}Cv\|\le2$: use $h_a(y)=1-\int_0^y a/(a+t)^2\,dt$. The constant term is at most one since $0\le\sum_a h_a(x)W_a\le I$. The integral has projections $1_{t\le T\le x}$ **on the left** of $\sum_a h_a(x)a/(a+t)^2 W_a v$, a vector of norm at most $1/x$ since each coefficient is at most $1/x$. Integrate from zero to $x$. Interchange $S,T$ and use $C^*$ for the other triangle. In respective eigenbases, with $T$ row values $y$ and $S$ column values $x$,

$$\|CB\|_{\rm HS}^2+\|C^*D\|_{\rm HS}^2=\sum_{y,x}(x+y)|C_{yx}|^2\le8(\mathrm{Tr}S+\mathrm{Tr}T)=16.$$

Indeed bound $x+y$ by $2x$ on $y\le x$ and $2y$ otherwise, counting multiplicities. The zero-zero block contributes nothing. Writing $S-T=B(B-D)^*+(B-D)D^*$ gives

$$|U(X,S)-U(X,T)|\le4\sqrt2\,\|B-D\|_{\rm HS}.$$

Here the second argument denotes a state. This is dimension and rank independent. Taking positive square roots as factors yields continuity in fixed dimension, and antisymmetry gives continuity in the other argument. The draft's derivative argument also works: its same-state triangular estimate is exactly the preceding estimate at $T=S$. No operator-norm bound on the weighted sum is implicit.

## 2. Minimax and chart sampling

The sets $\mathcal G_K,\mathcal G_J$ of self-adjoint bistochastic states with energy at most $\alpha$ are nonempty (identity channel), compact and convex: squared energy is linear, the expectation of $\sum_s (L_s-R_s)^*(L_s-R_s)$. Thus the attained values

$$v=\max_{X\in\mathcal G_K}\min_{D\in\mathcal G_J}U(X,D)=\min_{D\in\mathcal G_J}\max_{X\in\mathcal G_K}U(X,D)$$

agree. If $v\ge1/2$, the first optimizer beats every opponent at level $1/2$; otherwise the second optimizer, now in the **first** argument, beats every $K$ opponent at level $1-v$. This does not assert that a prescribed orientation works. Both chart systems must have been made valid on this same model. Since the optimizer beats *all* opponents in the other set, opponents can depend on the optimizer; a net, measurable selector, or fixed point is not needed.

Use $(A,D)$ for the chosen ordered halves. For $X$ this optimizer, $X_j=p_j X$ denotes simultaneous conjugation, $Y=\sum_{j=1}^n X_j/n$ a mixture, $Q=p_0(B_0,B_0^*)/\sqrt2$ the probe channel. Here $B_0$ is the mark in $D$; henceforth $B=p_0 B_0p_0^{-1}$ is the transported unitary. Use exactly

$$D_*=(Y^3+Y^2+YQY)/3=ZY,\qquad Z=(Y^2+Y+YQ)/3.$$

For each $i\ge1$, replace every occurrence of $Y$ in this target by the renormalized mixture $Y_{-i}$ omitting $X_i$. The squared list distance is $2-2\sqrt{1-1/n}\le2/n$ in aligned padded coordinates. Bistochastic multiplication preserves list distances when the other factor is held fixed, so the target distance is at most $3\sqrt{2/n}$. All products are expanded with independent indices, **including repetitions**; all surviving indices differ from $i$, with index zero allowed. The modified whole channel is self-adjoint by reversal of compositions. Thus the chart lemma gives a good $D$ opponent within $1/n$ of its pullback, allowing a different factorization of that same state. Applying stability twice, and invariance, gives uniformly

$$U(X_i,D_*)\ge\tfrac12-4\sqrt2(3\sqrt{2/n}+1/n).$$

Concavity gives the same lower bound for $U(Y,D_*)$. No averaging lower bounds over second-slot mixtures is valid by convexity alone. One must chart the **whole mixture**, not deduce this inequality from high scores on its summands. Neither $X_i$ nor $Y$ need be good in their original half after transport.

## 3. Quantitative attempted falsification of the single-defect step

In fact for any unitaries $H,B$, self-adjoint bistochastic channel $Y$, $Q=(B,B^*)/\sqrt2$, I get the dimension-free inequality

$$\boxed{\ \|[H,B]\|_2^2\le180\left(|[H,Y]|+|[B,Y]|+\sqrt{1/2-U(Y,D_*)}\right).\ }$$

Write $e=|[H,Y]|$, $b=|[B,Y]|$, $t=\sqrt{3(1/2-U(Y,D_*))}$. Norms of lists (and of operators with free indices) below sum squares over all free indices. Take Hermitian spectral Kraus matrices $v_i=\sqrt{x_i}u_i$ of $Y$, $S=S_Y$, $T=S_{D_*}$, $a=x_h$, $F_h(P)=\sqrt a\,R_{v_h} f_a(P)$ and $F_h=F_h(S)$. Since $R_v^*R_v=R_{vv^*}$, Hermiticity gives $W_a=\sum_{x_h=a}R_{v_h}^*R_{v_h}$. The $aI$ part of the exact positive deficit above gives

$$\|F_h(T)L_z-L_z F_h\|_{\rm HS}\le t,\ \sqrt2 t,\ t$$

respectively for the three **unscaled** families $z=v_l,v_l B,v_l v_j$; their actual coefficients are $1/\sqrt3,1/\sqrt6,1/\sqrt3$. Postcompose the first family by $L_B$ and subtract the second. Since $\sum L_{v_l}^*L_{v_l}=I$, this gives $\|[F_h,L_B]\|_{\rm HS}\le(1+\sqrt2)t$. No inverse of $v_l$ is used.

The columns $F_hu_i=\sqrt{a x_i}\,v_i v_h/(a+x_i)$, zero on the kernel, have both summed marginals at most $I/4$. Thus $\|(L_H-R_H)F_h\|_{\rm HS}\le e$ by the product rule. Transferring through $L_B$ via the commutator just estimated, then subtracting $L_B(L_H-R_H)F_h$, gives $\|L_{[H,B]} F_h\|_{\rm HS}\le2e+2(1+\sqrt2)t$. Set $C=[H,B]^*[H,B]$. Hence

$$\|L_C F_h\|_{\rm HS}\le4e+4(1+\sqrt2)t,\qquad r:=|[C,Y^2]|\le16(e+b).$$

For the latter bound use $\|[H,B]\|_{\rm op}\le2$, $|[[H,B],Y]|\le2(e+b)$, and the same estimate for the adjoint by Hermitian Kraus matrices. This is where the extra chart bound for $B$ matters.

For $z=v_l v_j$, insertion of $L_z$ on the right of $L_C F_h(T)$ in the summed HS norm is isometric by $\sum L_z L_z^*=I$. Move $L_z$ through $F_h(T)$ at cost $4t$, then through $L_C$ at cost $r/2$ by the column marginals of $F$. Drop $L_z$ on the left by $\sum L_z^*L_z=I$. This yields

$$\|L_C F_h(T)\|_{\rm HS}\le4e+(8+4\sqrt2)t+r/2.$$

The $S$ part of the same deficit for this family, multiplied by $L_C$ on the left, gives for $w=v_l v_j v_i$

$$\|L_C R_{v_h}(f_a(T)-f_a(x_i)I)w\|\le4t.$$

For fixed $h$, on $x_l\le a$ the frame sum of $w$ is at most $aI$: apply $P\mapsto\sum_{j,i}R_{v_jv_i}P R_{v_jv_i}^*$ to $S1_{S\le a}\le aI$, using $\sum_{j,i}(v_jv_i)^*(v_jv_i)=I$. This uses no assertion that the whole state $T$ is the frame sum. Thus the norm of the $f_a(T)$ term on this restriction is at most $\|L_C F_h(T)\|_{\rm HS}$ after summation. On $x_i\ge a$ additionally, the scalar factor is at least $1/2$. Move $C$ through $v_l v_j$ at cost at most $r$ using the unrestricted list. We obtain

$$\|1_{x_l\le x_h,\ x_i\ge x_h} v_l v_j C v_i v_h\|\le L:=8e+(24+8\sqrt2)t+2r.$$

Now $P=\sum_{x_i\ge x_h}v_i v_h^2 v_i\ge0$. On $x_i\ge x_h, x_j\ge x_l$, squared norms of these paths sum to $\tau(CPCP)$ by cycling, and reversal preserves both the event and weights by taking adjoints. At least half that sum occurs with $x_l\le x_h$, including ties. Thus $\tau(CP)^2\le\tau(CPCP)\le2 L^2$ by applying tracial Cauchy–Schwarz to $C^{1/2}PC^{1/2}$. For $w'=v_i v_h$ the two swapped weights differ by $\tau([C,w']w'^*)$, so the sum of absolute differences is at most $r$ since $|Y^2|=1$. Both triangular sums together cover the whole mass $\tau(C)$, with ties counted twice. Therefore

$$\tau(C)\le2\tau(CP)+r\le2\sqrt2 L+r,$$

which implies the boxed estimate. This check avoids (i) commuting a weight through $f_a(T)$, (ii) using an inverse on a small spectral atom, (iii) treating the two comparisons as independent, or (iv) taking a square root of the commutator as a new approximately central matrix.

## 4. Group-side and quantifier audit

**Prefix calculation.** For any fixed internal generator, refine independently on the first and second tails so output first prefixes have common length $k_0$ and input second prefixes common length $d_0$. A rotation moves $m$ leading bits to the other tape in reverse order. On input $(i p u,q v)$, the rotation inside the second strip gives $(p u,q\,\mathrm{rev}(i)v)$. The generator gives $(a u,b_1\,\mathrm{rev}(i)v)$. Inverting the rotation *inside this entire output rectangle* gives $(a i u,b_1 v)$; rotation inside the first strip and global inverse rotation give $(i a u,b_1 v)$. Repeated $a$ and variable $b_1$ are harmless. All four maps are fixed prefix tables for arbitrary $m$, and the squared length sum for these diagonals is $O(m^2)$, versus $2^m$ copies. The ambient compressor $t^m$ on first prefix zero inserts $m$ zeroes; the mirror by bitwise complement takes it to its inverse. The mirrored mark is a conjugate by a finite three-bit permutation; no approximate implementer of the full mirror is needed.

**Smoothing.** For sub-bistochastic lists $Z$ both $|MZ|,|ZM|\le\|M\|_2$, so a fixed equal-word replacement costs $O(\delta)$ in list norm, not necessarily in full operator norm on $\mathcal H$. Put $e_0=E_A(Z)$, $y_i=d_iR_i Z$, $z_i=d_i Z$ as in §2. The potentially dangerous coefficient is the one of $e_0^2$, which must not depend on $p$ except through $\epsilon_p$. Indeed $\|y_i\|\le\|z_i\|\le C_m e_0$ by spectral calculus and literal words. Move an intertwiner through the fixed polynomial *on $Z$* at cost $C_{m,p}\delta$, then bound $d_jR_j(W-I)Z$ by $\epsilon_p C_m e_0$. The same estimate for a different-copy generator nearly fixes $y_i$. For cross terms with $z_j$ use the oddness of $z_{js}$ under $A_{js}$ and near-fixity of $y_{is}$ there, not near-fixity of $z_j$. Oddness of $y_{js}$ uses sub-bistochasticity of $R_jZ$. Each parity error is consequently $O_m(\epsilon_p e_0^2)+O_{m,p}(\delta e_0)$. When pairing the diagonal displacement against $y_{is}$, put $i$ last separately in that pairing, so all prefixes moved off a telescoping summand involve only other copies. Replacement of the diagonal itself is paired against $O_m(e_0)$. Using $\Re\langle y_i,z_i\rangle\ge\|y_i\|^2$ gives precisely the advertised bound for $2^m\|y_0\|^2$. Choose $m$, then $p$, then Young's inequality with small fixed $e_0^2$ coefficient. This does not divide by the possibly zero energy. The loss and drift inequalities follow by summing $O(E_A^2)$ and $O(E_A)$ per step respectively against the geometric contraction with floor $O(\delta)$; powers of the transport are literal.

**Orientation.** Write $U_K=t^{-m}$, $U_J=t^m$, chosen as literal inverses. For $(A,D)=(K,J)$, $t^{-m}$ maps prefix one into a smaller subset of itself and $t^m$ similarly for prefix zero. Hence $U_A D U_A^{-1}\subset D$ and $U_A^{-1} A U_A\subset A$ in both orders. With disjoint $q_j$ images of the $D$ half, $q_j^{-1}q_i D q_i^{-1}q_j\subset A$ for $i\ne j$. Consequently $p_j^{-1}p_0 D p_0^{-1}p_j\subset A$ for $p_j=q_j U_A^k$. Apply this to **both** inverter and mark, expressing the resulting fixed words in the generators of $A$: each commutator with $p_j X$ costs $C_{n,k}(\alpha+\delta)$ uniformly for all good $X$. The probe before transport is good for $A$ since its words commute with $A$ up to fixed relator errors. The inverter conjugates the mark to its inverse; since the mark cubes to identity up to $O(\delta)$, $\|[H,B]\|_2\ge\|B_0-I\|_2-O(\delta)$.

**Completion.** For the pullback at $i$ the product is transported first by $U_A^k$ in each factor, then $q_i^{-1}q_j$, finally by $U_D^k$ on the product. The last inverse transport cancels exactly the leftmost power in the intended pullback because $U_D=U_A^{-1}$. Replacing each power by its respective smoothed action yields energy $\le C_n(\kappa^{2k}\alpha+\delta)$, drift $\le C_n(\alpha+k\delta)$ and mass loss $\le C_n(\alpha^2+k\delta^2)$; the middle fixed comparisons use $q_i^{-1}q_j$ only, so $C_n$ precedes $k$. Products cost at most the sum of deficits since $\tau((I-C_X)(I-D_Y))\ge0$; mixtures average squared errors, squared energies and deficits. Doubling with entrywise adjoints preserves distances and energy and preserves the self-adjoint **whole target**. The equalized marginal is $M=(C_Z+D_Z)/2$. The row and column contractions bound its HS change by twice list distance. With $r_0=\sqrt{1-\eta}$ the appended root $(I-r_0^2 M)^{1/2}$ changes by at most $r_0^2/\sqrt\eta$ times list distance (Sylvester equation); scaling the old list by $r_0$ gives total Lipschitz constant at most $1/\sqrt\eta$. Conjugation equivariance applies this to the energy. Distance to the uncompleted doubled approximation is at most the square root of its deficit plus $2\eta$ **inside** the root.

**Closing quantifiers.** Take a positive upper bound $\delta\to0$ on relator errors, even for exact tuples. First fix the smoothing constants for both halves. Given separated mark threshold $\beta>0$, one can take a *single* $n$ so large that

$$180\left(2/n+\sqrt{4\sqrt2(3\sqrt{2/n}+1/n)}\right)<\beta^2/4.$$

Choose both chart families, $\eta=1/(128 n^2)$, then $k$ large enough to absorb $\eta^{-1/2}C_n\kappa^{2k}\le1/2$. Then pick a late model with $\alpha=\sqrt\delta$ so all remaining completion and comparison errors fit, in both orders. In particular $\sqrt{2\eta}=1/(8n)$ leaves slack, $\eta^{-1/2}C_n\delta\le\alpha/2$, and both transported commutator bounds are at most $1/n$. Only now choose the minimax orientation and optimizer. The boxed inequality contradicts the separated mark in either orientation. The constants $C_{n,k}$ never need to be controlled as $k$ or $n$ grows.

Finally, for $s=\|W-I\|_2$, $z=|(1+\tau W)/2|^2$, the inequalities $s^2/4\le1-z\le s^2/2$ follow from $|\tau W|\le1$ and $|1-\tau W|^2\ge0$. The representation $(W\oplus I)\otimes\overline{(W\oplus I)}$ raised to tensor power $\lceil\|B_0-I\|_2^{-2}\rceil$ thus rules out unbounded mark/relator ratios even for scalar phases. Simplicity transfers the linear estimate to each fixed generator by a finite normal-closure calculation. A metric-ultraproduct embedding would already have furnished a separated mark and arbitrarily small relator errors.

**Editorial fixes recommended:** keep the notation for preimage and transported mark distinct; state the two commutator bounds in the chart lemma; display the actual three Kraus weights in the single-defect proof; distinguish the full output state from the frame sum of its selected family. None is a change of hypothesis. This audit does not establish the optional stronger trace-distance claim for general opponents from one scale.
