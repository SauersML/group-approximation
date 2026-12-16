# Split the signs, then average the other copies

This replaces §2 after the elementary list rules, and eliminates iteration in §3 of `two-tapes-choi-game.md`. Keep §1. No spectral estimates or Property (T). The common average uses only the **other** copies: this makes it commute with every letter at the copy being read.

**Idea.** For each generator, split the cheap diagonal displacement into sign patterns. Keep just those with exactly one minus. The part with a minus at $i$ is exactly the displacement at $i$ after averaging all other switches to plus. This gives a small mean-square budget but a different average for each generator. To make a single average work for them all, take a random walk using those averages, stopped at a uniformly random time. Adding any prescribed first step now costs little *on the displacement*, not on the whole starting list. Move every copy back to zero and average. Even extremely long moves are harmless if the model is chosen last.

## Finite proof

Write $g$ for conjugation by a lifted word. Let $Z$ be sub-bistochastic, $e=E_A(Z)$, and fix one half $A$ and depth $m$. Set $N=2^m$, $A_{is}=a_i(s)$, $z_{is}=(A_{is}-I)Z$, $b_s=(B_s-I)Z$. With literal $S$-words, $\|(b_s)_s\|\le De$ with $D^2=\sum_s\ell_s^2$, $\|(z_{is})_{i,s}\|\le C_m e$. All group-algebra identities below cost $O(\delta)$ on $Z$ by finite expansion, with constants depending on the fixed words and averages only.

Let $P_{is}=\prod_{j\ne i}((I+A_{js})/2)$ in a fixed order. For each $s$, the $2^N$ ordered products of $(I\pm A_{js})/2$ split squared norm exactly: iterate the parallelogram law since each $A_{js}$ is unitary. For the one-minus product $Q_{is}$, negative only at $i$, the group algebra gives
$$Q_{is}(B_s-I)=P_{is}(A_{is}-I)$$
by commuting involutions and $B_s=\prod_j A_{js}$. Therefore
$$\|(P_{is}z_{is})_{i,s}\|\le\|(b_s)_s\|+O_m(\delta)\le De+O_m(\delta).$$

**One average for all generators.** For any $r$ contractions $P_s$ let $M=r^{-1}\sum_s P_s$ and $R=p^{-1}\sum_{k=0}^{p-1} M^k$. Then $\|R(I-P_s)\|_{op}\le 2\sqrt{r/p}$ for every $s$: for $v=R^*u$ with $\|u\|=1$,
$$r^{-1}\sum_s\|v-P_s^*v\|^2\le 2\Re\langle v,(I-M^*)v\rangle\le 4/p,$$
since $(I-M^*)v=(u-(M^*)^p u)/p$. Apply to $(P_{is})_{s\in S}$ at fixed $i$ to obtain $R_i$. Thus $\|R_i z_{is}\|\le\|P_{is}z_{is}\|+2\sqrt{|S|/p}\|z_{is}\|$. Crucially $R_i$ uses only other copies, so commutes in the group algebra with $A_{is}$ for **all** $s$.

Take $W_i$ an $S$-word carrying copy $i$ to copy zero and put $L_A Z=U_A\, N^{-1}\sum_i W_i R_i Z$ with $U_A$ carrying copy zero to the base as before. This is a convex average of conjugations. Since $(s-I)U_AW_iR_i=U_AW_iR_i(A_{is}-I)$ in the group algebra, Cauchy–Schwarz gives
$$E_A(L_A Z)\le N^{-1/2}\|(R_i z_{is})_{i,s}\|+O_{m,p}(\delta)\le \big(D/\sqrt N+C_m/\sqrt p\big)e+C_{m,p}\delta.$$
Also $\|L_A Z-U_A Z\|\le C_{m,p}e$ by word length. **Hence for every $\rho>0$ choose $m$ and then $p$ so the coefficient is at most $\rho$, simultaneously on both halves.** The two $U$’s are literal inverses. These bounds are uniform for every dimension, list length and sub-bistochastic input. No relative lower bound on $e$ is needed.

## Charts in one step

Choose $n$ and the disjoint charts $q_i$ first. Their cross-energy bound has constant $C_n$ **independent of depth**. Choose $0<\rho<1$ next, then $m,p$ above, and put $p_i=q_i U_A$ (the chart symbol $p_i$ is unrelated to the averaging length $p$). For each product with $j_t\ne i$, $E_A(F_t)\le\alpha$ and length at most three use
$$Z=L_D\left(\prod_t(q_i^{-1}q_{j_t}) L_A F_t\right),$$
where $D$ now means the opposite half. Cross-energy and the product rule give energy $\le 3 C_n\rho\alpha+O_{n,m,p}(\delta)$ before the last average, hence $\le 3 C_n\rho^2\alpha+O_{n,m,p}(\delta)$ afterwards; distance from the literal pullback is $O_{n,m,p}(\alpha+\delta)$ by the two drift bounds and contractive multiplication. Concatenating a mixture preserves these estimates. For $\alpha=\sqrt\delta$, choose $\rho$ so $3 C_n\rho^2<1/(2n)$ and the model late enough to obtain energy $\le\alpha/n$ and distance $\le 1/n$, as required for `unify-sub.md`. Reader commutators follow exactly as in §3 with $k=1$.

For the bistochastic game of `unify-game.md`, keep the original single doubled completion with $\eta=1/(128n^2)$, choosing $3 C_n\rho^2<\sqrt\eta/2$ instead. No mass-loss estimate is needed: distance $o(1)$ to the unit target already gives $1-\|Z\|^2=o(1)$ for fixed $n,m,p$ as $\delta\downarrow0$, so total distance after completion is $\le1/n$ eventually. Apply to the whole adjoint-invariant target at once as in §3. Fix all words before taking a late model for both orientations simultaneously.

## Checks and discarded shortcuts

* Sign splitting itself is exact without commuting or rounding the lifted matrices. Only the group-algebra identities use their relations, evaluated on the original $Z$. Likewise the Cesàro estimate holds for arbitrary contractions and takes the **adjoint** to place the new step on the input side.
* A different $P_{is}$ for every $s$ cannot simply be used as a single chart map. Nor is one ordered sweep justified by contractivity: earlier projections can refill components the later projection would have discarded. The stopped walk costs $O(p^{-1/2})$ times the norm of a **fixed-word displacement**, already $O_m(e)$, avoiding both problems.
* If the original squared-loss bound is wanted anyway, $U_A^{-1}L_A$ averages fixed words $w$. The variance identity gives $\|Z\|^2-\|L_A Z\|^2\le\mathbb E\|w Z-Z\|^2\le C_{m,p}e^2$. This works without reversibility.
