# Predict a product: an elementary game and a one-line stability estimate

**Main simplification.** Use the minimum error of a linear prediction instead of a spectral payoff. It gives the same game up to reversing the sign and adding one. The normal equation proves stability in one line and completing a square gives the whole rigidity defect. No operator functions, matrix derivatives, Jensen theorem, or integral estimates. Only diagonalization of a Gram matrix, ordinary least squares, and finite-dimensional minimax. This note addresses the game; the group-side charts are inputs.

## The game

Use matrices as vectors with norm $\|u\|^2=\tau(u^*u)$, $\tau$ normalized trace. A list $D$ is also the matrix of these columns, and we sum squared norms over all free labels. HS on linear maps is the sum over an orthonormal basis, with no extra normalization. A bistochastic list has $\sum d_i^*d_i=\sum d_i d_i^*=I$. We play with covariances $DD^*$ invariant under the conjugate-linear isometry $u\mapsto u^*$. Thus each has an orthogonal Hermitian representative: diagonalize in the real space of Hermitian matrices and multiply unit eigenvectors by square roots of positive eigenvalues. The marginal equations and squared commutator tests depend linearly on covariance (each entry is a sum of quadratic forms). Mixture means concatenation scaled by square roots of probabilities.

Fix a row player $X=(v_h)$ in orthogonal Hermitian form, $a_h=\|v_h\|^2>0$. We want to predict all products $u v_h$ from input $u$, charging for large prediction matrices. Write $Ru=(uv_h)_h$, an isometry by bistochasticity, and $A$ for multiplication of output component $h$ by $a_h$. The row player wants **small**
$$m_X(D)=\min_F\left(\|(R-F)D\|^2+\sum_h a_h\|F_h\|_{HS}^2\right).$$
The fit $F$ consists of arbitrary linear maps $F_h$ from matrices to matrices. This minimum of affine functions of $DD^*$ is concave. If $D=(d_i)$ is also orthogonal Hermitian, $b_i=\|d_i\|^2$, scalar completion of squares in each orthonormal direction $d_i/\sqrt{b_i}$ gives
$$F_h(d_i)=\frac{b_i}{a_h+b_i}d_i v_h,\qquad m_X(D)=\sum_{i,h}\frac{a_h}{a_h+b_i}\|d_i v_h\|^2,$$
with $F$ zero on the orthogonal complement. Swapping the players reverses each product, preserving norm by adjoint, and all weights $\|d_i v_h\|^2$ sum to one. So $m_X(D)+m_D(X)=1$. In particular the cost depends only on both covariances, is convex in the row player, and is invariant under common unitary conjugation.

## Stability without spectral estimates

For arbitrary input columns $D$, let $G=R-F$ be the optimal residual. Least squares gives $GDD^*=AF$ (expand the square against arbitrary perturbations). Put $P=G^*G$. Then
$$\boxed{\quad\|PD\|^2=\Re\langle PD,R^*GD\rangle-\operatorname{Tr}(P F^*AF)\le\|PD\|\,\|D\|.\quad}$$
Indeed expand $PD=R^*GD-F^*GD$ in the second argument, cycle the trace, and use the normal equation. The subtracted trace is $\sum_h a_h\|G F_h^*\|_{HS}^2\ge0$; $\|GD\|\le\|D\|$ by comparison with the zero predictor.

Consequently $m_X$ is 2-Lipschitz in aligned columns on the unit ball. Along a straight segment the derivative is $2\Re\langle PD,D^{\prime}\rangle$: variation of the optimizer contributes zero by the normal equation. Ordinary differentiation is legitimate since the fit solves a positive definite linear system with polynomial coefficients. Or avoid calculus: testing the old fit at $D+E$ increases the minimum by at most $2\|E\|+C_X\|E\|^2$ on this ball, since $\sum a_h\|F_h\|_{HS}^2\le1$ bounds $\|G\|_{op}^2$ for fixed $X$. Subdivide the segment into $N$ equal parts and send $N$ to infinity, then reverse endpoints. In fixed dimension covariance continuity follows by taking positive square-root factors (or by compactness of bounded square factors and subsequences). Reciprocity gives joint continuity.

## Minimax and the single test

For each half take the compact convex set of good covariances from the chart lemma. Finite-dimensional convex-concave minimax and reciprocity give one orientation and a single good $X$ with $m_X(D)\le1/2$ against every good opposite input: if the minimizing row value exceeds half, switch sides and use the maximizing column. Transport it to lists $X_j$ in charts $1,\dots,n$ and mix them equally to form $Y$. Write $Q=(B,B^*)/\sqrt2$ for the probe in chart zero. Use the single test
$$D_*=(Y+Y^2+Y^3+YQY)/4=ZY,\qquad Z=(\mathrm{Id}+Y+Y^2+YQ)/4,$$
where products concatenate independent labels and sums here are mixtures. Omitting $X_j$ throughout and renormalizing moves this list by at most $3\sqrt{2/n}$ by telescoping, since bistochastic multiplication on either side preserves list norms. The chart lemma approximates the entire modified test in chart $j$ by a transported good opposite input within $1/n$. Hence $m_{X_j}(D_*)\le1/2+2(3\sqrt{2/n}+1/n)$ by stability, and convexity gives the same for $m_Y(D_*)$. The charts also give $|[H,Y]|+|[B,Y]|=o(1)$ but $\|[H,B]\|$ separated from zero.

## The whole defect by completing a square

Now $X=Y=(v_i)$ orthogonal Hermitian. Let $F$ be the fit on $Y$, $T$ the fit on $D_*$, and $L_z$ left multiplication by an entry of $Z$ (also acting componentwise). Set $K_z=T L_z-L_z F$. Then
$$m_Y(D_*)-1/2=\sum_z\left(\|K_z Y\|^2+\sum_h a_h\|K_{z,h}\|_{HS}^2\right).$$
Indeed the test cost is the sum over $z$ of the costs for target $L_z R$ on inputs $Y$ with fit $T L_z$: $R L_z=L_z R$, and $\sum L_z L_z^*=I$ preserves the total penalty. The optimal fit for that target is $L_z F$ by the normal equation. Its costs sum to $1/2$ by $\sum L_z^*L_z=I$. Completing squares gives the formula. Thus both errors vanish for each unscaled family $z=I,v_l,v_l B,v_l v_j$ since their coefficients are fixed nonzero constants.

## Why this forces the reader and probe to commute

Write $\widehat F_h=\sqrt{a_h} F_h$ and similarly for $T$. Use $\simeq$ for vanishing summed HS error. The penalty errors give $\widehat T\simeq\widehat F$ from $z=I$. They also give
$$L_{v_l}L_B\widehat F\simeq\widehat T L_{v_l} L_B\simeq L_{v_l}\widehat F L_B.$$
Cancel the stacked isometry $(L_{v_l})_l$, so $L_B\widehat F\simeq \widehat F L_B$. On unit basis vectors $u_i=v_i/\sqrt{a_i}$ the columns are
$$\widehat F_h u_i=\frac{\sqrt{a_i a_h}}{a_i+a_h}v_i v_h,$$
zero on the remaining basis vectors. These columns almost commute with $H$ by the product rule, since the coefficients are at most half. Therefore the columns of $\widehat F L_B$ do too (unitary input change), hence so do those of $L_B\widehat F$. Subtract $B$ times the original commutator. We obtain $L_{[H,B]}\widehat F\simeq0$ and consequently $L_C\widehat T\simeq0$ for $C=[H,B]^*[H,B]$, of norm at most four. Also $|[C,Y^2]|=o(1)$ by the two chart estimates and the product rule.

The data errors for $z=v_l v_j$ say that on words $w=v_l v_j v_i$,
$$T_h(w)\simeq\frac{a_i}{a_i+a_h}w v_h.$$
For each $h$, on $a_l\le a_h$, the column matrix of these $w$ has operator norm at most $\sqrt{a_h}$. Indeed for any matrix $u$, sum $|\langle u,w\rangle|^2$ first over $l$ by orthogonality, giving at most $a_h\|u v_i v_j\|^2$, then over $i,j$ by bistochasticity. Hence the summed norm of $C T_h(w)$ there is bounded by $\|L_C\widehat T\|_{HS}=o(1)$. When also $a_i\ge a_h$ the displayed coefficient is at least half. Commuting $C$ through $v_l v_j$ costs $o(1)$ even on unrestricted words. Thus
$$\sum_{a_l\le a_h\le a_i}\|v_l v_j C v_i v_h\|^2=o(1).$$
The weights are unchanged by reading backwards, by adjoint. On $a_l\le a_j, a_h\le a_i$ at least half their sum has $a_l\le a_h$, counting ties. Therefore the entire sum on that event vanishes asymptotically. Set $P=\sum_{a_h\le a_i} v_i v_h^2 v_i$. By cyclicity this sum is $\tau(CPCP)\ge\tau(CP)^2$ by Cauchy–Schwarz applied to $[H,B]P[H,B]^*$. Finally the weights $\tau(Cww^*)$, $w=v_i v_h$, add to $\tau(C)$ and are symmetric in $i,h$ up to total error at most $\sum|\tau([C,w]w^*)|\le|[C,Y^2]|=o(1)$. So $\tau(C)\le2\tau(CP)+o(1)=o(1)$, a contradiction.

## Attempts and checks

* The independent size-biased spectral race loses local information: labels on different blocks compare even when products are zero. I found no reflection argument for that version. The least-squares game instead automatically couples through products.
* Bounding the residual operator on all vectors by adding up bounds for its output blocks loses dimension. A direct two-endpoint expansion involves products of different optimal residuals, losing the positive square in the stability identity. Using a single endpoint, then subdivision, keeps positivity. Clipping large singular values and imposing bounded-fit constraints would require rechecking reciprocity; neither is needed.
* The old three-term test also works via the original transfer of $C$ through the left factors. Adding the $Y$ term gives the identity family directly, removing that transfer. This extra term is a one-letter chart word; it does not change the maximal chart length, leave-one-out estimate, or palindrome requirement. Orthogonalizing the common $Y$ is legitimate since the covariance of a product depends only on the covariances of its factors, by expanding the two independent label sums. We never assume orthogonality of the product list itself.
