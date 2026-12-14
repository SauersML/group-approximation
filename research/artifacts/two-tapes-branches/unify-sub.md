# Referee check and a game without bistochastic completion

I found no error in `unify-game.md` (SHA-256 prefix `78b56ea5fbf6`), conditional on its chart hypotheses. Neither optimizer nor transported tests need to be completed. One must not simply charge for lost mass and use the product test: a cubic product can lose three times the winner deficiency. Two distinct charts and a first-order optimality inequality remove the problem before taking products. We do not need smoothing mass-loss estimates or square-root regularization. An even shorter hard-budget variant is below.

## Penalized game

Use the notation and least squares of `unify-game.md`. For each side allow all adjoint-invariant positive covariances with common marginal $C_X=\sum x_i^*x_i=\sum x_ix_i^*\le I$. Write $d_X=1-|X|^2=\tau(I-C_X)$ and $e_A(X)=E_A(X)/\alpha$, $\alpha=\sqrt\delta$ for a positive relator error bound. Play, minimizing in the first slot,
$$
 g(X,D)+d_X+e_A(X)^2-d_D-e_{A^{\prime}}(D)^2,\qquad
 g(X,D)=m_X(D)-\tfrac12\tau(C_X C_D).
$$
Here $A^{\prime}$ denotes the opposite half. The product weights sum to $\tau(C_XC_D)$, so $g$ is skew, bounded in absolute value by $1/2$, convex-concave by reciprocity and the least-squares minimum. $R$ is now a contraction, so the same stability proof gives Lipschitz constant 2 for $m_X$ on the unit list ball (zero row is trivial). The centering adds at most 1 since $\tau(C_XC_D)=|DX|^2$ for symmetric lists. Thus $g$ is jointly continuous by factoring covariances and using skewness. Penalties are affine in covariance. Compactness and minimax give an orientation and a minimizing $X$ whose score is nonpositive against every opposite test. Testing identity gives $d_X+e_A(X)^2\le1/2$.

**Optimality forces mass from energy.** Put $M=I-C_X$ and consider the covariance direction $|M\rangle\langle M|$: the marginal changes by $tM^2\le M$ for $0\le t\le1$. In this direction $m_D(X)$ cannot decrease (each trial fit costs at least as much), hence $g(X,D)=-m_D(X)+\tau(C_XC_D)/2$ increases by at most $t\tau(M^2)/2$. The mass penalty drops by $t\tau(M^2)$ and the energy penalty increases by $t e_A(M)^2$. Since this comparison is uniform in $D$, optimality implies
$$
 \tfrac12 d_X^2\le\tfrac12\tau(M^2)\le e_A(M)^2\le4e_A(X)^2. \tag{1}
$$
The last step expands the difference of two column Grams under each generator; both columns are contractions. No differentiability of the optimizer or positive lower bound on its spectrum is used. The feasible direction can be tested for arbitrarily small $t$; no altered strategy is used in the charts.

**Two single letters force energy to zero.** Use the charts of `two-tapes-choi-game.md` §3 before completion. In both orientations arrange that every whole adjoint-symmetric test of length at most three from other charts, on inputs of energy at most $\alpha$, pulls back to within $o(1)$ in list norm of an allowed opposite strategy of energy $o(\alpha)$. Indeed the bounds are $C_n(\alpha+k\delta)$ for drift and $C_n(\kappa^{2k}\alpha+\delta)$ for energy: choose $k$ after $n$ so $C_n\kappa^{2k}\le1/n$, then the model sufficiently late for both bounds and the reader and mark commutators. Double with adjoints if necessary on both sides of the comparison. Mixtures average squared errors. No estimate on mass loss other than drift is needed. Products are sub-bistochastic and multiplication on either side is contractive. This includes the probe from chart zero since its initial energy is $O(\delta)$.

Let $X_i=p_i X$. In chart 1 challenge the winner with the approximation to $X_2$, and vice versa. The deficiency of either approximation is $d_X+o(1)$ by drift. After transporting the **unpenalized** terms,
$$
 g(X_1,X_2)+e_A(X)^2\le o(1),\qquad g(X_2,X_1)+e_A(X)^2\le o(1).
$$
Adding gives $e_A(X)=o(1)$, hence $d_X=o(1)$ by (1). The scaled energy penalty was controlled on the actual opponents, not compared by Lipschitz continuity.

**Shortcut: hard energy budget.** Instead restrict both players to $E\le\alpha$ and play $g(X,D)+d_X-d_D$. For each single-letter opposite approximation $D$, consider the feasible direction $|I-C_D\rangle\langle I-C_D|$ up to unit step: the squared energy stays at most $5 E(D)^2\le\alpha^2$. By the same monotonicity as in (1), but now for the maximizing player, the score can increase by at least $d_D^2/2$ over this step. Thus the two displayed inequalities hold with $d_X^2/2$ replacing $e_A(X)^2$. This saves the identity test, the energy price and the need for an exact optimizer. It uses a polynomial partial fill as a comparison only, not bistochastic completion. Prefer the penalized version if even that comparison on transported tests is undesirable.

**One whole product test.** Use $Y,Q,Z,D_*=ZY$ of `unify-game.md`. Product deficiency is at most the sum of the deficiencies by $\tau((I-C_U)(I-\sum v_i v_i^*))\ge0$ for $UV$ (here $C_U$ means its column marginal). Thus $d_Y=d_X$, $d_Z,d_{D_*}\le3d_X$, also for the leave-one-out versions. The corresponding opposite approximants have both penalties $o(1)$. Omitting chart $i$ throughout costs at most $3\sqrt{2/n}$ by contractivity, so $g(X_i,D_*)\le o(1)$ uniformly. Convexity gives $g(Y,D_*)\le o(1)$, hence $m_Y(D_*)\le1/2+o(1)$. This is an upper bound only; the lower bound follows next.

## Subunital defect and rigidity

Let $F,T,K_z,\widehat F,\widehat T$ be as in the note, $C_Z=\sum z^*z$. The total fit penalty of $T L_z$ summed over $z$ is **at most** the penalty of $T$, since $\sum L_z L_z^*\le I$. Completing squares therefore yields
$$
 m_Y(ZY)\ \ge\ \sum_{i,h}\frac{a_h}{a_i+a_h}\sum_z\|zv_i v_h\|^2
 +\sum_z\big(\|K_z Y\|^2+\|\widehat K_z\|_{HS}^2\big).
$$
The first term is at least $m_Y(Y)-d_Z$: dropping the weights in the loss bounds it by $\tau((I-C_Z)\sum_{i,h}v_i v_h^2v_i)\le d_Z$. And $m_Y(Y)=\tau(C_Y^2)/2\ge1/2-d_Y$. This proves the near-tie and vanishing of both errors with no operator-norm control on a marginal defect.

There are just two further changes to rigidity:

* The stacked $(L_{v_l})_l$ is not isometric. For $W=L_B\widehat F-\widehat F L_B$ we know $\sum_l\|L_{v_l}W\|_{HS}^2=o(1)$. The sum of $ww^*$ over all output columns of $\widehat F$ is $\le I/4$ by the explicit coefficient bound and sub-bistochasticity of $Y^2$. The same bound holds for either unitary change, so the column sum for $W$ is $\le I$ by $(x-y)(x-y)^*\le2xx^*+2yy^*$. Thus the missing squared norm is at most $d_Y$. Alternatively, use $D_*=(Y+QY+Y^3)/3$ for the square argument and its adjoint symmetrization for the game: swapping $QY$ and $YQ$ costs $o(1)$ by $|[B,Y]|=o(1)$, so $m_Y$ changes by $o(1)$ after aligning labels. Then $z=I,B$ give commutation directly.
* All product-rule and frame **upper** bounds need only contractions. In the last reflection step, $C=[H,B]^*[H,B]$, the two-letter weights sum to $\tau(C\sum_{i,h}v_i v_h^2 v_i)\ge\tau(C)-4d_{Y^2}\ge\tau(C)-8d_Y$. This is enough. The middle reversal and Cauchy–Schwarz are unchanged. Thus $\tau(C)=o(1)$ as before.

## Referee details on the original squares

1. The converse dependence on the row covariance follows from reciprocity because the **input** covariance already determines the cost for every fixed row representative. All spectral representatives here use nonzero eigenvalues only. In degeneracies the real orthonormal basis can be chosen separately in each eigenspace, and the conjugate-linear symmetry of the **whole** test is sufficient. Products themselves need not have orthogonal columns. In particular $YQ$ in $Z$ need not be adjoint-invariant; only $ZY$ is played in the original argument.
2. With $S=DD^*$, the cross term in the stability bound is $\operatorname{Tr}(PF^*GS)=\operatorname{Tr}(PF^*AF)\ge0$, not a presumed commuting product of positive operators. Thus $\|PD\|\le\|D\|$ including when $PD=0$. The subdivision bound is uniform along a fixed segment for each fixed nonempty row since $\min_h a_h>0$ there; take the subdivision limit **before** changing rows or dimensions. The derivative route also works. Joint continuity needs the dimension-independent bound in one slot and reciprocity, not continuity of a selected eigenbasis.
3. In completing squares the target for $Y$ is $L_zR$, the fit is $TL_z$, and the optimizer $L_zF$ follows by multiplying the normal equation on the left. The two Gram sums of $Z$ have genuinely different uses (input to the fit penalty versus output of the optimal cost). No inequality moving a singular $L_z$ through a projection is needed. $z=I$ means the identity family with coefficient $1/2$, and $v_lB$ has coefficient $1/\sqrt8$; unscaling is harmless.
4. On $w=v_lv_jv_i$, summing first in $l$ uses $\langle u,w\rangle=\langle u v_i v_j,v_l\rangle$ by cyclicity and Hermiticity. This puts the restriction $a_l\le a_h$ on the correct end. The other restriction $a_i\ge a_h$ is used only after the frame estimate. $C$ is moved through two unrestricted factors by the product rule, never through the predictor. For reversal the involution is $(l,j,i,h)\mapsto(h,i,j,l)$, preserving the two-pair event, swapping the endpoint comparison, and fixing the norm by adjoint. The unrestricted pair-event sum is $\tau(CPCP)$ because summing the **left** Gram uses $v_jv_l^2v_j$ and the right uses $v_iv_h^2v_i$. For the final swapped weights the exact difference is $\tau([C,w]w^*)$, requiring only the commutator with $Y^2$. The conclusion uses $\|[H,B]\|_2^2=\tau(C)$, not its operator norm.

**Negative check.** Without the two-single-letter step, testing identity bounds the deficiency only by $1/2$. Raising its penalty coefficient to $L$ alone gives only $L d_X\le1/2$, whereas the product opponent may pay $3L d_X$. There is no automatic near-tie from this bound. Likewise, small normalized trace defect does not justify canceling a near-isometry on arbitrary HS columns; the explicit row-Gram domination above is essential for that argument.
