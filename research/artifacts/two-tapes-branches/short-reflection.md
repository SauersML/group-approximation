# Two elementary finishes for the prediction game

**Verdict.** For shortest exposition keep the original test and use the Gram double count. To delete the four-letter reversal and the $Y^3$ test term altogether, use a three-letter local maximum and a trace cutoff. No independence or group rigidity theorem is needed.

Use normalized trace $\tau$, $\|x\|_2^2=\tau(x^*x)$, and sum squares over free labels. Let $Y=(v_i)$ have orthogonal Hermitian columns, $a_i=\|v_i\|_2^2>0$, $\sum v_i^2=I$. For unitaries $H,B$ commuting with $Y$ up to vanishing summed error put $K=[H,B]$, $C=K^*K$. Then $\|C\|_{op}\le4$, and $K,C$ almost commute with $Y,Y^2$ by the product rule (multiplying on either side by a full list preserves summed mass). All limits are along the sequence under study.

## Count blocks instead of paths

Given $\sum_{j,\ a_l\le a_h\le a_i}\|v_l v_j C v_i v_h\|_2^2=o(1)$, make a block row $U$ of $K v_i v_h$ for $a_i\ge a_h$, sorted by increasing $a_h$. **The estimate kills the upper triangle of the Gram matrix $U^*U$**: its $(j,l),(i,h)$ block is $v_l v_j C v_i v_h$. By Hermitian symmetry and Cauchy–Schwarz,
$$
\tau(UU^*)^2\le\tau((UU^*)^2)=\sum_{r,s}\|(U^*U)_{rs}\|_2^2=o(1).
$$
The equality follows by expanding blocks and cycling trace, without normalization by the block count. The full row has squared mass $\|K\|_2^2$; discarded blocks have at most the retained mass plus $o(1)$, since for $w=v_i v_h$,
$$
\sum_{i,h}\left|\|K w\|_2^2-\|K w^*\|_2^2\right|=\sum_{i,h}|\tau([C,w]w^*)|\le |[C,Y^2]|=o(1).
$$
Thus $\|K\|_2=o(1)$. This repackages the reversal and removes the auxiliary $P$.

## Really delete four-letter reversal: count local maxima

Use $D_*=(Y+Y^2+YQY)/3$ with $Q=(B,B^*)/\sqrt2$, sums meaning mixtures. This is adjoint invariant in covariance, and keeps the leave-one-out bound by telescoping. The chart approximation of this modified test is an input; alternatively keep the original test and ignore its $Y^3$ error. Here are the precise least-squares inputs needed from `unify-game.md`: for fits $T,F$ on $D_*,Y$ respectively, writing hats for scaling component $h$ by $\sqrt{a_h}$, we have
$$
\widehat T L_z\simeq L_z\widehat F,\qquad T_h(zv_i)\simeq \frac{a_i}{a_i+a_h}zv_i v_h
$$
for $z=I,v_l,v_l B$ by the completed-square defect. Here $L$ means left multiplication and $\simeq$ means vanishing summed HS error for maps, summed $2$-norm error for columns. The first relations give $\widehat T\simeq\widehat F$ and $L_B\widehat F\simeq\widehat F L_B$ by cancelling the stacked isometry $(L_{v_l})_l$. Columns of $\widehat F$ on $v_i/\sqrt{a_i}$ are $\sqrt{a_i a_h}\,v_i v_h/(a_i+a_h)$ and zero on the remaining basis, so almost commute with $H$ in summed norm. Right composition with $L_B$ preserves that estimate. Subtracting $B$ times the original commutators yields $L_K\widehat F\simeq0$, hence $L_C\widehat T\simeq0$.

For $z=v_l$ the input frame on $a_l\le a_h$ is bounded by $a_h I$ since $\sum_{i,l:a_l\le a_h}|\langle u,v_l v_i\rangle|^2\le a_h\sum_i\|u v_i\|_2^2=a_h\|u\|_2^2$. Thus the summed squared norm of $C T_h(v_l v_i)$ there is bounded by $\|L_C\widehat T\|_{HS}^2=o(1)$. Retaining $a_i\ge a_h$ makes the prediction coefficient at least a half. Move $C$ past $v_l$; taking adjoints interchanges the endpoints at cost $|[C,Y]|=o(1)$ for moving $C$ past $v_i$. Hence
$$
\sum_{a_l,a_h\le a_i}\|v_l C v_i v_h\|_2^2=o(1).
$$
In words, a three-step walk almost never peaks in the middle. Order indices by $a_i$ breaking ties arbitrarily, set $S_i=\sum_{r\le i}v_r^2$, $S_0=0$, $X_i=Cv_i$. Restricting both endpoints to indices $\le i$ gives
$$
\sum_i\|S_i^{1/2}X_i S_i^{1/2}\|_2^2=o(1). \tag{1}
$$

**Counting lemma.** For $0<t<1$ let $E_i$ project onto eigenvalues of $S_i$ below $t$. Then $\sum_i\tau(E_i v_i^2)\le t$. Indeed $f(S)=\tau((tI-S)_+)=\max_{E\text{ projection}}\tau(E(tI-S))$ by diagonalization. Testing $E_i$ at the previous step gives $f(S_{i-1})-f(S_i)\ge\tau(E_i v_i^2)$, and the entire budget is $f(0)=t$.

In an eigenbasis of $S_i$, (1) weights each squared entry of $X_i$ by the product of its row and column eigenvalues. Outside low rows and columns this is at least $t^2$. Low columns have total mass $\sum_i\|X_i E_i\|_2^2\le16t$ by the lemma; low rows have the same bound up to $o(1)$ since $X_i\simeq X_i^*$. Thus $\|C\|_2^2=\sum_i\|X_i\|_2^2\le32t+o_t(1)$. Take the limit superior and then $t\downarrow0$ to get $\|K\|_2^2=\tau(C)\to0$.

**Failure of a naive walk proof.** Reversibility alone does not force peaks. Choose a uniform starting point on a cycle of $m\ge3$ distinct labels in increasing cyclic order and a fair direction, then walk three consecutive labels. This stationary reversible triple law peaks only with probability $1/m$. Conditional independence of the two endpoints is also not automatic for matrix products. The trace budget is the extra fact about these walks. No group-side chart verification is claimed.
