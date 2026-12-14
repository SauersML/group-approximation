# Two splits, no sorting (replacement finish for §5)

Keep the paper through $L_C\widehat T\simeq0$ and $|[C,Y^2]|=o(1)$, where $C=K^*K$. The **actual predictor already splits each product into two complementary parts**. Use the very same split on the Gram matrix of the predictions. No cutoff, no discarded set, no ties. This is a local argument, using preceding steps as hypotheses.

## Suggested text

Put $b_{ih}=a_i/(a_i+a_h)$ and $W_{ih}=F_h(v_i)=b_{ih}v_i v_h$. The whole product is recovered by adding the adjoint of the opposite prediction:
$$v_i v_h=W_{ih}+W_{hi}^*.$$
We will show $KW\simeq0$. The data term for $z=v_l v_j$, followed by multiplication by $C$ and moving it past the first two factors, gives
$$C T_h(v_l v_j v_i)\simeq v_l v_j C W_{ih}.$$
To use the penalty on the left, multiply by $b_{hl}$. Indeed, for fixed $h$ and any matrix $u$, Bessel gives
$$\sum_{l,j,i} b_{hl}^2 |\langle u,v_l v_j v_i\rangle|^2\le \tfrac{a_h}4\sum_{j,i}\|u v_i v_j\|^2=\tfrac{a_h}4\|u\|^2,$$
since $a_l b_{hl}^2\le a_h/4$. Applying this to each row of $L_C T_h$ and summing in $h$ bounds the squared norm of the weighted left by $\|L_C\widehat T\|_{\rm HS}^2/4=o(1)$.

Multiply the weighted right by $b_{jl}\le1$ as well. This says
$$b_{hl}\, W_{jl}^* C W_{ih}\simeq0.$$
Exchange the pairs $(j,l)$ and $(i,h)$ and take adjoints. The matrix product is unchanged, but $b_{hl}$ becomes $b_{lh}$. Adding gives $W_{jl}^* C W_{ih}\simeq0$. Thus for $P=\sum_{i,h}(K W_{ih})(K W_{ih})^*$, cycling trace gives
$$|KW|^4=\tau(P)^2\le\tau(P^2)=\sum_{j,l,i,h}\| W_{jl}^* C W_{ih}\|^2=o(1).$$
Hence $CW\simeq0$. Also $C W_{hi}^*\simeq W_{hi}^* C=(CW_{hi})^*$ by the same commutation estimate for $Y^2$. Our first split now gives $C Y^2\simeq0$, so $\|C\|=o(1)$ by fullness and $\|K\|^2=\tau(C)=o(1)$, a contradiction.

## Dimension-free check

Write $e=|[C,Y^2]|$, $p=\|L_C\widehat T\|_{\rm HS}$, and $q=|(T_h(v_l v_j v_i)-v_l v_j W_{ih})_{l,j,i,h}|$, with fixed mixture weights removed. Multiplication by $C$ costs at most 4. Moving it through $v_l v_j$ costs at most $e$, because $\sum W_{ih}W_{ih}^*\le I$ by fullness. In Bessel, $v_l/\sqrt{a_l}$ are orthonormal in the normalized matrix Hilbert space and $\langle u,v_l v_j v_i\rangle=\langle u v_i v_j,v_l\rangle$; the row test uses $u=(L_C T_h)^*f$ for each vector $f$ in an orthonormal output basis. The scalar bound is just $4a_l a_h\le(a_l+a_h)^2$. Thus the weighted Gram array has norm at most $r=p/2+4q+e$, and the unweighted norm is at most $2r$. Cauchy–Schwarz is only on the original $d\times d$ matrix $P$, so $|KW|^2\le2r$; no factor involving $d$, the number of labels, or the smallest weight appears. Finally $\|K\|^2\le \|C\|\le2|CW|+e\le4\sqrt{2r}+e$.

## Teaching cue / rejected shortcuts

* For weights 3 and 1 the first prediction is three quarters of the product; the reversed prediction, turned back by adjoint, supplies the other quarter. Repeat this on the **two output labels** $h,l$ of a pair of predictions. A Hermitian array is always the sum of the array scaled by $b_{hl}$ and its adjoint. This is why the second split is chosen: it both matches the penalty scale and reconstructs everything. There is no probabilistic independence assumption.
* Dropping the second split and using Bessel unweighted costs $\max_l a_l$ where the penalty only pays $a_h$; their ratio is unbounded. The hard cutoff in the current paper addresses this correctly but then needs to count the discarded pairs. Trying $b_{lh}$ rather than $b_{hl}$ on the first pass has precisely the same large-$a_l$ problem.
* Using $K$ instead of $K^*K$ in the middle loses the exact exchange identity: taking adjoints changes $K$ into $K^*$. Using $CW\simeq0$ at the end also avoids inferring $K W^*\simeq0$ by adjoint from $KW\simeq0$ (that would only give $W^*K^*\simeq0$).
* It does not suffice to use only diagonal Gram blocks. For $N$ scalar columns each $1/\sqrt N$, the sum of squared diagonal blocks is $1/N$ while total squared column mass is 1. The trace calculation uses the full array recovered by exchange, not the diagonal.
