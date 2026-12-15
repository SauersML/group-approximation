# Uniform counting collapse: audit and normal-subgroup extension

**Verdict.** The whole-group conclusion holds. Iterating the square-root threshold recursion alone does not give uniform constants: its multiplicative loss can diverge as the starting threshold tends to zero, and zero never moves. One linearization on a large subspace fixes both issues.

Let $G$ be finitely generated, $H\triangleleft G$ finitely generated **as a group**, with finite abelianization. Suppose all homomorphisms of $G$ into tracial metric ultraproducts of finite unitary groups kill $H$. Fix ambient generators and words for generators $h_1,\ldots,h_k$ of $H$. For arbitrary ambient unitary tuples write $V_i=h_i(U)$, $n_t(A)=\#\{j:s_j(A)>t\}$ and $Bv=((V_i-I)v)_i$. There are a finite set $R$ of ambient null words and constants $C,c>0$ such that in every dimension, simultaneously for $t\ge0$,
$$ n_t(B)\le C\sum_{r\in R} n_{ct}(r(U)-I). \tag{1} $$
This implies the same bound for each generator of $H$. For $H=G$ the abelianization is trivial by separation of finitely generated abelian groups by characters.

## Uniform small scales

Choose $m\ge1$ with $h_i^m$ a product of commutators in $H$. Thus there are words $w_i$ in the $h_j$ trivial in $G$ with exponent vector $m e_i$. Let $L\ge1$ bound their lengths. Set $T=1/(4L^2)$ and $M=n_T(B)$. Edit each $V_j$ spectrally to $W_j$ by replacing deviations $>T$ by identity; each change has rank at most $M$. Write $D(v)=\max_j\|(W_j-I)v\|$. Then
$$ \|(w_i(W)-I)v-m(W_i-I)v\|\le L^2 T D(v). $$
Indeed telescope the product as prefix times letter deviation. Dropping a prefix of length $a$ costs at most $aT D(v)$; replacing an inverse deviation by the negative forward deviation costs at most $T D(v)$, since $W_j^{-1}-I= -W_j^{-1}(W_j-I)$. On the common kernels of all edits and $w_i(W)-w_i(V)$ we lose codimension at most $K M$, $K=k(1+L)$. Further remove the right singular spaces of $w_i(V)-I$ above $u=t/(2\sqrt k)$. Then $(m-1/4)D(v)\le u\|v\|$, hence $\|Bv\|\le t\|v\|$. By min-max,
$$ n_t(B)\le K M+\sum_i n_{t/(2\sqrt k)}(w_i(V)-I). \tag{2} $$
This works literally at zero. All null words may be used directly, or reduced to finitely many given defining relators by fixed normal-closure expressions, telescoping and dividing thresholds by the number of factors.

## The macroscopic estimate

Claim $M\le C_0\sum_{r\in R_0} n_\eta(r(U)-I)$ for some finite set and fixed $\eta>0$. Otherwise take tuples indexed by $j$, $M>0$, such that every fixed ambient null word has $n_{1/j}(r(U)-I)=o(M)$, by exhausting the countable list. By (2), for every fixed $s>0$, $p_s=1_{(s,\infty)}(|B|)$ has rank at most $KM+o(M)$. Pass to a subsequence on which $\operatorname{rank}(p_s)/M$ converges at all $s=T2^{-l}$, $l\ge0$. These limits are nondecreasing in $l$ and bounded by $K$.

For each ambient generator $x$ write $x^{-1}h_i x$ as a word $f_{ix}$ in the $h_j$. Outside a common subspace loss $o(M)$, all differences $U_x^{-1}V_i U_x-f_{ix}(V)$ have norm on vectors at most $1/j$ times vector norm (use the null word with $f_{ix}^{-1}$ on the left). On the remaining subspace intersected with $1-p_b$, telescoping gives
$$ \|B U_x v\|\le \sqrt k (F b+1/j)\|v\| $$
where $F$ bounds these word lengths. Thus for $0<b<a\le T$ on the grid, with unnormalized HS norm,
$$ \|p_a U_x(1-p_a)\|_{HS}^2\le \operatorname{rank}(p_b-p_a)+o(M)+\operatorname{rank}(p_a) k(F b+1/j)^2/a^2. $$
Indeed split off the intermediate band and exceptional directions orthogonally, then use the operator bound and output rank. Take $a=T2^{-l}, b=T2^{-2l}$, first $j\to\infty$ then $l\to\infty$. The RHS divided by $M$ tends to zero. Both off-diagonal blocks have equal HS norm. Diagonalize slowly to get $p=p_a$ with $M\le d'=\operatorname{rank}(p)\le (K+1)M$ and all leakages $o(\sqrt M)$.

Replace each compressed generator by a unitary polar completion on $p$; squared HS cost is at most squared leakage by $(1-s)^2\le1-s^2$ on $[0,1]$. Hence each fixed word on these unitaries differs from its compression by $o(\sqrt M)$ in HS by telescoping, also for inverses. Every null word compresses to identity up to squared error $\le 4o(M)+d'/j^2$ by singular truncation. Yet $\|Bp\|_{HS}^2\ge T^2 M$, and replacing the $V_i$ on inputs in $p$ by the compressed word evaluations costs only $o(\sqrt M)$ in HS including leakage. This contradicts the hypothesis on $H$ in the normalized HS ultraproduct of dimensions $d'$. Bounded dimensions are harmless (repeat blocks if necessary). This proves the claim. Combine with (2) using $c\le\min\{1/(2\sqrt k),\eta/(2\sqrt k)\}$ since $\|B\|\le2\sqrt k$.

For the whole group alone, taking $h_i$ to be the ambient generators, one can instead use the suggested rounding: choose fixed tiny $\epsilon<T/(2\sqrt k)$ and retain only deviations above $\epsilon$. The span of their ranges reduces the rounded tuple, has dimension $\le k n_\epsilon(B)\le k(K+1)M$ eventually, and stacked HS displacement there is at least $(T-\sqrt k\epsilon)\sqrt M$ by testing on $p_T$. Fix a finite normalized HS implication for separation $T/(2\sqrt{k(K+1)})$ in stacked norm **before** choosing $\epsilon$; its relator lengths are then fixed and rounding costs at most length times $\epsilon$ in operator norm. Original relator errors restricted to the span have normalized HS tending to zero since its dimension is $\gtrsim M$ by the displacement bound. This gives the same contradiction. One cannot simply restrict arbitrary ambient generators to this span in the relative case.

## Scope

Integrate the counting inequality with counts capped at each Ky Fan index to get weak majorization by $(\max(1,C)/c)\sum_{r\in R}s(r(U)-I)$, hence every unitarily invariant norm, including operator norm. In particular norm ultraproduct homomorphisms kill $H$ (MF obstruction if $H\ne1$); zero gives a rank estimate **for unitary tuples**, not arbitrary invertible matrices. Constants from compactness are not supplied effectively. No extension here to mere finite normal generation, arbitrary tracial-kernel elements, or infinite abelianization: the finite local linearization and bounded active dimension need justification in those settings.
