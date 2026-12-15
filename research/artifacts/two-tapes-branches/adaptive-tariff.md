# Trial-price erasure fails on a single exact edge

**Negative for a greedy comparison, not a Brin model.** Even with no corner losses, exact regular readers of arbitrarily large fixed size and unital algebras with square-zero radicals, adaptive greedy input prices can move arbitrarily far in the wrong direction on more than $1/12$ of the space. The same examples work simultaneously for all constants in an arbitrarily long interval $[1,C]$. The issue is a subsidy from other inputs, not instability at a phase transition.

## Rule

At prefix $J$ use the first positive trial price $t$ where $H_{L,ct}(T)\le t s_J(T)$ for some $s_J(T)=\dim((J+T)/J)>0$, and append $J+T$ (notation of `alien-code.md`). Equivalently minimize
$$\frac{f_{L,D}(T)}{s_J(T)-c h},\qquad h=\operatorname{codim}D,\quad s_J(T)>ch.$$
Here $D$ is an output dual test. For unital pencils and $c>1$ equivalence follows since zero restriction requires $h\ge\dim T$. At $c=1$ use the ratio rule to avoid vacuous zero-denominator ties; for $c\le1$ erasing the whole output already passes the initial trial at every positive price. The ratio minima exist by finiteness and increase weakly. The result holds for every tie breaking in this rule.

## Construction

Take the regular module $E$ of any finite reader group, $a=\dim E$. Write $V=U\oplus Y$ where $U=E\otimes\mathbb C^N$, $Y=\bigoplus_{j=1}^n Y_j$, $Y_j=E\otimes\mathbb C^{Nu_j}$, $u_j=4^{-j}$. Set $q=3/20$, and take $Q\subset U$ the first $qN$ base columns with all their $E$ copies. Choose integers $G_j=B^j$ with $B$ a large multiple of 20 compared with $a$, and $N$ divisible by $20\cdot4^n$ with $Nu_j>G_j$ for every $j$.

At level $j$, column $i$ (numbered from zero) is joined to $G_j$ consecutive cyclic rows starting at residue $i\bmod Nu_j$. Permute the column labels at this level so that the first $qN$ columns have residue counts periodic of period 20, each count either $\lfloor q4^j\rfloor$ or $\lceil q4^j\rceil$, of mean $q4^j$. This is possible since $20\mid Nu_j$. Hence every row has $G_j/u_j$ neighbors, exactly $qG_j/u_j$ in $Q$. The full bipartite graph is connected by overlapping cyclic intervals.

Let $L$ consist of scalar identity plus the pattern from $Q$ to the $Y_j$, one independent scalar times $I_E$ per edge. Let $M$ have independent $M_a$ diagonal blocks per base column of $U$, a separate common $M_a\otimes I$ on $Y$, and independent arbitrary $a\times a$ blocks on the full pattern from $U$ to $Y$. These are unital algebras, $L$ commutes with the reader, and $M$ contains even $\operatorname{End}(E)L$ (linear span). Thus (3) of `packing-audit.md` is exact.

For $1\le c\le (0.72)4^n$ choose $k$ with $0.18\le cu_k\le0.72$; the intervals abut. Write $p=\dim V-\dim Q$.

## Source

If $T$ projects to $s$ dimensions in $Q$, then
$$f_{L,D}(T)\ge (G_k/a)(s-qh/u_k).$$
Indeed take pivot columns of the projection and pivot rows of the restriction of $D$ to $Y_k$. Order the $E$ copies first, in opposite orders for the two factors, using last pivots. Matched copies on present edges give independent leading variables for distinct base edges: in the common copy only earlier base columns or earlier base rows can also occur, and other copies cannot match. Restrict the pencil to level $k$ only. Each pivot column has $G_k$ neighbors and each missing row costs at most $qG_k/u_k$ edges. Each variable was counted at most $a$ times.

The first price is $1/p$ on $P=Y\oplus(U\ominus Q)$: if the denominator exceeds $p$ then $s>ch$, and the bound above is at least $(G_k/6a)s>2$ for large $B$, while $\dim V/p<2$. For denominator exactly $p$ and $s>0$ the same bound holds since $s\ge ch$. Smaller denominators cannot tie by unitality. After $P$, every price is at least $G_k/a$ since $q/u_k<c$ and the new dimension is at most $s$.

## Target: first remove $Y$

Put $m=\dim Y/a$. For a subspace $Z\le E\otimes\mathbb C^m$ of dimension $v$ and output test of codimension $h_Y$, the restriction dimension of $M_a\otimes I_m$ is at least $a(v-h_Y)/m$. Identify the test with an orthogonal projection $P_D$ via a Hermitian metric. The map $X\mapsto P_D(X\otimes I)P_Z$ between Hilbert-Schmidt spaces has squared operator norm at most $m$, and sum of squared singular values at least $av-ah_Y$ by summing over matrix units (before output projection the sum is $av$, and even on full input the loss is only $ah_Y$). If equality in the rank bound holds with positive rank, then $Z=A\otimes\mathbb C^m$ for some $A$. Indeed every $X$ orthogonal to the kernel attains the norm bound, so $\operatorname{im} X^*\otimes\mathbb C^m\subset Z$ and $\operatorname{im} X\otimes\mathbb C^m\subset\operatorname{im}P_D$. Fix a nonzero $b$ in one such output image. For any coefficient $z$ of a vector of $Z$ along a multiplicity coordinate, $bz^*$ is orthogonal to the kernel by testing that vector against $b$ in that coordinate. Hence $z\otimes\mathbb C^m\subset Z$, as claimed.

For general $T$, put $Z=T\cap Y$, $s=\dim\operatorname{pr}_U T$, $h_Y$ the deficiency of $D$ projected onto $Y^*$, $h_U=h-h_Y$ the deficiency of $D\cap U^*$ in $U^*$. Testing $Z$ and separately the $U$ diagonal blocks against $D\cap U^*$ gives
$$ f_{M,D}(T)\ge (a/m)(v-h_Y)+a\max(0,s-h_U).$$
The diagonal bound follows by counting present edges in disjoint full $a\times a$ blocks with input and output pivots, losing at most $a$ edges per missing output. If $J=A_0\otimes\mathbb C^m\subsetneq Y$, an extension by a complementary reader direction times all multiplicities costs $a/m$. The bound shows this is optimal. In a tie $s=h_U$, $Z\cap J=0$, and the repeated-block bound is tight with positive rank. Thus all pattern evaluations vanish, since the evaluations on $Z$ alone already span the restriction and involve only the repeated $Y$ variable. For $s>0$ this forces $D$ projected onto $Y^*$ to miss a whole base row with all reader copies (some nonzero input column is joined there by arbitrary matrix blocks). This contradicts the full multiplicity output direction $b$ above. Hence $T=Z$, and the equality characterization continues the induction until $J=Y$.

## Target: all remaining inputs enter together

Write $g_j=aG_j$. For $J=Y$ and $s=\dim\operatorname{pr}_U T$, take pivots of the projected test on $Y^*$, missing $h_j$ rows in $Y_j$ with $\sum h_j=h_Y$. Then
$$ f_{M,D}(T)\ge a(s-h_U)+\sum_j\max\{0,g_j(s-h_j/u_j)\}.$$
Indeed on pattern variables use pivot inputs and pivot outputs, with leading independent entries on each present edge. These evaluations are independent modulo the diagonal evaluations against $D\cap U^*$ by restriction to the pattern. All physical edges now have independent variables.

Let $t$ be the unique positive solution of
$$t=a+\sum_j\min(g_j,ctu_j).$$
Existence and uniqueness follow by dividing by $t$ and strict decrease. We have $ct>a$ and
$$t\le (a+\sum_{j<k}g_j)/(1-c\sum_{j\ge k}u_j)\le25(a+\sum_{j<k}g_j).$$
Thus $ctu_k<g_k$ for large $B$. Adding $cth$ to the restriction bound gives at least $ts$, term by term. Equality is attained with full $U$ input and erasing precisely the levels with $ctu_j<g_j$: the remaining denominator is positive by the defining equation and $a>0$. Any minimizer must have $h_k=u_k s$ by strictness. Equality at level $k$ requires every neighbor of a pivot input to be missing, and every missing row to have all its neighbors among the pivot inputs (the edge-count bound is tight). Connectivity of the full physical graph forces $s=\dim U$. Hence $t$ is the only price after $Y$.

## Consequence and limits

Taking $B/a^2\to\infty$, the minimum source price after $P$ divided by the maximum target price tends to infinity uniformly in the displayed $c$ interval. The intrinsic bad fraction is at least $q/(1+\sum u_j)>9/80$. The target buys a large cut collectively, while the source has already used up the inputs that could have helped pay for it. Reader gain on the raw restriction term cannot change this imbalance. Letting $n$ grow covers any fixed distribution of common constants on $[1,\infty)$ in the limit. This also refutes multipliers $c=c(\dim J/\dim V)$ nondecreasing in the current prefix percentile and taking values in the displayed interval. The first source step works for its own multiplier, the target steps up to $Y$ work for any multipliers, and one chooses $k$ using the target multiplier at $Y$. After $P$ all source multipliers are at least this large, so the same level-$k$ lower bound applies. Nondecreasing multipliers preserve price order. I do not address arbitrary percentile schedules or non-greedy joint selection across charts. The example does not supply two opposite diagrams or settle unrestricted good relations.
