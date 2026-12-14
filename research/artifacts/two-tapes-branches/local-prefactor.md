# Product-line masks: local exponential precursor for arbitrary prefactors

**Proposed proof.** For fixed finite generators $S$ of $K=G_R$ in $G=2V$, there are $a,b,s_0>0$ and probabilities $M_m$ supported on words of length at most $a m$ such that, uniformly over Hilbert representations with $\|\pi(g)\|\le C e^{s|g|}$ and $0\le s\le s_0$,
$$\max_{h\in S}\|\pi((h-1) M_m)\|\le b C^b 2^{-m}.$$
This supplies (2) of `linear-signs.md`, since $\|\pi(M_m)\|\le C e^{s_0 a m}$. Given a random address, sparse masks all meet precisely there, so reordering their associated factors changes their product by the desired local action. Nevertheless the orders have exponentially close means by expanding conditional line incidence operators.

## Masks and cost

Work internally in $R$ by stripping its first zero, and write $a_i(h)$ for $h$ applied behind a first-tape address $i$ and trivial elsewhere. By perfectness of $K$, write each $h\in S$ as a finite product of commutators $p t p^{-1}t^{-1}$. Make one fixed list of $L$ factors $h_j$ by concatenating all the four-letter blocks, retaining distinct positions even for equal factors. The baseline order $\sigma_0$ uses $p p^{-1}t t^{-1}$ in every block and has product $1$. For each $h$, order $\sigma_h$ uses commutator order in just its own blocks, and has product $h$.

Take $q=2^k$ sufficiently large depending only on $L$, and $X=\mathbb F_q^3$ coded by $3k$ bits. Addresses are $i\in X^m$. Partition the $q^2+q+1$ directions in $X$ into $L$ pools $D_j$ of sizes at least $q^2/(2L)$. For position $j$, a mask $U_j$ is a Cartesian product of $m$ affine lines, with directions in $D_j$. Put
$$H_j(U_j)=\prod_{i\in U_j}a_i(h_j).$$
Each such word costs $O(m)$, constants allowed to depend on $q$ and the list. Here is an explicit chart. For each line $\ell$ fix a bijection $c\mapsto d_\ell(c)$ from $k$-bit strings onto its coded points. In ambient coordinates (the first zero is the marker of $R$), extend
$$(0u,cv)\mapsto(0d_\ell(c)u,v)$$
to a prefix bijection of the full space by matching nonempty clopen complements. There are finitely many such maps. Apply them for the $m$ lines in reverse order, giving $T$. The marker zero stays in front at each step. This sends $R$ onto the product of line strips inside $R$, with the first $km$ second-tape bits turned bijectively into the line address, and with both residual tails unchanged. Thus $H_j(U_j)$ is $T$ times the action in $R$ behind **all** second prefixes of length $km$, times $T^{-1}$. The latter diagonal costs $O(m)$ by the cheap diagonal of `attack-local.md` with tapes interchanged. Also choose $U(i)$ of length $O(m)$ with $U(i) a_i(h) U(i)^{-1}=h$ simultaneously for all $h$: invert the chart inserting address $i$ into $R$, via fixed child insertions in reverse order.

## One-letter incidence

On lines in pool $j$ use uniform law $\nu_j$ (uniform direction then uniform coset). For $x\in X$, $\nu_{j,x}$ is the uniform direction through $x$. The centered operator from line functions to point functions with rows $\nu_{j,x}-\nu_j$ has Hilbert $L^2$ norm at most $\lambda=\sqrt{2L(q+1)/q^2}$, all measures normalized. Indeed the uncentered operator times its adjoint averages a point function along a random direction in $D_j$ through the input point. Each nontrivial additive character has eigenvalue at most $(q+1)/|D_j|$, since its corresponding nonzero linear form vanishes on just $q+1$ projective directions (use the nondegenerate field-trace pairing). Centering removes the constant. The bound tensorizes on independent letters for Hilbert-valued functions. For two different pools, independent unconditional lines meet with probability $1/q$: given the first line and the second direction, its $q$ points lie in distinct cosets among $q^2$.

## Permutation estimate

Conditional on $i$, independently for every $j$ and letter $u$ draw the line with law $\nu_{j,i_u}$. Distinct masks meet in exactly $\{i\}$ because pools are disjoint. Write $W_\sigma(i)$ for the mean group-ring product of the $H_j$ in order $\sigma$ (first written factor on the left). Therefore as an exact identity
$$ W_{\sigma_h}(i)=a_i(h)W_{\sigma_0}(i).$$
Indeed at every other address at most one factor acts, and all factors preserve each address. We prove for any two orders and any $v$ that
$$\|\pi(W_\sigma(i)-W_\tau(i))v\|_{L^2_i}\le B_L D^L 4^{-m}\|v\|,\qquad D=C e^{s c m},$$
where $c$ bounds each mask and chart length divided by $m$. Here $i$ is uniform. All constants below are independent of $C,s,m$.

Expand each letter law as $\nu_j+(\nu_{j,i_u}-\nu_j)$. For $J\subseteq[m]$ denote by $A_{j,J}(i_J)$ the average of $\pi(H_j)$ with the centered signed laws on $J$ and the unconditional laws elsewhere. Its pointwise norm is at most $2^{|J|}D$. Each order expands into the same $2^{Lm}$ tuples $(J_j)$, with its own ordering of these operators.

* If $|\bigcup J_j|\le m/2$, at least $m/2$ letters are unconditional for every factor. On these independent letters, the probability that any pair of masks can intersect is at most $\binom L2 q^{-m/2}$ by the one-letter computation. On the complement the factors commute exactly. Integrate the product difference against the same signed measure in both orders, bounding all other letters by total variation. This costs at most $2D^L\binom L2 2^{Lm}q^{-m/2}\|v\|$ pointwise.
* Otherwise estimate each order separately. Assign each letter of the union to its **rightmost** occurrence in that order. Some factor $j$ has a set $F$ of at least $m/(2L)$ assigned letters. Fix all $i$ outside $F$. The vector $w$ from applying all factors to the right to $v$ is independent of $i_F$. The average $A_{j,J_j}w$ is the tensor of $|F|$ centered incidence operators applied to a function of the corresponding lines, of sup norm at most $2^{|J_j|-|F|}D\|w\|$ by integrating all remaining letters of $j$. Hence its $L^2_{i_F}$ norm gains $\lambda^{|F|}$. Bound all left factors pointwise, regardless of their dependence on $i_F$. The term is bounded by $D^L2^{Lm}\lambda^{m/(2L)}\|v\|$ in $L^2_i$.

Triangle inequality over all terms proves the estimate on taking $q$ large enough that $2^{2L}\max(q^{-1/2},\lambda^{1/(2L)})\le1/4$. No cost depending on $m$ was hidden in the number of factors or the one-letter alphabet.

## Conclusion

Take $M_m=\mathbb E_i U(i)W_{\sigma_0}(i)$. This is a finite probability of radius at most $(L+1)cm$. By intertwining and the permutation estimate, each $\|\pi((h-1)M_m)v\|$ is bounded by $B_L D^{L+1}4^{-m}\|v\|$. Choose $s_0>0$ with $s_0 c (L+1)\le\log 2$. This proves the asserted decay.

**Failures avoided.** A parity sieve fixing $i$ only projects away some unwanted sign patterns (four addresses with zero xor are invisible). Replacing the value of a random affine mask at $i$ by zero does give a single-generator derivative estimate by Parseval, but the corresponding mean need not be close to the unmodified mean, obstructing iteration over noncommuting generators. Also a one-letter incidence norm strictly less than one does not give a small second norm on the entire tensor product: functions of one letter survive. The centered expansion handles precisely those low-union terms by disjointness instead, and a fresh-coordinate argument, not operator-valued Parseval, controls the remaining ordered products.
