# Cyclic completion and a two-sided Edmonds bound

**Partial.** Generic trace-completion rank after independent multiplicity blowup lies between the two-sided noncommutative Edmonds threshold and **twice** that threshold, sharply. The two sides of an actual completion do not give freely noncommuting coefficients. A peeling argument realizes the estimate despite that constraint, and controls the whole deficiency profile. This gives exact reader scaling but not robust input prices.

## Completion versus detection

Let $L\le\operatorname{Hom}(V,W)$ be complex linear. For $S\le L$ write $a(S)=\dim\sum_{X\in S}\operatorname{im} X^*$ (algebraic dual) and $b(S)=\dim\sum_{X\in S}\operatorname{im} X$. Set
$$\rho=\max_{0\ne S\le L}\frac{\dim S}{a(S)+b(S)},\qquad \Delta(t)=\max_{S\le L}(\dim S-t(a(S)+b(S))),$$
with $\rho(0)=0$. These maxima have finitely many possible numerical data. Equivalently use subpencils supported in rectangles $L\cap(B\otimes A)$ with $A\le V^*,B\le W$. This is an intersection, not the kernel of a corner projection as in `rank-combinatorics.md`.

Set $L_q=M_q\otimes L$ with independent entries. A completion of a functional on $L_q$ is a map $Z:W^q\to V^q$ realizing it by $X\mapsto\operatorname{tr}(ZX)$. Define $c(L)$ as the infimum of $r/q$ for which rank at most $r$ suffices for a Zariski generic functional. For rational $t\ge0$ let $e_L(t)$ be the infimum over $q$ with $r=tq$ integral of the codimension of the closure of realizable functionals, divided by $q^2$.

Write $Z=PQ$ through $\mathbb C^r$. By cyclic trace the annihilator of the differential image is exactly
$$\{X\in L_q: XP=0,\ QX=0\}.$$
Indeed differentiate independently in $P,Q$ and use nondegeneracy of rectangular trace pairings. Thus the codimension is the minimum nullity of this test by generic smoothness. Direct sums of identical probes preserve normalized nullity: each pair of multiplicity groups gives one independent copy of the old kernel. Finitely many successful sizes at one rational rate can be synchronized by a common multiple.

**Claim.** For rational $t\ge0$ and rational $u>2t$,
$$\Delta(t)\le e_L(t),\qquad e_L(u)\le \Delta(t)/(1-2t/u),\qquad \rho\le c(L)\le2\rho.$$
Rate $2\rho$ works with finite probes. For the lower bounds test $M_q\otimes S$: the two images have dimensions at most $qr b(S)$ and $qr a(S)$.

For context, the formal test on $L$ sending $X$ to $p$ independent evaluations $Xv_i$ and $p$ independent evaluations $w_i X$ has image span on $S$ of dimension $p(a(S)+b(S))$. At rational rate $p/m$ take $m$ input copies of $L$ with independent coefficient maps into each output. On a subspace of $L^m$ the image span is determined by the sum $S$ of its projections, and its dimension as a domain is at most $m\dim S$, attained by $S^m$. Thus the noncommutative rank min-max theorem (shrunk-subspace formula and matrix blowup realization in characteristic zero) gives unrestricted threshold $\rho$ and normalized deficiency $\Delta(p/m)$ for this formal test. In genuine trace completion the multiplicity actions on block rows and columns commute instead.

## Peeling proof

The **one-sided** theorem does realize genuine probes. If $\dim S\le(p/m)a(S)$ for all $S\le D$, then for some $q$ divisible by $m$ a $Q:W^q\to\mathbb C^{pq/m}$ makes $X\mapsto QX$ injective on $D_q$. Indeed the pencil of maps $D^m\to(V^*)^p$ has entries $X\mapsto wX$ for independently chosen $w\in W^*$. By the projection argument it has no shrunk subspace, so some ordinary matrix blowup has full column rank. Rearrange its independent entries to give exactly $Q$ on a single block column of $D_q$, and each block column is tested the same way. Dually the $b(S)$ condition suffices for right probes.

Starting at $D=L$ take its effective input (quotient by common kernel) and effective output (span of all images). For nonzero $D$ put
$$\lambda=\min_{0\ne T\le V_{\rm eff}}\dim(D|_T)/\dim T.$$
If $\lambda\le u$, peel off $D|_T$ for a minimizing $T$ and continue on $\{X\in D:X|_T=0\}$ as a subspace of the original $L$. For $S\le D|_T$ its common kernel $K$ has dimension $\dim T-a(S)$, whence
$$\dim S\le\dim(D|_T)-\dim(D|_K)\le\lambda a(S).$$
So left probes at rate $u$ detect this quotient. If instead the transpose has such a minimum, use the dual step with right probes. Stop when neither step applies or the pencil vanishes. Each step decreases dimension. Take input representatives of $T$ and extend output covectors arbitrarily, or dually lift right probes through the common kernel. Each successful detection condition is nonempty open in the ambient probe entries after synchronization. Hence **one** generic pair works at every step. If $XP=QX=0$, the first quotient vanishes so all entries belong to the next pencil; induct. Final nullity is at most $q^2\dim D_{\rm final}$.

At a nonzero stop, testing both whole effective spaces gives $\dim D>u\max(a(D),b(D))$. This is impossible for $u=2\rho$, proving finite realization (zero is immediate). For $u>2t$ it gives $\Delta(t)\ge(1-2t/u)\dim D$, proving the profile estimate. The square full pencil $M_n$ has $\rho=n/2$ by $\dim S\le a(S)b(S)$ but $c=n$ since a generic functional uniquely specifies the entire matrix. Thus replacing constrained probes by free blowups is not an equality theorem.

## Tensor and corner laws

$$c(M_a\otimes L)=a c(L),\qquad c(I_a\otimes L)=c(L)/a.$$
The first follows by regrouping and synchronizing to a multiple of $a$. For the second, rank-$r$ probes test $I_a\otimes X$ exactly by concatenating $a$ right probes and stacking $a$ left probes on $X$. Conversely synchronize to make probe count divisible by $a$. Likewise $e_{M_a\otimes L}(t)=a^2 e_L(t/a)$ and $e_{I_a\otimes L}(t)=e_L(at)$. Independent block diagonal sums have $c$ equal to the maximum and $e$ equal to the sum: kernel conditions separate by blocks, with unrestricted probes in each block. Thus on a split invariant corner restricted to reader degrees $\ge R$, the independent matrix-unit pencil has $c$ at least $R^2$ times the correlated repeated pencil by monotonicity under pencil inclusion. This applies to averaged linear pencils in `packing-audit.md`, not automatically to unequal generic tangent entries in `variety-pack.md`.

For $D$ the projection of $L$ to an input subspace of codimension $h$ and output quotient of kernel dimension $k$,
$$c(L)\le c(D)+\max(h,k).$$
Include the entire deleted input complement among right probes and all covectors detecting deleted output coordinates among left probes, using fixed splittings. Any surviving matrix now has only the retained corner, and remaining probes detect that corner. Likewise $e_L(t+\max(h,k))\le e_D(t)$. On a corner of agreement and inclusion this controls the source by the **restricted** target, not the original target.

## Why these are not yet diagram prices

* Restriction can increase completion cost. The line spanned by a rank-$s$ matrix has $c=1/s$: the two probes on the coefficient matrix give $sr$ columns and $sr$ rows, leaving a nonzero outer product if both are insufficient. Thus the scalar identity has $c=1/d$ but on any input line its restriction costs one. Taking the monotone hull over subtests makes every nonzero scalar-identity test cost one, losing the repetition law. Even removing just one input can raise cost from $1/2$ to one for a line generated by a rank-two matrix in arbitrary dimension.
* On the line $T$ spanned by the identity tensor in $\mathbb C^a\otimes\mathbb C^a$, both $I_a\otimes\operatorname{Hom}(\mathbb C^a,\mathbb C)$ and its independent matrix-unit enlargement restrict to the full column $\operatorname{Hom}(T,\mathbb C^a)$ of cost one. There is no pointwise reader gain off split tests.
* Cheap rows affect the actual minimum rank. On $L=\mathbb C I+\operatorname{Hom}(V,Y)$ with $\dim Y=k<d$ one has $k\le c(L)\le k+1/(d-k)$: the rectangular free part requires $k$ by uniqueness of its generic completed rectangle and deleting $Y$ leaves one rank-$(d-k)$ generator. For $k=o(d)$ the corner bound has the right additive order but no relative control. This unital pencil is uniformly rank-close to scalars, and repeating on a fixed regular reader preserves the discrepancy.

The peeling theorem gives a constant-loss replacement of free two-sided rank by true cyclic completion. I do not have a simultaneous robust choice of prices or an unrestricted linear-soficity conclusion.

### A one-row deletion can *raise* completion cost without bound

The missing reverse corner bound is genuinely impossible. Take dimension $d=n+n^2+1$ with blocks $U,F,Y$ of sizes $n,n^2,1$. Write $N(X)$ for the matrix acting as $X$ on $U$ and as the flattened row of $X$ from $F$ into $Y$, zero elsewhere. The pencil spanned by $I$ and all $N(X)$ has $c\le1$: a single left probe per block row, selecting the $Y$ coordinate, detects every matrix entry of the pencil including the scalar (read it on the $Y$ input). After annihilating only $Y$ the pencil contains the full $U$ block and thus has $c\ge n$. The phenomenon is that vanishingly few coordinates can encode a large independent submatrix, making its generic dual functional cheap to complete **before** the cut. The same example works for a square-zero radical in a unital algebra: use two separate $n$-spaces with $X$ acting from the first into the second and keep the $F\to Y$ encoding. These matrices have all pairwise products zero. Thus even near-inclusion at rank one cannot yield an additive comparison in the favorable direction for this invariant. Tensoring the encoded algebra and the unencoded algebra by a fixed reader leaves the discrepancy unbounded.
