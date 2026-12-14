# Uniform linear rank stability of finite abelian groups in characteristic zero

**Result (research proof).** For any finite abelian $G$ and $T_g\in GL_m(\mathbb C)$ let $\epsilon=\mathbb E_{g,h}\operatorname{rank}(T_gT_h-T_{g+h})/m$. There is a representation $H$ **in the same dimension** with
$$\mathbb E_g\operatorname{rank}(T_g-H_g)/m\le 97\epsilon.$$
In particular this handles ordinary elementary abelian signs and hence the one-Lagrangian hypothesis of `finite-rank-stability.md`. No norm bound or unitarity is needed. Constants below are loose. The key is to conjugate an entire regular algebra, round **one generic element** by the invariant graph median, and differentiate the low-rank error to obtain a common exceptional input and output for all Fourier atoms. Taking associated gradeds then counts the ranks of those atoms without summing the exceptional costs.

Write $n=|G|$, $V=\mathbb C^m$, $M=\mathbb C^G\otimes V$, $N=nm$. All ranks below are ordinary, unnormalized. Use $R_g e_h=e_{g+h}$ (tensored with identity when acting on $M$), $C(e_h\otimes v)=e_h\otimes T_hv$. Put $A_g=C R_g C^{-1}$, an exact representation. Direct block summation gives
$$\mathbb E_g\operatorname{rank}(A_g-R_g\otimes T_g)=\epsilon N,\qquad
\mathbb E_g\operatorname{rank}(C^{-1} R_g C-R_g\otimes T_g^{-1})=\epsilon N.$$
The first compares $T_{g+h}T_h^{-1}$ with $T_g$ and the second $T_{g+h}^{-1}T_h$ with $T_g^{-1}$, using both orders of multiplication. Let $P_i$ be the character projections of $A$, indexed by $i\in\widehat G$ so $A_g=\sum_i i(g)P_i$. Each has rank $m$. For **every** $F=\sum_i z_i P_i$,
$$\mathbb E_g\operatorname{rank}[R_g,F]\le 2\epsilon N.$$
Indeed $C^{-1}FC$ belongs to the regular algebra tensored with identity, hence commutes with $R_g\otimes T_g^{-1}$. This uses the second estimate, not a sum of estimates on the $P_i$.

## One rounding and its derivatives

Decompose $M=\bigoplus_j M_j$ into character spaces of the unmodified $R$ ($j\in\widehat G$, $M_j\cong V$). For each $F$ there is a block diagonal $B$ in this decomposition with $\operatorname{rank}(F-B)\le 8\epsilon N$. Indeed act by doubled $R$ on the graph $X$ of $F$, with subspace distance $D(U,W)=\dim U+\dim W-2\dim(U\cap W)$. Mean orbit displacement is at most $4\epsilon N$. The largest minimizer of mean distance to the orbit is invariant: minimizers are closed under sum and intersection by submodularity (intersection dimension with a fixed space is supermodular). By invariance its distance to $X$ equals its mean distance to the orbit, at most the mean displacement by minimality (we allow twice this bound below). The invariant relation splits into character blocks. On each take a section over its projected domain and extend the map arbitrarily. Distance to this graph is total domain deficiency plus total vertical dimension, at most the distance of the relation to $X$ (intersection with a graph injects into the domain). Graph distance is twice rank difference, giving the claimed bound.

Choose $z_i\in\mathbb C$ algebraically independent over the countable field generated over $\mathbb Q$ by all entries of $C$, the chosen Fourier bases and the roots of unity. For this single choice factor $F-B=XY$ through dimension $k\le 8\epsilon N$. Extend the formal partial derivatives $\partial_i=\partial/\partial z_i$ to derivations of $\mathbb C$ fixing that field: complete to a transcendence basis, set the other derivatives to zero, then extend over the separable algebraic extension by implicit differentiation. No smooth choice of $B$ is presumed. The matrices $B_i=\partial_i B$ are block diagonal, and
$$P_i-B_i=(\partial_i X)Y+X(\partial_i Y).$$
Hence for $U=\ker Y$, $W=\operatorname{im}X$, **all** $P_i-B_i$ send $U$ into $W$, with $\operatorname{codim}U,\dim W\le k$. Every linear combination of these errors has rank at most $2k$. In particular $B(g)=\sum_i i(g) B_i$ satisfies $\operatorname{rank}(B(g)-A_g)\le 2k$ for every $g$, and $A_0=I$ regardless of the original $T_0$.

## Make the exceptional spaces split, without summing the errors

The maps $U\to M/W$ induced by the $B_i$ have sum of ranks at most $\sum_i\operatorname{rank}P_i=N$, by the common compression identity. Order the blocks $M_j$ arbitrarily and filter $M$ by their partial sums. Give $U$ the intersection filtration and $M/W$ the quotient filtration. The $B_i$ are block diagonal, so these compressed maps are filtered. On the associated graded they are exactly
$$U_j\xrightarrow{B_i|_{M_j}} M_j\longrightarrow M_j/W_j,$$
where $U_j,W_j\le M_j$ are the leading components of $U,W$ at block $j$ (project their intersections with the partial sum ending at $j$). The sum of ranks over $j$ is at most the original compressed rank for each $i$, since taking associated gradeds cannot increase rank. Thus $\sum_j\operatorname{codim}_{M_j} U_j,\sum_j\dim W_j\le k$ and the doubly summed graded ranks are at most $N$.

Choose projections onto $U_j$ and sections from $M_j/W_j$ once and for all. Pre- and post-compose the graded maps with these to get endomorphisms $D_{ij}$ of $M_j$. Set $D_j(g)=\sum_i i(g)D_{ij}$, $D(g)=\bigoplus_j D_j(g)$. Then
$$\sum_{ij}\operatorname{rank}D_{ij}\le N,\qquad \operatorname{rank}(D(g)-A_g)\le 4k.$$
Indeed pre- and post-compression of the whole $B(g)$ costs at most $2k$ in total, and its previous error was $2k$. We do **not** claim the graded exceptional spaces still give agreement with the original $P_i$.

## Read a basis from each block

Factor each $D_{ij}$ into $\operatorname{rank}D_{ij}$ rank-one terms. In block $j$, of the $r_j=\sum_i\operatorname{rank}D_{ij}$ output vectors select a maximal independent sublist of size $p_j$, retaining the character label on each selected vector. Extend to a basis, giving extra lines the trivial character. Denote this exact representation by $H_j$. Then
$$\operatorname{rank}(D_j(g)-H_j(g)D_j(0))\le r_j-p_j,$$
since selected terms cancel and each remaining term has the same input covector on both sides. Also $p_j\ge\operatorname{rank}D_j(0)$, so $\sum_j(r_j-p_j)\le N-\operatorname{rank}D(0)\le4k$. Replacing $D(0)$ by identity costs at most another $4k$. Hence $\bigoplus H_j(g)$ is within $12k$ of $A_g$ for every $g$. In the unmodified Fourier basis $R_g\otimes T_g$ acts by $j(g)T_g$ on $M_j$. The first estimate now gives
$$\mathbb E_{j,g}\operatorname{rank}(j(g)^{-1}H_j(g)-T_g)/m\le \epsilon+12k/N\le97\epsilon.$$
Choose a good $j$. For uniform input defect $d$, the mean bound also gives a uniform conclusion $\sup_g\operatorname{rank}(T_g-H_g)/m\le d+194\epsilon$ by comparing products at $(g,h)$ and averaging in $h$.

## Pitfalls

Directly summing sign defects or averaging matrices is not rank-safe. For $n=m=|G|$ take rank-one errors $E_{hh}$, one per group element. Every signed character sum $\sum_h i(h) E_{hh}/n$ has full rank. Even an actual approximate action $T_h=I+E_{hh}$ has defect at most $3/m$, while its raw nontrivial Fourier coefficients all have full rank. Intersecting all agreement kernels may leave zero. Likewise rounding $P_i$ separately and adding their error bounds loses a factor $n$. A derivative of the one generic approximation gives *common* exceptional spaces; they need not split over the unmodified character blocks, and naively projecting each exception into every block would lose the same factor. The filtration step preserves the total cost instead. The argument uses characteristic zero at differentiation and uses commutativity at the regular-algebra step; it is not a claim for arbitrary finite groups.


**Rational variant.** Even the derivation-extension step is dispensable: do the whole median and subsequent linear algebra over the rational function field $K(z_i:i\in\widehat G)$, the $z_i$ formal variables. The median only uses subspaces over that field and the Fourier decomposition is split if $K$ contains a primitive root of order the exponent of $G$, with characteristic not dividing the order of $G$. The partial derivatives are then ordinary formal derivatives in any such characteristic. For infinite $K$, specialize the finitely many entries of the final representation away from all denominator zeros and determinant zeros. The representation identities survive, ranks of differences cannot increase by minors, and the same estimate follows over $K$. This does not directly handle small finite coefficient fields or modular signs.
