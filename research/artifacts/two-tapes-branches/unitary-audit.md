# Unitary seams audit: sharp total cost via two overlapping windows

The logarithmic loss in the construction of `unitary-seams.md` is **necessary in full** for that cube geometry. The chain proof there checks out, but one can skip chains, get the sharp sum of ranks, and improve the asymmetric tradeoff. For the growing-prefix problem write
$$R=\sum_{t=1}^n r_t,\qquad U=\sum_{t=1}^{n-1} h_t.$$
For arbitrary pairwise distinct nodes as there, one has
$$\boxed{n\log(2n)\lesssim R\log(2+U/R)\lesssim R+U.}$$
More explicitly, for $n\ge 2$,
$$n\lfloor\log_2 n\rfloor\le 4R+4(U+1).$$
The first inequality with the ratio is stronger than the original product bound because $R\ge n$. Old-block updates instead of padded updates only cost an additive $O(n)$. This argument does not assume interlacing.

## A parity estimate on arbitrary subspaces

Take the same common real Möbius coordinates, with $T_t=X_t\oplus Y_t$, $J_t=I_t\oplus(-I_t)$, and $H_t=\{(K_tv,v)\}$ embedded by zeros in the ambient space at $n$. Write $P_t=\{x_i,y_i:1\le i\le t\}$ as a **set**. For any constant complex subspace $A$ take the restriction to $A$ of
$$B=J_n(z-T_n)^{-1}$$
over $\mathbb C(z)$, conjugating coefficients and fixing $z$. Write $b(A)$ for its rank and $\pi(A)$ for its real odd determinant orders on the nondegenerate quotient as in the earlier note. Padding has no effect, so on $A\subset H_t$ we may compute in the $2t$-dimensional space. In particular $b(H_t)=r_t$ by the rank of $K_t^*(z-X_t)^{-1}K_t-(z-Y_t)^{-1}$ after multiplying on the left by $(z-X_t)K_t$ and on the right by $(z-Y_t)$.

For **every** $A\subset H_t$,
$$|P_t\mathbin\triangle\pi(A)|\le 2(t-\dim A). \tag{1}$$
Indeed let $E=A^{\perp_{J_t}}$. The $B$-orthogonal complement of $A$ in dimension $2t$ is $(z-T_t)E$, with form $J_t(z-T_t)$ in coordinates from $E$. By the parity identity for a subspace and its orthogonal complement, the parity of this last restriction is $P_t\triangle\pi(A)$. To recall the identity even for degenerate restrictions: split off nondegenerate complements to the shared radical in both restrictions. What remains in the ambient form is twice the radical dimension, with that radical totally isotropic. In a basis extending it by dual vectors the determinant is a sign, unchanged modulo norms under change of basis. Norms have even real orders. Now $A\subset E$ by $J_t$-isotropy, and $J_t|_E$ has rank $\dim E-\dim A=2(t-\dim A)$. A nonzero principal minor representing the nondegenerate quotient of $J_t(z-T_t)|_E$ has polynomial degree at most this rank by column multilinearity (choose basis vectors whose images form a quotient basis). This proves (1). In particular $\pi(H_t)=P_t$.

One further elementary rule is crucial. If $D\subset L\cap M$ and $b(D)=b(L)=b(M)$, then
$$\pi(L+M)=\pi(D). \tag{2}$$
Split off a nondegenerate complement to the radical in $D$. The remaining parts of $L$ and $M$ are each totally isotropic by equality of ranks. On their sum the form pulls back along addition to a block matrix with zero diagonal blocks and opposite off-diagonal blocks $C,C^*$. The quotient is hyperbolic by reducing $C$ to an identity and zeros by invertible row and column operations. Surjective pullback does not change quotient parity. **Rank itself need not be preserved** on the sum.

## Two windows and two telescoping budgets

Extend $H_t$ periodically with period $n$ solely for counting. For an integer $l\ge 1$ set
$$W_{t,l}=\bigcap_{j=0}^l H_{t+j},\quad B_l=\sum_{t=1}^n b(W_{t,l}),\quad C_l=\sum_{t=1}^n (\dim H_t-\dim W_{t,l}).$$
Then $B_l$ is nonincreasing with $B_1\le R$, and $C_1\le U+1$: for $t<n$, the intersection dimension is $t+1-h_t$ by unitarity of $K_{t+1}$ (the padded difference kernel has no new coordinates). The last transition costs at most $n$.

At time $t$ take $L_t=W_{t-l,l}, M_t=W_{t,l}$ and set $s_t=\dim H_t-\dim(L_t+M_t)$, suppressing the scale $l$. Their intersection is $W_{t-l,2l}$. Thus
$$\sum_t s_t=2C_l-C_{2l},\qquad \sum_{l=1,2,4,\ldots}\frac{\sum_t s_t}{l}\le 2C_1. \tag{3}$$
This is the saving over charging every update anew at every scale.

First compare $t$ and $t+l$ for $l\le n/2$. Call a time bad if either half-window has larger $b$ than their intersection. There are at most $2(B_l-B_{2l})$ bad times by integrality. At good times (1) and (2) say that $P_t$ differs by at most $2s_t$ from the parity of **either** half-window. If both endpoints are good, they share a half-window, so $2l\le |P_t\triangle P_{t+l}|\le 2(s_t+s_{t+l})$, with $P$ also extended periodically (a wrap gives $2(n-l)$). Counting bad endpoints otherwise gives
$$n\le 4(B_l-B_{2l})+2(2C_l-C_{2l})/l.$$
Sum over dyadic $l\le n/2$ to obtain the explicit bound stated above.

For the ratio tradeoff take any positive integer $a$, now comparing $t$ to $t+al$ for $al\le n/2$. The four half-windows at these endpoints all contain the common subspace $D=W_{t-l,(a+2)l}$. If all four ranks equal $b(D)$, (1) and (2) give $al\le s_t+s_{t+al}$. Otherwise charge a positive rank gap to one of the four windows. Summing over $t$ gives
$$n\le 4(B_l-B_{(a+2)l})+2(2C_l-C_{2l})/(al).$$
Summing dyadically and using monotonicity of $B$,
$$n\max(0,\lfloor\log_2(n/a)\rfloor)\le 4\lceil\log_2(a+2)\rceil R+4(U+1)/a.$$
Take $a=\max(1,\lceil U/R\rceil)$ and use $R\ge n$ to absorb the lost $n\log(2a)$, proving the claim.

## Consequences

The restriction to growing prefixes in `unitary-seams.md` now gives $\Omega_d(n^{d-1}\log(2n))$ largest generator error, matching the dyadic construction at record returns. The lower bound is independent of the arithmetic and not a claim for other interiors. For the prefix problem the ratio tradeoff also has the natural upper construction on interlaced lists: use base $a\ge2$, split each prefix into at most one block per nonzero base-$a$ digit (a union of consecutive children of one aligned parent), with a fixed displacement-one unitary per block. Each level contributes $O(n)$ displacement and $O(an)$ padded update cost, since a level of child size $a^j$ changes only on multiples of $a^j$ and a change has support at most $O(a^{j+1})$. Thus $R\le n(1+\lfloor\log_a n\rfloor)$ and $U=O(an(1+\lfloor\log_a n\rfloor))$. No optimal constants asserted.

## Independent audit and failed shortcuts

* Good return, Möbius factors and rank-one construction check out, for either orientation. Strict disjointness leaves a cut in a gap (the arcs cannot cover the circle); reversing the orientation if necessary puts old points first. There is no norm estimate implicit in passing from Möbius images to the original nodes. The trace and residue signs in the single-block obstruction agree: $v=-u^*K$ gives $K^* X K-Y=-v^*v$ and $|v_j|^2=P(y_j)/Q^{\prime}(y_j)$ in its notation. The polynomial degree and root counts hold even when some dependence coefficients vanish.
* In fact for two distinct growing times of displacement one, the graph intersection is zero immediately. Any nonzero **constant** vector $w$ gives $w^*Bw\ne0$ since distinct simple poles have signed absolute-square residues, at least one nonzero. Its line would have rank one, and hence if common would have the parity of both graphs, impossible by (1). Singularity of the old-block difference would give a common graph vector since equality with the old unitary on an input already exhausts its norm and forces zero output tail. This proves the full-rank assertion without Loewner interpolation, including insertion of multiple pairs at once.
* The dyadic update count works with zero padding, including empty active sets. Maximality is exactly containment minus parent containment, hence at most four indicator switches. The mixed commutator on a right edge is indeed $P_{y+1}(K_y-K_{y+1})P_y$: shift viability uses the output sheet for the first term and the input sheet for the second. In growing prefixes the left projection deletes nothing relevant, and deleting the new input column loses at most one rank. The opposite mixed term vanishes there because neither an interior shift in the rightward direction nor its zero value on the edge can create a top input. The two seam products factor through corner projections, so their ranks are at most $n$ each per slice. All the relevant restricted outputs before subtracting these products sum directly over heights, and the full errors sum directly over the frozen coordinates. Applying the explicit estimate to a prefix of length $p\ge n/2$ loses only $O(n)$ per slice. The ordered-word and fixed-radius Schur arguments require the stated unimodular cocycle for unitarity, not positive definiteness.
* The all-dimensions limsup argument correctly fixes the sheet count before sending dimension to infinity. The leftover estimate is $O_{d,t,q}(m^{(1-1/d)^2})$ in rank, including the identity tail. The bounded-type greedy summation is valid because the ratio bound implies a uniform geometric decrease of the remaining dimension, not because each convergent can be used only once. For the arithmetic obstruction, in turns the deviations from a given rational center all have one sign and magnitude below $1/(4b)$; strict separation and monotone order suffice. For Liouville approximations of exponent $A\to\infty$ one can take $n=\lfloor b^{A-1}/16\rfloor$, proving the stated subsequence. This excludes a power saving only for those specific lists and side lengths.
* No gap found in the original chain proof. The quotient maps use $Tv\in H_j$ for $v\in H_j$ iff $v\in H_{j+1}$. Splitting moments works up to $d_i+d_j-2$, exactly sufficient for the resolvent expansion. The radical formula holds after scalar extension because the defining equations for $H_1$ are constant linear equations. Every minor has at most simple poles by residue rank, so multiplication by the full node polynomial clears all poles even in the cofactor argument. A principal minor for the quotient exists by selecting a basis from images of coordinates. The dimension projection argument for full row rank uses constant, not rational, independence of the polynomial columns. The old endpoint intersection and Markov/dyadic count prove the claimed weaker inequality; $h_j\ge1$ avoids zero-threshold issues when $n>1$.
* Failed shortcut: a chain of length $d$ can be eligible for all dyadic scales between $d/C$ and $d$. Counting eligibility alone loses $\log C$; charging the full endpoint update path every time also reuses the same cost across scales. Nor is one-sided intersection dimension loss summable with weight $1/l$: with $K_t=I_t$, intersections along nonwrapping length-$l$ windows lose exactly $l$ dimensions from the latest graph at each scale, despite $U=n-1$. The two-sided **sum** in (3) removes this overcount. Another false shortcut is to assume equality of ranks of the sum from equal ranks on both halves and their intersection: the two coordinate axes of the hyperbolic plane show the failure over the rational field. Only parity is needed. No claim of optimal numerical constants or of a lower bound beyond the specified geometry.
