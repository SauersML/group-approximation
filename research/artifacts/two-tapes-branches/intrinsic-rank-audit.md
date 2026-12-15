# Audit of the intrinsic rank game: a simultaneous test on sliding blocks

**Verdict.** I find the hard game and its negative example correct. I can rule out the *simultaneous* diagram for a class that includes the sliding-block example with its displayed transports, even allowing arbitrary changes of basis **within** the blocks. This does not rule out arbitrary charts or the general relation sets in the Brin problem. The argument uses the two chart orientations, not just the two independently conjugated laws.

## Referee checks

* The sum/intersection inequality for $e_X$ has the claimed direction. Diagonal transport is isometric; on graphs the factor $1/2$ cancels the two contributions to $D$. The minor test separates each index from all the others even if some ranks lie exactly at $cd$. No finiteness of the field or of the sets inside atoms is needed.
* Min-max gives concavity in $P$ because its penalty is independent of the maximizer **after fixing the minimizing law**. Max-min gives the reverse curvature in $Q$. A column with failure probability above $1/2$ is strictly dominated by the empty column, so cannot have positive mass in an optimal guaranteeing strategy (replace that mass and improve uniformly). In fact the race gain over the empty column is at most 1. For a surviving column, $2p-p^2\le1/2$ gives $p\le1-1/\sqrt2$, ample for the stated estimate. An independent copy extended by the reader changes the penalty by $-2\mathbb E p(1-p)$; in the small-mean case the deterministic extension of a largest good column gives race at most $1/8$ and positive penalty below $1/8$. Thus the strict gain holds. The chart inequality uses only chart 1 as target, 2 as old source and 0 for the added pair. For the $m$-pair version all cross tests and the freshness of every reader must be assumed, as in the proposed replacement hypothesis.
* The common first-factor action really does generate **independent** enlarged blocks by taking the span of products: use old elements supported on a single block. After cyclic shift the wrap contributes at most $2/N$ in $D$. For $H=S_3$, two distinct transpositions have relative product of the two orders a 3-cycle, hence commutator difference of normalized rank $2/3$, also in characteristics 2 and 3. With $N=1$ the distance estimate is vacuous but the deterministic gain still holds. The steep-profile inequality uses first the exact reader and then the direction of Hausdorff approximation carrying old graphs close to enlarged graphs. Averaging any common distribution of thresholds on $[0,c]$ leaves the gap unchanged. For ramps the maximum-test estimate is uniform even for unbounded certificate size (assign zero maximum to the empty certificate). The sandwich uses monotonicity in the second penalty with its **negative** sign.

## A rank-metric fact for homogeneous semisimple algebras

Work over $\mathbb C$. Call an algebra on a space of dimension $d$ homogeneous here if, up to similarity, it is

$$A=\bigoplus_i M_{n_i}\otimes I_{m_i},\qquad m_i/n_i=\lambda_A\quad\text{independent of }i.$$

Write $a=\dim A=\sum n_i^2$, so $d=\lambda_A a$. This includes any repeated left regular action of a finite group by the regular decomposition. Write $\delta(A,B)=\sup_{X\in A}\inf_{Y\in B} r(X-Y)$ with ranks divided by $d$.

**Claim.** For homogeneous $A,B$ and $\delta(A,B)\le u$, one has $b=\dim B\ge(1-4u)a$. If $b\le a$ and $u<1/4$, then

$$\delta(B,A)\le 2u+6\sqrt u.$$

First obtain a linear correspondence $L\subset A\oplus B$ projecting onto $A$ such that $r(X-Y)\le2u$ on $L$. Indeed take an irreducible component of the rank-$\le ud$ incidence variety dominating $A$ (the finite union projects onto $A$). At a generic smooth point its differential onto $A$ is surjective by generic smoothness in characteristic zero. There the difference has its component's maximal rank $q\le ud$. Every tangent difference carries the kernel into the image of the base difference, by differentiating the $(q+1)$-minors in adapted bases. Its rank is at most $2q$. Take this tangent space as $L$.

The kernel of $L\to B$ identifies with a linear space $E\subset A$ of normalized ranks at most $2u$. The maximal ranks $q_i$ in its simple coordinates are attained simultaneously on a nonempty Zariski open set. Thus $\sum n_i q_i\le2u a$. Each coordinate projection of $E$ has dimension at most $2n_i q_i$, by the same tangent argument at a maximal rank element in that linear space. Therefore $\dim E\le4ua$ and $B'=\operatorname{pr}_B L$ has dimension at least $(1-4u)a$. If $b\le a$, the codimension of $B'$ in $B$ is at most $4ub$.

Here is the covering fact needed to turn this into an estimate for **all** of $B$. In a homogeneous algebra $B=\bigoplus M_{n_i}\otimes I_{m_i}$, a linear subspace of codimension $k$ has normalized rank covering radius at most $3\sqrt{k/b}$. Identify its annihilator $T$ with a $k$-dimensional space of matrix tuples by the entrywise pairing. It suffices to find a sum of row and column strips whose pairing separates $T$: the strips then map onto the quotient by duality. A strip dual to evaluating $M_i x$ or $y^t M_i$ costs at most $n_i/b$ in normalized rank. For $k>0$ put $\eta=\sqrt{k/b}$.

1. Whenever an evaluation $M\mapsto M_i x$ has rank at least $\eta n_i$ on the residual space, select it and replace the space by its kernel. Total cost is at most $k/(\eta b)$.
2. On the resulting space, for each nonzero coordinate take a maximizing $x_i$ and let $W_i$ be the image of evaluation there, of dimension $0<l_i<\eta n_i$. Select this evaluation and $l_i$ row evaluations separating $W_i$. Their cost summed over the active coordinates is at most $2\eta\sum n_i^2/b$. To see injectivity, if $M_i x_i=0$, then $M_i z\in W_i$ for every $z$: apply the maximal-rank tangent argument to the pencil of evaluation maps at $x_i+t z$ on the residual space. The chosen rows now force $M_i=0$.

The case $k=0$ is immediate. Applying the covering fact to $B'$ and then using the rank bound on $L$ proves the claim.

## Two orientations force a contradiction in a block model

Suppose the two families are graphs of all elements of independent block sums $\mathcal A=\bigoplus_x A_x$, $\mathcal B=\bigoplus_x B_x$ in a **common** decomposition, with each local algebra homogeneous as above. Allow every chart in either orientation to permute the blocks by arbitrary linear isomorphisms. Unequal block dimensions are fine if permutations respect them. Assume the diagram in `intrinsic-rank-game.md` with $\epsilon\to0$ and a fixed $s>0$. I show this is impossible. The proof also allows a vanishing directed error in graph membership by replacing the reader matrices by nearby elements of chart 0.

Sample a block with probability its dimension divided by the whole dimension. Use $A_i,B_i$ for the transported local algebras at that block in the forward diagram and $a_i,b_i$ for their dimensions as algebras. The six local distances $\delta(A_j,B_i)$ for $j\ne i$ have expectation at most $\epsilon/2$ each: graph $D$ is twice rank, and all worst input choices can be made simultaneously by independence of the blocks. The reader matrices $a,b$ are block diagonal, and each local supremum of $r([a,X])$ over $X\in A_i$, $i=1,2$, has expectation at most $\epsilon$ by the same reasoning. Write $r$ locally in block units. Outside a set of probability $o(1)$ all these bounds hold locally with $u=\sqrt\epsilon$ in place of $\epsilon$ (or any positive $u\to0$ with $\epsilon=o(u)$). The analogous assertion holds in reverse.

For exact local inclusions, $a_i>b_i$ implies $b_j>a_j$ for both other indices. An attempted replacement by a large directed distance from $A_i$ to $B_i$ fails: $A_i=B_j$ and $A_j=B_i$ can be incomparable, with the remaining $A_k$ scalar and $B_k$ full. Instead use a Lipschitz function of the **dimension ratio** alone.

Put $f(z)=\min(1,\max(0,z))$, $P_i=f(\log(a_i/b_i))$, $M_i=f(\log(b_i/a_i))$. Write $w=-\log(1-4u)$. On a good block, for each $j\ne i$,

$$\log(b_j/a_j)\ge\log(a_i/b_i)-2w.$$

Consequently at most one $P_i$ exceeds $2w$, and both other $M_j$ are at least $P_i-2w$ if one does. Hence $\sum M_i\ge2\sum P_i-12w$ (if none does, the same bound holds). Each chart preserves the joint dimension-ratio law, since the two families undergo the **same** permutation. Taking expectations and repeating in reverse gives $\mathbb E M\ge2\mathbb E P-o(1)$ and $\mathbb E P\ge2\mathbb E M-o(1)$. Both tend to zero. Thus every $a_i/b_i\to1$ in probability, and the off-diagonal inequalities force every $a_j/b_i\to1$ as well.

The claim's proof now gives $\delta(B_i,A_j)=o(1)$ in probability for $i\ne j$: the codimension fraction is at most $1-(1-4u)a_j/b_i=o(1)$, without needing the dimension ordering in the special bound. In particular $A_0$ lies within $o(1)$ of $A_2$ through $B_1$ in directed rank distance. The local reader element $b\in A_0$ then has commutator with $a$ of rank at most $u+2\delta(A_0,A_2)=o(1)$ in probability. Boundedness gives the same in mean, contradicting $s$.

For the sliding regular-group blocks $n_i$ are the simple degrees of $H^j$ and $m_i=|H|^{N-j}n_i$, so this theorem applies even though the density varies exponentially across blocks. What remains missing is a way to obtain such a common decomposition respected by charts, or replace its probability space by a coupling stable under arbitrary linear changes. Global homogeneous dimension counting fails for the sliding sum precisely because its multiplicity ratios vary. Nor is there a general reduction from all low-energy relations to independent semisimple block sums.
