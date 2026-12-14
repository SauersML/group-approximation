# Relation games: a rank cost and a remaining scale problem

Partial result, **not** a non-linear-soficity proof. I get a game in which arbitrary relations are allowed throughout transport. No restoration to low-energy graphs is necessary. Its residual obstruction is an anti-concentration requirement on pairs of flags under their intrinsic dimension coupling. I do not know if it can hold in a model.

## Capacities

Work on $V$ of dimension $d$. Here ranks and subspace distances $D$ are divided by $d$, even on $V^2$. A relation $X$ is any subspace of $V^2$; $gX$ denotes the diagonal action. An ordinary flag $F$ has strictly increasing terms from 0 to $V$. Put

$$r_X(F)=\tfrac12\min_{T:\,TF_i\subseteq F_i}D(X,\Gamma T),\qquad b_X=r_X((0,V)).$$

Both are $1/2$-Lipschitz in $X$, and $0\le b_X\le r_X(F)\le 3/2$. On graphs $r$ is the minimum rank correction making an operator block upper triangular. Although a minimizer need not be equivariant, the cost is. If $X$ has small displacement under $h$, **every** minimizing $T$ satisfies

$$\mathrm{rk}[h,T]\le 2r_X(F)+D(X,hX)/2.$$

Thus commutation can be spent at the scale of the test itself. For relation composition, $D(XY,AB)\le D(X,A)+D(Y,B)$: form the fiber product by intersecting $Y\oplus X$ with the middle equality and then project. Hence $r_{XY}(F)\le r_X(F)+r_Y(F)$ by composing triangular candidates. The same argument using a common input and adding the outputs handles relation sums. Domain failure, kernel, range and multivalued part can have arbitrary size. Maximizing dimension under span saturates on the entire relation; maximizing transmitted dimension (dimension modulo the two axial kernels) saturates on identity. Neither can see a fresh invertible operator.

For a probability law $P$ on relations, $0<t<1/2$, set

$$L_P(F)=\mathbb E_{X\sim P}\frac{r_X(F)}{t+b_X},\qquad C_P(F)=\frac{4}{\log(1/t)}\log(1+L_P(F)).$$

The denominator permits any graph deficiency without excluding relations at a hard boundary. The one-layer cost is $o(1)$ uniformly. At fixed $t$ these costs change by $O_t(\mathbb E D(X,X^{\prime}))$ under a coupling. They are concave in $P$. Multiplying $1+L$ by any fixed constant costs $o(1)$ as $t\downarrow0$.

Couple two flags $F,G$ by the nonnegative mixed differences of $\dim(F_i\cap G_j)/d$; equivalently count vectors of a common adapted basis. At the sampled pair write $a,b$ for **unnormalized** layer dimensions and set $R(F,G)=\mathbb E[a/(a+b)]$. Refining the first flag can only reduce the race, by projecting the coupling back. Define

$$U(P,Q)=\min_{\text{laws of }F}\max_{\text{laws of }G}\mathbb E[R(F,G)+C_P(F)-C_Q(G)].$$

Use finite fields for now. Finite minimax gives $U(P,Q)+U(Q,P)=1$. It is concave in $P$ (use min-max), convex in $Q$ (use max-min), continuous and invariant under simultaneous transport. Errors uniform on flags give the same errors in value.

## Transport to one nested game

Suppose a sequence of characteristic-zero models has vanishing relator defect with a separated mark. Use the two chart orientations of `two-tapes-choi-game.md`, the fixed-depth contraction for arbitrary relations of `balance-audit.md`, and a fixed finite nonabelian reader group $H$ in the omitted half, for instance $S_3$ on three proper rectangles. By `rank-characters.md` we can work on the active space, with the reader asymptotically regular. Rectify this fixed group at negligible cost. Its two-dimensional simple isotypic part then has mass $2/3+o(1)$; call this part $W$. Only a positive lower bound is needed.

Here is why finite games suffice. For a **fixed dimension** and fixed lifts, require relation contraction with the chosen constants (slacken to rational bounds), universally for subspaces over the algebraic closure. Require the fixed word rank inequalities and reader representation type too. These are first-order conditions by basis matrices and rank tests. The assertion of existence of these lifts transfers from characteristic zero to algebraically closed fields of sufficiently large prime characteristic by the Lefschetz principle. To descend outputs to a finite field there is a subtlety: a general first-order existential output need not descend. Instead transfer the actual flag-projection construction. For each repaired finite mask choose the repairs as part of the lifts. Transfer the universal statement that the finite procedure of projections, choices of address and central thresholds succeeds with the prescribed drift and contraction. This is first-order: for fixed input rational weights, optimal output weights on each strict layer are means of the induced weights (vary one layer as in `balance-audit.md`); the set of candidates is finite, and metric comparisons are rational. Start with 0,1 and close under such means a fixed number of rounds in that dimension. Each projection is unique among these candidates (also express this in the statement), hence for inputs over a finite field containing the lifts it is fixed by Frobenius, and its subspaces descend by echelon forms. Address and threshold choices require no scalar extension. Thus the finite field containing the coefficients supports the uniform procedure on its own finite relation lattice. This uses no positive-characteristic estimate uniform in dimension.

Take good laws supported on relations of half energy at most $\alpha=\sqrt{u}$, for normalized rank relator bound $u\to0$ chosen positive. Fixed depth gives contraction by $\rho<1$ plus $O(u)$ and drift $O(e+u)$ before charting. As in the Choi game take $n+1$ charts $p_i=q_iU_A^k$. For $i\ne j$, pulling $p_jX$ back by $p_i$ is approximable by a good opposite relation with drift $o(1)$ for each fixed $n$, uniformly in good $X$: first cool $k$ steps for $A$, apply $q_i^{-1}q_j$, then cool $k$ steps for the opposite half. The energy is at most $C_n(\rho^{2k}\alpha+u)$ with $C_n$ independent of $k$, so choose $k$ after $n$, the model later. Drift is $O_n(\alpha+ku)$. The same works for laws by coupling. All charts except 0 send good inputs to relations with $o(1)$ displacement by the reader $p_0 H p_0^{-1}$ by the fixed support inclusions there. The uniform law $Q$ of the graphs of this transported reader is itself transported from a good input at 0. Below $H,W$ denote their transported versions.

By continuous convex-concave minimax for $U$, in one orientation some good $P$ has $U(P,D)\ge1/2$ against every good opposite law. Write $Y=n^{-1}\sum_{i=1}^n p_iP$, $Z=(Y+Q)/2$. Omit $i$ from $Y$ inside $Z$, renormalize and use the preceding pullback. At fixed $t$ this changes the payoff by $O_t(1/n)+o(1)$. Average $U(p_iP,Z)$ and use concavity. Taking $t\downarrow0$, $n$ sufficiently large after $t$, models sufficiently late after both, gives

$$U(Y,Z)\ge1/2-o(1),\qquad \sup_{X\in\mathrm{supp}(Y),h\in H} D(X,hX)=o(t).\tag{1}$$

## A genuine reader gain unless scales separate

Choose a maximizing law $\nu$ of flags $G$ for $U(Y,Z)$ in its max-min order. On its support $C_Z(G)\le1+o(1)$: any larger cost than 1 plus the one-layer cost is strictly dominated by the one-layer flag. Thus $L_Z(G)\le t^{-1/4-o(1)}$ and

$$\sum_{h\in H} r_{\Gamma h}(G)\le 2|H|t L_Z(G)=o(1).$$

For each $h$ pick a triangular approximation, and intersect the kernels of its difference from $h$ for all $h$. Intersect also all $H$-translates of that intersection. This gives an invariant subspace $A$ of normalized codimension $\eta\le 2|H|^2 t L_Z(G)$. The flag induced there is $H$-invariant. In each layer of $G$ first take the contribution of $A$ (image of $A\cap G_i$ modulo $G_{i-1}$). Split this contribution by the central idempotent for $W$, then its $W$-piece by the two diagonal matrix units in that simple component. Use a fixed order for the parts, finishing with the remainder outside $A$. This defines a refinement $F(G)$ in $V$. A total mass at least $\dim W/d-\eta$ now lies in layers at most half their previous size, because the matrix-unit parts have equal dimension. This does not require $G$ itself to be invariant.

For each $X$ take a triangular approximation $T$ realizing $r_X(G)$. Choose a complement of $A$ adapted to $G$ (extend graded bases), and compress $T$ to $A$, zero on that complement. This changes rank by at most $2\eta$ and preserves $A\cap G_i$. Its commutators on $A$ have rank in units of $d$ at most $2r_X(G)+4\eta+o(t)$ by (1) on the support of $Y$. Average the compression under $H$ on $A$, at cost at most the sum of these bounds. Extend by zero. The result preserves the refinement since it commutes on $A$ with the whole group algebra and preserves the induced flag. Therefore

$$r_X(F(G))\le C_H(r_X(G)+\eta+o(t)),\quad 1+L_Y(F(G))\le C_H^{\prime}(1+L_Z(G)).$$

In particular $C_Y(F(G))\le C_Z(G)+o(1)$ uniformly. This use of a finite average costs the fixed group order, *inside* the log; there is no attempt to contract ranks by averaging.

For independent $G,G^{\prime}\sim\nu$ play $F(G)$ against $G^{\prime}$. The expected race before refinement is $1/2$ by symmetry. The penalty difference after refinement is at most $o(1)$ in expectation. Since the maximizer guarantees (1), the expected drop from refinement is $o(1)$. In the coupling of $F(G),G^{\prime}$ let $a$ be the original size at $G$, $a_*$ the refined size and $b$ the size at $G^{\prime}$. For each fixed $K>1$ we get

$$\Pr[a_*\le a/2,\ K^{-1}\le a/b\le K]=o_K(1).\tag{2}$$

Indeed the drop on this event is at least the positive minimum of $x/(1+x)-x/(2+x)$ on $[1/K,K]$. The first condition alone holds on mass at least $2/3-o(1)$. Thus any obstruction to (1) via this test needs to exclude very broad relative layer sizes at the maximizing strategy. No finite-dimensional lower bound depending on $d$ suffices.

## Why a direct refinement proof is missing

For two flags one would like to use the lexicographic refinement of one by intersections with the other. If a matrix preserves *both*, it preserves that refinement. If it is rank-close to each triangular algebra, the implication is false with any uniform modulus. In dimension $2m$ take $T$ with ones strictly above the diagonal. It preserves the flag $G$ of consecutive pairs; it differs by rank one from a lower triangular matrix, so is close to preserving the complete reverse flag $J$. Refine $G$ by $J$; now the second vector in each consecutive pair enters before the first. The error of any correction to preserve this refinement has submatrix in odd rows and even columns upper triangular with unit diagonal, hence rank at least $m$. This does not exclude a more careful choice of ordering or a different capacity; in this example $J$ itself is fine.

Independent flags can certainly exhibit (2) *absent optimality*: on $V$ consisting of many copies of a two-dimensional simple reader module, take coordinate blocks of size $2^j$ in the same basis of copies, $j$ uniform from 1 to $m$ with $d=2^m$. Both sizes are then independent log-uniform, regardless of the coupling inside each draw. Thus positivity of the dimension coupling and the refinement gain on a single draw do not suffice. This is a failure of the current closing step, not a model of Brin.

## Stronger barrier: an actual near-equilibrium with a regular fresh reader

**The nested-game contradiction is false from (1) and reader freshness alone.** Here is a family satisfying (1), including its near-half value, with exact commutation, regular reader, and only graphs of invertibles. Arbitrarily large extra multiplicity is allowed, so the choice of model size after game parameters is not an escape. This is not a Brin model; the obstruction is to this payoff argument after discarding the rest of the model structure.

Use a field of characteristic zero or finite of characteristic $>3$. Put $t=\exp(-N^3)$ and

$$V=K[S_3]\otimes(K^2)^{\otimes N}\otimes K^M$$

with any $M\ge1$. The reader $H=S_3$ acts regularly on the first factor; $Q$ is its uniform graph law. On each binary factor take the two matrices $\mathrm{diag}(1,-1)$ and the coordinate swap. They generate a group of order eight and span the full matrix algebra under multiplication and linear combination. Define $Y$ by taking the two graphs at each site $1\le j\le N$ with total weight

$$w_j=t^{1-c_j/4},\qquad c_j=1-(j-1)/N,$$

shared equally, and filling the remaining probability with the identity. These graphs commute with $H$. Put $Z=(Y+Q)/2$. At each $0\le k<N$ there is a flag $G_k$ in which all layers have size $6\cdot2^k$, with one layer for each basis vector of the remaining tensor factors, including the multiplicity. It is preserved by the reader and the first $k$ sites. Therefore

$$C_Z(G_k)\le 4\log(1+Nw_{k+1}/t)/\log(1/t)\le 1-k/N+o(1).$$

The maximizing player chooses $k$ uniformly, paying mean penalty at most $1/2+o(1)$. Against an arbitrary minimizing flag $F$ set $c=C_Y(F)$. For $c\ge1$ the nonnegative race already suffices. Otherwise set $l=\max(0,\lfloor N(1-c)\rfloor-1)$. Every one of the first $l$ generators (both at each site) has triangular error at most

$$2t^{(c_j-c)/4}\le2\exp(-N^2/4),$$

by its weight and the definition of $c$. The product group on those sites has size at most $8^N$. Intersect the agreement kernels of the $2l$ triangular corrections and all translates under this product group. The resulting invariant subspace has codimension fraction at most $4N8^N\exp(-N^2/4)=o(1)$. Its induced flag is invariant under the product algebra $M_{2^l}(K)$, so all nonzero layers there have dimension at least $2^l$. Consequently all but $o(1)$ mass of the original flag is in layers of at least that size. This includes $l=0$ trivially. Since the layer sizes in $G_k$ are constant, **any** coupling of the two dimension laws satisfies

$$\mathbb E_k R(F,G_k)\ge (1-o(1))N^{-1}\sum_{k=0}^{l-1}\frac{2^l}{2^l+6\cdot2^k}\ge l/N-o(1)\ge1-c-o(1).$$

Thus $U(Y,Z)\ge1/2-o(1)$. Conversely $C_Z\ge C_Y-4\log 2/\log(1/t)$ gives $U(Y,Z)\le1/2+o(1)$ by comparison to $U(Y,Y)$. This proves the claimed barrier. In fact the maximizing law displayed has broad independent log scales and is itself asymptotically optimal. The same proof works with **direct-sum block decompositions and minimal corrections to block diagonal operators**, or a cost given by a maximum of commutator ranks with all subset projections of the decomposition (for this last variant one needs a uniform correction or has to intersect the kernels for the layer prefixes without loss; see below). For block diagonal correction the preceding proof applies verbatim using any ordering of the blocks and the resulting triangular correction. For a cost averaging commutator ranks with random signed block sums, or maximizing over subset projections, a uniform correction follows from the characteristic-zero all-flags detector in `balance-audit.md` applied to the graph and the sign group on the blocks: all distinct characters have fixed separation, so a threshold of the invariant projected flag is a split relation at distance $O(\mathbb E\,\mathrm{rk}[T,s])$ from the graph. Complete that relation separately in each block to its nearest graph. This costs at most the same additional distance: for a relation the minimum graph distance is codimension of its domain plus dimension of its vertical kernel, by choosing a section then extending to all inputs, and these quantities add on blocks. Thus this last variant has the same barrier in characteristic zero. The example can also be taken with arbitrarily many extra finite reader factors of fixed total dimension, replacing 6 with that dimension before $N\to\infty$.

A separate set-valued variant: testing families of flags with cost $\max_F\mathbb E_X r_X(F)$ permits arbitrary unions at the same threshold, but loses concavity in the law of $X$. Reversing max and expectation gives the desired concavity after log, but arbitrary unions no longer preserve the budget. Take independent tensor sites as above with the swap at each site of weight $1/N$; a two-layer test for the coordinate halves at one site sees only that swap, of normalized correction $1/2$. The union sees all swaps and costs $1/2$ instead of $1/(2N)$.
