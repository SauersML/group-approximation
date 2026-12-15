# Intrinsic rank game: a packing race and its discontinuity

Partial, **not an exclusion of complex rank models**. A reciprocal game has a dimension-independent strict reader gain at a hard threshold, with no conditioning or restoration of relations. It is the hard threshold that fails transport. Even averaging thresholds does not repair it.

## The two-sided dimension test

On a space $V$ of dimension $d$ write $r$ for rank divided by $d$ and $D(X,Y)=(\dim X+\dim Y-2\dim(X\cap Y))/d$ for subspaces of $V^2$ (relations). An invertible $a$ acts diagonally. Put

$$e_X(a)=D(X,aX)/2=\dim((X+aX)/X)/d.$$

Thus $e_{\Gamma b}(a)=r(ab-ba)$ detects disagreement of left and right multiplication, even for singular $b$. This changes by at most $D(X,Y)$ under replacement. For fixed $a$ it is submodular in $X$: the map $X\mapsto X+aX$ preserves sums and maps intersections into intersections, and the subtracted dimension is modular. No such claim for a maximum of tests is required.

## A hard-threshold game

Choose $0\le t\le c<s<1$. A certificate of size $k$ consists of invertible pairs $(a_i,b_i)$, with $r(a_ib_i-b_ia_i)\ge s$ and commutator rank at most $c$ between every entry of one pair and every entry of a different pair. Size zero is allowed. Sizes are bounded in fixed dimension even over infinite fields. Put $h=\lfloor cd\rfloor+1$. For each $i$ choose an $h$-minor of $a_i B-Ba_i$ nonzero at $B=b_i$. These homogeneous degree-$h$ polynomials vanish at the other $b_j$, hence are independent, giving $k\le {d^2+h-1\choose h}$.

An atom $S$ is any set of relations. A certificate passes it if $e_X(u)\le t$ for every entry $u$ and every $X\in S$. For finite laws $P,Q$ of atoms define

$$U(P,Q)=\min_\mu\max_\nu\mathbb E[\tfrac12+\tfrac12\operatorname{sgn}(k_G-k_F)+2p_P(F)-2p_Q(G)],$$

where $F,G$ are independent certificates of laws $\mu,\nu$ and $p_P(F)$ is the probability of failing a random atom. Only finitely many patterns on the supports and sizes matter. Mixed minimax gives reciprocity $U(P,Q)+U(Q,P)=1$, concavity in $P$ and convexity in $Q$ by the two orders of play. It is invariant even under independent coordinate changes of the two laws and is 2-Lipschitz per slot in total variation. For deterministic atoms this compares the maximum passing sizes: failing costs more than the range of the race, and a larger passing size weakly dominates a smaller one.

**Strict gain.** Suppose every atom of $Y$ passes the single certificate $(a,b)$, and $Z$ is the law of the union of two independent $Y$-atoms and $\{\Gamma a,\Gamma b\}$. Then

$$U(Y,Z)\le 1/2-1/128.$$

Take a maximizing strategy $\nu$ in max-min order. On its support $p_Z(G)\le1/2$ by comparison with the empty certificate. In particular each $G$ passes both reader graphs. Hence $G^+$ obtained by appending $(a,b)$ is a certificate since $t\le c$, with $p_Y(G^+)=p_Y(G)=p$ and $p_Z(G)=2p-p^2$. Respond with an independent draw from $\nu$ extended this way. The original race averages $1/2$, appending cannot increase it, and the penalty gain is $2\mathbb E[p(1-p)]\ge\mathbb E p$. If the latter is at least $1/128$ we are done. Otherwise a mass greater than $7/8$ has $p<1/16$. Take a largest size in that good subset and play its extension deterministically. This beats all those sizes, giving an upper bound $1/8+1/8$. For deterministic $Y$ the value is exactly zero.

This defeats a spread in random violation probabilities by making one atom impose both independently sampled tests. In a chart mixture omitting a chart from the two draws costs at most $2/n$ in total variation. The union of arbitrarily long bundles causes no loss in maximum transport distance.

## Necessary instability in both orientations

Here are the chart hypotheses in full, taken as inputs rather than reproved. There are two sets $\mathcal A,\mathcal B$ of good relations and, in the orientation $\mathcal A\to\mathcal B$, diagonal transports $p_i$ for $0\le i\le 2$. For $i\ne j$, every $p_jX$ with $X\in\mathcal A$ lies within $D$-distance $\epsilon$ of some element of $p_i\mathcal B$. There is a pair $a,b$ with $r(ab-ba)\ge s$, whose graphs belong to $p_0\mathcal A$, and both tests on every $p_i\mathcal A$, $i\ne0$, are at most $\epsilon$. Assume the same diagram in reverse with new transports and pair. In the 2V reduction of `relation-game.md` the sets are all relations of half energy below the chosen cutoff, $\epsilon=o(1)$, and a fixed regular noncommuting finite reader gives such a pair. Small errors in reader graph membership just add to $\epsilon$.

Write $K_{\mathcal A}(t)$ for the largest certificate passing the single atom of all good relations, keeping $c,s$ fixed. For $t+\epsilon\le c$, a certificate passing $p_1\mathcal B$ at $t$ passes $p_2\mathcal A$ and the two reader graphs at $t+\epsilon$. Appending the pair and undoing $p_2$ gives

$$K_{\mathcal A}(t+\epsilon)\ge K_{\mathcal B}(t)+1.$$

The reverse orientation gives the reverse inequality with the same shift, so each function gains at least two on **every** interval of length $2\epsilon$ inside $[0,c]$. For any fixed $m$, replace the pair by $m$ commuting copies of the finite reader pairs in the chart hypothesis and gain $2m$ instead. Exact transport is impossible. This does not force a contradiction for nonzero shifts: rank granularity $1/d$ need not exceed the chart error.

## A nested example with nowhere to smooth

Use the sliding blocks of `rank-combinatorics.md`. Take $N$ blocks of $U^{\otimes N}$, $U=K[H]$ for a fixed finite nonabelian group $H$, and $L$ the left regular algebra on $U$. Put

$$A=\bigoplus_{j=0}^{N-1} I^{\otimes(N-j)}\otimes L^{\otimes j},\qquad A^+=L_{(1)}A,$$

where the last product denotes linear span with the common first-factor reader. Let $S,S^+$ be the respective sets of graphs of all elements. Pick two noncommuting group elements on the first factor. Their commutator difference has normalized rank at least $1/2$ by the cycle decomposition of the relative permutation; their tests on $S$ vanish, and their graphs belong to $S^+$. On each block permute active factors to the end, then shift the blocks to identify the $j+1$ active factors with their counterpart in $A$ except for the wrap. Thus after one conjugation the symmetric Hausdorff $D$-distance of the sets is at most $2/N$: arbitrary entries outside the wrap match in either direction. These are even permutation changes of basis.

For fixed $s<1/2$ and $0<c<s$, the deterministic game gives $U(S,S^+)=0$ at **every** threshold in $[0,c]$, writing atoms for point masses. But $U(S,S)=1/2$. Hence even averaging thresholds gives no dimension-uniform modulus. More quantitatively,

$$K_S(t+2/N)\ge K_{S^+}(t+2/N)+1\ge K_S(t)+1$$

whenever $t+2/N\le c$. This is an actual steep profile. If failure is replaced by a uniformly Lipschitz ramp of the maximum test, the value tends to $1/2$ instead by independent conjugation invariance and uniform continuity. The same holds with $S^+$ replaced by the smaller union $S\cup\{\Gamma a,\Gamma b\}$ for nondecreasing loss: it is sandwiched between $S$ and $S^+$. With a ramp the penalty gain in the proof disappears for a deterministic intermediate maximum, since taking two copies does nothing.

## Other false starts

* The linear span of all low-displacement matrices is useless at fixed tolerance: even invertible rank-one perturbations of identity have displacement at most $2/d$ on every relation, and together with identity linearly generate the full matrix algebra over the complex numbers. The paired gap is why the packing test survives.
* Multiplying soft success probabilities under concatenation would improve intermediate probabilities. But repetitions of one relation then distinguish zero from arbitrarily small positive loss at the bundle level: $(1-u)^k$ is small for $ku$ large. Restricting lengths loses closure under doubling.
* Maximizing the difference of the two failure profiles over tests detects the reader, but is convex in both laws, not the required opposite curvatures.

The example is **not** the simultaneous Brin diagram. It obstructs the nested inference for a stable payoff factoring through independent similarity classes and monotone under inclusion. A coupled comparison of the certificates retaining their relative positions rather than just their sizes is still missing. The submodular test uses both multiplication orders but has not reproduced the joint-product rigidity of least squares.
