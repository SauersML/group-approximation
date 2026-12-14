# Referee check: fixed points on uniformly convex spaces

**Verdict.** No fatal error found in `dyadic-uc.md` or `uc-affine.md`. The analytic core admits a finite version: no invariant projection, renorming, reflexivity theorem, ultraproduct, or compactness argument for actions is needed. In fact one can prescribe one finite probability measure for the global improvement step.

## Finite smoothing by a reverse martingale

Use the finite involutive list $S$ from `uc-affine.md`, $d=|S|$. Write $M$ for the mean linear operator of a step: choose $s$ uniformly from the list, then take $1$ or $s$ by a fair coin. Write $Q_n=n^{-1}\sum_{j=0}^{n-1}M^j$. For every linear isometric representation $\pi$ on a uniformly convex space $V$ and $z$ with $\pi(s)z=-z$ for one specified list entry, we have

$$\|Q_{2^l} z\|\le d\theta^l\|z\|,\qquad \theta<1$$

uniformly for a given lower modulus. Indeed, take independent steps $g_1,\ldots,g_n$, $n=2^l$, and write $I_i$ for the indicator of choosing the specified entry **before** tossing coin $i$. Then $Q_n z$ is the expectation of

$$\frac dn\sum_{i=1}^n I_i\pi(g_1\cdots g_{i-1})z.$$

Multiplying this random vector by $\pi(g_1\cdots g_n)^{-1}$ preserves its norm pathwise. It leaves $d$ times the average of

$$D_i=I_i\pi(g_n^{-1}\cdots g_i^{-1})z.$$

Read in order $n,\ldots,1$ these are martingale differences, since conditioning on the later steps leaves the cancelling coin at $i$. Their $L^2(V)$ norms are at most $\|z\|$. For consecutive equal blocks in that reading order let $b,c$ be their averages, each of norm at most $H$ in $L^2(V)$. Conditioning at the break sends $b-c$ to $b$, so $\|b-c\|\ge\|b\|$. If $\|b\|\le H/2$, the midpoint has norm at most $3H/4$; otherwise use uniform convexity at $1/2$. Thus $\theta=\max(3/4,1-\delta_{L^2(V)}(1/2))$ works by dyadic merging and Jensen’s inequality.

Here the modulus is uniform even as the finite probability space varies. To verify this let $x,y$ be in the $L^2$ unit ball, with distance at least $\epsilon$, and put $a=\|x(\cdot)\|, b=\|y(\cdot)\|, c=\min(a,b)$. Write $u,v$ for the unit directions (arbitrary at zero). If $\|a-b\|_2\ge\epsilon/2$ use the scalar parallelogram law. Otherwise $\big\|c\,\|u-v\|\big\|_2\ge\epsilon/2$, so on the set $F$ where $\|u-v\|\ge\epsilon/4$, $\|1_F c\|_2\ge\epsilon/8$. Pointwise the midpoint norm is at most $(a+b)/2-1_F c\delta_V(\epsilon/4)$ by splitting off the excess length. Squaring and integrating thus loses at least $\delta_V(\epsilon/4)\epsilon^2/64$ from one. Counting measure gives the same statement by scaling.

## A fixed average at each split

Take the commuting homomorphisms $A,B$ of `uc-affine.md`. At an arbitrary point $v$ abbreviate the displacement tuples by $Z_A,Z_B,Z=Z_{AB}$, and write $T_A$ for the coordinatewise action of $\pi(A(s))$. Then

$$Z=Z_A+T_A Z_B=Z_B+T_B Z_A.$$

Denote the above linear Cesàro operators for $A,B$ by $Q_{A,n},Q_{B,n}$, and the corresponding affine averages by $F_{A,n},F_{B,n}$. For dyadic $n=2^l$ put $\eta=d\theta^l$. Then $\|Q_{A,n}Z_A\|\le\eta\|Z_A\|$ by oddness, and similarly for $B$. Moreover $Z_A(F_{B,n}v)=Q_{B,n}Z_A(v)$ by commutation and affinity. No averaging operator is assumed to commute with its own generators.

Choose $N=2^p n$ with $2^{-p}\le\delta_W(1/2)$ for $W=\ell^2(S;V)$ (use a common lower bound). Put $R=Q_{B,n}$, $P_A=Q_{A,N},P_B=Q_{B,N}$, $D=\|Z_A\|+\|Z_B\|$. We have

$$\|P_A R Z\|\le\eta D,\qquad \|P_B(I-R)\|\le n/N.$$

For the first bound apply $P_A$ first to $Z_A$ and $R$ first to $T_A Z_B$ (it commutes with $T_A$). For the second, shifting a Cesàro sum by $j$ costs $2j/N$ and one averages over $0\le j<n$.

If $\|Z-RZ\|\le\|Z\|/2$ then $\|P_A Z\|\le\|Z\|/2+\eta D$. Otherwise

$$\|P_B Z\|\le\|P_B (Z+RZ)/2\|+(n/2N)\|Z\|\le(1-\delta_W(1/2)/2)\|Z\|.$$

The other norm is always at most $\|Z\|$. Since $Z_A(F_{B,N}v)$ differs from $P_B Z$ by at most $\eta\|Z_B\|$ (expand with $Z_A$ first), and symmetrically, we obtain

$$\tfrac12(\|Z_A(F_{B,N}v)\|+\|Z_B(F_{A,N}v)\|)\le \rho\|Z\|+\eta D,\qquad \rho=1-\delta_W(1/2)/4<1.$$

This uses the **mean of the two child norms**, not just their minimum.

## Choosing the constants, with no circular dependence

Fix $m$ sufficiently large that $C(1+m^3)\rho^m\le1/4$, using the replication estimate. For this fixed tree, all child generator tuples at the original $v$ have norm at most $C_m e(v)$ by their intrinsic word lengths. Pass from each parent to each child using the affine average over the **sibling** as above. Every preceding average on its branch is supported on a subgroup commuting with every descendant. Consequently every child tuple evaluated at the current parent point still has norm at most $C_m e(v)$, regardless of $N$. Fix $l$ so $2m\eta C_m\le1/4$. Iterating the split estimate over level means gives mean leaf displacement at most $e(v)/2$. Conjugate each leaf point back by an internal prefix permutation identifying its copy with copy zero. The arithmetic mean $w$ of those points has zero-copy displacement at most $e(v)/2$ by convexity, and is a **fixed finite average** of translates of $v$ by elements of $K$. Hence $\|w-v\|\le L e(v)$ with $L$ bounded by the maximum support word length. This substitutes directly into (2) of `uc-affine.md`. All subsequent maps, including the final barycenter, are fixed finite averages. Neither selection of a good branch nor ultraproduct transport remains necessary.

## Checks on the original arguments

* The reflexive-space averaging in `dyadic-uc.md` is valid with the stated fixed-point input. The dual norm need not be strictly convex. For any nonzero fixed $y$, its norming face in the dual unit ball is weakly compact by reflexivity and is preserved by the contragredient isometries. An invariant functional in it gives $fR=f$ by the Cesàro limit. All such $f$ separate fixed vectors, so $R\pi(h)=R$. The separable reduction, Baire argument, and compact convex diameter argument in `uc-affine.md` supply that input without assuming norm compactness of the original orbit. Directly asserting that a dual harmonic functional is invariant by strict convexity of the primal would not work.
* The commuting cocycle identity is $(\pi(g)-I)b(h)=(\pi(h)-I)b(g)$, with the same sign on both sides. Orbit averages must be simultaneous across coordinates; separate annihilation by each involution is not a common affine correction. Perfectness kills the additive projection in the first proof; involutive generation suffices in the second. In the first proof distinguish the original tuple $Z_i$ from the projected singleton $Z_{\{i\}}$ typographically.
* For ultraproducts normalize only the $K$-action, with the basepoint translated to zero. Each fixed word then has bounded origin displacement; the diagonal action descends by isometry. Unit-ball representatives may be radially truncated, and the common modulus at half the tested separation suffices. A fixed depth can be chosen before the counterexample sequence with this weakened modulus; alternatively the depth may be chosen inside the limit as in the first proof since the counterexamples simultaneously exclude all depths up to the sequence index. Only finitely many tests are needed for the resulting witness. In a $G$-action the direction is $t^{-m}$, not $t^m$. Even for variable depths the pure comparison sequence is $t^{-\sum m_j}v$, with the very same chosen depths; its error grows by at most the sum of the corrections.
* For a moving chart, $\tau_i v_i$ is within $a$ of $g v_i$, so involutivity gives the reverse endpoint estimate; translations cancel in the difference. Off-diagonal charts give two identical-sign endpoint estimates. The telescoping error per vector is at most $2na$ independently of the chosen subset. Alternatively commuting swaps give the exact signed vectors of `uc-affine.md`, with error $na$. The factor $n=2^r$ is absorbed before choosing $k=r^2$ and then fixing $r$. The mean of signed vectors is only an estimate; the actual next point is the affine mean of the original chart points.
* The extension to finitely generated binary twisted groups on at least two tapes passes the geometry checks in `propagate-T.md`, using its cited simplicity and generation results. Global twists move the address to $\gamma 1$; if this differs from $1$, transferring it back and reversing it restores exactly the address, leaving the permuted tails, even if the donor doubles as the temporary buffer. For localized twists the bit moved to the front is the control bit and the replicated global twist below it preserves the next $m$ bits, so undoing the move is legitimate. Untwisted chart conjugations therefore suffice. The two-grid refinement avoids a false recursive-subdivision assumption in dimension at least three. In infinitely many coordinates the relevant comparison words use only boundedly many labeled factors and fixed untwisted charts, so only finitely many transported coordinate sets and labels arise, independently of $r$. An arbitrary ambient word of length $O(r)$ would not justify that last assertion. Constants are for each fixed group, generators and common lower modulus, not uniform over all twists.
