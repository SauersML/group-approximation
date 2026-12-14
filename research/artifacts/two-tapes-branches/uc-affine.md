# Fixed points for Brin's two-tape group on uniformly convex Banach spaces

**Proposed proof for critical review.** Let $G=2V$ and fix finite generators $P$. For any affine isometric action on a uniformly convex Banach space $V$ and every point $v$, there is a fixed point $v_*$ with

$$\|v-v_*\|\le C\Big(\sum_{g\in P}\|gv-v\|^2\Big)^{1/2}.$$

The constant can be chosen uniformly over spaces with a common positive lower bound on the modulus of uniform convexity at each positive argument. No power-type estimate is needed. Use real scalars, passing to the underlying real space if necessary. The mechanism is a binary inequality for **infimal** displacements, followed by an affine ultraproduct on the half-space subgroup to bound the cost of decreasing its displacement. A separate binary inequality handles the final averaging.

## 1. A binary inequality for commuting actions

Write $\pi$ for the linear part of the action. Fix a finite involutive generating list $S$ of a group $K$. For a homomorphism $A$ from $K$ into the acting group put

$$Z_A(v)=(A(s)v-v)_{s\in S},\qquad d(A)=\inf_v\|Z_A(v)\|_{\ell^2(S;V)}.$$

Write $AB$ for the pointwise product of two homomorphisms with elementwise commuting images. We claim

$$\min\{d(A),d(B)\}\le \rho d(AB),\qquad 0<\rho<1.\tag{1}$$

Write $\delta_W(\epsilon)$ for the modulus defined using pairs in the closed unit ball separated by at least $\epsilon$. The finite sum $W=\ell^2(S;V)$ is uniformly convex, uniformly for the indicated class of spaces. Indeed if midpoint norms tend to one for two unit-ball tuples, the two Euclidean vectors of coordinate norms approach one another by the parallelogram law. Pass to a subsequence with common limiting coordinate norms. In every coordinate the gap between the mean norm and the norm of the midpoint tends to zero (compare sums of squares). For positive limiting norms divide both vectors by the larger norm and use uniform convexity; for zero norms use the triangle inequality. Thus the tuples approach one another.

**Invariant projections.** For a countable group $H$ acting linearly by isometries on $V$ there is a contraction $P_H$ projecting onto the fixed subspace $F$ along the closed span $M$ of differences $\pi(h)x-x$. It commutes with operators commuting with the action and is simultaneously approximable on finite tuples by convex averages of the action. Here is a proof to clarify why amenability is unnecessary.

Each closed convex orbit hull has a unique point of least norm by reflexivity and strict convexity, hence a fixed point, giving $F+M=V$. To see $F\cap M=0$, a purported nonzero $y$ in the intersection can be studied in a separable invariant closed subspace containing $y$ and the countably many vectors in approximations of $y$ by sums of differences, with all their translates. Its dual is separable and reflexive. The weakly compact convex set of norm-one functionals norming $y$ contains an invariant functional, as follows. Choose a minimal nonempty weakly compact invariant subset $L$ by compactness. For every $\epsilon>0$ cover it by countably many weakly closed norm balls of radius $\epsilon$. Baire gives one with nonempty relative weak interior; translates of this interior cover $L$ by minimality, and finitely many suffice. Thus $L$ is norm compact. Its closed convex hull is norm compact too, by finite nets. A minimal nonempty compact convex invariant subset of this hull is a singleton: if its diameter is $D>0$, the average of a finite $D/2$-net has maximum distance strictly below $D$ from the set, so the points minimizing maximum distance form a proper nonempty compact convex invariant subset. This proves the assertion about functionals, contradicting $y\in M$. Thus $V=F\oplus M$; the least-norm orbit point is the corresponding linear projection, which is contractive. Apply the orbit argument to a tuple under the diagonal action to approximate all projections simultaneously, since each coordinate belongs to its own orbit hull and has a unique fixed point there. Commutation follows from preservation of both summands.

Apply these projections coordinatewise for $H=A(K),B(K)$, writing them $P_A,P_B$. They commute: $P_A$ commutes with the $B$-action and hence with $P_B$. Also $P_A Z_A(v)=0$ since each displacement is negated by the linear part of its involution. For $Z=Z_{AB}(v)$ we have

$$P_B Z=P_B Z_A(v),\qquad P_A Z=P_A Z_B(v),\qquad P_A P_B Z=0.$$

The first identity uses $Z_s=(B(s)v-v)+\pi(B(s))(A(s)v-v)$, and likewise for the second. In particular $d(A)\le\|P_B Z\|$: for $h\in B(K)$, $\pi(h)Z_A(v)=Z_A(hv)$, and the same identity holds for convex combinations by affinity. Simultaneous approximation is essential here. Likewise $d(B)\le\|P_A Z\|$.

If $\|Z-P_B Z\|\le\|Z\|/2$, applying $P_A$ gives $\|P_A Z\|\le\|Z\|/2$. Otherwise applying $P_B$ to the midpoint of $Z,P_B Z$ gives $\|P_B Z\|\le(1-\delta_W(1/2))\|Z\|$. Taking infima proves (1), with $\rho=\max(1/2,1-\delta_W(1/2))$ or a uniform upper bound below one. Neither infimum need be attained.

## 2. Cheap diagonal and bounded drift

Let $X$ be a pair of infinite binary tapes. Elements of $G$ are finite tables bijectively matching partitions into prefix rectangles by replacing the two prefixes and leaving the tails unchanged. Any two nonempty clopens can be matched by such charts by splitting to equalize row counts; a chart between proper nonempty clopens extends globally by matching complements. Put $R=[0]\times\{0,1\}^{\mathbb N}$, $D=X\setminus R$ and let $K$ fix $D$ pointwise. Stripping the first zero identifies $K$ with $G$. We use Brin's finite generation and simplicity of $2V$; hence finitely many conjugates of a nontrivial swap generate $K$ (normal generation, then express a finite generating set). Fix such a list $S$. Enlarge $P$ to include $S$; finite generator displacements compare by the triangle inequality.

Internally in $R$, let $a_i:K\to K$ be the copy acting under first-tape prefix $i$ of length $m$, fixing the rest. The $2^m$ images commute pairwise and internal prefix permutations conjugate the maps to each other. Write $B=\prod_i a_i$. For each $s\in S$, $|B(s)|_S=O(1+m)$. To check this, refine rows $(p,q)\mapsto(a,b)$ of $s$ so output first depths are all $k$ and input second depths all $d$, extending the respective tails independently. Let $F$ transfer the first bit of tape one to the front of tape two. Let $Y,H,J$ perform $F$ on tails respectively within the depth-$d$ second strips, refined output rectangles, and depth-$k$ first strips. All four maps are fixed independently of $m$. For $j$ the reverse of $i$,

$$(ipu,qv)\xrightarrow{Y^m}(pu,qjv)\xrightarrow{s}(au,bjv)\xrightarrow{H^{-m}}(aiu,bv)\xrightarrow{J^m}(au,jbv)\xrightarrow{F^{-m}}(iau,bv).$$

This gives the length bound. The ambient first-tape map $t:0,10,11\mapsto00,01,1$ satisfies $t^mst^{-m}=a_{0^m}(s)$.

Consider **any action of $K$** and set $e(v)=\|Z_{\mathrm{id}_K}(v)\|$. Repeatedly bisect the index set of $B$ into equal parts and apply (1) to the two subproducts, following the smaller infimum. Conjugacy makes all leaf infima equal, so

$$d(a_{0^m})\le\rho^m d(B)\le C(1+m)\rho^m e(v).$$

Fix $m$ making this coefficient less than $1/4$. There is a finite $L$ uniform in the action, point and indicated class of spaces, such that some $w$ satisfies

$$\|w-v\|\le L e(v),\qquad \|Z_{a_{0^m}}(w)\|\le e(v)/2.\tag{2}$$

For $e(v)=0$ take $w=v$. Otherwise, if (2) fails for $L=n$ along a sequence, translate the basepoints to zero and divide distances by the respective $e(v)$, obtaining actions with $e(0)=1$. Each fixed $h\in K$ moves zero by at most $|h|_S$, so these affine actions act coordinatewise on the Banach ultraproduct over a free ultrafilter on the sequence. This is the space of bounded sequences modulo sequences of ultralimit norm zero, with norm the ultralimit. It is uniformly convex with a common positive modulus bound (normalize unit-ball representatives and use the input bound at $\epsilon/2$ for separation $\epsilon$). In choosing $m$, use the uniform $\rho$ for both the original class and these ultraproducts from the outset. The preceding infimum estimate now gives an actual point with copy displacement below $1/3$. Its bounded representative has norm at most $n$ eventually and copy displacement less than $1/2$ on an ultrafilter-large set, a contradiction.

Return to a $G$-action, put $E(v)=(\sum_{g\in P}\|gv-v\|^2)^{1/2}$, and set $U=t^{-m}$. Starting at $v$, at each step choose $w$ by (2) for the current point and replace it by $Uw$. This halves local displacement by the copy identity. After $k$ steps the resulting $u$ satisfies

$$e(u)\le 2^{-k}E(v),\qquad \|u-v\|\le (2L+k|U|_P)E(v).\tag{3}$$

Indeed compare with $U^kv$ using the geometric sum of the correction costs, then telescope the ambient word.

## 3. Transport costs and global averaging

A table with maximum individual prefix depth $h$ on either side has length at most $C2^{Ch}$ in any fixed generators. Here are details to avoid any assumption about distortion of $K$. There are $l\le4^h$ leaves by area. Each side is a recursive binary subdivision: unless there is only one leaf, either no leaf spans the first axis or no leaf spans the second, since leaves spanning opposite axes would intersect. Bisect on an available axis and repeat inside each child. Convert both trees to first-tape subdivisions of the same shapes by working top down and transferring one second-tape bit to the front of the first tape on the tails within each node split on the second tape. This preserves both residual tails in each child. A fixed map localized under a first-tape prefix of length $j$ costs $O(1+j)$, by conjugating its version inside $[0]$ by a prefix chart. Such charts use the fixed maps $0x\mapsto 0b x$ for bits $b$, extended globally, composing in reverse bit order and finally flipping the initial bit if needed. Whole-space maps are fixed too. Rotate each resulting tree into a right comb using localized $((a,b),c)\mapsto(a,(b,c))$ at successive right-spine nodes until each left child is a leaf (at most $l^2$ moves since each rotation decreases that left subtree). Sort comb leaves by at most $l^2$ adjacent swaps, localized swaps of $0,10$ or finally $0,1$. Every localization depth is at most $l$, proving polynomial cost in $l$. This also applies internally in $K$. Conversely word length $j$ gives depth $O(1+j)$: when composing tables, intersect intermediate rectangles, adding at most the other table's depth on either tape.

Choose a proper rectangle $B_0$ such that each $g\in P$ fixes it pointwise or moves it disjointly. Avoid the finitely many nowhere dense boundaries of fixed sets and shrink to a single prefix row for every generator. For $n=2^r$ take disjoint rectangles $D_i$ by appending $r$ first-tape bits to $B_0$. Choose charts $q_i$ taking $D$ onto $D_i$ with $|q_i|_P=O(1+r)$: use a fixed match to $B_0$, then fixed charts sending $B_0$ onto either first-tape child, in reverse bit order.

Let $v_i=q_i u$ for $u$ from (3), and fix $g\in P$. Put $x_i=gv_i-v_i$, so $\|v_i-v\|,\|x_i\|\le C(1+k+r)E(v)=:M$. If $g$ fixes $B_0$ pointwise, $q_i^{-1}gq_i\in K$. Otherwise let $\tau_i$ exchange $D_i$ and $gD_i$ by $g$ and its inverse, fixing the rest. These swaps commute by joint disjointness. Since they agree with $g$ on $D_i$ and fix $D_j,gD_j$ for $j\ne i$,

$$q_i^{-1}g^{-1}\tau_i q_i\in K,\qquad q_j^{-1}\tau_i q_j,\ q_j^{-1}g^{-1}\tau_i g q_j\in K\quad(j\ne i).$$

All displayed elements and the fixed-case conjugate have intrinsic $S$-length at most $C2^{Cr}$. Indeed the swap has depth $O(1+r)$ by using the two rows and a grid on the remainder, and all other factors have that depth by word length. Restrict to $R$ and strip its prefix (refine once if needed), then use the table estimate.

Put $a=C2^{Cr}2^{-k}E(v)$. In the fixed case $\|x_i\|\le a$. Otherwise $\|\tau_i v_i-gv_i\|\le a$, so $\|(I+T_i)x_i\|\le2a$ for $T_i=\pi(\tau_i)$ by involutivity. For $j\ne i$, $\|(I-T_i)x_j\|\le2a$ since $\tau_i$ moves both endpoints of $x_j$ by at most $a$. Replace the differences by

$$y_i=\frac{I-T_i}{2}\prod_{j\ne i}\frac{I+T_j}{2}x_i.$$

These commuting contractions give $\|y_i\|\le M$, $\|y_i-x_i\|\le na$ by telescoping, and exact signs $T_j y_i=(-1)^{[j=i]}y_i$.

If $b,c$ are averages over disjoint index sets and both have norm at most $H$, then $\|b-c\|=\|b+c\|$ by applying the product of the sign flips on the second set. Thus $\|(b+c)/2\|\le\sigma H$ with $\sigma=\max(1/2,1-\delta_V(1))<1$: either the distance is at most $H$ or uniform convexity applies. Merging equal halves up the binary tree gives $\|n^{-1}\sum y_i\|\le\sigma^r M$.

By affinity $v'=n^{-1}\sum_i v_i$ therefore satisfies

$$ E(v')\le C\big[(1+k+r)\sigma^r+2^{Cr}2^{-k}\big]E(v),\qquad \|v'-v\|\le C(1+k+r)E(v),$$

absorbing $n$ into the exponential constant. Choose $k=r^2$ and fix $r$ large enough that the energy halves. Iterating these pointwise choices gives a norm-Cauchy sequence by the geometric sum, and its limit is fixed by every generator. This proves the claim.

## 4. Checks and failed shortcuts

* An infimal restriction bound alone allows a correcting vector of uncontrolled norm. The ultraproduct argument supplies a bound for one fixed contraction on $K$; normalizing the whole $G$-action by local energy could fail because the ambient generators can have unbounded normalized displacement.
* Projecting each generator separately by its own involution does not produce a common correcting point. The invariant projection on a whole commuting subgroup must be approximated simultaneously on the tuple. A fixed point of a single averaging operator on the primal space alone would not justify that its projection kills *all* group differences; the invariant-functional argument supplies this step without assuming dual strict convexity.
* Power-type renorming is unnecessary. If an equivalent power-uniformly convex norm is available, taking the supremum of its translates by the linear isometry group preserves a power midpoint inequality (use the common equivalence constants to bound each translated difference from below). But the binary inequality already gives geometric decay per split in the original norm. Plain pairwise cancellation without a quantitative word bound would not justify the final choice of $k$.
* The proof uses only a polynomial bound on the length of the diagonal in $m$, and an exponential intrinsic cost in $r$ for the chart comparisons. Thus it applies unchanged to any version with these geometric hypotheses and the same commuting-copy and swap identities. It makes no inference from a subgroup fixed-point property to its overgroups.
