# Three partitions and a fresh bit: a proposed obstruction to soficity of Brin’s $2V$

**Research manuscript for adversarial review, not a formally verified result.** Vesper and parallel research workers, SauersML group-approximation program. The proof below consolidates the prefix-table, missing-permutation and minimax arguments. The companion branch notes record the earlier approaches and checks. No entropy-tree induction, Property (T), expansion hypothesis or matrix dimension upper bound is used. The argument is for permutations; it does **not** establish nonhyperlinearity.

**Claim.** Fix any finite presentation of ordinary Brin $G=2V$. There exists $u_0>0$ such that no permutation tuple on any nonempty finite set satisfies both (i) every relator acts nontrivially on at most $u$ mass, (ii) the marked three-cycle $b$ below fixes at most $u$ mass, for $0<u<u_0$. All measures on vertices are uniform. This implies $G$ is not sofic: near-multiplication on the finite set of generators, inverses, identity, relators, the mark and their word prefixes, with near-separation of the mark from identity, would give such tuples by telescoping. More explicitly the identity image is within the multiplication error of identity by approximate idempotence; replacing inverse letters by literal inverses costs at most twice that error. Word lengths are fixed.

We use the classical simplicity and finite presentability of $2V$ (Brin, *On the baker’s map and the simplicity of the higher dimensional Thompson groups*, and *Presentations of higher dimensional Thompson groups*). The proof first builds a way to reduce a partition’s boundary while approximately translating it. The two halves use opposite translations. Then, against any partition of small boundary for one half, the other half supplies a bit the partition cannot predict. Yet a finite game forces one of these bits to be predictable.

## 1. Is the diagonal cheap in ordinary $2V$?

Use left actions and composition right to left. For labels on the model vertices write $gF(x)=F(g^{-1}x)$; $d_H$ is disagreement probability and $\mu$ is uniform measure. We denote a fixed group word and its permutation lift by the same letter. Constants in error estimates may depend on fixed words and the presentation, never the degree or label alphabet. Write $C$ for binary Cantor space, $R=[0]\times C$, $L=[1]\times C$, $K=G_R$, $J=G_L$ for $G=2V$; the subscript means pointwise stabilizer of the complement. We use the standard simplicity and finite generation of ordinary $2V$ as in `two-tapes-non-mf.md`. The rigid groups are isomorphic to $G$ by prefix charts. One may restrict a prefix table to any clopen by finite refinement. In two dimensions even the requirement of recursive subdivisions presents no difficulty: unless there is just one leaf, either no leaf spans the first axis or no leaf spans the second, since two such spanning leaves would intersect. Bisect on an available axis and repeat in each child. Nonempty clopens can be matched by prefix tables by subdividing to equal rectangle counts, and likewise on nonempty complements. None of these charts is required to preserve product measure.

Choose a finite involutive generating list $S$ of $K$ by taking finitely many conjugates of a transposition: simplicity gives normal generation, and only finitely many conjugates occur in expressions for a finite generating set. Work internally to $R$ by stripping its initial zero. Add the transposition $h$ of $01,10$ on tape one, and mark the cycle $b$ on $01,10,11$. The copy $a_i$ inserts a prefix $i$ of length $m$ on tape one around the internal action, with identity extension. Distinct copies commute and an internal prefix permutation intertwines any two *generator by generator*. For $t:0,10,11\mapsto00,01,1$ on ambient tape one, $T=t^m$ maps $(0x,y)$ to $(0\,0^m x,y)$, so $TsT^{-1}=a_{0^m}(s)$. This copy commutes with $b$ for $m\ge2$, and $hbh^{-1}=b^{-1}$.

Fix $s\in S$. Write a row as $(p u,q v)\mapsto(a u,b_1 v)$. Take $d$ to be the maximum input second depth and $k$ the maximum output first depth. For each original row replace $(p,q;a,b_1)$ by all

$$ (p w,q z;a w,b_1 z),\qquad |w|=k-|a|,\quad |z|=d-|q|.$$

The two extensions are independent. Relabel the refined rows as before. Now $|q|=d$ and $|a|=k$, **not** necessarily $|p|=k$ or $|b_1|=d$. Use $F(cu,v)=(u,cv)$ for a single bit $c$. Let $Y$ apply $F$ inside each depth-$d$ second strip, $X$ inside each depth-$k$ first strip, and $H$ inside each refined output rectangle, always on the tails. Each map preserves the rectangles on which it is defined piecewise, so its powers act there without changing branches. With $j$ the reversal of $i$, the successive states are

$$
\begin{aligned}
(i p u,q v)&\xrightarrow{Y^m}(p u,q j v)\xrightarrow{s}(a u,b_1 j v)\\
&\xrightarrow{H^{-m}}(a i u,b_1 v)\xrightarrow{X^m}(a u,j b_1 v)\xrightarrow{F^{-m}}(i a u,b_1 v).
\end{aligned}
$$

In particular $H$ sees the *whole* refined output prefix pair before any rotation. Variable $b_1$ and repeated $a$ cause no ambiguity. The last rotation needs only the common depth $k$. The argument covers zero depths too. These rows exhaust the domain, proving

$$ B_s=\prod_{|i|=m}a_i(s)=F^{-m}X^m H^{-m}sY^m.$$

All four auxiliary maps are fixed before varying $m$. Thus there are literal $S$-words of lengths $\ell_s\le1+m(|F|_S+|X|_S+|H|_S+|Y|_S)$, giving $D^2=\sum_s\ell_s^2=O(m^2)$ versus $N=2^m$. No comparable bound is needed on individual copy or intertwiner lengths.

As a check against an indexing error I also tested 40 random pairs of recursive dyadic partitions (2–9 matched leaves, shuffled target; Python `Random(14627)`, choosing the leaf count uniformly, then splitting a uniformly chosen leaf on a uniformly chosen axis for each split, appending the two children in bit order, source tree then target tree), using the original unrefined lookup for $s$ and the refined output lookup for $H$. For all refined rows and all $i$ of lengths 1 through 6, implementing the four baker powers one bit at a time on just the displayed finite prefixes gave the predicted output in all 118,062 cases. This finite check is supplementary; the row formula proves the identity.

## 2. A smoothing estimate with the error on the correct class of inputs

Fix a finite presentation, and a permutation model on a finite uniform space $\Omega$ with maximum relator Hamming error $u$. Inverses are evaluated literally. For equal fixed group words the lifts disagree on $O(u)$ mass by bi-invariance and a finite normal-closure expression. We use either of two Hilbert spaces and associated bounded classes:

* $\ell^2(\Omega;\mathbb R^r)$ with probability normalization, action by precomposition with the inverse permutation, and pointwise Euclidean norm at most one;
* matrices with normalized Hilbert–Schmidt norm, action by permutation conjugation, and operator norm at most one.

In both, a fixed word replacement on a bounded input costs $O(\delta)$ in Hilbert norm, $\delta=\sqrt u$. For fields this uses **one** exceptional set for the whole vector (pointwise difference at most two). For matrices use $\|P-Q\|_2^2=2d_H(P,Q)$ for permutations and the ideal inequality on both sides of conjugation. The matrix estimate also works for general unitary lifts with normalized HS relator error $\delta$. These are not operator estimates on the whole Hilbert space. A transposition on two of $d$ sites illustrates why: it acts by minus one on a normalized difference of the two site indicators even as $d\to\infty$.

Write $C_s$ for the action and $E(Z)^2=\sum_s\|(C_s-I)Z\|^2$. Choose literal $S$-words for the copies, intertwiners, and cheap diagonals. For an action $W$ of any such word of length $l$,

$$\|(W-I)Z\|\le l E(Z)$$

exactly, including inverse letters. Write $A_{is}$ for the copy action and put

$$d_i=(A_{is}-I)_s,\qquad L_i=d_i^*d_i,\qquad R_i=(I-L_i/M)^p,\quad M=4|S|.$$

The base is $I/2+\sum_s(A_{is}+A_{is}^*)/M$, a convex average and a positive Hilbert contraction since $0\le L_i\le M$. In particular $R_i$ preserves both bounded classes. Spectral calculus gives

$$\|d_iR_i\|\le\epsilon_p=\max_{0\le x\le M}\sqrt x(1-x/M)^p\to0,$$
$$\|(I-R_i)Z\|^2\le\|Z\|^2-\|R_iZ\|^2\le (2p/M)\|d_i Z\|^2.$$

Fix a bounded $Z$, $e=E(Z)$, $y_i=d_iR_i Z$, $z_i=d_i Z$. Then $\|y_i\|\le\|z_i\|\le C_m e$ and $\Re\langle y_i,z_i\rangle\ge\|y_i\|^2$ by commutation of $L_i$ with $R_i$ and $R_i\ge R_i^2$. Constants $C_m$ below are independent of $p$, though possibly very large.

For any chosen intertwiner $W$ from $i$ to $j$, acting componentwise on tuples,

$$\|W y_i-y_j\|\le C_{m,p}\delta+\epsilon_p\|(W-I)Z\|\le C_{m,p}\delta+C_m\epsilon_p e=:\tau.$$

Indeed first move $W$ through $d_iR_i$ using the expanded finite polynomial, word by word **on $Z$**; only then replace $WZ$ by $Z$. This also applies with $j=i$ and $W$ any generator of a different copy. Thus norms agree to $\tau$ and other copies fix the tuple to $\tau$. Meanwhile

$$\|(I+A_{is})y_{is}\|+\|(I+A_{is})z_{is}\|\le C_m\delta$$

by applying the involution identity to $R_iZ$ and $Z$. For unitary $A$,

$$2|\langle v,w\rangle|\le\|(A+I)v\|\|w\|+\|v\|\|(A-I)w\|.$$

This bounds the pairings of $y_{is}$ with $y_{js}$ or $z_{js}$ for $i\ne j$ by $C_m e(\delta+\tau)$, using $A_{js}$ for the odd vector from $j$.

Set $Y_*=\sum_i y_i$, $Z_*=((C_{B_s}-I)Z)_s$ with the cheap words, and $P=\sum_i\|y_i\|^2$. Then $\|Z_*\|\le De$, and with errors at most $C_m\epsilon_p e^2+C_{m,p}\delta e$,

$$\|Y_*\|^2\simeq P,\qquad P\simeq N\|y_0\|^2,\qquad \langle Y_*,Z_*\rangle\simeq\sum_i\langle y_i,z_i\rangle.$$

For the middle estimate multiply a norm difference by a sum of norms $O_m(e)$. For the last, separately for each $i,s$ replace $B_s$ by the copy product in an order with $i$ rightmost. Its displacement on $Z$ telescopes as

$$\sum_{r=1}^N A_{i_1s}\cdots A_{i_{r-1}s} z_{i_rs},\qquad i_N=i.$$

Moving the preceding factors across the pairing with $y_{is}$ costs at most $(r-1)\tau\|z_{i_rs}\|$. None is from copy $i$. Only the final term survives up to the parity errors. The initial replacement cost $O_m(\delta)$ pairs with $O_m(e)$, not with a unit vector.

Now $2\Re\langle Y_*,Z_*\rangle\le\|Y_*\|^2+D^2e^2$ gives

$$ N\|y_0\|^2\le (D^2+C_m\epsilon_p)e^2+C_{m,p}\delta e.$$

First make $D^2/N$ small by fixing $m$, then fix $p$ to make $C_m\epsilon_p/N$ small, then use Young inequality with an arbitrarily small fixed coefficient on $e^2$. There is no requirement that $C_{m,p}\delta$ be small relative to $e$. Writing $U$ for the action of $T$, and $R_*=R_0$, we obtain with $\kappa<1/32$

$$ E(U^{-1}R_* Z)\le\kappa E(Z)+C\sqrt u,\qquad \|(I-R_*)Z\|^2\le C E(Z)^2.\tag{A}$$

Here $UC_sU^{-1}=A_{0s}$ up to word error on $R_*Z$. For matrices we may also replace $R_*Z$ in the first bound by $B^j R_*Z$, $j=0,1$, where $B$ lifts $b$ and acts by left multiplication only. Indeed the copy action on this product conjugates $B$ to $B$ up to HS error $O(\sqrt u)$ by commutation; the remaining factor is an operator contraction. Left multiplication by $B$ is an isometry. This establishes the one-step estimates without the downstream spectral dimension argument.

## 3. The same alphabet at every step

A field is now nonnegative with coordinate sum at most one at each vertex. A matrix is nonnegative with row and column sums at most one; this implies the operator bound by Cauchy–Schwarz. A site means a field value or a matrix column. Let $w$ be the fraction of sites neither zero nor a coordinate unit vector. Apply (A), including the optional bit for matrices, to get $Z_1$. These positivity and sum constraints persist by convexity and permutation invariance. Let $Z_{\rm bare}$ denote the same transform without smoothing. Then $\|Z_1-Z_{\rm bare}\|^2\le C E(Z)^2$ and $w(Z_{\rm bare})=w(Z)$.

Consider the two scalar maps which are zero up to the lower endpoint, one from the upper endpoint onwards, linear between, with intervals $[1/2,5/8]$ and $[3/4,7/8]$. Apply one map entrywise throughout $Z_1$, choosing the map with fewer fractional sites; denote the result by $Z_2$. The constraints persist since at most one entry per site (also per row for matrices) can exceed $1/2$. Endpoints give no ambiguity. Each map is 8-Lipschitz and equivariant under the actions, so

$$ E(Z_2)^2\le128\kappa^2 E(Z)^2+C u\le\tfrac12 E(Z)^2+C u.$$

A site can be fractional for at most one ramp. A nonfractional site of $Z_{\rm bare}$ at distance less than $1/8$ from the corresponding site of $Z_1$ is unchanged by either ramp relative to $Z_{\rm bare}$. Consequently

$$ w(Z_2)\le\tfrac12 w(Z)+C E(Z)^2,\qquad
\Pr[Z_2\ne Z_{\rm bare}\text{ at a site}]\le w(Z)+C E(Z)^2.$$

Here the second event refers to a uniformly sampled site. Thus for sufficiently small fixed $c>0$, $P(Z)=E(Z)^2+c w(Z)$ satisfies $P(Z_2)\le\lambda P(Z)+C u$ for a fixed $\lambda<1$.

For a label $F$ take the field of unit indicators of its values. Initially $P=2e_K(F)$ with $e_K(F)=\sum_{s\in S}\Pr[sF\ne F]$. Decode zero and all fractional sites to a fixed existing color, unit sites to their indicated color. Decoded boundary is at most $E^2+2|S|w$: ignore fractional endpoints and any two nonfractional sites decoding differently are at squared distance at least one. Decoding commutes with permutation of sites. Iterating $n$ steps, sum the disagreement bounds by the exact isometry of the bare transport. The output $F_n$ therefore satisfies

$$ e_K(F_n)\le C\lambda^n e_K(F)+Cu,\qquad d_H(F_n,T^{-n}F)\le C(e_K(F)+nu).\tag{B}$$

This is (1) of `recursive-transport.md`, with no dependence on the alphabet or degree, and no use of a growing word identity. Applying it to a tuple means taking **one** indicator of its joint value, not cooling each bit with a separate additive loss. A hard threshold in place of the ramps would not be Lipschitz even for two coordinates near a tie. Also, decoding back to a vertex of the simplex and restarting after every step would not carry the small potential through the recursion; decoding is only for comparison and final output.

Complementing *every* first-tape bit conjugates prefix tables to prefix tables (the tail is complemented twice). It exchanges $K,J$ and sends the three rows of $t$ to $1,01,00\mapsto11,10,0$, exactly $t^{-1}$. Hence (B) applies with the mirrored generators and $T^n$ for $J$. The automorphism need not have any implementing permutation in the model. Just choose the inverse lift for the mirrored transporter and evaluate the finitely many mirrored identities. Swapping only the initial bit is instead an element of $G$ interchanging the halves; it need not reverse the transporter.

## 4. A missing permutation forces an internal half cut

Keep the preceding notation; write $B$ for the permutation lifting $b$, and use $T$ also for the permutation lifting $t^m$. We now impose the fixed-point bound on $B$. For subsets put $\partial A=\sum_{s\in S}\mu(sA\triangle A)$. Here $M$ is a fresh large constant bounding the potential, unrelated to the polynomial denominator. The operation of §3 with no left multiplier is the map $F$ below; its bare version is conjugation by $T^{-1}$.

Consider all nonnegative doubly substochastic matrices $X$ with

$$P(X)=E(X)^2+c w(X)\le M u,\qquad E(X)^2=\sum_{s\in S}\|sXs^{-1}-X\|_2^2,$$

using normalized Hilbert–Schmidt norm. Here $w$ counts the fraction of columns neither zero nor a basis vector, and $c$ is the small constant of §3 and $M$ is fixed below. Observe a basis column as its row index, every other column as $\bot$. Write $f_X$ for this map. Distances $d$ are Hamming on the **entire** vertex set, with every permutation fixing $\bot$. The following three properties suffice:

1. $d(f_Xs,sf_X)=O(u)$ for $s\in S$; thus every disagreement set $\{f_X\ne f_Y\}$ has $\partial=O(u)$.
2. For each $X$ there is another admissible $F(X)$ with $d(f_{F(X)},T^{-1}f_XT)\le C_1 u$.
3. The permutation matrix $P_*=T^{-1}BT$ is admissible.

Property 1 follows by excluding fractional columns at both endpoints and charging every remaining mismatch at least one unit of squared column displacement. Property 3 holds for large fixed $M$: $B$ commutes up to $O(u)$ Hamming error with each $TsT^{-1}$ by disjoint support, and squared normalized Hilbert–Schmidt distance between permutations equals twice Hamming distance. Property 2 follows from §3: take $M$ large enough for $P\le Mu$ to be preserved, and decode after the ramp. Constants are uniform on the family once $M$ is fixed.

The missing permutation is far from **every** bare image:

$$d(T^{-1}BT,T^{-1}f_XT)=d(B,f_X)\ge \tfrac12-O(u).$$

Indeed $hB$ and $Bh$ disagree on $1-O(u)$ mass by $hB=B^{-1}h$, $B^3=1$ up to $O(u)$ and near-freeness of $B$. Explicitly $B^2y=y$ implies $By=y$ whenever $B^3y=y$. Now $d(hB,Bh)\le 2d(B,f_X)+d(hf_X,f_Xh)$. No exceptional set is pulled back through a partial map.

Take a largest collection of admissible matrices whose observations have mutual distance at least $1/2$. This exists because the observation alphabet and vertex set are finite. Apply $F$ once to each and adjoin $P_*$. All resulting pairwise distances are at least $1/2-C_2u$ for fixed $C_2$, by the preceding bound and the isometry of bare transport. For small $u$ these observations are distinct. By maximal cardinality at least one distance is **less** than $1/2$. Its disagreement set $A$ satisfies

$$\boxed{\quad 1/2-C_2u\le\mu(A)<1/2,\qquad \partial A\le C_3u.\quad}$$

The same argument with packing threshold $a\in(0,1/2]$ gives mass in $[a-C_2u,a)$ for $a>C_2u$. It does not assert joint compatibility of these cuts.

## 5. Freshness against an arbitrary side partition

Write $r(X\mid Z)=\min_f d(X,f(Z))$. A change on mass $\rho$ in the pair changes $r$ by at most $\rho$, by evaluating each predictor under both laws (extend to unused names). Binary entropy in bits dominates twice $r$ by concavity. I check the stronger direct prediction formulation; no continuity estimate involving the side alphabet is needed.

**Local repair.** Write $e_G$ for the sum of label disagreements over the ambient presentation generators. Given a partition $W$, let $v=e_G(W)$. Retain every generator arrow internal to a cell and complete the remaining arrows by bijections of the holes within each cell. This changes precisely the crossing arrows and has the same cost for inverses. In each cell $D$ use its own uniform measure; set $u_D$ equal to $u$ plus maximum repaired relator error plus repaired fixed fraction of $B$. Then

$$\sum_D\mu(D)u_D\le C(u+v).$$

Indeed telescope each fixed word globally and bound the maximum by the sum over finitely many relators. Use §4 on every cell below its fixed tolerance threshold, and a constant bit elsewhere. The discarded mass is $O(u+v)$. On each retained cell the minority mass is at least $1/2-Cu_D$. Summing, then reverting the fixed internal generator words at cost $O(v)$, yields a bit $Y$ with

$$r(Y\mid W)\ge 1/2-C(u+v),\qquad e_K(Y)\le C(u+v).$$

The mark may have very nonuniform fixed mass across cells; only a weighted average was used. The mirrored statement for $J$ needs no extra hypothesis: on this particular three-cycle the infinite complementing automorphism has exactly the same effect as conjugating by the finite prefix permutation complementing the first three first-tape bits. Thus the mirrored mark has fixed fraction $O(u)$, also after local repair in weighted average.

**Side pullback.** Fix a budget $H$ greater than twice the additive constants of both cooling estimates. Take arbitrary $Z$ with $e_J(Z)\le A u$ for fixed $A$. Choose $n=O(\log(1/u))$ large enough to cool any partition to budget $Hu$ in either orientation. Dual cooling gives $e_J(W)\le H u$ and $d(W,T^n Z)=O_A(nu)$. Only this one $W$ need be considered.

If $e_G(W)\le v_0$ for a small fixed constant, apply local repair to $W$ and cool $Y$ in the $K$ direction for $n$ steps. The output $X$ has $e_K(X)\le Hu$, and the pair $(X,Z)$ differs from $T^{-n}(Y,W)$ on $O_A(v_0+nu)$ mass. Hence $r(X\mid Z)\ge1/4$ by choosing $v_0$ small then $u$ small. No growing-word identity is used: the powers of $T$ cancel literally, and the cost of cooling is geometric in the initial boundary, not $nv_0$.

If $e_G(W)>v_0$, take a fixed finite generating list of elements $g$ supported on clopens $U_g$ each missing some nonempty subclopen of $L$. To see existence, simplicity and finite generation give a finite generating list of conjugates of a rectangle swap. Split each swapped pair into matched smaller clopens by refining its prefix table until both pieces of every subpair have product Bernoulli measure less than $1/4$. Their swaps generate the original ones and each support misses part of $L$. By fixed-word telescoping, some $g$ moves $W$ on mass $\gtrsim v_0$. Coloring its values by independent fair bits gives a choice of bit $Y$ moved on at least half this mass and with $e_J(Y)\le Hu$.

Choose a fixed chart $q$ carrying $R\cup U_g$ into $L$, possible by subdivision of nonempty clopens and their nonempty complements. Now $q^{-1}Kq\subset J$ and $qgq^{-1}\in J$. Thus $qY$ has $K$ boundary $O_H(u)$; cool it for a **fixed** number $k$ of steps to budget $Hu$. The resulting $X$ is within $O_H(u)$ of $T^{-k}qY$. The corresponding reader $w=T^{-k}qgq^{-1}T^k$ belongs to $J$ since $T^{-1}L\subset L$. Its word is fixed independently of the earlier $n$, so $d(wZ,Z)=O_A(u)$ while $d(wX,X)\gtrsim v_0$. The triangle inequality through any predictor yields

$$2r(X\mid Z)\ge d(wX,X)-d(wZ,Z).$$

This proves a uniform positive lower bound in both cases. The direct chart into $L$ combines the chart and swap of the original argument. Interchange halves and invert the transporter for the reverse statement, using the mirrored mark above.

## 6. Four charts

For either ordering let $A$ be one of $K,J$, $D$ the other, and $U_A=T^{-1}$ for $K$, $T$ for $J$. Set $B_0=H$ from §5. Good partitions for each half are all those with total boundary for that half at most $B_0u$; constants are good. Here carrier means the clopen supporting that half in the Cantor square, not a subset of the finite vertices.

For each orientation choose four charts $q_i$ sending the carrier of $D$ to pairwise disjoint clopens. Then $q_j^{-1}q_i D q_i^{-1}q_j\subset A$ for $j\ne i$, so $e_D(q_i^{-1}q_j F)\le C(e_A(F)+u)$. Put $p_i=q_i U_A^k$ with $k$ fixed large. In $p_i^{-1}(p_jF_j:j\ne i)$ first replace the $U_A^k F_j$ by their cooled approximations for inputs with $e_A\le B_0u$. Their boundaries are bounded by $C(B_0+1)u$ independently of $k$. The joint label after relative charts thus has $D$-boundary at most $C_1(B_0+1)u$. Cool jointly by $U_A^{-k}$, obtaining boundary at most $(C\lambda^k C_1(B_0+1)+C)u\le B_0u$. Total disagreement is $O_{B_0,k}(u)$, and no choice uses $F_i$. In particular constants for the chart step do not depend on $k$: one must not first charge the $O(ku)$ replacement errors to its input boundary.

For a good $A$ label $F_2$, take the other unused labels constant and $i=4$. Apply §5 to the good $D$ approximation of $p_4^{-1}p_2F_2$. Transport the bit and side by $p_4$; returning to the actual side costs $O(u)$ in prediction error. The result is a good $A$ bit $Q$ with $r(p_4Q\mid p_2F_2)$ bounded below uniformly. The two orders may use different charts. For the final finite lemma let $\mathcal K,\mathcal J$ denote the good families. Its $c$ denotes a fresh positive entropy lower bound, available since binary entropy dominates twice the prediction error.

## 7. A quantitative finite obstruction

Let $\mathcal K,\mathcal J$ be families of partitions of one finite probability space, both containing the constant partition. Identify partitions up to renaming, choosing names when comparing disagreement probabilities. For **each** ordering $(\mathcal A,\mathcal B)$ suppose there are four measure-preserving permutations $p_i$ with the following properties. They may differ between orderings. Write $pX=X\circ p^{-1}$ and use bits for entropy.

1. For each $i$ and $X_j\in\mathcal A$ for $j\ne i$, the pullback by $p_i$ of the tuple $(p_jX_j:j\ne i)$ differs from some $\mathcal B$ label on mass at most $\varepsilon$.
2. For each $X\in\mathcal A$ there is a binary $Q\in\mathcal A$ with $H(p_4Q\mid p_2X)\ge c$.

Then for $162\varepsilon\le 1/2$ necessarily

$$c\le h_2(162\varepsilon).$$

**Proof.** For partitions $A,D$ write $a,d$ for their atom masses at the sampled vertex. Put $U(A,D)=\mathbb E[d/(a+d)]$. If $D,D^*$ disagree on mass $\rho$, let $d_z,d_z^*$ denote the marginal masses of color $z$ (zero for a missing color). On agreement with that color the integrand changes by at most $|d_z-d_z^*|/\max(d_z,d_z^*)$, by subtracting fractions. The measure of this agreement set is at most the denominator. Summing gives at most $2\rho$, since each mismatched sample contributes at most two to the $\ell^1$ difference of color indicators. Off agreement pay $\rho$. This permits arbitrary tiny atoms and no positive lower bound on their masses.

Finite minimax for row payoff $U(K,J)$ gives one ordering with a law $\nu$ on $\mathcal A$ satisfying $\mathbb E_{X\sim\nu} U(X,D)\ge1/2$ for every $D\in\mathcal B$. Indeed, if the value is less than half, use an optimal column strategy and $U(J,K)=1-U(K,J)$. There are finitely many partitions regardless of the allowed alphabets.

Fix any deterministic $Q\in\mathcal A$. Take three independent draws $X_i\sim\nu$, set $A_i=p_iX_i$, $V=p_4Q$ and $D_i=(V,(A_j)_{j\ne i})$ for $1\le i\le3$. Condition on the other two draws. The label approximating $p_i^{-1}D_i$ can be chosen as a function of just these draws and $Q$, since property 1 does not involve $X_i$. The conditional law of $X_i$ is still $\nu$. By simultaneous transport invariance and stability,

$$\mathbb E U(A_i,D_i)\ge 1/2-3\varepsilon.$$

The payoff already integrates against the vertex law. The independent draws are of entire partitions, not of their colors at the vertex.

Here is an alternative to the factor 20 in the draft. Fix the draws and a vertex, put $f_i=d_i/(a_i+d_i)$ and $\Delta=3/2-\sum_i f_i$. For $i\ne j$,

$$L_{ij}=\frac{a_j}{a_i+a_j}-f_i\ge0,\qquad \sum_{i\ne j}L_{ij}=2\Delta.$$

These follow from refinement and pairing the two ordered fractions. If $l\le b\le M$ are the sorted $a_i$, the three fractions $f_i$ are bounded above in that order by $b/(l+b),l/(b+l),l/(M+l)$. Thus $\Delta\ge(M-l)/(2(M+l))$. If $M>2l$, then $1-d_i/a_j\le1<6\Delta$. Otherwise set $t=a_i/a_j\in[1/2,2]$ and $z=d_i/a_j\in[0,1]$. Then

$$L_{ij}=\frac{t(1-z)}{(1+t)(t+z)}\ge\frac29(1-z).$$

In either case $1-d_i/a_j\le9\Delta$ for **every ordered pair**. Since $\mathbb E\Delta\le9\varepsilon$, the mean of each ratio deficit is at most $81\varepsilon$.

Write $r(F\mid E)$ for optimal deterministic prediction error. When $D$ refines $E$, its conditional atom probabilities $(w_k)$ inside an $E$ cell satisfy $\max_k w_k\ge\sum_k w_k^2$; the right side is the conditional mean of $d/e$. Projection of a tuple cannot increase prediction error. Hence with $(i,j)=(3,1)$,

$$\forall Q\in\mathcal A:\quad \mathbb E_{X_1} r(p_4Q\mid p_1X_1)\le81\varepsilon.$$

With $(i,j)=(3,2)$ and constant $Q$ we get $\mathbb E_{X_1,X_2} r(p_1X_1\mid p_2X_2)\le81\varepsilon$. Fix a value $X_2^*$ for which the same bound holds averaged over $X_1$. Choose the probe for this fixed value by property 2. The first bound still applies because the probe is now deterministic and the law of $X_1$ is unchanged. Composition of predictors followed by averaging gives

$$r(p_4Q\mid p_2X_2^*)\le162\varepsilon.$$

The composed predictors need not coincide for different draws: optimal error for the fixed prediction problem is bounded by each of their errors. A binary variable is determined by the predictor and its error flag, so the conditional entropy is at most the binary entropy of its optimal error. This proves the obstruction. $\square$


The four charts in §6 give property 1 with $\varepsilon=O(u)$ in both orders and property 2 with a fixed positive $c$. For sufficiently small $u$ the finite obstruction is impossible. This concludes the proposed proof.
