# Audit: from prefix tables to uniform contraction of partitions

**Finding.** I found no counterexample or gap in the diagonal words, polynomial smoothing, uniform label estimate (1), or their use in the two orientations of the sibling and probe rules. Here is a rederivation. For the probe I give a short route through a single cut on the whole model: no return lemma, small-mesh profile or entropy iteration is needed. This is a check of the inputs to the atom game, not a formal verification of the full nonsoficity claim.

Versions checked (SHA-256 prefixes): `two-tapes-non-mf.md` 86feac96d0f0, `positive-dimension.md` acc497a73275, `sofic-junction.md` 777928c422a3, `recursive-transport.md` 2986d26e9207, `smooth-tree.md` df994748a16f. Only the geometric and one-step estimates of the first two are used, not the MF compression or the entropy argument for low rank.

## 1. Is the diagonal cheap in ordinary $2V$?

Use left actions and composition right to left. Write $C$ for binary Cantor space, $R=[0]\times C$, $L=[1]\times C$, $K=G_R$, $J=G_L$ for $G=2V$; the subscript means pointwise stabilizer of the complement. We use the standard simplicity and finite generation of ordinary $2V$ as in `two-tapes-non-mf.md`. The rigid groups are isomorphic to $G$ by prefix charts. One may restrict a prefix table to any clopen by finite refinement. In two dimensions even the requirement of recursive subdivisions presents no difficulty: unless there is just one leaf, either no leaf spans the first axis or no leaf spans the second, since two such spanning leaves would intersect. Bisect on an available axis and repeat in each child. Nonempty clopens can be matched by prefix tables by subdividing to equal rectangle counts, and likewise on nonempty complements. None of these charts is required to preserve product measure.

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

## 4. A short route to the one-bit input

Assume also that the fixed fraction of $B$ is at most $u$. Only the following weak consequence of `sofic-junction.md` is needed: there exists an internal binary cut with both masses at least $\eta=1/20$ and boundary $O(u)$ for all sufficiently small $u$. Here is a direct proof.

Use matrices in §3 with $P\le Mu$, now taking $M$ large enough for both ramped branches to preserve the bound. This class contains the identity. Read each unit column as a defined image of its index and every other column as undefined. The resulting $f$ is a partial injection by the row bound. Count undefined as a single extra symbol fixed by permutations. Every $f$ satisfies $d_H(fs,sf)=O(u)$ for $s\in S$, by ignoring fractional columns at either endpoint and using squared distance at least one for distinct nonfractional columns. The output after branch $j$ differs on $O(u)$ mass from $T^{-1}B^j f T$. Thus domains and pairwise agreement sets have boundary $O(u)$, by equivariance off the exceptional sets.

If none of these tests gives a cut, every test has mass below $\eta$ or above $1-\eta$. Among maps with domain above $1-\eta$, agreement above $1-\eta$ is an equivalence relation by the triangle inequality and this dichotomy. There are finitely many classes, at least one. Choose a witness matrix for one representative of each. Both branches produce maps still in the large-domain collection: domain mass is at least $1-\eta-O(u)>\eta$ before using dichotomy. For a fixed branch distinct representatives remain distinct by the same isometry and $O(u)$ comparison. A collision across branches would give $f=B g$ except on mass at most $\eta+O(u)$ after undoing the common transport. Applying this also at $hv$ and using both approximate commutations with $h$ gives $hB y=B h y$ for $y=g(v)$ on at least $1-3\eta-O(u)$ mass of defined inputs. Yet $hB=B^{-1}h$ and $B^3=1$ off $O(u)$ imply $B h y=h y$ there apart from $O(u)$ exceptions in $y$. Near-freeness and injectivity bound this input mass by $O(u)$, impossible. We would have twice as many distinct classes as available. This proves the cut claim; no return of a proper subset is needed.

For either half $A$ this gives a binary cut of $A$-boundary $O(u)$ and both masses at least $\eta$: for $J$ transport the cut by the initial-bit swap, writing conjugated generators as fixed $S$-words. Thus no mirrored mark is needed. If a label $W$ has ambient generator boundary $v$, complete each ambient generator inside each cell of $W$, retaining internal arrows and matching holes. The change per generator and its inverse is at most $v$. The cell-mass-weighted mean of local maximum relator error plus local fixed fraction of $B$, inflated by $u>0$, is $O(u+v)$ by the fixed lengths and maximum bounded by sum. Use the cut on cells below the fixed small-error threshold and a constant elsewhere, reverting the half-generator words at total cost $O(v)$. For $u+v$ sufficiently small this gives a bit $Y$ with

$$e_A(Y)\le C(u+v),\qquad H(Y\mid W)\ge h_2(\eta)/2.$$

This argument needs small **ambient** boundary, not just the boundary for a half.

Here is a symmetric proof of the probe lemma. Let $A$ be either half group, $D$ the other, $U_A=T^{-1}$ for $K$ and $T$ for $J$, so $U_A$ sends the carrier of $D$ into itself. Take a fixed budget $B_0>2C$ for (B) in both directions. Given $Z$ with $e_D(Z)\le B_0u$, cool it in direction $D$ for $n=O(\log(1/u))$ steps to $W$ within $O(nu)$ of $U_A^{-n}Z$, with $e_D(W)\le B_0u$. Choose $n$ large enough also to cool any label in direction $A$ to budget $B_0u$.

* If ambient boundary of $W$ is at most a small fixed $v$, use the preceding cell cut and cool $Y$ in direction $A$ for $n$ steps. The resulting bit and $Z$ agree as a pair with $U_A^n(Y,W)$ except on $O(v+nu)$ mass. Binary conditional entropy changes by at most $h_2(\rho)+\rho$ at pair disagreement $\rho$, by conditioning on disagreement. Choose $v$ small, then $u$ small. The entropy remains bounded below.
* Otherwise choose from a fixed generating list a $g$ moving $W$ on mass $\gtrsim v$, with support in a clopen $P_g$ missing part of the carrier of $D$. Such a list exists: split finitely many generating conjugate transpositions into matched rectangle pairs by common tail refinements, making the sum of the two rectangle masses below $1/2$ per pair. The products recover the generators; fixed-word telescoping gives the asserted movement. Random fair coloring of values yields a bit retaining at least half of it and no greater $D$-boundary. Choose a fixed chart $q$ sending the union of $P_g$ and the carrier of $A$ inside the carrier of $D$. The preimage of the carrier of $A$ is therefore contained in the carrier of $D$, so $q^{-1}Aq\subset D$ and $qgq^{-1}\in D$. Mapping just the carrier of $D$ into itself instead would give $q^{-1}Aq\subset A$, the wrong control for this direct one-chart argument. Hence with the stated choice the transported bit has $A$-boundary $O(u)$ while a fixed $D$-word moves it on mass $\gtrsim v$. Cool it in direction $A$ for a **fixed** number of steps to meet budget $B_0u$; the reader stays in $D$ and movement loses only $O(u)$. The reader moves $Z$ on $O(u)$ mass. For a bit $X$ and reader $w$, $H(X\mid Z)\ge d_H(wX,X)-d_H(wZ,Z)$ by majority prediction at both endpoints and $h_2(t)\ge2\min(t,1-t)$. This proves the desired lower bound also in this case.

## 5. Alignment of the sibling condition

For each orientation choose four charts $q_i$ sending the carrier of $D$ to pairwise disjoint clopens. Then $q_j^{-1}q_i D q_i^{-1}q_j\subset A$ for $j\ne i$, so $e_D(q_i^{-1}q_j F)\le C(e_A(F)+u)$. Put $p_i=q_i U_A^k$ with $k$ fixed large. In $p_i^{-1}(p_jF_j:j\ne i)$ first replace the $U_A^k F_j$ by their cooled approximations for inputs with $e_A\le B_0u$. Their boundaries are bounded by $C(B_0+1)u$ independently of $k$. The joint label after relative charts thus has $D$-boundary at most $C_1(B_0+1)u$. Cool jointly by $U_A^{-k}$, obtaining boundary at most $(C\lambda^k C_1(B_0+1)+C)u\le B_0u$. Total disagreement is $O_{B_0,k}(u)$, and no choice uses $F_i$. In particular constants for the chart step do not depend on $k$: one must not first charge the $O(ku)$ replacement errors to its input boundary. The probe lemma against the resulting approximation for $p_4^{-1}p_2F_2$ transfers back by binary continuity. This verifies the geometric inputs used by `smooth-tree.md` with a common budget and the original mark alone.
