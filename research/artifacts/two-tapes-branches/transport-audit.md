# Audit: two-sided conditioning and short readers in ordinary Brin $2V$

**Verdict: pass**, including the double-exponential statement of §§1–2 of `recursive-transport.md` (SHA-256 prefix `cbe8286fd3cc`, also checked §2 at `2986d26e9207`). I checked the earlier one-sided proof (`5407bc510d6e`) separately. The two-sided proof is both shorter and stronger. It does **not** rely on a uniform bound on areas of growing identities. Below I also give an independent polynomial-cost construction of the one-sided readers. Section 4 below gives a further result: every such model has a balanced cut of cost $O(u)$ for the **ambient** generating list. Neither this nor the earlier proofs gives nonsoficity.

## 1. Inputs

I use the notation of `recursive-transport.md`. The dependencies are `two-tapes-non-mf.md` §1, `positive-dimension.md` (`acc497a73275`) only through one-step smoothing, `sofic-junction.md` (`777928c422a3`) at fixed mesh and the verification in `junction-check.md` (`e0c984ca2f0d`). The stronger union-of-returns result is unnecessary.

* The baker calculation works with common second input depth and common first output depth. The refinements extend matching input-output prefixes on separate tapes. The strip baker stores the reversed address; the output rectangle identifies where to restore the address after the output prefix; the first-strip baker followed by the global inverse puts it in front. Thus $D^2=O(m^2)$ with $N=2^m$ commuting copies. Conjugation by $T$ implements the zero copy, disjoint from the mark for $m\ge2$. All prefix maps between proper nonempty clopens extend over nonempty complements by subdivision. These support statements are in the group, not the model.
* For vector-valued labels the pointwise Euclidean unit ball is crucial. In probability $L^2$, a word discrepancy on mass $r$ costs at most $2\sqrt r$ there, in **total** over colors. All fixed polynomial intertwining errors have this form after expansion. With $e=E(X)$, $y_i=d_iR_i X$, one has $\|y_i\|,\|d_iX\|=O_m(e)$ by literal internal words. In the comparison of $y_i$ with a copy translate, replace the translated input by $X$ only after applying $d_jR_j$, at cost $O_m(\epsilon_p e)$ independent of smoothing power except for $\epsilon_p\to0$. Other-copy near-invariance follows identically. Oddness under the own generator costs $O(\sqrt u)$ since $R_i$ averages translations. Pairing almost odd against almost fixed components and telescoping the diagonal with the paired copy last therefore gives, for $Y=\sum_i y_i$ and diagonal displacement tuple $Z$,

$$N\|y_0\|^2=\|Y\|^2+O_m(\epsilon_p e^2)+O_{m,p}(\sqrt u\,e),\qquad
\Re\langle Y,Z\rangle\ge\|Y\|^2-O_m(\epsilon_p e^2)-O_{m,p}(\sqrt u\,e).$$

Here the own term uses $R_i L_i\ge R_i^2 L_i$, and the displacement in each product term is $O_m(e)$. The bound $2\Re\langle Y,Z\rangle\le\|Y\|^2+D^2e^2$ permits choosing $m$, then $p$, then the small Young coefficient to reach $\kappa<1/32$ after transport. The movement bound follows from $(I-R_i)^2\le I-R_i^2\le (2p/(4|S|))L_i$. No relative spectral estimate is needed.

* The ramps preserve the subprobability simplex: only one coordinate can be strictly above half. Squaring the Lipschitz estimate costs at most $128\kappa^2 e^2+O(u)$. Old ambiguous sites contribute to at most one fractional count; a new ambiguous site or changed decoding at an old zero or basis vector costs at least $1/64$ squared displacement from bare transport. Thus $E^2+c_0 w$ contracts up to $O(u)$ and the sum of one-step decoding errors is $O(e(F)+nu)$. Distinct nonambiguous decodings cost at least one in squared distance, even with zeros sent to a default color. The initial energy squared is $2e(F)$.
* In the matrix version for fixed-mesh splitting, double substochasticity gives the contraction bound and injectivity of defined columns. The partial-map Hamming metric includes undefined; bare composition is isometric. At mass $\alpha$ bounded below, the overlap argument has delay $O(\log(1/u))$, observation errors $o(1)$ and domain error $O(\partial A)+o(1)$. For $q=10^{-3}\alpha^2$ the near return costs at most $2q$ either way when $\partial A$ is sufficiently small. Full/empty agreement tests give transitivity by $2q<\alpha-q$. After the first bit and then zeros, domain loss is at most $4q$; same-bit distinct classes have agreement at most $5q$. Opposite-bit collision implies $f_X=B f_Y$ except for $5q$ mass in the cell. Testing also at $hv$, missing $\partial A$ further mass, and using commutation off $O(u)$ yields $hBy=Bhy$ at defined $y=f_Y(v)$. Inversion and the cube relation force $Bhy=hy$ off $O(u)$, and the partial injection pulls the exceptional mass back without inflation. Hence $\alpha\le11q+\partial A+O(u)$, impossible. Finitely many observation classes suffice, one representative each; no induced branch action on classes is needed. Bounded-depth splitting at mesh $1/4$ costs total boundary $O(u)$.
* Completing a generator on cells changes exactly its crossing arrows, and costs the same for inverses. For local maximum errors the weighted sum is bounded by the sum over the fixed words, including the mark fixed fraction. Adding $u$ to local defects handles zero errors. A fixed small threshold discards mass $O(u+v)$; accumulating pieces to the quarter threshold gives binary entropy bounded below on retained cells. Reverting the $S$-words costs $O(v)$. Thus (2) holds for **fixed** $v$ below a fixed sufficiently small constant. It requires ambient boundary, not just $K$-boundary.

## 2. Dual cooling and rate bookkeeping

Complementing every first-tape bit conjugates each row to the row with both first prefixes complemented: the untouched tails cancel. The three rows for $t$ become exactly those for $t^{-1}$. This proves mirrored cooling without a lift of the complementing automorphism or a second freeness hypothesis. Use the literal inverse transporter.

The $s$-movement of $gX$ equals the $g^{-1}sg$-movement of $X$. The crucial side-label calculation tests $q_j^{-1}q_i S_J q_i^{-1}q_j$ on $X$, supported in $q_j^{-1}q_i L\subset R$. Also $q_i^{-1}R\subset R$ and $q_i L\subset L$. With $B$ fixed, the sibling contribution to the pulled side boundary is $O_B(u)$, independent of dual budget or delay. Cool the side first, then apply $q_i^{-1}$ and append the sibling. The delay drops out of $p_i^{-1}p_j$ by literal cancellation. This ordering gives $C_2\lambda^{n_*}B^\prime+C_3$ as joint coefficient, so the choices $B$, $B^\prime$, $n_*$ are noncircular. Increasing $B^\prime$ to include a prescribed fixed side budget is legitimate; constants can depend on that budget.

In the high-ambient-boundary case, splitting finitely many generating swaps into matched smaller swaps works even when charts are not measure preserving: subdivide each table row until both matched rectangles are small. A moving factor has movement bounded below by telescoping fixed words for the ambient generators. Fair independent colors retain half the disagreement in expectation. Transport into $R$ of both $R$ and the support is allowed since their union has nonempty complement. Dual cooling keeps the conjugated reader in $K$, the first-bit swap exchanges the groups, and ordinary cooling keeps the final reader in $J$. Times are fixed uniformly over the finite list. For the majority predictor $a(Z)$,

$$\Pr[X\ne wX]\le 2\Pr[X\ne a(Z)]+\Pr[Z\ne wZ]\le H(X\mid Z)+\Pr[Z\ne wZ].$$

The last inequality is the binary entropy chord bound. In the other case the dual approximation to $T^n Z$ is itself in the tested class, so the ambient bound applies **after** transport. Simultaneously transporting the split bit and this side label back incurs $O(v+nu)$, not $O(nv)$. Choose $v$ small after fixing budgets and then take $u$ small.

For coupled pairs let $D$ indicate disagreement. The decomposition

$$H(X\mid Z)=\sum_{i=0}^1\Pr(D=i) H(X\mid Z,D=i)+I(X;D\mid Z)$$

has correction in $[0,h_2(\Pr(D=1))]$. Agreement terms coincide; each disagreement term before weighting belongs to $[0,k]$. This proves the bound with one binary entropy and no side alphabet dependence. Conditioning on agreement alone without accounting for the mutual information would not justify it.

The quantifier in doubling is $\forall Z\,\exists X$, not a common $X$. Choose the first child before constructing the second side label. Transport both entries of each conditional pair; the chain rule then gives precisely the two required terms. For $\rho\le C u<1/2$, the two child errors and final parent error total at most $3h_2(Cu)+4Cuk$. Dividing by $2k$ and summing over $k=1,2,4,\ldots,2^{h-1}$ loses at most $3h_2(Cu)+2Cuh$. At $h=\lfloor c^\prime/u\rfloor$ the rate stays positive for small $c^\prime$; a slightly smaller exponent absorbs the floor and rate prefactor. Every label is a function of the uniform vertex, so $H(X\mid Z)\le\log_2 d$. This proves $\log_2 d\ge 2^{c/u}$. The prefix conversion uses identity, generators and inverses, and all prefixes of relators and mark; inversion and telescoping cost at most $2M_0/r$ for maximum length $M_0$, and separation adds $1/r$.

## 3. One-sided version and polynomial prefix compression

The older argument also passes. Maximizing $P$ over partitions, rather than names, is valid. The range of a transported pair contains at most $d$ values even when the declared alphabet is larger, giving the stated ceiling $1+Cu\log d$. Literal inverses cancel at every substituted reader letter; off-target preservation is a joint event on each sibling vector, not a sum over its bits. Comparing against $q_0P$ allows the same sibling argument, and conditioning on the previous bits then gives the chain-rule lower bound. The chosen $h$ makes $M^{h+1}u=O(\sqrt u)$ and $2^{-h}=O(u^a)$, with $a<1/2$. In recursive splitting the entropy loss per step is $O(h_2(Cnv)+nvN)=o(1)$ for the stated powers since $nvN=O(u^{a/4}\log(1/u))$. This uses the coupled conditional bound above; charging $\log d$ for the side label would not work.

Here is an independent sharpening of reader complexity. It is redundant for the double-exponential theorem but records what the group geometry alone gives. The issue is not just finding a short word: one needs short derivations comparing that word to literal nested conjugation in an approximate action.

### A change-of-buffer lemma

Use a finite list of at least six pairwise disjoint nonempty clopens inside $L$, each identified with $C^2$ by a prefix chart. Inside each such region $a$ regard first prefixes $1^j0$, $j\ge0$, as slots. Write $s_{ab}$ for a shift transferring the first slot of $a$ to the first slot of $b$, closing the gap in $a$ and pushing the old $b$ slots up one. This is a finite prefix table: strip a leading 1 on the remainder of $a$, attach a 1 on $b$, and use the charts to identify first slots. Fix literal inverse words $s_{ba}=s_{ab}^{-1}$ in $J$. For distinct $a,b,c$ put

$$D_n(a,b;c)=s_{cb}^n s_{ac}^n.$$

In the group this transfers the first $n$ slots **in order** from $a$ to $b$, fixing buffer $c$: two stack reversals cancel. This is not generally $s_{ab}^n$. In any model,

$$d_H(D_n(a,b;c),D_n(a,b;d))\le C n^2\log(2n) u\qquad(n\ge1).$$

Indeed bound the distance in units of $u$ by $E(n)$ uniformly over distinct regions. For $n=m+r$ split nearly equally, and take two further distinct spare regions $e,f$. Replace the inner $D_r$ in each expression by $D_r(a,b;e)$, at cost $2E(r)$. To compare the resulting words cancel common ends by bi-invariance: we need to compare

$$D_m(c,d;b) D_r(a,b;e)\quad\text{and}\quad D_r(a,b;e) D_m(c,d;a).$$

This follows by multiplying on the left by $s_{db}^{-m}$ and on the right by $s_{ac}^{-m}$. Replace the two $D_m$ by $D_m(c,d;f)$ at cost $2E(m)$. The middle words now commute letter by letter at cost $O(mr)$ by disjointness. Thus $E(n)\le 2E(r)+2E(m)+O(mr)$, $E(1)=O(1)$. The bound follows by the balanced recurrence (at each depth $j$ at most $4^j$ problems of size at most $\lceil n/2^j\rceil$). Single-step comparison via a third buffer instead gives an exponential recurrence.

### A variable embedding

Use as one of these regions $A=T^{-1}L$, proper in $L$, with the other regions in $L\setminus A$. The initial reader after a positive cooling time is supported in $A$, and $p_iL\subset A$ for $n_*\ge1$. Since $p_i(A)$ is a proper subset of $A$, there is a fixed $V_i$ supported in $A$ such that

$$U_i^a=V_i s_{aA}$$

agrees with $p_i$ on $A$, for every auxiliary region $a$. Indeed, on $A$ the shift inserts a 1, independent of $a$; extend the required map from this image over its complement in $A$. All these words can be lifted literally in fixed generators of $J$.

For a string $I$ of length $n$ let $U_I^a$ be its product in written order. For distinct $a,b,e$ outside $A$,

$$d_H((U_I^b)^{-1} U_I^a,D_n(a,b;e))=O((n+1)^3\log(2+n)u).$$

Induct by appending a letter $i$ on the right. Replace the old difference by $D_n(a,b;e)$, commute past $V_i$ at cost $O(nu)$, change buffer to $A$, and combine the outside shifts $s_{Ab}$ and $s_{aA}$ literally to obtain $D_{n+1}(a,b;A)$. Change buffer back to $e$. Each step adds $O((n+1)^2\log(2+n)u)$; the old error enters once. The empty product is exact.

For the fixed initial $J$-reader $w$ supported in $A$, write $W_I^a=U_I^a w (U_I^a)^{-1}$. Since $D_n(a,b;e)$ commutes with $w$ letter by letter, all choices of $a$ give readers agreeing to $O((n+1)^3\log(2+n)u)$. Next, $(U_i^a)^{-1}p_i$ fixes $A$ pointwise. Factor this fixed element in $G_{A^c}$ as a product of fixed elements each missing an entire auxiliary region. This follows by simplicity and finite generation in that chart: split generating swaps into matched subpairs refined by the partition into the auxiliary regions and the remainder, so each factor touches at most two such regions. For each factor choose a missed region $b$ and replace $W_I^a$ by $W_I^b$ for the commutation test. Every letter **block** $U_j^b$ and $w$ commutes with this factor in the group. Thus the cost of commuting with $W_I^b$ is $O((n+1)u)$, in addition to the two comparison costs. Summing over the fixed factorization gives

$$d_H(p_i W_I^a p_i^{-1},W_{iI}^a)=O((n+1)^3\log(2+n)u).$$

This resolves a difficulty with simply restricting a conjugator to a smaller support: agreement on $A$ does not imply agreement on the spare region used by the short word. The change of buffer is what makes the disagreement commute with a **word** of controlled cost.

### Consequence

The reader at depth $h$ now has $J$-length $O(h+1)$. The sibling and final side tests cost $O((h+1)u)$ per test by fixed substitutions, and the cumulative error of the target and off-target induction is $O((h+1)^4\log(2+h)u)$. The earlier ceiling therefore gives for every good $F$

$$e_G(F)\le C\left[2^{-h}(1+u\log d)+(h+1)^4\log(2+h)u\right].$$

In particular under any fixed polynomial upper bound on $\log d$, taking $h$ a sufficiently large multiple of $\log(1/u)$ yields $e_G(F)\lesssim u\log^4(1/u)\log\log(1/u)$. In the one-sided recursion this alone rules out $\log d\le u^{-2+\eta}$ for any fixed $0<\eta<1$: take $N=\lfloor u^{-1+\eta/2}\rfloor$ so $nvN=o(1)$ and $N\gg 1+u\log d$. The dual proof bypasses even this polynomial reader cost.

## 4. Further result: a balanced cut for the **ambient** generators

**Theorem (research proof).** Under the same hypotheses there are fixed $\alpha,C>0$ such that some vertex subset $E$ satisfies

$$\alpha\le \mu(E)\le1-\alpha,\qquad e_G(1_E)\le C u.$$

Thus the dual proof can be iterated indefinitely **unless there is an ambient sparse cut**. The extra tool is to track the set of vertices with large pointwise conditional information, and to take unions of its transports. Overlapping locations now help rather than hurt. This is not nonsoficity.

### Information tails and simultaneous transports

For finite labels let $I(X\mid Z)(x)=-\log_2\Pr[X=X(x)\mid Z=Z(x)]$. It is at most $\log_2 d$. There are three useful estimates independent of alphabet sizes.

1. Pointwise chain rule holds, so appending coordinates cannot decrease $I$ for fixed side. Removing side data $W$ costs at most $t$ in $I$ off mass $2^{-t}$: the expectation of $\Pr[X\mid Z]/\Pr[X\mid Z,W]$ evaluated at the sample is at most one, by summing over the support conditional on $(Z,W)$.
2. When both entries of a pair change on total mass $\rho$, the new $I$ is at least the old $I-2$ outside mass $O(\rho)$. Indeed on agreement compare the two joint masses and the two side masses at the common values. Relative to the original law, the event that the new joint mass exceeds twice the old costs at most $\rho$ by total variation; the event that the new side mass is below half the old costs at most $2\rho$. Also discard the actual disagreement. This also works in reverse.
3. If $X$ has a $k$-bit alphabet, $\Pr[I(X\mid Z)>k+s]\le2^{-s}$ by counting in each cell. In particular $H(X\mid Z)\le t+k\Pr[I(X\mid Z)\ge t]+1/\ln 2$ for $0\le t\le k$, by integration.

Fix a list $g_j$ generating $G$, including the identity, and a nonempty proper clopen $U\subset L$ with $g_j U\subset L$ for every $j$. To ensure a **common** $U$, take proper nonempty $U\subset L$ with $L\setminus U$ nonempty, and split the finitely many generating swaps into matched subpieces subordinate to $U,L\setminus U,R$. Swaps crossing from $U$ to $R$ can be factored through a disjoint copy of the swapped piece in $L\setminus U$: $(a\ c)=(a\ b)(b\ c)(a\ b)$ with matched charts. All the resulting factors carry $U$ into $L$. Take $qL=U$, $q_j=g_j q$ with literal product lifts.

Besides ordinary disjoint doubling, allow the following **union operation** for this fixed overlapping list. For $p_j=T^{-n_*}q_j$ and any $J$-good $Z$, there is a $J$-good $W$ approximating the whole tuple $(p_j^{-1}Z)_j$ up to $O(u)$ mass. For any good $X$ there is a good $Y$ approximating $(p_j X)_j$ to $O(u)$. Indeed cool $Z$ dually first, then take all $q_j^{-1}$ translates together; for $X$ take all $q_j$ translates together then cool. The same budget choice as in §2 works after increasing the constants for this fixed list and for the separate disjoint pair. There is no sibling term in this operation. Choose $B$, then $B^\prime$, then a common fixed delay. The union operation works with one common $X$, chosen **after** $W$.

If $E=\{I(X\mid W)\ge t\}$, then for $L_u=\lceil\log_2(1/u)\rceil+4$,

$$\mu\{I(Y\mid Z)\ge t-L_u\}\ \ge\ \mu\left(\bigcup_j p_j E\right)-C_0u.$$

Indeed undo the side approximation at cost 2 bits, discard the other side coordinates at cost $\lceil\log_2(1/u)\rceil$ bits and $u$ mass for each $j$, and transport by $p_j$. The information of the uncooled tuple dominates each coordinate pointwise. The final approximation costs 2 more bits. The exceptional masses add over a fixed list. No assertion of pointwise monotonicity under removal of conditioning was made.

### Growth and contradiction in the absence of a cut

Say $P(t,b)$ holds if **for every** $J$-good side there is a good label (alphabet unrestricted) with conditional information at least $t$ on mass at least $b$. By the positive rate at the end of the double-exponential proof and estimate 3, $P(t_0,\alpha)$ holds for some fixed $0<\alpha<1/10$ and $t_0\ge2^{c/u}$ after decreasing $c$: take half the final rate times the bit length as threshold, and a smaller fixed fraction of the rate as mass. Here all budgets are already fixed.

Suppose no set of mass in $[\alpha,9/10]$ has ambient boundary $\le C_*u$. For every such $E$ the union operation gives

$$\mu\left(\bigcup_j p_j E\right)-\mu(E)\ \ge\ (C_0+1)u$$

for $C_*$ sufficiently large. In fact after dropping the common $T^{-n_*}$, the union contains $qE$ and every $g_j(qE)$. If the gain were smaller, every $g_j$ would move $qE$ on mass at most $2(C_0+1)u$; writing each presentation generator as a fixed word in them gives $e_G(1_{qE})\le C_*u$, a contradiction. This tests the boundary of $qE$, not $E$. For larger $E$ the union has mass at least $9/10$. Consequently for $\alpha\le b\le4/5$,

$$P(t,b)\ \Longrightarrow\ P(t-L_u,\min\{4/5,b+u\})$$

for sufficiently small $u$. Iterating at most $M=\lceil1/u\rceil$ times raises the success mass to $4/5$, at threshold loss at most $ML_u$.

Now apply **disjoint** doubling to this large-mass statement exactly as in §2. The first child is chosen against the pulled side and the second against the pulled side with the first child appended. Correct each side approximation by estimate 2. The two transported successes intersect on mass at least $3/5-O(u)$, and there the pointwise chain rule adds their information. Correct the final tuple at cost 2 bits and $O(u)$ more mass. Thus

$$P(t,\alpha)\quad\Longrightarrow\quad P(2(t-ML_u)-6,\alpha).$$

For small enough $u$, $t_0>2ML_u+6$. With $u$ **fixed**, the thresholds then tend to infinity, impossible since each information is at most $\log_2 d$. This proves the ambient cut theorem. The proof does not require a spectral gap, uniformity of model components, or expansion below mass $\alpha$. In the statement one may decrease $\alpha$ to cover the complementary mass $1/10$.

### Consequences and remaining barrier

By completing ambient generators on the two cells and repeating, one obtains for each fixed mesh $a>0$ an **ambient** partition into cells of mass at most $a$ and total boundary $O_a(u)$. Indeed the required depth is bounded in terms of $a,\alpha$; for each parent of mass $>a$ the normalized local errors are $O_a(u)$ inductively by completion and the fixed-word bounds. Each new cut increases total boundary by at most a constant times the weighted local error. For arbitrary $D$ of fixed mass $\theta>0$, take $a=\theta/2$ and accumulate leaves until reaching $\theta/4$ inside $D$. This gives an induced balanced cut there of cost $O_\theta(u)$, ruling out even positive-density induced ambient expanders along a sequence with $u\to0$. This does not bound the sizes of the remaining components absolutely.

The pointwise approach avoids a failed Shannon-rate reset: random hashing cannot repair a common positive-mass set on which all conditional labels are constant. A maximal entropy partition also pays $O(u\log d)$ per approximation, possibly larger than the gain. Averaging transported weights alone would require a mixing estimate; keeping **all** transports together instead turns success into a union and tests a balanced cut directly. Multiple transports with distinct pulled sides would not work without the simultaneous side tuple. The argument still stalls if that union scarcely grows. Restricting to the bad set then changes the defect by the cost of completing crossing arrows, and normalizing in a mass $\theta$ cell can multiply it by $1/\theta$. There is no uniform bound through arbitrarily many levels of restriction. Thus this further iteration establishes an ambient obstruction, not a third exponential or a contradiction for all models.

**Explicit mesh dependence.** There is a fixed $p<\infty$ for which one may take total ambient boundary $O(u a^{-p})$ for every $1/d\le a\le1$. Let $m(A)$ be the sum of the masses of the original relator and fixed-mark failure sets intersected with $A$, plus $e_G(1_A)$. In the completed model on $A$, the sum of normalized local defects times $\mu(A)$ is at most $C m(A)$: for each word discard any initial vertex whose path first exits the cell, charging that outgoing arrow, pulled back by the preceding permutation prefix. If $Cm(A)/\mu(A)$ is below a fixed threshold, use the ambient theorem with that tolerance (add an arbitrarily small positive amount if zero). This gives an internal cut of cost $O(m(A))$ in ambient probability, because retained arrows agree with the original ones. If the ratio is larger, any near-bisection costs $O(\mu(A))=O(m(A))$. In either case, unless already a singleton, split in a fixed ratio. Original failure-set masses add on the two children and the sum of boundaries goes up by at most twice the internal cut cost. Thus the sum of $m$ over current leaves multiplies by at most a fixed $C_1$ per depth. Depth $O(1+\log(1/a))$ suffices, proving the bound. This also localizes an ambient vertex isoperimetric profile by averaging over leaves; the polynomial exponent here is not optimized.

## 5. Other checks and unsuccessful routes

* In the exact overlap lemma appended to `recursive-transport.md`, pairwise matching on two disjoint image charts is valid because a further gap remains; the residual homeomorphism fixes $U$ pointwise, including $D$. Exchanging the two charts makes the common Gram coefficient real. Squared norms of differences of two averages tend to zero even for overlapping subsequences, since the nonconstant diagonal contributes only $O(1/n+1/m)$. Shrinking to three limit points lets split transpositions of $G_{D^c}$ fix a subsequence tail. Pairing against the invariant ranges proves the stated projections agree. Without a gap the coset example indeed gives a vector fixed by both halves but not by $G$. This exact argument does not replace the finite growing-alphabet calculation.
* The compression argument initially suggests comparing two restricted conjugators by an additional smaller support. Iterating that comparison naively reintroduces growing word substitution; one cannot assume the disagreement commutes with all letters implementing the restriction. Likewise one ray shift to the $n$th power reverses slot order, so it cannot be used in place of the two-shift buffer transfer. The balanced recurrence and the spare regions in §3 avoid both issues, with no general filling-function assumption.
* Other rate-reset ideas included clipping conditional information at a threshold, choosing a child greedily on the low-information residue, and attempting to average a bad-set weight over a generating family of transports. The greedy argument loses its hypothesis once the residue is smaller than the required target mass. Averages need a uniform mixing estimate and choices adapted to different pulled sides cannot simply be averaged. A pointwise information deficit for a pair of labels need not itself be invariant under either half: each of the two entries has a different boundary budget. Neither a common maximizer over sides nor an ambient-invariant information-level function follows. The simultaneous tuple in §4 bypasses these issues only up to the balanced-cut alternative. No drift argument using a putative local capacity scale, nor a recursive application inside the resulting sparse sets, yielded a dimension-independent contradiction.
