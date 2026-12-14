# Audit of the fresh bit: a missing permutation forces a half cut

**Verdict.** No gap found in the constant-mesh split or its use for the binary probe in `smooth-tree.md` §1. There is a shortcut: a single packing argument gives an internal cut of mass $1/2+O(u)$ and boundary $O(u)$, without a partition tree, returns, a second smoothing branch, or any propagation of large domains. I give the proof, check the inputs and both orientations of the probe, and record the attacks on the original proof. This is an audit of the inputs, not an independent assessment of the subsequent game.

Versions checked (SHA-256 prefixes): `smooth-tree.md` `df994748a16f`, `recursive-transport.md` `2986d26e9207`, `sofic-junction.md` `777928c422a3`, `positive-dimension.md` `acc497a73275`, `two-tapes-non-mf.md` `86feac96d0f0`. Related checks are in `junction-check.md` and `transport-audit.md`.

## 1. A one-step packing argument

Use a fixed finite presentation of ordinary $G=2V$, a permutation tuple on a finite set of uniform measure $\mu$, maximum normalized Hamming relator error at most $u>0$, and $\mu(\mathrm{Fix}(B))\le u$. Here $B$ lifts the three-cycle on internal first-tape prefixes $01,10,11$ in $R=[0]\times C$, $C=\{0,1\}^{\mathbb N}$. Write $L=R^c$, $K=G_R$, $J=G_L$ for the two support groups, $S$ for the fixed involutive generators of $K$ including the transposition $h$ inverting $b$, and $T=t^m$ for the fixed ambient transport in the cited notes. Inverses are literal; $h$ in the model need not be an involution. Fixed identities cost $O(u)$ by normal closure and bi-invariance. Put $\partial A=\sum_{s\in S}\mu(sA\triangle A)$.

Consider all nonnegative doubly substochastic matrices $X$ with

$$P(X)=E(X)^2+c w(X)\le M u,\qquad E(X)^2=\sum_{s\in S}\|sXs^{-1}-X\|_2^2,$$

using normalized Hilbert–Schmidt norm. Here $w$ counts the fraction of columns neither zero nor a basis vector, and $c,M$ are fixed below. Observe a basis column as its row index, every other column as $\bot$. Write $f_X$ for this map. Distances $d$ are Hamming on the **entire** vertex set, with every permutation fixing $\bot$. The following three properties suffice:

1. $d(f_Xs,sf_X)=O(u)$ for $s\in S$; thus every disagreement set $\{f_X\ne f_Y\}$ has $\partial=O(u)$.
2. For each $X$ there is another admissible $F(X)$ with $d(f_{F(X)},T^{-1}f_XT)\le C_1 u$.
3. The permutation matrix $P_*=T^{-1}BT$ is admissible.

Property 1 follows by excluding fractional columns at both endpoints and charging every remaining mismatch at least one unit of squared column displacement. Property 3 holds for large fixed $M$: $B$ commutes up to $O(u)$ Hamming error with each $TsT^{-1}$ by disjoint support, and squared normalized Hilbert–Schmidt distance between permutations equals twice Hamming distance. Property 2 is checked in §2. Constants are uniform on the family once $M$ is fixed.

The missing permutation is far from **every** bare image:

$$d(T^{-1}BT,T^{-1}f_XT)=d(B,f_X)\ge \tfrac12-O(u).$$

Indeed $hB$ and $Bh$ disagree on $1-O(u)$ mass by $hB=B^{-1}h$, $B^3=1$ up to $O(u)$ and near-freeness of $B$. Explicitly $B^2y=y$ implies $By=y$ whenever $B^3y=y$. Now $d(hB,Bh)\le 2d(B,f_X)+d(hf_X,f_Xh)$. No exceptional set is pulled back through a partial map.

Take a largest collection of admissible matrices whose observations have mutual distance at least $1/2$. This exists because the observation alphabet and vertex set are finite. Apply $F$ once to each and adjoin $P_*$. All resulting pairwise distances are at least $1/2-C_2u$ for fixed $C_2$, by the preceding bound and the isometry of bare transport. For small $u$ these observations are distinct. By maximal cardinality at least one distance is **less** than $1/2$. Its disagreement set $A$ satisfies

$$\boxed{\quad 1/2-C_2u\le\mu(A)<1/2,\qquad \partial A\le C_3u.\quad}$$

The same argument with packing threshold $a\in(0,1/2]$ gives mass in $[a-C_2u,a)$ for $a>C_2u$. It does not assert joint compatibility of these cuts.

## 2. Uniformity of the one-step operation

Put $l=|S|$. Write $a_i$ for the $N=2^m$ internal copies, $A_{is}$ for conjugation by a literal $S$-word lifting $a_i(s)$, $d_i=(A_{is}-I)_s$, $L_i=d_i^*d_i$, $R_i=(I-L_i/(4l))^p$. The base of this power is half identity plus the sum of the conjugations and their inverses divided by $4l$. It is positive on Hilbert space and a convex average. Smoothing preserves double substochasticity and operator-norm contractions. The former imply the latter by the row and column sum bounds. Spectral calculus gives

$$\|d_i R_i\|\le\epsilon_p\to0,\qquad \|(I-R_i)X\|_2^2\le (2p/(4l))\|d_iX\|^2\le C_{m,p}E(X)^2.$$

The last inequality uses literal internal words; no presentation error occurs there.

The simultaneous diagonal $\prod_i a_i(s)$ has a word of length $O_s(m)$: refine the table of $s$ to common second input depth and common first output depth, extending corresponding input and output prefixes together on each tape. The second-strip baker stores the reversed $m$-bit first address behind the second input prefix. Apply $s$; its output row identifies the rectangle in which inverse baker steps restore that address behind the first output prefix. The first-strip baker then stores it in front of the second tape and the global inverse restores it in front of the first. These are powers of fixed elements. Thus the sum $D^2$ of squared diagonal word lengths is $O(m^2)$, even though single-copy words may be very expensive.

Set $e=E(X)$, $y_i=d_iR_i X$. Their norms and those of $d_iX$ are $O_m(e)$ independently of $p$, by spectral calculus and internal words. An internal word $W$ implementing copy exchange intertwines $d_iR_i$ and $d_jR_j$ on $X$ up to $O_{m,p}(\sqrt u)$ by fixed polynomial expansion: equal group words act on operator-norm contractions to this accuracy by the ideal inequality. **After** intertwining, replacing $WX$ by $X$ under $d_jR_j$ costs $O_m(\epsilon_p e)$, where $W$ denotes conjugation here. Likewise generators of other copies almost fix $y_i$ by commutation. Own components of $y_i$ and $d_iX$ are odd under $A_{is}$ up to $O_m(\sqrt u)$ by involutivity on contractions. For unitary $A$, twice the absolute pairing of $z,w$ is bounded by $\|(A+I)z\|\|w\|+\|z\|\|(A-I)w\|$.

Consequently, for $Y=\sum_i y_i$ and the displacement tuple $Z$ of the cheap diagonal words, with $r=C_m\epsilon_p e^2+C_{m,p}\sqrt u\,e$,

$$\|Y\|^2=N\|y_0\|^2+O(r),\qquad \Re\langle Y,Z\rangle\ge\|Y\|^2-O(r).$$

For the second inequality, in the pairing with $y_i$ replace each diagonal by the copy product with $i$ last. Telescope the product and move preceding factors onto $y_i$; they all belong to other copies and their errors multiply displacements of norm $O_m(e)$. Other-copy displacements pair by the parity bound. The own term is at least $\|y_i\|^2$ by $L_iR_i\ge L_iR_i^2$. No $p$-dependent constant multiplies $\epsilon_p$ in the leading term. Apply $2\Re\langle Y,Z\rangle\le\|Y\|^2+D^2e^2$; choose $m$, then $p$, then absorb the mixed term. Copy zero is implemented by $T$ to fixed-word accuracy. We obtain

$$E(T^{-1}(R_0 X)T)\le \kappa e+C\sqrt u,\qquad \kappa<1/32.$$

On this last matrix apply one of the two entrywise ramps with linear transition intervals $[1/2,5/8]$, $[3/4,7/8]$, choosing the smaller fractional count. Only entries strictly above half can survive, so no two positive outputs share a row or column. Equivariance and the Lipschitz constant 8 give $E(F(X))^2\le128\kappa^2e^2+O(u)$. Each old fractional column can contribute to at most one ramp count; for any old zero or basis column, change of observation or creation of a fractional column requires at least $1/8$ Euclidean displacement from bare transport. Thus

$$w(F(X))\le w(X)/2+C e^2,\qquad d(f_{F(X)},T^{-1}f_X T)\le w(X)+C e^2.$$

This includes entries exactly on a ramp endpoint. Take $c>0$ small to get $P(F(X))\le(3/4)P(X)+C_4u$, then $M\ge4C_4$ large enough also for property 3. There is no bound needed on the number of zero columns.

The same estimates apply to fields of nonnegative subprobability vectors, replacing conjugation by permutation of sites. Indeed the word-error bound on these fields uses their pointwise Euclidean norm at most one and is $2\sqrt{O(u)}$ **in total**, not per coordinate. Start with basis-vector labels; decode zero or fractional vectors by one default color. With $e_K(H)=\sum_{s\in S}d(sH,H)$ for labels acted on by precomposition with inverses, initial $P=2e_K(H)$ and decoded boundary is at most $E^2+2l w$. Summing one-step disagreement by the geometric series proves, uniformly in alphabet and $n$,

$$e_K(H^{\prime})\le C\lambda^n e_K(H)+Cu,\qquad d(H^{\prime},T^{-n}H)\le C(e_K(H)+nu),\quad \lambda<1.$$

Complementing the entire first tape conjugates prefix tables to prefix tables, takes $t$ to $t^{-1}$, and exchanges the halves. Thus $J$ has the same estimate with $T^n$ and mirrored generators. It is not necessary that the complementing homeomorphism itself be in the group.

## 3. Freshness against an arbitrary side partition

Write $r(X\mid Z)=\min_f d(X,f(Z))$. A change on mass $\rho$ in the pair changes $r$ by at most $\rho$, by evaluating each predictor under both laws (extend to unused names). Binary entropy in bits dominates twice $r$ by concavity. I check the stronger direct prediction formulation; no continuity estimate involving the side alphabet is needed.

**Local repair.** Write $e_G$ for the sum of label disagreements over the ambient presentation generators. Given a partition $W$, let $v=e_G(W)$. Retain every generator arrow internal to a cell and complete the remaining arrows by bijections of the holes within each cell. This changes precisely the crossing arrows and has the same cost for inverses. In each cell $D$ use its own uniform measure; set $u_D$ equal to $u$ plus maximum repaired relator error plus repaired fixed fraction of $B$. Then

$$\sum_D\mu(D)u_D\le C(u+v).$$

Indeed telescope each fixed word globally and bound the maximum by the sum over finitely many relators. Use §1 on every cell below its fixed tolerance threshold, and a constant bit elsewhere. The discarded mass is $O(u+v)$. On each retained cell the minority mass is at least $1/2-Cu_D$. Summing, then reverting the fixed internal generator words at cost $O(v)$, yields a bit $Y$ with

$$r(Y\mid W)\ge 1/2-C(u+v),\qquad e_K(Y)\le C(u+v).$$

The mark may have very nonuniform fixed mass across cells; only a weighted average was used. The mirrored statement for $J$ needs no extra hypothesis: on this particular three-cycle the infinite complementing automorphism has exactly the same effect as conjugating by the finite prefix permutation complementing the first three first-tape bits. Thus the mirrored mark has fixed fraction $O(u)$, also after local repair in weighted average.

**Side pullback.** Fix a budget $H$ greater than twice the additive constants of both cooling estimates. Take arbitrary $Z$ with $e_J(Z)\le A u$ for fixed $A$. Choose $n=O(\log(1/u))$ large enough to cool any partition to budget $Hu$ in either orientation. Dual cooling gives $e_J(W)\le H u$ and $d(W,T^n Z)=O_A(nu)$. Only this one $W$ need be considered.

If $e_G(W)\le v_0$ for a small fixed constant, apply local repair to $W$ and cool $Y$ in the $K$ direction for $n$ steps. The output $X$ has $e_K(X)\le Hu$, and the pair $(X,Z)$ differs from $T^{-n}(Y,W)$ on $O_A(v_0+nu)$ mass. Hence $r(X\mid Z)\ge1/4$ by choosing $v_0$ small then $u$ small. No growing-word identity is used: the powers of $T$ cancel literally, and the cost of cooling is geometric in the initial boundary, not $nv_0$.

If $e_G(W)>v_0$, take a fixed finite generating list of elements $g$ supported on clopens $U_g$ each missing some nonempty subclopen of $L$. To see existence, simplicity and finite generation give a finite generating list of conjugates of a rectangle swap. Split each swapped pair into matched smaller clopens by refining its prefix table until both pieces of every subpair have product Bernoulli measure less than $1/4$. Their swaps generate the original ones and each support misses part of $L$. By fixed-word telescoping, some $g$ moves $W$ on mass $\gtrsim v_0$. Coloring its values by independent fair bits gives a choice of bit $Y$ moved on at least half this mass and with $e_J(Y)\le Hu$.

Choose a fixed chart $q$ carrying $R\cup U_g$ into $L$, possible by subdivision of nonempty clopens and their nonempty complements. Now $q^{-1}Kq\subset J$ and $qgq^{-1}\in J$. Thus $qY$ has $K$ boundary $O_H(u)$; cool it for a **fixed** number $k$ of steps to budget $Hu$. The resulting $X$ is within $O_H(u)$ of $T^{-k}qY$. The corresponding reader $w=T^{-k}qgq^{-1}T^k$ belongs to $J$ since $T^{-1}L\subset L$. Its word is fixed independently of the earlier $n$, so $d(wZ,Z)=O_A(u)$ while $d(wX,X)\gtrsim v_0$. The triangle inequality through any predictor yields

$$2r(X\mid Z)\ge d(wX,X)-d(wZ,Z).$$

This proves a uniform positive lower bound in both cases. The direct chart into $L$ combines the chart and swap of the original argument. Interchange halves and invert the transporter for the reverse statement, using the mirrored mark above. Alternatively the reverse bit in `smooth-tree.md` works as written: for fixed $k$, $s^{-1}T^{-k}Z$ has $J$ boundary $O_k(u)$ for a $K$ side and half-swap $s$; the output $K$ budget is independent of $k$, so the swapped bit can be cooled for $k$ steps once $k$ is chosen sufficiently large. This order prevents circular budget choices.

For the probe, sibling closure gives a side approximating $p_4^{-1}p_2X_2$ in disagreement $O(u)$, taking unused sibling labels constant. Apply the preceding result to this side, transfer prediction error back and permute both labels by $p_4$. The bound is uniform over fixed choices of $X_2$, not a claim about a single bit working simultaneously for all sides.

## 4. Attacks on the original proof and failed simplifications

* **Undefined agreement and shrinking domains.** In `sofic-junction.md` a zero column can stay undefined forever. Treating undefined as a symbol makes bare transport exactly isometric, but agreement could be entirely vacuous on a small domain. The original proof restricts to domains full on the cell and includes domain tests. At fixed mesh let $\alpha$ be the cell mass and $q=10^{-3}\alpha^2$. With depth bounded independently of $u$, $\partial A=O(u)$. The diagonal indicator has initial $P=\partial A$. At a delay $k=O(\log(1/u))$ the state is admissible; among $J_0+1$ translates spaced by $k$, $J_0=\lceil4/\alpha\rceil$, averaging off-diagonal intersections gives at least $((J_0+1)\alpha^2-\alpha)/J_0\ge3\alpha^2/4$. For the resulting lag $n$ the warmed domain differs from $T^{-n}A$ by $O(\partial A+nu)<q$. Hence under the no-split dichotomy it is full. Both return losses are at most $2q$ by measure preservation. Overlap alone would not suffice.
* **Ambiguous classes and collision errors.** Two full agreements imply a third by $2q<\alpha-q$ and dichotomy. Only one representative per class is needed; no induced action on classes is assumed. The left multiplier $B^j$ in the first step preserves the estimates by disjointness from copy zero, and bare transport thereafter is isometric. Final errors are $O(nu)<q$. Domain loss is at most $4q$; same-bit distinct inputs have agreement at most $5q$. Opposite-bit collision implies $f_X=B f_Y$ up to $5q$ on $A$ and at $hv$ up to $5q+\partial A$. Exclude undefined $f_Y$ at cost $q$ and the two commutation errors. Where defined, $f_Y$ is injective since no two basis columns can share a row. Thus the $O(u)$ exceptional set for $hB=Bh$ pulls back at cost $O(u)$, forcing $\alpha\le11q+\partial A+O(u)$, impossible. Without row control mere column stochasticity would not justify this step.
* **Induction on cells.** For fixed mesh $a$, reciprocal mass grows by at least $10^{-3}$ at each split; internal depth is bounded by $1/(10^{-3}a)$. Intersecting with a test adds at most its boundary. Each nonroot leaf has mass at least $10^{-3}a^2$, so summing the $O(u)$ costs is valid for fixed $a$. Local repair needs ambient boundary, not merely internal boundary. Reapplying this repair directly inside arbitrary internal cells would be unjustified.
* **Removing rounding.** Raw contractions can vary continuously through scalar multiples of the identity, with zero energy, so a medium Hilbert distance need not produce any nonconstant cut. Nor does small Hilbert movement by itself control exact equality of columns. Direct discontinuous rounding has no Lipschitz estimate; ignoring the old fractional count allows an uncontrolled error at ties. I kept both ramps. Trying to count only total permutations would require an unproved domain-preserving completion with contracted energy.
* **From classes to packing.** Restricting the original dichotomy to the entire vertex set already removes the return step. Comparing only with the one-branch image of the identity avoids a pullback through partial injections. A full/empty equivalence relation still needs a gap for transitivity, typically tolerance below $1/3$. Replacing classes by a maximum separated family avoids transitivity and allows threshold $1/2$. The argument pays no union bound over this potentially enormous family: each pair has a deterministic distance estimate and only one final pair is used.

None of these checks needs a tree of growing alphabets, a limit of approximate components, or a uniform bound on presentation areas of growing words.
