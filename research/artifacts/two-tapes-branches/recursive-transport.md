# Recursive transport and an ambient entropy obstruction for ordinary Brin 2V

**Claim (research proof).** There are constants $c,u_0>0$ such that in a permutation model of degree $d$ of any fixed finite presentation of ordinary Brin $2V$, with maximum normalized Hamming relator error and fixed fraction of the internal three-cycle $b$ at most $u\in(0,u_0)$,

$$\log d\ge 2^{c/u}.$$

Thus a single fixed sofic test forces degree at least $\exp(\exp(c' r))$ at tolerance $1/r$ (use the prefix test of `density-audit.md`). This improves the exponential profile, **not** a proof of nonsoficity. No hypothesis on expansion, connectedness, or Property (T). The proof uses `sofic-junction.md` only at constant mesh.

The main idea is dual cooling: while copying a partition into disjoint locations, pull the side information back through the inverse transport and cool it using the opposite half group. Joint boundary and conditional entropy estimates are uniform in alphabet size.

## 1. Models and two inputs

Write $G=2V$, $R=[0]\times C$, $L=R^c$, $K=G_R$, $J=G_L$, where $G_D$ fixes the complement of the clopen $D$ pointwise. Use the internal involutions $S$, mark $b$, $T=t^m$ of `two-tapes-non-mf.md`, with fixed $m$ sufficiently large for smoothing below. In particular $T R\subset R$, so $T^{-1} L\subset L$. Use the same letters for fixed permutation lifts with inverses literal. All fixed identities cost $O(u)$ by normal closure. Entropies are in bits. A label $F$ on the vertices is a partition with named parts; $gF(x)=F(g^{-1}x)$. Write $d_H$ for disagreement probability, $e(F)=\sum_{s\in S}d_H(sF,F)$, and $e_G$ for the analogous sum over the original presentation generators. Call a label good when $e(F)\le B u$ for a large fixed $B$ chosen below. This is a joint budget for the entire arbitrary finite alphabet.

**Cooling.** For $n\ge1$ every label has a replacement $F'$ in the same alphabet satisfying

$$e(F')\le C\lambda^n e(F)+C u,\qquad d_H(F',T^{-n}F)\le C(e(F)+nu),\qquad 0<\lambda<1.\tag{1}$$

Constants are independent of the alphabet, $n,d,u$. Represent labels by vectors of indicator functions viewed as diagonal matrices. Use the copy-0 polynomial $R_0$ of `positive-dimension.md` and transport by $T^{-1}$ after smoothing, with no bit. For a vector field $X$ with pointwise Euclidean norm at most one let $E^2=\sum_s\|sX-X\|_2^2$ with probability normalization. The one-step estimates there give

$$E(T^{-1}R_0X)\le \kappa E(X)+C\sqrt u,\qquad \|R_0X-X\|_2^2\le C E(X)^2,$$

with $\kappa<1/32$. Indeed the Hilbert-space calculation applies on the orthogonal sum of diagonal spaces: replacement of a permutation word by an equal word in the group costs vector error at most $2\sqrt{O(u)}$ since the fields have norm at most one pointwise. This applies term by term to the fixed polynomial expansions; all other steps are Hilbert-space estimates (leading squared coefficient before absorption $(D^2+O_m(\epsilon_p))/2^m$ with $D=O(m)$). **Not** one additive error per color. Smoothing is convex averaging of permutations and keeps the pointwise nonnegative subprobability simplex.

Apply the two ramps of `sofic-junction.md` entrywise, choosing the one producing fewer fractional sites. At most one coordinate can exceed $1/2$. With $w$ the fraction neither zero nor a unit coordinate vector, the resulting $X'$ has

$$E(X')^2\le \tfrac12 E(X)^2+C u,\qquad w(X')\le \tfrac12 w(X)+C E(X)^2.$$

Indeed the two transition intervals $[1/2,5/8]$, $[3/4,7/8]$ are disjoint and the ramps are 8-Lipschitz. A new fractional outcome or a change of a transported zero or unit vector requires displacement at least $1/8$. Decode all zeros and fractional sites as one fixed default color. Decoded disagreement from the transported previous decoding is at most $w(X)+C E(X)^2$. Thus $E^2+c_0w$ contracts up to $O(u)$ for small fixed $c_0>0$; initially it is $2e(F)$. Decoded boundary is at most $E^2+2|S|w$ since distinct nonfractional decodings cost at least one in squared distance. Summing disagreement costs proves (1).

Take $B>2C$ for (1). For any fixed $A$, a label with $e\le Au$ cools to good in fixed time depending on $A$, with disagreement $O_A(u)$ from the transported label. For arbitrary labels a common $n=O(\log(1/u))$ suffices since $e\le |S|$.

**Local splitting.** If $Z$ is any label with $e_G(Z)\le v$ and $u+v=o(1)$, there is a binary label $Y$ with

$$H(Y\mid Z)\ge c_1>0,\qquad e(Y)\le C(u+v).\tag{2}$$

Complete each generator on each $Z$-cell to a permutation of that cell by retaining its internal arrows and matching the remaining holes. The total changes for each generator have mass at most $v$, with the same bound for inverses. Hence the cell-mass-weighted sum of local maximum relator errors plus fixed fractions of $b$ is $O(u+v)$, by telescoping fixed words and bounding a maximum by a sum. Inflate each local error by $u>0$. Cells exceeding a small fixed threshold have total mass $O(u+v)$; use a constant bit there. On every other cell the internal theorem of `sofic-junction.md` at mesh $1/4$ gives a cut of both masses at least $1/4$ in local probability and boundary $O(\text{local error})$ (accumulate whole pieces). Summing and reverting the fixed $S$ words gives (2). This step genuinely uses **ambient** cell boundary.

## 2. Double-exponential profile by two-sided conditioning

**Theorem.** In the setting above, for sufficiently small $u$,

$$\boxed{\log_2 d\ge 2^{c/u}}$$

for a fixed $c>0$. In fact for **any** partition of boundary $O(u)$ for the complementary half group $J$ (fixed implicit constant), there is a good $K$-partition carrying at least $2^{c/u}$ bits of entropy conditional on that partition. Thus even labels coding separate components of a disjoint union cannot account for this entropy. The proof never assumes ambient expansion.

### Dual cooling

Let $\iota$ be conjugation by complementing every bit on the first tape. This homeomorphism need not belong to $G$; it induces an automorphism, since it complements first-tape table prefixes and leaves the tail replacement rule unchanged. It exchanges the two halves and sends $t$ to $t^{-1}$: the rows $0,10,11\to00,01,1$ become $1,01,00\to11,10,0$. Thus with $S_J=\iota(S)$ the dual boundary $e_J$ has (1) with transport $T^{n}$ in place of $T^{-n}$. Use the exact inverse lift for the mirrored transporter. Every fixed identity after mirroring is again a fixed identity, so constants can be increased to cover both. No second mark is needed for cooling. Let $J$-good mean $e_J\le B' u$ with $B'$ large fixed as specified below. Unqualified good continues to mean $K$-good.

Fix $q_0,q_1$ mapping $L$ into disjoint subclopens of $L$. Such maps exist by equalizing the rectangle counts on source and target and on their nonempty complements. For $i\ne j$,

$$q_i^{-1}Kq_i\subset K,\qquad q_j^{-1}q_i J q_i^{-1}q_j\subset K,\qquad q_i J q_i^{-1}\subset J.$$

These follow respectively from $q_i^{-1}R\subset R$, $q_j^{-1}q_i L\subset R$, and $q_i L\subset L$. Thus for good $X$ and arbitrary $W$,

$$e(q_i X)\le C u,\quad e_J(q_i^{-1}q_j X)\le C u,\quad e_J(q_i^{-1}W)\le C(e_J(W)+u).$$

Each follows by replacing conjugates of generators by fixed subgroup words, with error $O(u)$ on *any* label. Put $p_i=T^{-n_*}q_i$ with $n_*$ fixed sufficiently large. We use the following rules:

* For good $X_0,X_1$, the pair $(p_0 X_0,p_1 X_1)$ is within $O(u)$ disagreement of a good pair in the same alphabet. Apply (1) to $(q_0X_0,q_1X_1)$.
* For $J$-good $Z$, the label $p_i^{-1}Z$ is within $O(u)$ of a $J$-good label. The same holds for the **pair** $(p_i^{-1} Z,p_i^{-1}p_j X)$ if $X$ is good and $j\ne i$. Indeed cool $Z$ dually for $n_*$ steps to get $W$ close to $T^{n_*}Z$, apply $q_i^{-1}$, and append $q_i^{-1}q_j X$ unchanged if desired. The resulting joint boundary is at most $(C_2\lambda^{n_*} B'+C_3)u$ with constants independent of $n_*,B'$. Here $p_i^{-1}p_j=q_i^{-1}q_j$ literally. Choose $B'>2C_3$ also larger than twice the additive constant in dual (1) and any requested side-information budget. Then take $n_*$ large enough for both rules. All disagreement constants may now depend on these fixed choices.

We repeatedly use: if pairs $(X,Z),(X',Z')$ agree off mass $\rho$, and the first labels use $k$ bits, their conditional entropies differ by at most $h_2(\rho)+\rho k$. Indeed condition on disagreement; on agreement the two laws coincide, and on disagreement the conditional entropies lie in $[0,k]$. Removing the conditioning changes either entropy by between zero and $h_2(\rho)$. There is no cost for the alphabet size of $Z$.

### One conditional bit, uniformly over side information

There is a fixed $b_0>0$ such that for every $J$-good $Z$ there exists a good binary label $X$ with $H(X\mid Z)\ge b_0$. We split into two cases, with small fixed $v>0$.

**Some $J$-good label $F$ has $e_G(F)>v$.** We first produce a $J$-good bit moved by a fixed element of $K$. Choose finitely many generators $g$ for $G$ each supported in a clopen $W_g$ missing some nonempty subclopen of $L$. Indeed start with finitely many conjugates of a rectangle transposition generating by simplicity and finite generation. Each swaps two clopens by prefix charts; split into matched subpairs of small product Bernoulli masses on both sides. The factors still generate. Some such $g$ moves $F$ on mass $\gtrsim v$ by fixed-word telescoping for small $u$. Color the values by independent fair bits and select a coloring retaining at least half this movement. Choose $q$ carrying $R\cup W_g$ into $R$. Transport this bit by $q$; it has $J$-boundary $O(u)$ since $q^{-1}Jq\subset J$, and is moved by $qgq^{-1}\in K$. Dual cooling for fixed time returns it to $J$-good while transporting this reader inside $K$ since $TR\subset R$.

Now exchange the two halves by the fixed first-bit swap, sending $J$ to $K$ and $K$ to $J$. The resulting bit has $K$-boundary $O(u)$ by fixed-word telescoping. Cool for fixed time to good, conjugating the reader into $J$ since $T^{-1}L\subset L$. The final bit $X$ is moved by some fixed $J$-word $w$ on mass $\gtrsim v$; all fixed conjugacy errors and cooling disagreements were $O(u)$. But $d_H(wZ,Z)=O(u)$ for every $J$-good $Z$. For binary labels,

$$H(X\mid Z)\ge d_H(wX,X)-d_H(wZ,Z):$$

binary entropy dominates twice the minority probability, and displacement without changing $Z$ requires a majority-prediction error at one of the two endpoints. This proves the first case.

**All $J$-good labels have $e_G\le v$.** For the given $Z$, take $n=O(\log(1/u))$ large enough to cool any label to good, or dually to $J$-good. Cool $Z$ dually to a $J$-good $W$ with $d_H(W,T^n Z)=O(nu)$. Apply (2) to $W$ to obtain a bit $Y$ with $H(Y\mid W)\ge c_1$ and $e(Y)\le C(v+u)$. Here (2) only needs $v+u$ below a fixed threshold, as its proof shows. Cool $Y$ for $n$ steps to good $X$ close to $T^{-n}Y$ within $C(v+nu)$. Thus $(X,Z)$ is close to $T^{-n}(Y,W)$ within $C(v+nu)$; conditional entropy is at least $c_1/2$ for $v$ sufficiently small then $u$ small. Crucially we split relative to the **pulled-back** side information, not the original $Z$; no $nv$ term occurs. The constants in this case do not depend on the chosen $v$.

### Doubling

Suppose that for every $J$-good $Z$ we can find a good $k$-bit label with conditional entropy at least $k b_k$. Choose $X_0$ this way relative to a $J$-good approximation of $p_0^{-1}Z$. Then choose $X_1$ relative to a $J$-good approximation of $(p_1^{-1}Z,p_1^{-1}p_0X_0)$. The two rules above apply. By simultaneous permutation invariance of conditional entropy and the continuity bound,

$$H(p_0X_0,p_1X_1\mid Z)\ge 2k b_k-2(h_2(Cu)+Cuk).$$

Replace the pair by its good approximation, losing at most $h_2(Cu)+2Cuk$ more. Thus we may take $b_1=b_0$ (the one-bit constant) and

$$b_{2k}=b_k-C' u-C'h_2(Cu)/k.$$

Over $h$ levels the total rate loss is $O(hu+h_2(Cu))$. For $h=\lfloor c'/u\rfloor$ with $c'$ small, the rate remains at least half the initial constant. Since conditional entropy is at most $\log_2 d$, this proves the theorem. All growing objects here are finite label alphabets or a sequence of fixed operations. No long-word relator bound is used. $\square$

## 3. Earlier weaker argument and barriers

The following independent one-sided version predates the dual pullback. It yields $\log d\gtrsim u^{-1-\epsilon}$ for some $\epsilon>0$, and a quantitative ambient boundary estimate useful as a diagnostic. It is included to document the route.

### Entropy ceiling

Let $P$ maximize $H(P)$ among good labels, possible by finiteness of the partition set. For every good $Q$ and any fixed permutations lifted from words $q_0,q_1$ such that $q_i L\subset L$,

$$H(q_1 Q\mid q_0 P)\le 1+C u\log d.\tag{3}$$

Indeed $q_i^{-1}Kq_i\subset K$, so the pair has boundary $O(u)$ by writing each $q_i^{-1}s q_i$ as a fixed $S$-word up to $O(u)$ error. Cool for fixed time to a good label $W$. The transported pair differs from $W$ on $O(u)$ mass. Given $W$, pay one bit to specify error and on error at most $\log d$ bits to specify the transported pair (at most $d$ values in its range). Thus $H(q_0P,q_1Q)\le H(W)+1+Cu\log d$, implying (3). We use this both with identity transports and with disjoint images.

### The ambient boundary estimate

There is a constant $a\in(0,1)$ such that for **every** good $F$,

$$e_G(F)\le C u^a(1+u\log d).\tag{4}$$

Any two nonempty clopens admit a prefix-table bijection by subdividing rectangles to equalize their numbers. This gives prescribed maps on disjoint clopens when both complements are nonempty. The group on any nonempty clopen is a copy of $G$ by such a chart. Fix generators of $J$. Choose a finite generating list $\mathcal D$ for $G$ such that every $g\in\mathcal D$ is supported on a clopen $W_g$ missing some nonempty subclopen of $R$. Indeed start with finitely many conjugates of a rectangle transposition generating by simplicity and finite generation. Each swaps two clopens by prefix charts. Split the swapped pair into finitely many matched subpairs so that each subpair misses some of $R$ (refine to small product Bernoulli masses on both sides). The resulting factors generate. Controlling movement by these fixed words controls the presentation generators up to $O(u)$.

For $g\in\mathcal D$ choose $q$ carrying $L\cup W_g$ inside $L$. Then $q^{-1}Kq\subset K$ and $qgq^{-1}\in J$. Set $\delta=d_H(gF,F)$. Color the values of $F$ by independent fair bits and select a coloring with disagreement at least $\delta/2$; this does not raise boundary. Transport the bit by $q$; its boundary is $O(u)$ as in (3). Cool it for fixed time to good. Conjugating the reader $g$ by the total transport $T^{-n}q$ gives a fixed $J$-word moving this new bit on at least $\delta/2-O(u)$ mass. All choices of $n$ can be fixed uniformly over the finite list.

Choose fixed $q_0,q_1$ carrying $L$ into disjoint subclopens of $L$. Given a good vector of $k$ bits $X$, form $(q_0 X,q_1 X)$ and cool for a fixed $n_*$ steps to good. This is possible since both transported boundaries are $O(u)$ independently of $k$. Put $p_i=T^{-n_*}q_i$. The output is within $C u$ joint disagreement of $(p_0X,p_1X)$. Moreover

$$p_i J p_i^{-1}\subset J,\qquad p_j^{-1}p_i J p_i^{-1}p_j\subset K\quad(i\ne j).\tag{5}$$

The second inclusion follows from disjointness of $p_i L,p_j L$. These are support assertions in the group, not assumptions about permutations of the model.

At each duplication replace each old reader word $w$ of length $l$ in $J$ by the word for $p_i w p_i^{-1}$ obtained by fixed substitutions of the generators of $J$. Its new length is at most $C l$ and its permutation differs from the literal conjugate by at most $C l u$. The other conjugation in (5) likewise yields an $S$-word of length at most $C l$ with error at most $C l u$: substitute letter by letter and cancel intervening inverses literally. Thus the new reader preserves the entire sibling vector up to $C l u$ disagreement since $X$ is good. On its own vector it inherits both the old target movement and the old off-target joint invariance up to $O((l+1)u)$ errors, including the joint cooling disagreement at both endpoints.

Consequently after $h$ levels there is a good $k=2^h$ bit vector $X$ and for each bit $i$ a $J$-word $w_i$ of length at most $M^{h+1}$ with

$$d_H(w_i X_i,X_i)\ge \delta/2-M^{h+1}u,\qquad d_H(w_i X_{-i},X_{-i})\le M^{h+1}u.$$

Here $M>2$ is fixed large by summing geometric errors. Now compare $q_1X$ against **$q_0P$**, not $P$. The literal reader $q_1w_i q_1^{-1}$ also preserves $q_0P$ up to $C M^{h+1}u$ disagreement by (5) for the $q$'s. No claim that $J$ fixes $P$ is needed.

For a binary label $D$, side information $Z$ and permutation $w$,

$$H(D\mid Z)\ge d_H(wD,D)-d_H(wZ,Z).$$

Indeed conditional binary entropy dominates twice the minority mass. Predict by the majority given $Z$; moving $D$ without changing $Z$ requires prediction error at one of the two endpoints. Apply this to each transported bit with $q_0P$ and previous transported bits as side information. The chain rule and (3) give

$$k(\delta/2-CM^{h+1}u)\le H(q_1X\mid q_0P)\le 1+C u\log d.$$

Take $h=\lfloor\log(1/u)/(2\log M)\rfloor$. This gives (4) with $a=\log 2/(2\log M)$ after summing the finite generator estimates. Note that all growing-word errors were paid for by fixed substitutions, not by assuming control of large diagrams.

### Recursive splitting over a fixed base

Suppose $\log d\le u^{-1-\epsilon}$, where $\epsilon=a/4$. Then every good label has ambient boundary at most $v=C u^{3a/4}$ by (4). We will construct good $j$-bit labels $Q_j$, starting with the constant empty vector, for $j\le N=\lfloor u^{-a/2}\rfloor$, with

$$H(Q_j\mid P)\ge c_1 j/2.$$

Given $Q_j$, apply (2) with $Z=(P,Q_j)$ of ambient boundary at most $2v$. Get a bit $Y$ and set $D=(Q_j,Y)$. Then $H(D\mid P)\ge H(Q_j\mid P)+c_1$ and $e(D)\le C v$. Cool **only $D$** for $n=O(\log(1/u))$ steps by (1) to a good $Q_{j+1}$. We have

$$d_H(Q_{j+1},T^{-n}D)\le C(v+nu),\qquad d_H(P,T^{-n}P)\le C n v,$$

since $T$ is a fixed word in the ambient generators. Hence the pairs $(Q_{j+1},P)$ and $T^{-n}(D,P)$ agree except on mass $\rho\le C n v$. Conditional entropy changes by at most

$$h_2(\rho)+\rho(j+1)=o(1)$$

uniformly in $j<N$. Indeed condition on disagreement; on agreement the two conditional laws coincide, and on disagreement each conditional entropy is between zero and $j+1$. Removing the conditioning adds between zero and $h_2(\rho)$ bits. **There is no $\rho\log d$ cost for the side information.** This proves the induction because simultaneous transport preserves entropy. Now (3) with identity transports bounds $H(Q_N\mid P)$ by $1+C u^{-a/4}$, a contradiction for small $u$. This proves the claim.

## 4. Commuting square, scope and failed improvements

**An exact overlap lemma.** In any unitary representation write $P_U$ for projection to vectors fixed by $G_{U^c}$, for clopen $U$ (including the empty set). If $U\cup W$ has a nonempty clopen gap, then

$$P_WP_U=P_{U\cap W}=P_UP_W.$$

Here is the argument. Nested cases are immediate. Put $D=U\cap W$ and take $f=P_U f$. Transport $U\setminus W$ by maps $g_i\in G_{W^c}$ onto pairwise disjoint nonempty clopens $V_i$ inside the gap, leaving a further gap. The vectors $g_i f$ have constant off-diagonal inner product: any ordered pair of charts onto distinct $V_i,V_j$ is carried to any other pair by matching their prescribed restrictions and completing on the complement inside $W^c$; the residual maps fix $U$ pointwise. This constant is real. Thus averages converge in norm, to a common limit $f_*$ for all infinite subsequences (square the difference of two averages). Choose the $V_i$ in subsequences accumulating separately at at least three distinct points of the gap, by subdividing small clopens. A generator of $G_{D^c}$ supported away from at least one of those points fixes a tail of the corresponding subsequence of vectors, hence fixes $f_*$. Such generators suffice: inside the clopen chart for $D^c$, use split conjugate transpositions as above, with both matched pieces small enough that each contains at most one of the three points. Thus $f_*$ lies in the range of $P_D$. Pairing against that range gives $f_*=P_D f$ since all $g_i$ fix $D$ pointwise. Pairing instead against the range of $P_W$ shows $P_W f=f_*$, proving the lemma.

For probability actions this yields conditional independence over the global invariant algebra for disjoint locations with a gap. Without a gap the lemma need not hold: in the coset permutation representation for $G/(K\times J)$ the base vector is fixed by both halves but not globally. Even with a gap weak independence for fixed tests does not control conditional entropy against a growing partition: e.g. equality of two large random labels may go undetected by a restricted list of coarse tests. The finite transport argument instead keeps the whole side-information partition as a single object. It needs inverse cooling and disjoint charts, not a claim that an ambient transporter normalizes the internal subgroup.

**What seems essential.** The ascending HNN fragment $\langle K,T\rangle$ alone supplies the forward compression, not the mirrored smoothing or disjoint ambient transports used here. An extra normalizer acting trivially on the invariant algebra would not give a split inside each cell without a way to repair *all* model generators there. An alternate ambient group supporting this proof would need two finitely generated rigid subgroups, both cooling estimates in opposite directions for the same word, the disjoint chart containments in section 2, the ability to localize an ambient displacement into the opposite half by finitely many conjugations, and the internal constant-mesh splitting test. The subgroup relation $TKT^{-1}\subset K$ alone does not imply any dual contraction. In ordinary $2V$ the first-tape complement automorphism verifies exactly the needed inverse identity; merely swapping the first bit verifies exchange of halves but not this transport identity.

**Why the argument stops.** After $h$ levels, fresh conditional entropy per bit has paid $O(hu)$, not $O(u)$ uniformly. The $\rho k$ term in continuity is real even for highly uniform bits: with probability $\rho$ erase an independent uniform $k$-bit label, retaining the erasure flag in the conditioning variable. The loss is $\rho k$. This is a counterexample to the estimated-information shortcut, not a construction of group models. Random hashing after each doubling could reduce the alphabet but does not by itself repair synchronized bad sets: both children could be constant on a common small region visible in the conditioning partition. Conditional Shannon entropy on the entire space does not guarantee entropy on that region. To force concentration by splitting again there would require hypotheses stable on still smaller sets; restricting a sofic test to a mass $\theta$ can cost $O(u/\theta)$ even for unions of actual components. A recursive uniform-error extractor or a way to charge all such losses just once is missing. Similarly, treating the entropy-maximizing partition as an exact factor loses $O(u\log d)$, which can dominate any fixed gain. No conclusion of nonsoficity, hyperfiniteness or spectral expansion of the ambient graph follows here.
