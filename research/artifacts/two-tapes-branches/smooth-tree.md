# Atom races instead of an entropy tree

**Research proof for audit.** Assuming (1), its dual and the one-bit lemma of `recursive-transport.md` §§1–2, the fixed permutation test there has an absolute positive error floor. In particular those inputs imply nonsoficity of ordinary Brin $2V$. No infinite concatenation: finite minimax selects an orientation, and three independent labels and a fourth probe suffice. Compare *atom masses on the same vertex*, with the conditioning partition chosen separately for each competitor. No entropy estimate on a growing alphabet is used.

Suppose along a sequence of models $u\to0$. All $O(u)$ constants below are fixed independently of degree. Write $K,J,T,e_K,e_J$ as there; $K$-cooling transports by $T^{-n}$ and $J$-cooling by $T^n$. For a common fixed $B$ sufficiently large (in particular greater than twice both additive constants in (1)), write $\mathcal K,\mathcal J$ for **all** partitions of respective boundaries $\le Bu$. Renaming colors never matters.

## 1. Sibling closure in both directions, with identical budgets

Use the following property for either ordering $(\mathcal A,\mathcal B)$ of $(\mathcal K,\mathcal J)$. There are four fixed permutations (lifts of fixed words) $p_i$ such that, for $X_j\in\mathcal A$ and each $i$, the joint label

$$p_i^{-1}(p_j X_j:j\ne i)$$

is within $O(u)$ disagreement of a member of $\mathcal B$. The choice of approximation does not involve $X_i$.

For the order $\mathcal K,\mathcal J$ take four charts $q_i$ sending $L$ to pairwise disjoint clopens. Then $e_J(q_i^{-1}q_j F)\le C(e_K(F)+u)$ for $j\ne i$ by the support containment and fixed-word argument of §2. **Put the cooling factor on the right**, $p_i=q_iT^{-n}$, so that

$$p_i^{-1}p_j=T^n q_i^{-1}q_j T^{-n}$$

literally. The joint label $(q_i^{-1}q_j T^{-n} X_j:j\ne i)$ has $J$-boundary $O_B(u)$ with constant independent of $n$ *after* replacing each $T^{-n}X_j$ by its $K$-cooled approximation from (1). The total replacement disagreement is $O_{B,n}(u)$. Cool the joint label dually for $n$ steps. Its boundary is now at most $(C_B\lambda^n+C)u$ with $C$ the additive constant in (1); take $n$ fixed large enough. This proves the property. Reverse halves and invert $T$ for the other order. In particular there is no circular requirement $B_J\gg B_K\gg B_J$. Only sibling closure, not forward closure, is needed.

We also use **a fresh probe**: for any $X_2\in\mathcal A$ there is a binary $Q\in\mathcal A$ with

$$H(p_4Q\mid p_2X_2)\ge c>0.$$

Indeed $p_4^{-1}p_2 X_2$ is $O(u)$-close to a $\mathcal B$ partition by sibling closure. Apply the one-bit lemma and binary continuity. The reverse-order one-bit lemma requires no new mark. The original one-bit lemma supplies a $K$ bit of boundary $\le Bu$ against any side of $J$-boundary $O(u)$ with arbitrary fixed constant (enlarge only its side budget in §2). To obtain a $J$ bit against a $K$ side $Z$, let $s$ be a fixed swap of the halves. Apply that lemma against $s^{-1}T^{-m}Z$, of $J$-boundary $O_m(u)$ since $T^m K T^{-m}\subset K$. Transport the resulting bit by $s$, giving $J$-boundary $O_B(u)$ independently of $m$, and cool dually for fixed sufficiently large $m$ to budget $B$. The bit is $O_m(u)$-close to the one simultaneously transported with its side by $T^m s$. This proves the assertion. Alternatively, for the original one-bit lemma an enlarged $J$ side budget can first be reduced by dual cooling and the output bit cooled back in the opposite direction.

## 2. A bounded, stable zero-sum game

For a partition $A$, let $a(x)=\mu(A^{-1}(A(x)))$ denote the mass of the atom containing $x$. Use the payoff

$$U(A,D)=\mathbb E_x\frac{d(x)}{a(x)+d(x)},$$

where $d(x)$ is the analogous atom mass for $D$. This favors the finer partition. It is invariant under simultaneous permutation, and $U(A,D)+U(D,A)=1$. If $D,D^*$ disagree on mass $\rho$, then

$$|U(A,D)-U(A,D^*)|\le 3\rho.$$

Indeed pay $\rho$ on disagreement. For each common color of respective masses $d,d^*$ on its agreement set, the pointwise difference is at most $|d-d^*|/\max(d,d^*)$; that set has mass at most $\min(d,d^*)$. Sum and use total variation. Thus tiny atoms carry no additional penalty.

Play the finite zero-sum game with rows $\mathcal K$, columns $\mathcal J$, row payoff $U$ and column payoff $1-U$. By minimax one of the two orderings $(\mathcal A,\mathcal B)$ admits a distribution $\nu$ on $\mathcal A$ with

$$\mathbb E_{X\sim\nu}U(X,D)\ge 1/2\qquad(D\in\mathcal B).$$

Pass to a subsequence with constant ordering. Draw $X_1,X_2,X_3$ independently from $\nu$. Fix *any* deterministic $Q\in\mathcal A$. Set $A_j=p_jX_j$ for $1\le j\le3$, $V=p_4Q$, and $D_i$ the joint partition of both rivals $(A_j:j\ne i,1\le j\le3)$ and the probe $V$. Conditional on the rivals, $p_i^{-1}D_i$ has an approximation in $\mathcal B$ independent of $X_i$. By stability and minimax,

$$\mathbb E U(A_i,D_i)\ge 1/2-O(u),\qquad i=1,2,3.\tag{*}$$

No minimax strategy against a correlated copy of itself has been assumed.

## 3. Three-way rigidity

At each vertex, relabel temporarily so $a_1\le a_2\le a_3$. The masses $d_i$ satisfy $d_i\le m_i=\min_{j\ne i}a_j$. Therefore

$$\sum_{i=1}^3\frac{d_i}{a_i+d_i}\le\frac{a_2}{a_1+a_2}+\frac{a_1}{a_2+a_1}+\frac{a_1}{a_3+a_1}\le\tfrac32.$$

The deficit $\Delta$ has expectation $O(u)$ by (*). In fact for **every** original pair $i\ne j$,

$$1-d_i/a_j\le 20\Delta.$$

Indeed $1-\min a/\max a\le4\Delta$. If $\min a/\max a<1/2$ this already suffices. Otherwise each summand loses $a_i(m_i-d_i)/((a_i+m_i)(a_i+d_i))\ge (m_i-d_i)/(8\max a)$ on replacing $m_i$ by $d_i$; combine with $1-m_i/a_j\le4\Delta$. This is why two rivals alone would not do.

Write $r(F\mid E)=\min_f\mu\{F\ne f(E)\}$ for prediction error. For a refinement $D$ of $E$, $r(D\mid E)\le1-\mathbb E_x[d(x)/e(x)]$, since the largest conditional atom probability dominates the sum of squares. Taking $i=3,j=1$ gives, uniformly over deterministic $Q$,

$$\mathbb E r(V\mid A_1)=O(u).$$

Taking $i=3,j=2$ and a constant probe gives $\mathbb E r(A_1\mid A_2)=O(u)$. Fix one draw $X_2^*$ for which $\mathbb E_{X_1}r(A_1\mid p_2X_2^*)=O(u)$. Now **after fixing it**, choose the fresh binary probe $Q$ of §1 against this draw. By composition of predictors and averaging over $X_1$,

$$r(p_4Q\mid p_2X_2^*)\le\mathbb E_{X_1}[r(V\mid A_1)+r(A_1\mid p_2X_2^*)]=O(u).$$

Binary entropy conditional on $p_2X_2^*$ is then at most $h_2(O(u))=o(1)$, contradicting the probe. This proves the claimed implication. $\square$

## 4. Why one-direction quantiles alone fail

For comparison, the *one-order* pair-copy and inverse-side rules and a perfect fresh bit do admit synchronized errors. On a uniform phase $t\in\{0,\ldots,N-1\}$ and $D=2^{N-1}$ independent bits, let the first family see the phase and the first $2^t$ bits, and the second see the phase and the remaining bits; allow arbitrary functions of the respective observations. Let $p_i$, $i=0,1$, advance phase cyclically and, except at wrap, send the first block to half $i$ of the new first block, filling the other half and new remainder bijectively from the old remainder. At wrap use any coordinate permutation. The forward pair is first-family measurable off one phase, and the inverse image of a second-family side together with the sibling is second-family measurable off one phase. Fill the exceptional phase by constants. All errors are $1/N$; the first bit is perfectly fair even given all second-family information. Yet conditioned on the full second observation, each first-family label has support size at most $2^{2^t}$ on phase $t$, attained with equality and uniformity by the full first observation. Thus at depth $h\le N$ at most $(N-h)/N$ of the space can have a full $2^h$ bits of conditional surprise for this full observation; any label on lower phases is covered by shorter lists. This is an abstract counterexample only, not a group model. Trying to make it symmetric fails: both directions would have to pack all siblings into the opposite family. Comparing the two local capacities led to the bounded race above; optimizing a single global entropy or counting support alone misses the rigidity of three simultaneous races.

### Additional failed routes and motivation

* In trying to symmetrize the phase model I allowed separate private coordinate counts $a_t,b_t$, shared coordinates and unused coordinates. At a common output phase, the private coordinates transported from first-family inputs must avoid the output second-family coordinates; each must also avoid all sibling first-family coordinates, including shared ones. Thus first-private blocks pack disjointly in the output first-private block, and at each input the other siblings private blocks plus the output second-private block must fit into its second-private block. Shared or unused bits do not remove the latter constraint. For example, $a_t=2^t,b_t=2^{N-1-t}$ with both siblings advancing from phase $t$ fails $b_t\ge b_{t+1}+a_t$ for high $t$. Permuting phases separately to send large first-private blocks against large second-private blocks still leaves at most one sibling with strictly more first-private than second-private bits, suggesting a sign comparison. This coordinate heuristic is not the proof.
* For general labels the difference of pointwise conditional surprises $I(A\mid D)-I(D\mid A)$ is exactly $\log(d/a)$, since the common joint atom cancels. A hard sign comparison fails at ties (and is discontinuous under tiny perturbations of nearly equal atom sizes). The logistic transform used above is stable and has strict rigidity at three competitors. Two competitors alone can saturate the pointwise bound with very unequal sizes, leaving no useful quantitative prediction control.
* A single maximal factor for each family would make the coordinate intuition easier, but there is no reason for the union of an arbitrary number of good partitions to remain good. Even replacing a mixed strategy by a bounded sample join changes the spatial alignment when cooled. Minimax is therefore used with independent samples, not a joint factor. A fresh bit against each fixed side need not a priori work against a mixed distribution of sides: fixing the reference draw before choosing the probe and transferring predictors is essential.
