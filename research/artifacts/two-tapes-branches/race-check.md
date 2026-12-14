# Audit of the atom comparison argument for ordinary Brin $2V$

**Verdict.** I found no gap in the implication in `smooth-tree.md` (SHA-256 prefix `df994748a16f`). In particular the quantifiers of minimax and freshness are compatible, and the two sibling budgets can be equal. I checked the use of `recursive-transport.md` (`2986d26e9207`) §§1–2. Its entropy doubling construction is unnecessary. This is a mathematical audit, not formal verification.

## 1. A quantitative finite obstruction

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

## 2. Checking the order of choices

Let $R=[0]\times C$, $L=R^c$, with $K,J$ supported on $R,L$ respectively. The boundaries $e_K,e_J$ sum generator disagreement probabilities; the generating lists are $S$ and its image under first-tape bit complementation. Let $T=t^{m_0}$ be the fixed ambient transporter, $TR\subset R$. Use fixed word lifts with literal inverses. An identity between fixed words costs $O(u)$ Hamming error by bi-invariance and a finite expression in conjugates of relators. Replacing a permutation by one this close costs at most that disagreement on any label.

Take common constants $C\ge1$, $0<\lambda<1$ in cooling (1) for both halves. Complementation conjugates the three rows of $t$ to the rows of its inverse and takes prefix maps to prefix maps. This mirrors the fixed identities for cooling; it requires neither implementing complementation in the model nor a second free mark. Choose $B>2C$ and the two families by $e_K,e_J\le Bu$, respectively.

### Siblings

For order $K,J$, take $q_i$ carrying $L$ to disjoint proper nonempty clopens. A prefix map extends over the complement by subdividing to equalize rectangle counts. For $g=q_i^{-1}q_j$, $i\ne j$, the support to check is

$$g^{-1}L=q_j^{-1}q_i L\subset R.$$

Thus $g^{-1}S_Jg$ consists of fixed $K$ words, giving $e_J(gF)\le M(e_K(F)+u)$ for common $M$. The same estimate holds with halves exchanged using a second chart list and increasing $M$. This is a statement about supports **in the group**, not in the approximate permutations.

Put $p_i=q_iT^{-n}$. First cool each $X_j$ for $n$ steps; the replacements have $K$-boundary at most $C(B+1)u$ and differ from $T^{-n}X_j$ by at most $C(B+n)u$. After the chart changes, the tuple of three replacements has $J$-boundary at most $Au$, where $A=3M(C(B+1)+1)$ is independent of $n$. Dual cooling of this tuple gives boundary at most $(C\lambda^n A+C)u$. Choose $n$ so this is at most $Bu$. The disagreement from the required tuple is at most

$$\varepsilon=[3C(B+n)+C(A+n)]u,$$

since $p_i^{-1}p_j=T^nq_i^{-1}q_jT^{-n}$ literally. Exchange halves and invert $T$ for the reverse order. No error involving the length of a conjugating word enters $A$. In particular the initial disagreement is not added to the boundary before the second cooling. Padding by constant labels and projecting proves the one-sibling version.

### Bits

The one-bit lemma for a $K$ bit against a $J$ side needs only the common budget $B$, not the larger side budget of the doubling proof. Even a side with $e_J\le Du$ for arbitrary fixed $D$ reduces to this case: dual cool it for fixed $k$ to budget $B$, find the bit there, and cool the bit back for the **same** $k$, chosen also so $C\lambda^k B+C\le B$. Joint disagreement after aligning both variables is $O_{D,k}(u)$. For two coupled pairs differing on mass $\rho$ with binary first entries, the conditional entropies differ by at most $h_2(\rho)+\rho$: condition on the error flag, whose conditional mutual information with either bit is between zero and $h_2(\rho)$. No side-alphabet penalty is present.

For the reverse bit let $s$ exchange halves. The $J$-boundary of $sX$ for a $K$-good bit is at most $D_0u$ for fixed $D_0$ independent of any delay. Choose $m$ with $C\lambda^mD_0+C\le B$. For a $K$ side $Z$ of budget $B$, the $J$-boundary of $s^{-1}T^{-m}Z$ is at most $D_m u$ since $T^m sJs^{-1}T^{-m}\subset K$. Use the enlarged-side argument with $D=D_m$, then apply $s$ to the bit and dual cool for $m$ steps. The side comes back exactly under $T^m s$; the bit incurs $O_m(u)$ disagreement. The possibly large $D_m$ affects how small $u$ must be, not the choice of $m$. Finally apply the bit lemma to the opposite-family approximation of $p_4^{-1}p_2X$ and use binary continuity once more. Taking a smaller common positive entropy constant gives property 2 in both orders.

### Where the one-bit constant comes from

The small-$v$ case uses a **fixed** sufficiently small $v$, whereas displayed local statement (2) is phrased asymptotically. The proof gives the needed uniform threshold: repair each presentation generator inside the side cells by completing its internal arrows. Its changed mass is at most $v$, also for the inverse. Summing over the fixed relators and mark shows that the cell-mass-weighted mean local defect (maximum relator error plus fixed fraction plus $u$) is $O(u+v)$. Discarding cells above the fixed-mesh threshold loses $O(u+v)$ mass. On the rest the mesh-$1/4$ partition of `sofic-junction.md` gives a cut of mass in $[1/4,1/2]$ by accumulation. Summation and reverting the fixed words gives $e_K(Y)=O(u+v)$ and conditional entropy at least $h_2(1/4)/2$ for all sufficiently small $u+v$.

If all $J$-good labels have ambient boundary at most $v$, first dual cool the side for $k=O(\log(1/u))$ chosen to cool **arbitrary** labels in either direction. The preceding local argument applies to that cooled side, not necessarily to the bare transport. Cool the split bit back for $k$ steps. The total aligned error is $O(v+ku)$, not $O(kv)$, by (1). Choose $v$ small before taking $u$ small. No fixed-word estimate is applied to a word growing with $k$.

Otherwise a $J$-good label has ambient boundary $>v$. A fixed finite generating list of swaps with supports missing some clopen of $L$ is obtained by subdividing matched prefix pairs of generating conjugates of a transposition. Both sides of each matched pair can be made small by refining the common tails. Some swap $g$ moves the label by $\gtrsim v$ by telescoping. A binary coloring retains at least half that movement. A chart $q$ taking $R\cup\operatorname{supp}(g)$ into $R$ has $q^{-1}Jq\subset J$ and $qgq^{-1}\in K$. After applying $q$ and then $s$, the bit has $K$-boundary $O_B(u)$ and the moving word lies in $J$. One fixed $K$ cooling suffices since $T^{-1}L\subset L$; the intermediate dual cooling in the source is harmless but unnecessary. All choices are from a finite list. A $J$-good side is moved only $O(u)$ by the resulting reader. A majority predictor fails at one endpoint whenever the bit changes without a side change; binary entropy dominates twice the minority probability. This gives the uniform positive lower bound in this case too.

## 3. Upstream checks and failed objections

* In (1), a vector of indicators has pointwise Euclidean norm one. A word discrepancy on mass $r$ costs at most $2\sqrt r$ in total probability $L^2$, not once per color. In the one-step smoothing estimate of `positive-dimension.md`, the diagonal words have squared lengths summing to $O(m_0^2)$ against $2^{m_0}$ copies by the strip baker identity of `two-tapes-non-mf.md` §1. The reversal of the stored address is undone by the inverse baker. Fix $m_0$ first, then the polynomial power, then absorb the mixed $O(\sqrt u\,E)$ term. The coefficient of $E^2$ from replacing translated inputs is small because the replacement is **after** applying $d_iR_i$, whose operator norm tends to zero; the copy-word lengths are fixed before the power is chosen. The odd/even pairings only use fixed identities on bounded inputs or convex averages. The two ramps preserve the subprobability simplex, and the energy multiplier after squaring is at most $128\kappa^2<1/2$. The fractional-site recurrence counts an old fractional site for at most one ramp; changing a zero or unit decoding costs at least $1/64$ squared displacement. Summing the geometric potential bound gives (1) with additive $O(nu)$ only in disagreement.
* For the fixed mesh in `sofic-junction.md`, the cells to split have $\alpha\ge1/4$ and bounded depth, hence boundary $O(u)$. With $q=10^{-3}\alpha^2$, cooling the diagonal indicator at a return of overlap $\ge\alpha^2/2$ incurs $o(1)$ disagreement. The full/empty dichotomy then gives a near return with one-sided loss $\le2q$. On the finite set of full-domain observation classes, applying either initial bit and the remaining zeros to one representative per class preserves distinctness within that bit (agreement at most $5q$ for distinct inputs). An opposite-bit collision yields $f_X=B f_Y$ except on $5q$ mass in the cell, where here $B$ denotes the lifted mark. Testing also at $hv$ and using approximate commutation gives $hBy=Bhy$ at defined $y=f_Y(v)$ outside another $5q+O(u)$ mass. Inversion and the cube identity force $hy$ fixed by $B$ off $O(u)$; partial injectivity prevents amplification of that exceptional mass. Including the missing domain gives $\alpha\le11q+O(u)$, impossible. No branch needs to descend to a well-defined map on equivalence classes.
* Two competitors alone do not give the ratio bound: take one partition constant and the other discrete, with constant probe. Their scores sum to one exactly, while predicting the discrete partition from the constant one can have error approaching one. A hard comparison of atom sizes also fails stability: on two equal cells shift one vertex across the boundary in just one of two identical partitions. Almost all ties disappear despite vanishing disagreement. For a half-credit tie rule, instead use one cell of mass $2/3$ and one of mass $1/3$, so the two changes do not cancel in expectation.
* Choosing the probe as a function of a live draw would invalidate the minimax lower bound for that competitor. Nor does a separate bit against each fixed side imply one bit against a random side. The fixed reference and transfer of prediction errors in §1 avoid both exchanges of quantifiers. The phase construction in `smooth-tree.md` concerns one ordering only; it cannot satisfy the two-order hypotheses above with vanishing error and fixed freshness.
* Left placement $T^{-n}q_i$ in the doubling argument cancels the delay from sibling comparisons. It does not by itself justify a common budget. Right placement here gives a new cooling step on the other side and needs no forward closure. A second possible mistake would be using the common-budget lemma on $s^{-1}T^{-m}Z$ without paying for its larger boundary; the fixed-delay reduction above explains why this is repairable without a second mark.

Thus, with the indicated inputs, $\varepsilon=O(u)$ and $c$ bounded below contradict the finite obstruction. A sofic approximation would make both the finitely many relator defects and the fixed fraction of the nonidentity three-cycle tend to zero (include inverses and word prefixes in the finite tests). This is exactly the sequence excluded here. The obstruction concerns permutation models; it does not give the analogous conclusion for unitary models.
