# Two tapes force sparse partitions on the vertex graph

**Necessary condition, not nonsoficity.** In an accurate permutation model of ordinary Brin $2V$, the graph of the **internal** half-rectangle copy $K$ must break up after few edge deletions. This concerns the original vertices, not the conjugation graph on pairs. It rules out even a positive-density induced expander for $K$. It does not improve the exponential lower bound on degree.

Use the presentation and fixed word lifts of `two-tapes-non-mf.md`. Suppose the maximum normalized Hamming relator error and the fraction fixed by the internal three-cycle $b$ are both at most $u>0$. Write $\mu$ for uniform measure on the $d$ vertices, and $S$ for the internal generating list. Define

$$\partial A=\sum_{s\in S}\mu(sA\triangle A).$$

**Theorem.** There are constants $C,C_0,u_0>0$ such that whenever $0<u<u_0$ and

$$ C_0(u\log(1/u))^{1/3}\le a\le 1,$$

there is a partition into pieces of mass at most $a$ with sum of boundaries at most $Cu/a^2$. For fixed mesh $a$ this costs $O_a(u)$. This applies to one fixed sofic test at tolerance $1/r$ with $u=O(1/r)$ by the prefix tests of `density-audit.md`. Near-freeness of $b$, stronger than fixed positive separation, is used.

Any subset $D$ of mass $\theta\ge 2a$ admits a cut separating at least $\theta/4$ on each side inside $D$, of ambient boundary at most $Cu/a^2$: accumulate whole pieces until first reaching $\theta/4$ inside $D$. Thus induced expansion on $D$ at fixed positive density is $O_\theta(u)$. In the ultralimit the algebra of asymptotically $K$-invariant sets is nonatomic by the partitions at each fixed mesh. Neither statement is for the full ambient generating list.

## 1. A branching machine with discrete observations

Use normalized Hilbert–Schmidt norm, and $E(X)^2=\sum_{s\in S}\|sXs^{-1}-X\|_2^2$ for permutation lifts $s$. Put $T=t^m$ as a permutation, $B=b$ as lifted, and let $R$ be the fixed polynomial smoothing for the all-zero copy. We use the following input from `positive-dimension.md`, (1) and its bit step: for $j=0,1$,

$$Z_j(X)=T^{-1}B^j (RX)T,\qquad E(Z_j(X))\le \kappa E(X)+C\sqrt u,\qquad \|RX-X\|_2^2\le C E(X)^2. \tag{1}$$

It holds for every operator-norm contraction, and we may take $\kappa<1/32$: in the squared estimate there the leading coefficient before absorbing mixed terms is $(D^2+C\epsilon_p)/N$, where $D=O(m)$ and $N=2^m$. First increase $m$, then the fixed smoothing power $p$, then absorb using a small fixed extra coefficient. Constants may depend on these choices. Hamming error $u$ gives HS error $\sqrt{2u}$; all fixed identities hold outside $O(u)$ mass. The final bound in (1) follows by positivity and the smoothing loss bound. $R$ is a convex combination of permutation conjugations.

Work with nonnegative doubly **sub**stochastic matrices $X$; they are contractions by the row and column sum bounds. Interpret a column equal to a standard basis vector as a defined value of a partial injection $f_X$; every other column is undefined. Let $w(X)$ be the fraction of columns neither zero nor a basis vector. Zero columns need not be rare.

Apply to $Z_j(X)$ entrywise one of two ramps. A ramp is zero below its interval, linear from 0 to 1 across the interval and one above it. Use intervals $[1/2,5/8]$ and $[3/4,7/8]$. Each output remains substochastic since there can be at most one positive output in any row or column. Choose the ramp with fewer fractional columns, obtaining $F_j(X)$. Ramps commute with row and column permutations and are 8-Lipschitz, hence

$$ E(F_j(X))^2\le \tfrac12 E(X)^2+C u,\qquad w(F_j(X))\le\tfrac12 w(X)+C E(X)^2. \tag{2}$$

Indeed a column can be fractional for at most one ramp. Outside the old fractional columns (reindexed by $T$), creating one requires a change of Euclidean norm at least $1/8$ from the corresponding column of $T^{-1}B^jXT$, so use (1). The same reasoning for the selected ramp gives

$$ d_{\rm Ham}(f_{F_j(X)},T^{-1} B^j f_X T)\le w(X)+C E(X)^2. \tag{3}$$

Undefined is a separate symbol fixed by all permutations, with disagreements counted on the whole vertex set. Unlike direct discontinuous rounding, the two ramps maintain both small energy and few ambiguous columns indefinitely. They **do not** maintain a large domain indefinitely.

Choose small fixed $c>0$ so $P(X)=E(X)^2+c w(X)$ satisfies $P(F_j(X))\le\lambda P(X)+C_1u$ with $\lambda<1$. For fixed $M>2C_1/(1-\lambda)$ let $\mathcal X$ consist of all such substochastic $X$ with $P(X)\le Mu$. This family contains $I$ and is closed under both branches. For its members (3) costs $O(u)$ per step. More generally, after $n$ steps starting at any $X$, the Hamming cost relative to applying the bare partial-map transitions in (3) is

$$ O(P(X)+nu),\qquad P(X_n)\le\lambda^n P(X)+C_1u/(1-\lambda). \tag{4}$$

This uses the isometry of the bare transitions, not a bound on the length of any expanded word.

For $X\in\mathcal X$ we have $d_{\rm Ham}(f_X s,s f_X)=O(u)$ for each $s\in S$: ignore fractional columns at either endpoint and note different binary columns have squared distance at least one. Consequently every domain $D_X$ and every agreement set $H_{XY}=\{v:f_X(v)=f_Y(v)\}$, including agreement at undefined, has boundary $\le L u$ for uniform $L$. Call these the tests. There are only finitely many distinct tests at each finite degree despite the continuous family of matrices.

## 2. No unsplit small-boundary cell

We show that for $\eta=10^{-3}$, a constant $c_0>0$ sufficiently small and $C_0$ sufficiently large, every $A$ of mass $\alpha\ge C_0(u\log(1/u))^{1/3}$ with $\partial A\le c_0\alpha^2$ is split by some test with both sides of mass at least $\eta\alpha^2$ inside $A$.

Suppose not, put $q=\eta\alpha^2$, and call a test full or empty according as its missing or present mass on $A$ is below $q$. We first find a near return of $A$ under $T$. Take $k=\lceil C_2\log(1/u)\rceil$ so $\lambda^k\partial A\le Mu/2$. Among $A,T^k A,\dots,T^{Jk} A$ for $J=\lceil 4/\alpha\rceil$ two overlap by at least $\alpha^2/2$: square the sum of indicators, use Jensen and subtract the diagonal. Thus for some $k\le n\le Jk$,

$$ \mu(A\cap T^{-n} A)\ge\alpha^2/2.$$

Start at $X=\operatorname{diag}1_A$, so $P(X)=\partial A$, and run $n$ zero bits. By (4) the result belongs to $\mathcal X$ and its domain differs from $T^{-n} A$ by $O(\partial A+nu)\le q$. Here $nu=O(u\log(1/u)/\alpha)$, so the constants can be chosen as asserted. This test cannot be empty, hence it is full and

$$ \mu(A\setminus T^{-n}A)=\mu(A\setminus T^n A)\le 2q. \tag{5}$$

This cooling of the *cell indicator* avoids assuming that $T$ preserves a $K$-component or that translating a small-boundary set in the wrong direction preserves its boundary.

Take all $X\in\mathcal X$ with $D_X$ full. Equate two when $H_{XY}$ is full. This is an equivalence relation by the triangle inequality and the full/empty dichotomy ($2q<\alpha-q$). There are finitely many classes since observations are partial maps, and there is at least one from $I$. Take one representative of each. Apply either branch first and then $n-1$ zero bits. By (3)–(5) each observed output is within $O(nu)\le q$ globally of

$$ T^{-n} B^j f_X T^n.$$

Thus its domain misses at most $4q$ on $A$ and is full by dichotomy. For the same bit two distinct representatives still have agreement at most $q+2q+2q$ there and hence give distinct classes. For opposite bits a collision of classes would imply

$$ f_X(v)=B f_Y(v)\quad\text{on } A\text{ except for at most }5q\text{ mass}. \tag{6}$$

Indeed undo the two output errors, the class error and the return error. This is impossible. The same equality holds at $hv$ off at most $5q+\partial A$ mass in $A$, where $h\in S$ inverts $b$. Both partial maps commute with $h$ off $O(u)$ mass. Thus for a defined $y=f_Y(v)$ we would have $h B y=B h y$. The set of such $y$ has mass $O(u)$: $hB=B^{-1}h$ and $B^3=1$ off $O(u)$, and $B$ fixes at most $u$ mass. Pulling this exceptional set back through the partial injection costs only $O(u)$. Including undefined inputs gives $\alpha\le 11q+\partial A+O(u)$, a contradiction. We would therefore have twice as many distinct classes as available. This proves the splitting claim.

## 3. Iterate the split

Begin with all vertices and split every cell of mass $\alpha>a$ as above. Along any branch the reciprocal mass increases by at least $\eta$ each time, since a child has mass at most $\alpha-\eta\alpha^2$. Thus an internal cell has depth at most $1/(\eta a)$, hence boundary at most $Lu/(\eta a)\le c_0 a^2$ by increasing $C_0$. This justifies every split inductively. Each leaf has mass at least $\eta a^2$ unless the root was the only leaf. Each split adds at most $2Lu$ to the sum of boundaries, by counting cut edges of the test inside its parent. This proves the theorem.

## Scope and failed routes

* Directly storing whole near-centralizing permutations encounters an erasure problem: replacing the value on even one isolated bad vertex can erase a choice among order $d$ images. Keeping the whole permutation without modification avoids that cost but no longer contracts commutation error. Trying to reconstruct the value from neighbors requires equivariance at a connecting path; linked samples have correlated errors and independent samples need not admit short good paths. An expander on the **pair** graph would be a much stronger assumption than expansion on vertices. The argument above only uses agreement sets on the vertices, and never requires the approximate centralizers to be closed under arbitrary products.
* I also considered more bits from longer words in the disjoint group, and multiplying independently smoothed histories in commuting copies. Longer words bring growing identity costs; multiplying contractions has additive worst-case squared-norm losses (trace against positive deficits). Neither observation supplies better bits per unit of loss. A large near-centralizer packing alone does not rule out a finite model. The proof instead uses finite classes under a hypothesized lack of sparse cuts. The one-action entropy counterexample of `entropy-recycle.md` does not give the two intertwining branches, and the register example has a different marked action; neither is being used as a model of $2V$.
* Without dichotomy the domains can shrink by $O(u)$ every step. Direct use of a short return of an arbitrary subset only gives overlap of order $\alpha^2$, not a near return; the overlap need not be nearly $h$-invariant. The small-boundary premise and warming up the diagonal state in (4) are needed in this proof. Qualitatively one might use a largest atom of an invariant-set algebra and its translates; the finite return calculation instead gives a rate and avoids any assumption that approximate atoms are attained.
* A partition into $o(d)$-sized pieces with $o(d)$ crossing edges is **not** hyperfiniteness: the piece sizes may still grow arbitrarily fast. Nonamenability obstructs uniformly bounded pieces at small edge cost, not the relative sizes here. Nor can we reapply the argument inside each piece at will: the cuts concern $K$, whereas the crucial transporting permutation $T$ is ambient, not among its generators. Applying the theorem inside a model of $K$ would control a still smaller supported subgroup. I have no uniform contradiction from these partitions.
