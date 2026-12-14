# Audit and a balanced return lemma for the internal vertex graph

I checked `sofic-junction.md` (SHA-256 prefix `777928c422a3`) against `positive-dimension.md` (`acc497a73275`), the geometry in `two-tapes-non-mf.md`, and the prefix argument in `density-audit.md`. **Verdict: pass.** In fact at mesh $a\ge C\sqrt{u\log(1/u)}$ total boundary can be taken **$O(u/a)$**, with a balanced binary partition tree. This gives a scale-localized vertex isoperimetric bound. The new step is to test a union of returns after a common smoothing delay. These are necessary conditions only, not nonsoficity.

## 1. Dependencies

Use uniform probability $\mu$, ambient $T=t^m$, internal $B=b$, the inverting $h\in S$, and $\partial A=\sum_{s\in S}\mu(sA\triangle A)$ counting directed generator edges with unequal endpoint labels. All words are fixed, inverses literal. Hamming relator defect and fixed fraction of $B$ are each at most $u$. For a chunk containing identity, generators, inverses and all prefixes of the relators and mark, multiplication and separation at tolerance $1/r$ allow $u=(2M_0+1)/r$ for maximum word length $M_0\ge1$: inverse replacement and multiplication each cost at most $1/r$ per letter. Repeated prefix values cause no issue. Fixed identities cost $O(u)$ by normal closure, or $O(\sqrt u)$ in normalized HS since squared permutation distance is twice Hamming distance.

Only the **one-step** estimate of the dimension note is used. The geometric coefficient $D^2=O(m^2)$ versus $N=2^m$ is legitimate: common second input and first output depth refinements let the strip baker store the word in reverse, the refined output identifies its local inverse restoring the word behind the first output prefix, then a first-strip baker and global inverse put it in front. These are powers of fixed elements. The zero copy is transported by $T$ and disjoint from $b$ for $m\ge2$.

Write $e=E(X)$ for internal HS conjugation energy square root, $d_i$ for copy conjugation differences, $l=|S|$, $R_i=(I-d_i^*d_i/(4l))^p$. Its base is half identity plus $1/(4l)$ times the sum of copy conjugations and their inverses, positive as a Hilbert-space operator even for noninvolutive lifts. Thus $R_i$ is a convex combination of conjugations and

$$\|d_iR_i\|^2\le4l/(2p+1)=:\epsilon_p^2,\quad \|(I-R_i)X\|_2^2\le\|X\|_2^2-\|R_iX\|_2^2\le(2p/(4l))\|d_iX\|^2\lesssim_{m,p} e^2.$$

The last bound needs literal internal copy words. For $y_i=d_iR_iX$ on matrix contractions, polynomial expansion and the ideal inequality give intertwining error $O_{m,p}(\sqrt u)$. Replacing the transported input by $X$ **after** applying $d_iR_i$ costs $O_m(\epsilon_p e)$. This compares norms by copy permutations and bounds motions by other copies. Displacement norms are $O_m(e)$ independently of $p$. Oddness of each smoothed or unsmoothed displacement under its own generator costs $O(\sqrt u)$ by involutivity on contractions. For a unitary $A$, $2|\langle z,w\rangle|\le\|(A+I)z\|\|w\|+\|z\|\|(A-I)w\|$. Consequently for $Y=\sum y_i$ and diagonal displacement tuple $Z$,

$$\|Y\|^2=N\|y_0\|^2+O_m(\epsilon_p e^2)+O_{m,p}(\sqrt u\,e),\qquad
\Re\langle Y,Z\rangle\ge\|Y\|^2-O_m(\epsilon_p e^2)-O_{m,p}(\sqrt u\,e).$$

In the pairing with $y_i$ telescope with $i$ last, move preceding other-copy products onto $y_i$, and pair other-copy odd displacements against almost fixed vectors. The diagonal term uses $d_i^*d_iR_i\ge d_i^*d_iR_i^2$. In particular no smoothing-dependent factor multiplies $\epsilon_p$ in the leading coefficient. Use $2\Re\langle Y,Z\rangle\le\|Y\|^2+D^2 e^2$, first increase $m$, then $p$, then absorb the mixed term. Transport via $T$ and left multiplication by $B^j$ cost only additive $O_{m,p}(\sqrt u)$ by copy identity and commutation. Thus $\kappa<1/32$ in junction (1) is valid. No entropy or rank conclusion, nor uniform bound on unbounded HS unit vectors, is needed.

## 2. Discretization and original rates

Nonnegative doubly substochastic matrices are contractions by weighted Cauchy–Schwarz. Basis columns form a partial injection, and $f\mapsto T^{-1}B^jfT$ is an isometry including undefined as a fixed symbol. Smoothing preserves substochasticity. Each ramp requires an entry strictly above half for positive output, so ties do not collide. Lipschitz constant 8 and permutation equivariance give squared energy at most $128\kappa^2 e^2+O(u)\le e^2/2+O(u)$. Fractional outputs for the two ramps occur in disjoint columns because at most one entry exceeds half. A change of observation or creation of a fractional column from an old zero or basis column requires perturbation at least $1/8$, hence costs at most $64\|(R_0-I)X\|_2^2$ mass. This verifies (2)–(3) even with many zeros.

Take $P=e^2+cw$ with $cC\le1/4$ for the fractional-column estimate, so $\lambda=3/4$ works. Fixed $M>2C_1/(1-\lambda)$ gives a branch-invariant family $\mathcal X=\{P\le Mu\}$ in the substochastic ball containing $I$. Summing the geometric series and using the isometry proves (4). In particular, starting at a diagonal indicator of $A$, with $P=\partial A$ exactly, the error at step $i$ **relative to bare transport of the previous observation** is at most

$$C(\lambda^{i-1}\partial A+u). \tag{7}$$

For $X\in\mathcal X$, commutation of its observation with $s$ fails on at most $2w+E^2$ mass by discarding fractional columns at either endpoint and comparing binary columns. Hence domain and agreement tests have $\partial\le Lu$, by one or two such exceptional sets per generator. Finiteness of observations suffices.

For the original $J=\lceil4/\alpha\rceil$, mean off-diagonal intersection is at least $((J+1)\alpha^2-\alpha)/J\ge3\alpha^2/4$. The delay $k=\lceil C_2\log(1/u)\rceil$ works uniformly since $\partial A\le l$. For $n\le Jk$, $nu/\alpha^2\lesssim u\log(1/u)/\alpha^3$. Thus the stated choices of $c_0,C_0$ make errors at most $q=10^{-3}\alpha^2$, giving one-sided return loss $2q$ in both directions by measure preservation.

The class argument requires no well-defined branch map on classes: choose just one representative per class. Two full agreements force a third by dichotomy and the bound $2q$ on disagreements. For return loss $2q$ and observation errors at most $q$ each, output domain loss is at most $4q$, same-bit agreement of distinct inputs at most $5q$, and an opposite-bit collision forces $f_X=Bf_Y$ on $A$ up to $5q$ (rename inputs by bit). At $hv$ add another $5q+\partial A$. Discard undefined $f_Y$ and both commutation exceptions to obtain $hBy=Bhy$ for $y=f_Y(v)$. Off $O(u)$ mass inversion makes $hy$ fixed by $B^2$, hence by $B$ using the cube relation. Pullback by $h$ and the partial injection is legitimate. Thus $\alpha\le11q+\partial A+O(u)$, impossible. Near-freeness is essential here.

Intersection with a test adds at most $Lu$ to boundary; splitting raises total boundary at most $2Lu$ by counting directed edges. Reciprocal mass increases by at least $10^{-3}$ along any branch, giving $O(1/a)$ internal depth and boundary $O(u/a)\ll a^2$ in the original range. Nonroot leaves have mass at least $10^{-3}a^2$. Accumulating leaves inside arbitrary $D$ of mass $\theta\ge2a$ overshoots $\theta/4$ by at most $a$. This controls induced cut cost, not ambient boundary of the intersection with $D$. At fixed mesh the ultralimit partition has boundedly many invariant cells, so an invariant atom larger than the mesh cannot lie in any one cell. Nonatomicity follows.

## 3. Improvement: a union of delayed returns

**Lemma.** For small fixed $c_*>0$ and sufficiently large $C_*>0$, if $\mu(A)=\alpha\ge C_*\sqrt{u\log(1/u)}$ and $\partial A\le c_*\alpha$, some test cuts off at least $\eta\alpha$ on each side in $A$, where $\eta=10^{-3}$.

**Proof.** Suppose every test is full or empty on $A$ with tolerance $q=\eta\alpha$. Let $k$ be the uniform cooling delay above and $J=\lceil8/\alpha\rceil$. Write $D_i$ for the domain after $i$ zero steps starting at $\operatorname{diag}1_A$, so $D_0=A$ and $\partial D_i\le Lu$ for $i\ge k$. By (7),

$$\sum_{i=1}^{Jk}\mu(D_i\triangle T^{-1}D_{i-1})\le C(\partial A+Jku). \tag{8}$$

For $y\in A$, the condition $T^{-i}y\in D_i$ holds for **all** $0\le i\le Jk$ except for a common exceptional set of starting $y$ of mass bounded by (8): pull each one-step failure back to its starting point. This is not a sum of $J$ separate final error estimates.

Put $U_j=\bigcup_{r=1}^j D_{rk}$, $U_0=\varnothing$. Then

$$\mu(A\cap U_J)\ge\alpha-1/(J+1)-C(\partial A+Jku). \tag{9}$$

Indeed under $T^k$ the subset of $A$ with no backward visit to $A$ in the first $J$ steps has $J+1$ disjoint consecutive translates. For every other good $y\in A$ take its first backward return $x=T^{-rk}y$. The first-return map on $A$ is a permutation (read each finite cycle backward), so the good returned points have the same mass and lie in $A\cap U_J$.

Although $U_j$ need not be a test, it is within $C^{\prime}(\partial A+Jku)$ of one, uniformly in $j\ge1$. Set $V_j=\bigcup_{r=0}^{j-1}D_{rk}$. By (8), telescoping over the disjoint time blocks of length $k$,

$$\mu(U_j\triangle T^{-k}V_j)\le\sum_{r=1}^j\mu(D_{rk}\triangle T^{-k}D_{(r-1)k})\le C(\partial A+Jku).$$

Moreover $\partial V_j\le\partial A+(j-1)Lu$. Cool **one** diagonal indicator of $V_j$ for $k$ steps. By (4) its final domain is a test and differs from $T^{-k}V_j$ by at most $C(\partial V_j+ku)$. This proves the approximation; cooling $U_j$ itself would shift the target incorrectly.

Since $Jku/\alpha\lesssim u\log(1/u)/\alpha^2$, make the error in (8) and the total approximation error at most $q$ by choosing $c_*$ small and $C_*$ large, then $u$ small. Each $U_j$ therefore meets $A$ in mass at most $2q$ or at least $\alpha-2q$. By (9) there is a first large union. At this jump $D_{jk}$ contributes at least $\alpha-4q$ on $A$; as a test it must be full. By (8), $T^{-jk}A$ misses at most $2q$ of $A$. Apply the verified class argument with $n=jk$, $q=\eta\alpha$: observation errors from $\mathcal X$ are $O(Jku)\le q$ after enlarging constants. The same $11q+\partial A+O(u)<\alpha$ contradiction holds. $\square$

## 4. Profiles and limits

Split while mass exceeds $a\ge C_*\sqrt{u\log(1/u)}$, $a\le1$. Depth is $O(1+\log(1/a))$ by the balanced lemma, so each internal boundary is $O(u(1+\log(1/a)))\le c_*a$ for small $u$. This verifies the premise inductively. Each leaf has mass in $[\eta a,a]$ and total boundary is $O(u/a)$.

* For $I(a)=\inf_{\eta a\le\mu W\le a}\partial W$, one has $I(a)\lesssim u$ by averaging over at least $1/a$ leaves. Even the union of leaves with $\partial W/\mu W\le C u/a$ carries at least half the mass for suitable $C$. This is a scale-localized profile, not just a minimum over all smaller sets.
* For arbitrary $D$ of mass $\theta\ge2C_*\sqrt{u\log(1/u)}$, use $a=\theta/2$ and accumulate leaves. The induced quarter-balanced cut has cost $O(u/\theta)$ in ambient measure, or $O(u/\theta^2)$ after normalization by $\theta$. If $\partial D\le c_*\theta$, the lemma directly gives a fixed-ratio induced split of cost $O(u)$, or normalized $O(u/\theta)$. To get quarter balance in this last case, split large descendants a bounded number of levels until each has mass at most $\theta/2$, shrinking the initial boundary constant to $c_*/4$; accumulate as before.
* For the internal vertex Laplacian with form $\sum_s\|sf-f\|_2^2$, the span of indicators of good leaves in the first bullet has dimension at least $1/(2a)$ and Rayleigh quotient $O(u/a)$: on crossing edges use $|c_i-c_j|^2\le2(|c_i|^2+|c_j|^2)$, with zero on unselected leaves. This differs from the adjoint spectrum of the dimension note.

**Failed shortcuts.** Using all long-run errors separately costs $O(J\partial A+J^2ku)$, losing the scale. One overlap of order $\alpha^2$ cannot force a balanced split; the jump in a sequence of approximately testable unions does this. Translating a test forward by $T$ need not preserve boundary. Using every time rather than every $k$th time leaves a delay before a cooled union can be observed; returns can cluster at lags shorter than the delay. No log-free threshold follows here. Nor does the profile imply bounded component sizes, expansion failure for the full ambient generators, or a stronger degree exponent.
