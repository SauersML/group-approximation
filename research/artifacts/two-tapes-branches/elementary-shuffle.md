# Weight the failed tests by how badly they fail

**Exact replacement paragraph.** Write $s(X,D)=m_X(D)-1/2$ on the good covariances of the two halves. We have $s(X,D)=-s(D,X)$, and mixing the first entry can only lower the average score. We need one half and one $X$ there with $s(X,D)\le0$ against every opposite $D$. If the first half fails, compactness gives finitely many opposite tests $D_i$ such that every $X$ fails at least one: $s(X,D_i)>0$. Minimize $\sum_i s(X,D_i)_+^2$ on the first half, say at $X_0$, and put $w_i=s(X_0,D_i)_+$. Moving a fraction $t$ toward any $X$ cannot lower the sum, even if we replace the new scores by the larger linear interpolations. Taking the right derivative of these **scalar squares** at zero gives
$$
 \sum_i w_i s(X,D_i)\ \ge\ \sum_i w_i^2>0.
$$
So the opposite mixture $D=\sum_i w_i D_i/\sum_i w_i$ has $s(D,X)\le-\sum_i w_i^2/\sum_i w_i<0$ for every $X$. This proves the claim.

Here and below mixtures are of covariances. Only the first half needs compactness. In fact no continuity lemma about changing eigenbases or even square roots is needed: $s(X,D)=1/2-m_D(X)$ is a supremum of continuous affine functions of $X$ (one per trial predictor). Thus its strict positive set is open, and the sum of squared positive parts attains its minimum by taking a convergent subsequence of a minimizing sequence. Alternatively cover by strict **affine** violations, fixing a witness predictor along with each $D_i$, and minimize those squared positive parts instead; the actual scores dominate the witnesses. The derivative at a tie is zero; the whole calculation also follows by expanding $(u+tv)_+^2\le u_+^2+2tu_+v+t^2v^2$ and taking small $t>0$.

## A genuinely iterative version (no optimizer)

Take the same finite tests, $N$ in number, and $|s|\le M$. Set $S_i=0$. At each step mix the $D_i$ in proportion to $(S_i)_+$ (arbitrarily when all vanish). If this mixture wins, stop. Otherwise choose a first-half $X$ beating it, i.e. $s(X,D)<0$, and add $s(X,D_i)$ to each $S_i$. Since $s(X,D)$ is **at least** the weighted average, $\sum (S_i)_+s(X,D_i)\le0$ before the update. The scalar inequality above shows that $\sum (S_i)_+^2$ grows by at most $NM^2$ per step. Thus after $T$ steps the mean $\bar X$ of the responses satisfies
$$
 \max_i s(\bar X,D_i)\le\max_i S_i/T\le M\sqrt{N/T}.
$$
But $c=\min_X\max_i s(X,D_i)>0$ by the finite cover. Hence the mixture must win before completing $T>NM^2/c^2$ updates. This exact version uses an existence dichotomy and a response oracle; it is not an effective way to detect an exact tie.

**Finite scans only, if slack is allowed.** Instead take $D_i$ from a $\rho$-net of the opposite half and scan a $\rho$-net of the first half for a negative response each step. Use aligned list distance, choosing one orthogonal Hermitian representative padded to the ambient matrix-space dimension for each covariance; these representatives are contained in a finite-dimensional unit ball and admit finite internal nets by a grid. Given the nets, no optimization or response oracle remains. If no negative response appears, the mixture wins up to $L\rho$; otherwise after $T$ updates $\bar X$ wins up to $M\sqrt{N/T}+L\rho$, where $L$ is the input Lipschitz constant. For $s=m-1/2$ take $M=1/2,L=2$. For the hard budget of `unify-sub.md`, take
$$s(X,D)=m_X(D)-\tfrac12\tau(C_X C_D)+d_X-d_D,\qquad M=3/2,\quad L=5$$
(the three Lipschitz costs are $2,1,2$). Thus $\rho=\epsilon/(2L)$ and $T\ge4NM^2/\epsilon^2$ suffice. The nets need not be efficient or dimension uniform. The exact paragraph applies to this score unchanged, and also with the squared energy penalties, which are affine in covariance.

## Bookkeeping and unsuccessful shortcuts

* With the exact paragraph the bound in `unify-game.md` stays $m_Y(D_*)\le1/2+2(3\sqrt{2/n}+1/n)$, with no slack. A finite-scan win adds just $\epsilon$. With hard budget, a single-letter comparison at drift $r$ gives $g(X_i,X_j)+d_D^2/2\le\epsilon+5r$ by the feasible fill of its opposite approximation $D$ and $|d_X-d_D|\le2r$. Adding both directions yields $d_X\le 2r+\sqrt{2\epsilon+10r}$, enough before testing products. For the penalized proof, the winning point need not minimize its worst score; if using that proof’s optimality step, first minimize the worst score on the winning side (again a supremum of affine functions) or use the hard budget instead.
* Uniformly weighting the violated tests need not work. On $x\in[0,1]$ use scores $x$ and $1/4-2x$, extend by affine mixing in the test, and define the reverse by negation. They cover, but their mean is negative at $x=1$. The weighted argument supplies the missing balance. Cycling best replies alone can also loop: for $s(x,y)=xy$ on $[-1,1]^2$ with reverse score $-xy$, strict replies cycle through the corners while the winning strategy is zero. The running sums, not the latest challenge, are essential in that iteration.
* The argument proves only the needed one-sided alternative; it makes no assumption that the chart response map is continuous, and never evaluates it at an interpolated pair. Stability is still needed for transporting the resulting score, not for selecting an exact winner.
