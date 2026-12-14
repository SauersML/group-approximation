# Two tapes: audit of the dimension bound and a sofic-profile corollary

Reviewed `two-tapes-non-mf.md` and `positive-dimension.md` (SHA-256 prefixes `86feac96d0f0` and `acc497a73275`, respectively). Here $G$ is ordinary Brin $2V$. Matrix assignments to presentation generators are unitary, inverses are literal adjoints, and logarithms are natural.

**Verdict.** Both arguments pass. The operator-norm proof gives linear collapse to the trivial tuple. The normalized Hilbert–Schmidt proof gives exponentially many low eigenvalues, not positive relative multiplicity. In particular **one fixed finite chunk of $G$ has sofic profile at least $\exp(cr)$** with Hamming tolerance $1/r$. This lower bound allows the value infinity. Neither proof decides soficity or hyperlinearity.

## 1. The profile statement and the change of metric

Fix a finite presentation $\langle A\mid\mathcal R\rangle$ and the word for the internal three-cycle $b$. Take a finite subset $F$ containing $1$, the generators and inverses, and the values of all prefixes of the chosen relator and $b$ words. Let $\sigma_F(r)$ be the least degree $d$ admitting a map $\phi:F\to\mathrm{Sym}(d)$ sending $1$ to $1$, with normalized Hamming multiplication defect at most $1/r$ whenever all three entries are in $F$, separating distinct elements by at least $1-1/r$. Use $+\infty$ if no such map exists.

Assign permutation matrices $u_a$ of $\phi(a)$ to generators. A negative letter evaluated by literal inversion differs from its assigned inverse by at most $1/r$, by the inverse product test. Bi-invariance and the prefix tests thus give Hamming error at most $2|w|/r$ from $\phi([w])$ for each chosen word $w$. With $M\ge1$ bounding the lengths, relator defects are at most $2M/r$, and $b(u)$ moves at least $1-(1+2M)/r$ of the points. Repeated prefix values cause no problem.

For permutation matrices $P,Q$,

$$\|P-Q\|_{2,d}^2=2d_{\rm Ham}(P,Q),\qquad \|X\|_{2,d}^2=d^{-1}\operatorname{Tr}(X^*X).$$

Hence take $\delta=2\sqrt{M/r}$ and $\beta=1$ for large $r$. The dimension bound yields

$$d^2\ge \exp(c/\delta^2)=\exp(cr/(4M)),\qquad \sigma_F(r)\ge \exp(cr/(8M)).$$

The same conclusion holds for larger chunks by restriction, including balls of radius $r$ at tolerance $1/r$ for large $r$. Even a fixed positive separation of $b$ alone suffices after changing $\beta$. This is not a claim about **every** finite chunk, nor a quadratic-in-$r$ exponent for Hamming tolerance $1/r$.

## 2. Geometry and the operator-norm proof

Use the internal copy $K$ on the half rectangle, involutive generators $S$ including the inverting transposition $h$, and $N=2^m$ disjoint internal copies. Finite generation and simplicity give the involutions: express finite generators as products of conjugates of a transposition and collect the factors. The conjugates need not be single switches. The table calculation applies to arbitrary fixed elements.

The potentially ambiguous diagonal step is sound even for unequal second output depths. After paired tail refinements to common input second and output first depths, storage and application of $s$ give $(a u,b_0 j v)$ with $j$ the reversal of the stored prefix $i$. The pair $(a,b_0)$ still identifies one refined output rectangle. Its inverse local baker power gives $(a i u,b_0 v)$. No further row recognition is needed: the common first depth lets the strip baker move $i$ to the second tape in reverse and the inverse global baker restores it before $a$. All baker bases are fixed as $m$ varies. Fix $m\ge2$ with $D^2=\sum_s |B_s|_S^2<N$ for the diagonal words. Fix literal internal words also for copies and prefix permutations. The ambient $t^m$ implements the zero copy, disjoint from the support of $b$.

Write $C_s,A_{is},U$ for the conjugations implementing $s,a_i(s),t^m$, $d_i=(A_{is}-I)_s$, $E(X)=\|(C_sX-X)_s\|$, and $L$ for the internal Laplacian with quadratic form $E^2$. Fixed identities cost $O(\delta)$ by normal closure. Operator-norm errors control induced actions on the **entire** Frobenius unit sphere since $\|VXV^*-WXW^*\|_F\le2\|V-W\|_\infty\|X\|_F$.

For $r=\sqrt\delta$, $\eta=\sqrt r$, $Q=1_{[0,r^2]}(L)$ and unit $v\in QH$, use $R_i=(I+d_i^*d_i/\eta^2)^{-1}$. For the self-adjoint dilation with off-diagonal blocks $d_i,d_i^*$, the lower-left block of $f(M_i)$ is $d_iR_i$, where $f(x)=\eta^2x/(x^2+\eta^2)$. A unitary approximate intertwiner for $d_i,d_j$ also intertwines their adjoints with the same error by unitary transport. In the two-resolvent formula the two factors $1/\eta$ from the resolvent identity cancel the prefactor $\eta^2$. Thus smoothed intertwining costs $O(\delta)$. Replacing $Wv$ by $v$ afterwards costs $O(\eta r)$ since $\|d_jR_j\|\le\eta/2$. Both errors are $o(r)$. The parity and diagonal estimates in §3 then give $\|d_0 R_0v\|\le(D/\sqrt N+o(1))r$.

The cutoff divides the displacement of $U^*R_0v$ by $r$ **before** replacing $R_0v$ by $v$, so replacement costs just $O(r/\eta)$. Leakage for $U^*$ transfers to $U$: on $QH$ the squared leakage norms are one minus the squared least singular values of the square compression $QUQ$ and its adjoint, equal in finite dimension. No invariance is assumed.

Round $b$ to cube roots at linear operator cost by simplicity of the roots. If the result $B$ is nontrivial, $X=B-B^*$ has $\|X\|_F^2=3\operatorname{rank}X$. Each parity or invariance error on $X$ has operator norm $O(\delta)$ and rank at most twice that of $X$. Thus after division by $\|X\|_F$ the Frobenius error is $O(\delta)$ even for rank one. Oddness gives $\|Qx\|=O(r+\delta)$ for the normalized $x$, while $\|(1-Q)U^*x\|=O(\delta/r)$. These contradict the reverse leakage bound $D/\sqrt N+o(1)<1$. Linear collapse propagates by ambient simplicity. Exact tuples follow by arbitrarily small positive tolerances. Unitary classes in a norm matrix corona admit unitary lifts by polar correction on the tail, so the collapse rules out faithful embedding.

## 3. Polynomial smoothing with tracial errors

Now use normalized HS on $H=M_d$. Distinguish Hilbert-space operator norm **on** $H$ from matrix norm **of elements** of $H$. With $L_i=d_i^*d_i$ and $l=|S|$,

$$P_i=I-L_i/(4l)=\tfrac12 I+\tfrac1{4l}\sum_s(A_{is}+A_{is}^*).$$

Here $A_{is}^*$ is inverse conjugation even if the lift does not square to identity. Thus $P_i$ is positive contractive on $H$ and a convex combination of conjugations. So is $R_i=P_i^p$, which preserves the matrix operator-norm ball. Scalar calculus gives

$$\|d_iR_i\|^2\le\max_{0\le x\le4l}x(1-x/(4l))^{2p}\le4l/(2p+1)=:\epsilon_p^2,$$
$$\|(I-R_i)X\|_2^2\le\|X\|_2^2-\|R_iX\|_2^2\le\tfrac{2p}{4l}\|d_iX\|^2.$$

For a contraction $X$ put $e=E(X)$. Literal internal words give $\|d_iX\|\le C e$ without additive defect. A fixed identity $V=W$ costs at most $2\|V-W\|_2$ when comparing conjugations on $X$. Expanding $d_iR_i$ into finitely many word actions at fixed $p$ thus gives

$$\|W^{\oplus l}d_i R_i X-d_j R_j W X\|\le C_p\delta$$

for a copy intertwiner $W$. Replacing $WX$ by $X$ on the right costs at most $\epsilon_p|W|_S e$, with coefficient independent of $p$. Use prefix permutations to compare norms of $y_i=d_iR_i X$ and generators of other copies to bound their motions on $y_i$ by $O(\epsilon_p e)+O_p(\delta)$.

For any unitary $A$,

$$2|\langle z,w\rangle|\le\|(A+I)z\|\|w\|+\|z\|\|(A-I)w\|.$$

The odd inputs $z$ are $(A_{is}-I)R_iX$ or $(A_{is}-I)X$; applying $A_{is}+I$ costs $O(\delta)$ by involutivity on contractions. All displacements here have size $O(e)$ independently of $p$. In the diagonal expansion with copy $i$ last, every preceding product consists of other copies, so moving it onto $y_{is}$ costs $O(\epsilon_p e)+O_p(\delta)$ against an $O(e)$ term. For a term indexed by $j\ne i$ use oddness of the **unsmoothed** $j$ displacement and evenness of $y_{is}$ under $A_{js}$. Replacing the diagonal by the reordered product costs $O(\delta e)$ in the pairing. Consequently, with $Y=\sum_i y_i$ and $Z$ the diagonal displacement tuple,

$$\|Y\|^2=N\|y_0\|^2+O(\epsilon_p e^2)+O_p(\delta e),\qquad
\Re\langle Y,Z\rangle\ge\|Y\|^2-O(\epsilon_p e^2)-O_p(\delta e).$$

The latter uses $L_iR_i\ge L_iR_i^2$. The same computation gives $o(r^2)$ errors in §2 with its resolvents and uniform sphere estimates. Since $\|Z\|\le De$, first take $p$ large to exploit $D^2<N$, then absorb $C_p\delta e$ with a fixed small multiple of $e^2$ and a constant times $\delta^2$. This gives $\|d_0R_0X\|\le\kappa e+C_p^{\prime}\delta$ with $\kappa<1$. There is no need to let $p$ grow with precision.

## 4. Entropy versus rank

Write $B$ now for the **unrounded** lift of $b$. Starting at $I$, apply $X\mapsto U^*(B^j R_0X)$ with independent fair bits $j$. Left multiplication by $B$ is unitary on $H$ and preserves the contraction ball. Its commutator with zero-copy conjugation on a contraction is $O(\delta)$ in HS by the group identity. The same ideal estimate handles the ambient copy identity. Thus $E(X)\le A\delta$ pathwise by geometric summation, and each smoothing loses at most $J\delta^2$ in squared HS norm. The constants are independent of path and depth.

Before the last bit put $Y=R_0X$. Then $\|(C_h-I)Y\|_2=O(\delta)$ by the smoothing loss. On the other branch $C_h(BY)$ differs from $B^{-1}Y$ by $O(\delta)$. For $M=B^{-1}-B$ one has $\|M\|_2\ge\beta-O(\delta)$ from $B^3\approx I$, and

$$\|MY\|_2^2\ge\|M\|_2^2-4(1-\|Y\|_2^2).$$

This uses $YY^*\le I$, not just $\|Y\|_2\le1$. For $n\le a/\delta^2$ take $Ja\le\min(1/2,\beta^2/32)$ and then $\delta$ small. The second displacement is at least $\beta/2$. Undoing $U^*$ and measuring $(C_h-I)^*(C_h-I)/4$ gives a probability gap at least $g=\beta^2/32$ for the two normalized ensembles: their pre-normalization traces coincide and are at most one. Path weights need not stay uniform after normalization.

Use ordinary trace on operators on $H$. Let $P_n=\mathbb E|X\rangle\langle X|$, $s_n=\operatorname{Tr}P_n$, and $Q=R_0P_{n-1}R_0$. The two images of $Q$ are unitarily equivalent and have trace $s_n\ge1/2$. For $F(P)=-\operatorname{Tr}P\log P$, the mixing gain is $s_n$ times the normalized entropy gain because scalar trace terms cancel. By data processing for relative entropy under the binary measurement and Pinsker’s inequality, each normalized branch has relative entropy to the mixture at least $2(g/2)^2$. Thus $F(P_n)-F(Q)\ge\gamma=g^2/4$.

The dangerous step is **not** justified by $Q\le P_{n-1}$, which generally fails. Instead $Q$ has the same ordered eigenvalues as $P_{n-1}^{1/2}R_0^2P_{n-1}^{1/2}\le P_{n-1}$. The ordered eigenvalue losses $x_i$ are nonnegative, total $\ell\le J\delta^2$, and at most $2^{n-1}$ are nonzero. Subadditivity of $-x\log x$ on nonnegative scalars and Jensen give

$$F(P_{n-1})-F(Q)\le\sum_i -x_i\log x_i\le\ell(n-1)\log 2-\ell\log\ell.$$

At zero use continuity. Shrink $a$ so $Ja\log 2<\gamma/4$; the remaining term is uniformly $o(1)$. Hence $F(P_n)\ge n\gamma/2$. This avoids a continuity bound involving the unknown ambient dimension.

Finally $S(P_n/s_n)=F(P_n)/s_n+\log s_n\ge n\gamma/2-\log 2$. Compress $L$ to the span of the depth-$n$ paths, of dimension at most $2^n$. Its mean energy in this state is at most $2A^2\delta^2$. Cut the compression at $C\delta^2$ with upper mass $q\le2A^2/C<1$. Pinching increases entropy weakly (average with a block sign conjugation), so for lower rank $k\ge1$,

$$n\gamma/2-\log 2\le\log 2+\log k+qn\log 2.$$

Choose $C$ so $q\log 2\le\gamma/4$. The lower space has Rayleigh quotient at most the cutoff for **every** vector in it, hence min–max gives at least $k$ eigenvalues of the full $L$ below or at the cutoff. Taking $n=\lfloor a/\delta^2\rfloor$ proves the exponential bound. It is neither necessary nor generally true that the path span is invariant under $L$.

## 5. Failed extensions and the density obstruction

* **Importing the reverse angle.** A rank-one sign flip has HS distance $2/\sqrt d$ from identity but its conjugation moves a normalized off-diagonal matrix unit meeting that coordinate by distance two. Thus HS identities do not control the supremum over a spectral subspace as in §2. Averaging a full HS orthonormal basis of a $k$-corner gives mean left density $(d/k)P_k$, still unbounded for $k=o(d)$.
* **Counting paths, or resetting them.** Readability of the final bit does not imply orthogonality of all histories. A trace loss $\ell$ spread over $M$ equal eigenvalues and reset to one new direction can cost $\ell\log M$ even with the rest of the spectrum unchanged. Trace control alone cannot justify indefinite recycling. Keeping random conjugations separately also fails to recover the smoothing estimate: squared norm of a mean is bounded **above**, not below, by mean squared norm.
* **Tensor amplification.** In hypothetical regular-trace models let $W_s=u_s\otimes V_s$ with arbitrary auxiliary unitaries and put $P=I-\sum_s(W_s-I)^*(W_s-I)/(4|S|)$. For each fixed $j$, expanding the lazy walk gives $\limsup\operatorname{tr}(P^j)\le p_j(1)$: nonreturn words vanish in the first normalized trace and the other trace has modulus at most one. The generating walk on $K$ has regular norm $\rho<1$ by the nonamenability criterion for symmetric random walks. Indeed a free pair already acts on the first tape: choose four disjoint cylinders leaving a nonempty complement, and for each attracting/repelling pair map the complement of the repeller onto the attractor and the repeller onto its complement by prefix tables (refine to equal piece counts). Ping-pong applies. For any $\rho<r<1$, the limiting upper fraction of eigenvalues of $P$ at least $r$ is at most $(\rho/r)^j$ for every $j$, hence zero. This includes conjugation. The order of limits matters: this gives no rate at growing $j$.
* **Assuming flatness of the low projector.** At a common small fixed cutoff, write $a_d=o(d^2)$ and $b_d=o(d)$ for the original adjoint and defining low ranks in such models. Choose $k=o(d)$ with $1+\sqrt{a_d}+b_d=o(k)$. Appending a trivial $k$-block preserves limiting traces and vanishing defects, but gives low rank $a_d+2kb_d+k^2\sim k^2$. The trivial corner then dominates. This refutes a general flatness inference conditional on such models, not a strategy that first selects a better sector and proves new error bounds there.

The moment obstruction concerns **fractions** of the full space. The entropy estimate concerns **absolute rank** over a finite time window. They are compatible if ambient dimensions grow sufficiently fast. No conclusion about existence of regular-trace models follows from their combination alone.
