# Restoring mass without spreading rank: a transfer from quantum parallel repetition

**Status.** Local derivation only. A completion lemma for positive matrix defects preserves *each* rank test, even for nonunitary intertwiners. It plugs into `illustrate/illustrated.tex` but does not prove a GL-rank analogue. The lower bound below shows why counting columns matters.

## Source and change of variables

Local `openai/math` checkout `0a7d702ba75db81ba09de7600adeefcd637588c1` (HEAD and local origin/main). In [Threshold parallel repetition for finite-dimensional entangled games, build/sections/01-operators.tex:4–48](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Threshold-parallel-repetition-for-finite-dimensional-entangled-games-September-25-2026/build/sections/01-operators.tex#L4-L48), Lemma `lem:resolvent`, a common purification of an effect has components $x/(x+s)$ with Lebesgue measure on the positive axis. Lines 82–86 use a resolvent difference; lines 97–112 compress the common codomain. Lines 11–13 credit *Ten Advances*, Chapter 6, Definition 4.2, Lemma 4.3 and Appendix A.4. I use only the scalar integral, not the paper's entropy estimate or parallel-repetition claim.

Set $s=t/(1-t)$ and absorb the square root of the Jacobian into the column. For $0<t\le1$ put
$$f_t(x)=\frac{x}{t+(1-t)x},\qquad 0\le x\le1.$$
Then $0\le f_t\le1$ and $\int_0^1 f_t(x)^2dt=x$ by direct integration. This makes the measure a **probability** and every unweighted column a contraction. Define $f_0(0)=0$ and $f_0(x)=1$ for positive $x$.

## Common rank-preserving completion

For finitely many effects $M$ let $d_0$ be the size of the union of their spectra. There exist common $t_j\in[0,1]$ and probabilities $p_j$, at most $d_0+1$ terms, such that
$$\sum_j p_j f_{t_j}(M)^2=M$$
for every one. Indeed the integral of the vector of squared values on this finite spectrum belongs to the convex hull of a compact continuous curve; use Carathéodory. This is **positive quadrature**, not arbitrary isometric mixing. For effects $M,N$ and *any* rectangular linear map $V$ of the appropriate size,
$$f_t(M)V-Vf_t(N)=t(tI+(1-t)M)^{-1}(MV-VN)(tI+(1-t)N)^{-1}.$$
Every individual output displacement thus has rank at most $\operatorname{rank}(MV-VN)$, also at zero by continuity and closedness of the rank bound. In particular an approximate representation nearly stabilizing an effect in rank by conjugation stabilizes every added component uniformly in rank, without condition-number bounds. No adjoint covariance of nonunitary conjugation is asserted.

For unitary $V$ and $r=\operatorname{rank}(MV-VN)/d$ the weighted sum of normalized squared HS displacements is at most $r$, because the difference of two effects has operator norm at most one. If at most $rd$ singular values of $MV-VN$ exceed $u\ge0$, the continuous mean squared displacement is at most
$$r+\int_0^1\min(1,u^2/t^2)\,dt\le r+2u.$$
Indeed the resolvent factors increase the residual operator norm by at most $1/t$, preserving the exceptional rank. Retain this mean by finite quadrature for any finite set of specified unitary tests by including the squared displacement functions among the coordinates. No such norm bound follows for arbitrary $V$.

## Test at the actual repair step

At `illustrated.tex:163–167`, let the symmetric bounded list $Z$ have equal marginals $M$, let $r_0=\sqrt{1-\eta}$, and put $D=I-r_0^2 M$. Replace the one column $D^{1/2}$ by $(\sqrt{p_j} f_{t_j}(D))_j$. Both marginals are restored, adjoint symmetry is exact, and squared distance to padded $Z$ is unchanged: $(1-r_0)^2|Z|^2+\tau(D)$. Every unweighted new column has commutator rank with each generator at most the original marginal commutator rank, **even at $\eta=0$**. Under rank control this gives a zero-floor repair with squared energy cost at most the sum of normalized marginal commutator ranks for unitary generators.

For the actual HS hypotheses retain $\eta>0$. For $x,y\ge\eta$ the integrated squared divided difference of $f_t$ is bounded by
$$\int_0^1\frac{t^2}{(t+(1-t)\eta)^4}\,dt=\frac{1}{3\eta}$$
by substituting $v=t/(t+(1-t)\eta)$. Choose quadrature matching all pairwise products of the finitely many spectral functions as well; the estimate is exact on all distinct eigenvalue pairs. In an eigenbasis of $D$ apply the divided-difference bound entrywise to the commutator. By the marginal Lipschitz bound of the draft, the squared energy factor is at most $r_0^2+4r_0^4/(3\eta)\le4/(3\eta)$. Require both precompletion energy contributions below $\sqrt\eta\,\alpha/3$ instead of $\sqrt\eta\,\alpha/2$. This works but is **not shorter or sharper** than the square root for HS alone. At zero floor even the scalar comparison $x$ versus zero costs $x$ in squared output, not $O(x^2)$; a unitary swap of two eigenvalues realizes the obstruction. HS smoothing at lines 115–131 does not supply rank smoothing.

## Obstruction for total rank

Choose diagonal $A$ with $d$ distinct eigenvalues $x_i$ inside $(1/4,1/2)$ and $B=A+uu^*$ with every coordinate of $u$ nonzero and $0<\|u\|^2<1/4$. Its eigenvalues $y_j$ are simple and disjoint from those of $A$: the eigenvector equation excludes each $x_i$ and otherwise determines the eigenvector up to scale. In their two eigenbases the change-of-basis entries are nonzero row and column factors times $1/(x_i-y_j)$ by that equation. Hence $f(A)-f(B)$ has the rank of
$$\left(\frac{f(x_i)-f(y_j)}{x_i-y_j}\right)_{ij}.$$
For $f(x)=\sqrt x$ this is a nonsingular Cauchy matrix $1/(\sqrt{x_i}+\sqrt{y_j})$ (a linear combination of columns vanishing at all $d$ points has a numerator of degree at most $d-1$). So the original repair can turn rank one into full rank. This is a single involution test on $D=A\oplus B$ by swapping blocks, doubling both ranks. Such a missing marginal can arise from the single Hermitian column $(I-D)^{1/2}$ at zero floor. This example tests the marginal step, not small displacement of that starting column.

More strongly, suppose any finite scalar functional-calculus completion $\sum_h |g_h(D)|^2=D$ is used, weights absorbed. Put $r_h=\operatorname{rank}(g_h(A)-g_h(B))$, $R=\sum_h r_h$. Then **$d\le2R+1$**. If any rank is $d$ this is immediate. Otherwise take a nonzero dependence with coefficients $c_j$ on $r_h+1$ columns of the divided-difference matrix for each $h$. Clearing denominators gives $Q_h(x_i)g_h(x_i)=P_h(x_i)$ for every $i$, with polynomials of degree at most $r_h$; $Q_h(z)=\sum_j c_j\prod_{k\ne j}(z-y_k)$ on the chosen indices is nonzero by evaluation at a chosen pole with nonzero coefficient. No division at exceptional zeros is needed. With $Q=\prod_h Q_h$ we get
$$x_i |Q(x_i)|^2=\sum_h |P_h(x_i)\prod_{k\ne h}Q_k(x_i)|^2.$$
On the real axis the sides are polynomials of degree at most $2R+1$. They cannot agree identically (evaluate at a negative nonroot of $Q$). This proves the bound, even for spectrum-dependent choices. Thus maximum or probability-averaged column rank differs from the unweighted sum; a fixed number of columns with uniformly bounded rank loss is impossible in this class. Nor does arbitrary mixing preserve individual rank bounds. The manuscript uses changes of list coordinates at lines 143–145, 198 and 207, so a rank proof needs another invariant there.

**Stronger input test.** Use the same pair $A,B$ but start with $Z=A\oplus B$ itself, so its swap displacement has rank two, the missing marginal is $I-Z^2$, and the marginal displacement has rank at most four. Apply the preceding dependence argument to $h_j(x)=g_j(1-x^2)$ on the spectra of $A,B$. In the polynomial identity replace $x_i$ on the left by $1-x_i^2$. The degrees are now at most $2R+2$ and evaluation at a real nonroot larger than one still rules out an identity. Thus $d\le2R+2$ for the sum of half-block displacement ranks even starting from a rank-good single Hermitian column. To make the initial list as close to full in mass as desired, take the distinct eigenvalues of $A$ in $(1-2\epsilon,1-\epsilon)$ and $0<\|u\|^2<\epsilon$ with $0<\epsilon<1/4$. Nothing changes in the proof. The same argument works for a fixed positive floor $\eta<1$ by using $1-(1-\eta)x^2$ and evaluating beyond its positive root.

## Other lead checked

[The entropy photon-number inequality, build/sections/02-interpolation.tex:65–98](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-entropy-photon-number-inequality-September-24-2026/build/sections/02-interpolation.tex#L65-L98) transports comparisons by taking the minimizing split for the parallel sum. With $X=b_i,Y=a_h,z=d_i v_h$ this is exactly the predictor calculation at `illustrated.tex:182–188` (the $Y$-penalized part is $b_i z/(b_i+a_h)$). The comparison argument recovers monotonicity in the hiding step, but one must retain the **gap**, not just the minimum inequality, to obtain both terms at lines 201–205. This is an interpretation, not a new shortcut. Neither calculation uses a direct-finiteness claim or supplies the missing GL-rank proof.
