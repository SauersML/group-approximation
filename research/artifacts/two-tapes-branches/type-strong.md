# Strong Banach property (T) for 2V: edge-labelled masks

**Proposed proof for review.** In `local-prefactor.md` replace lines by the stars of a randomly edge-labelled complete graph, keeping all other geometry. The new incidence operator has arbitrarily small centered norm for fixed nontrivial type data. In `linear-signs.md` use the normalized Walsh norm, not the Hilbert second moment identity.

Fix $1<p\le 2$, $T<\infty$, and a finite word metric on $G=2V$. There is $s_*>0$ so that **for every** $C\ge1$ the completion for the supremum representation norm over spaces of Rademacher type $p$ with constant at most $T$ and representations satisfying $\|\pi(g)\|\le C e^{s_* |g|}$ has a central Kazhdan projection. It is the limit of symmetric finite probabilities. There is one sequence for all $C$ for these type data. The proof works over the real or complex field, with no reflexivity assumption. More quantitatively there are finite probabilities of support radius $O(m)$ with exponentially small *relative* displacement factor $O(C^b 2^{-m})$, for fixed $b$.

## 1. Walsh estimate with duality built in

All finite $L^2$ norms use probability measures unless stated otherwise. Put $N=2^r$, and
$$W_r x(a)=N^{-1}\sum_{i\in\mathbb F_2^r}(-1)^{a\cdot i}x_i.$$
On $L^2(\mathbb F_2^r;E)$ write $w_r(E)=\|W_r\|$. We have $w_r\le1$, $w_{r+t}\le w_r w_t$ by slicing the product coordinates successively, $w_r(E^*)=w_r(E)$ by transposition on finite sums, and $w_r(E\oplus_2 F)=\max(w_r(E),w_r(F))$. Complex conjugation of the space changes nothing.

Take type in the convention $\|\sum_i\epsilon_i x_i\|_{L^2}\le T(\sum_i\|x_i\|^p)^{1/p}$ for independent uniform signs. If the input convention has $L^p$ on the left, the same estimate with $(T^2+1)^{1/2}$ follows since the variance of the norm is at most $\sum_i\|x_i\|^2$ (reveal signs one at a time; the scalar conditional-mean increments are bounded in absolute value by $\|x_i\|$).

Choose $k$ with $T k^{1/p-1}\le1/2$, $N_0=2^k$. In $W_k$ the $k$ columns indexed by standard basis vectors have independent signs for a uniform row. On those columns use type; on every other column use the triangle inequality. With $a,b$ the unnormalized $\ell^2$ norms of the two parts of the input,
$$\|W_k x\|_{L^2}\le N_0^{-1}\big(\tfrac12\sqrt k\,a+\sqrt{N_0-k}\,b\big)\le \sqrt{1-3k/(4N_0)}\,\|x\|_{L^2}.$$
Enlarge the bound to $\rho=\max(2^{-k/2},\sqrt{1-3k/(4N_0)})<1$ to include scalars. Work henceforth on the class $\mathcal B=\{E:w_k(E)\le\rho\}$, closed under duals, conjugates and scalar Hilbertian lifts. Then
$$w_r(E)\le \rho^{\lfloor r/k\rfloor}\le \rho^{-1}2^{-\delta r},\qquad \delta=-\log_2(\rho)/k>0.\tag{1}$$
No type theorem for duals is needed.

We also need a bound for $n=2^r$ independent, not necessarily centered, random vectors $Y_i$ in any $F\in\mathcal B$. Write $\eta=2\rho^{-1}n^{-\delta}$. Then
$$\big\|n^{-1}\sum_i (Y_i-\mathbb E Y_i)\big\|_{L^2}\le \eta\Big(n^{-1}\sum_i\|Y_i\|_{L^2}^2\Big)^{1/2}.\tag{2}$$
For deterministic $y_i$ multiply the columns by independent signs, apply (1), and average squares over the signs. For each Walsh row the resulting signs are independent uniform; this gives the signed-average version with constant $\eta/2$. For independent $Y_i$ use Jensen to bound the left by the norm with independent copies in place of the expectations, insert signs by symmetry of each difference and independence, then use the signed estimate and triangle inequality. This also applies on conditional finite probability spaces with the indicated independence.

## 2. A small incidence operator with exact intersection control

Use the $L$ labelled positions from the simultaneous commutator list of `local-prefactor.md`. Let $H$ be a binary vector space of size at least $\max(2,L)$ with distinct colours $c_j\in H$ for all positions. Choose a large power of two $n$, set $d=n^2$, and take the alphabet
$$X=\{(v,(z_u)_{u\ne v}):v\in[d],\ z_u\in H\}.$$
This has $d|H|^{d-1}$ elements, a power of two. For colour $j$ choose independent uniform edge variables on the unordered pairs of $[d]$. Write them at the two ends as $z_{vu},z_{uv}$ with $z_{vu}+z_{uv}=c_j$ (use the raw variable at the smaller vertex). A line consists of the $d$ points $x_v=(v,(z_{vu})_{u\ne v})$. Denote its law by $\nu_j$. A uniform vertex of a random line is uniform on $X$; conditional on this point being $x$, the law $\nu_{j,x}$ just fixes the star specified by $x$ and randomizes the remaining edges.

Two common points would determine the colour by their mutual edge. Hence different-colour lines meet in at most one point, **exactly** one if both are conditioned through the same point. Two independent unconditional lines of different colours meet with probability
$$\beta=d|H|^{-(d-1)},$$
by summing the agreement probabilities at the $d$ vertices.

**Claim.** The map from line functions to point functions with rows $\nu_{j,x}-\nu_j$ has norm at most $\lambda=2\eta$ on $L^2(E)$, uniformly over $E\in\mathcal B$.

By finite $L^2$ duality it suffices to bound its transpose on point functions $f$ valued in $F=E^*$, namely
$$d^{-1}\sum_v f(x_v)-\mathbb E_X f=d^{-1}\sum_v(Y_v-\mathbb E Y_v),\qquad Y_v=f(x_v).$$
We have $(d^{-1}\sum_v\|Y_v\|_2^2)^{1/2}=\|f\|_2$. The $Y_v$ are **not** independent. Randomly partition $[d]$ uniformly into $n$ cells of size $n$, independently of the edges. For a fixed partition and a cell $A$, let $B_v$ for $v\in A$ be the conditional expectation of $Y_v$ given all edges internal to $A$. Only the $n-1$ internal incident edges matter for this conditional mean. Given the internal edges, the $Y_v$ for $v\in A$ are independent: the outside edges they use are disjoint. Apply (2) conditionally and integrate. Averaging over the cells by triangle and Cauchy–Schwarz yields
$$\big\|d^{-1}\sum_v(Y_v-B_v)\big\|_2\le\eta\Big(d^{-1}\sum_v\|Y_v\|_2^2\Big)^{1/2}=\eta\|f\|_2.$$

For the conditional means, fix $v$. Its internal neighbours are a uniform $(n-1)$-subset of the $d-1$ other vertices. Sample instead $n$ disjoint such subsets $S_i$ by a random permutation (discard the leftover vertices); each marginal is correct. For fixed disjoint subsets let $Z_i=\mathbb E[Y_v\mid (z_{vu})_{u\in S_i}]-\mathbb E Y_v$. Choose $F^*$-valued functions $g_i$ of their respective blocks, of $L^2$ norm at most one, pairing with $Z_i$ to give $\|Z_i\|_2$ in expectation (finite sums and Hahn–Banach). Then
$$n^{-1}\sum_i\|Z_i\|_2=\mathbb E\left\langle n^{-1}\sum_i(g_i-\mathbb E g_i),Y_v\right\rangle\le\eta\|Y_v\|_2,$$
by (2) on $F^*$, since the blocks are independent. Averaging in the permutation gives the same bound on $\mathbb E_{\rm partition}\|B_v-\mathbb E Y_v\|_2$. Thus
$$\Big\|d^{-1}\sum_v(Y_v-\mathbb E Y_v)\Big\|_2\le\eta\|f\|_2+d^{-1}\sum_v\mathbb E_{\rm partition}\|B_v-\mathbb E Y_v\|_2\le2\eta\|f\|_2.$$
Here the left side does not depend on the partition. This proves the claim.

## 3. Local and chart estimates

Choose $n$ once so large that
$$2^{2L}\max(\beta^{1/2},\lambda^{1/(2L)})\le1/4.$$
Use $m$ independent letters at each position with the laws above. A line has $d$ elements coded by $\log_2 d$ bits, so the mask chart of `local-prefactor.md` works verbatim with output length $\log_2|X|$ per letter, input length $\log_2 d$; there are finitely many fixed charts, however large. Their costs and diagonal lengths are absorbed in a constant $c$ independent of $m,C,s$. Different masks conditioned through the same address meet precisely there. In the centered expansion the low-union terms now use $\binom L2\beta^{m/2}$ as the probability bound for any pair to meet on all fully unconditional letters. For high-union terms the rightmost-factor argument uses $\lambda^{m/(2L)}$: the centered incidence norms multiply by applying one coordinate at a time and integrating squares in the others (ordinary Fubini, not a Hilbert tensor norm assertion). No change is made to the pointwise total-variation bounds, the exact reordering identity, or the intertwining chart. Thus with $D=C e^{scm}$ the local probability $M_m$ of that proof satisfies
$$\|\pi(M_m)\|\le D^{L+1},\qquad e(\pi(M_m)v)\le B_L D^{L+1}4^{-m}\|v\|.$$
Here $e$ denotes the maximum generator displacement in the local subgroup; $E_P$ below denotes its ambient counterpart.

For the charts $Q_r$ of `linear-signs.md`, the main signed average in the proof of (1) there has $L^2$ norm at most $\rho^{-1}2^{-\delta r}\max_i\|x_i\|$ by (1) above (the affine bit $b$ adds only a common sign). The geometric comparisons and the pointwise error estimates use no Hilbert structure. Consequently for a fixed $a$ and $s\le1$,
$$E_P(\pi(Q_r)u)\le a C^3 e^{as(1+r)}\big[2^{-\delta r}\|u\|+(1+r)e(u)\big].$$
Choose $r=\lceil2m/\delta\rceil$. At some fixed $0<s_1\le1$ with $s_1[a(2+2/\delta)+c(L+1)]\le (\log 2)/2$, the support-$O(m)$ probability $V_m=Q_rM_m$ satisfies
$$E_P(\pi(V_m)v)\le B C^{L+4}2^{-m}\|v\|,$$
using boundedness of $(1+m)2^{-m/2}$. All constants depend on the fixed geometry and type data, not on the growth prefactor.

## 4. Projection and scope

At $s_*=s_1/2$, lift as in `linear-signs.md` to $E\oplus_2\mathbb K$ with off-diagonal cocycle $(\pi(g)v-v)/E_P(v)$ when $E_P(v)>0$. The lift is in $\mathcal B$ and has growth prefactor at most $1+C(1+1/(s_1-s_*))$ at slope $s_1$. Applying the absolute estimate to $(0,1)$ yields
$$E_P(\pi(V_m)v)\le B^{\prime} C^{L+4}2^{-m} E_P(v).$$
Zero displacement is automatic. For fixed $C$ take $m$ large enough to halve. Telescoping over the finite support gives $\|(\pi(V_m)-I)v\|\le B_C E_P(v)$; the powers converge uniformly in operator norm to a projection onto invariants. Invariant functionals separate invariants by taking the contragredient limit on an arbitrary separating functional, since the class includes duals and this preserves values on invariant vectors. Every invariant functional is preserved by the primal limit, so the projection is right invariant too. The adjoint of the contragredient projection **restricted along the canonical embedding** agrees with the primal projection: indeed for an invariant vector $y$ and any $\varphi$, $(P_{\pi^\vee}\varphi)(y)=\varphi(y)$, and $P_{\pi^\vee}\varphi$ is invariant so its value on $v$ equals its value on $P_\pi v$. Thus the reversed powers converge to the same projection in primal operator norm, with no identification of $E$ with $E^{**}$. Average the powers and their reversals. The resulting mass-one limit is a central self-adjoint idempotent in the enlarged completion and maps to the requested projection in the original class (use the enlarged class for the involution if necessary). Diagonalize over integer $C$ for a single sequence; uniqueness on overlaps follows by multiplying two two-sided mass-one limits. Word length dominates every length up to a constant factor.

This also gives fixed points for affine actions with linear parts of the indicated growth: use the same lift with the affine displacement cocycle at the current point and iterate a halving average, bounding increments by telescoping. It does not require a common equivalent uniformly convex norm. A single slope or uniform completion over *all* nontrivial-type spaces is not asserted: for the isometric regular actions on $\ell^p(G)$ as $p\downarrow1$ any finite probability has operator norm with supremum one, but the invariant subspaces are zero. No uniformity as $p\downarrow1$ or $T\to\infty$ is claimed.

## Failed shortcuts

* Pairwise independent signs cannot be treated as independent in the type inequality. Even for $x_i$ the unit basis of $\ell^p_N$, $1<p<2$, every normalized signed sum has norm $N^{1/p-1}$, worse than the Hilbert exponent. One independent subfamily at a fixed length gives a strict norm gain, and tensorization then suffices.
* The scalar Fourier diagonalization of affine-line incidence does not transfer just by replacing the Fourier transform by its Banach norm: inverse transforms may be very costly. Merely sampling independent points would give type cancellation but can break the exact single-intersection requirement. The edge construction encodes the colour in every pair of points while permitting the two independent-block estimates above. It does not prove an estimate for the original finite-field lines.
* Treating different vertex stars as independent fails: they share an edge. Conditioning on internal edges creates a nonzero conditional mean; centering and dropping that term would leave a gap. Randomizing the partition and bounding the mean by dual independent blocks addresses it.

## 5. Stronger single-sequence estimate

In fact no diagonalization is needed. Choose $m_C=O(1+\log C)$ large enough that $V_{m_C}$ halves relative displacement. With support radius $R_C=O(m_C)$, telescoping gives $\|(\pi(V_{m_C})-I)v\|\le C R_C e^{s_* R_C} E_P(v)$. Sum this on the successive powers, which halve at each step, obtaining
$$\|(I-P_\pi)v\|\le 2 C R_C e^{s_* R_C} E_P(v)\le K C^{b_0} E_P(v)$$
for fixed $K,b_0$. Since $P_\pi$ is right invariant, apply this to $\pi(V_m)v$ and use the absolute estimate at slope $s_1$ to get
$$\|\pi(V_m)-P_\pi\|\le K B C^{b_0+L+4}2^{-m}.$$
The same estimate holds for reversals by the dual argument. Thus the symmetric probabilities $(V_m+\check V_m)/2$ themselves work, simultaneously for every prefactor, with a fixed exponential rate in the support-radius parameter and a polynomial loss in $C$. This does not imply uniform one-step displacement contraction for all $C$ at any fixed $m$.
