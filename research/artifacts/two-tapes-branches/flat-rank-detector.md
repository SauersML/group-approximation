# Flat detection by balancing and Gaussian comparison

For a linear action of $H=\mathbb F_2^n$ in characteristic other than two put $x=1_X$, $L=d(x,\mathrm{Fix}\,H)^2$ (distance in the weighted flag building of `odd-masks.md`), $r_h=D(X,hX)/2$. No assumption of an apartment containing the orbit. A law of tests $h$ is $\delta$-separating if every pair of different characters takes different values with probability at least $\delta$. Here $n=2^m$ and the uniform-dimension affine-flat law of `rank-round.md` gives $\delta\gtrsim 1/(m+1)$.

## A polynomial detector in characteristic zero

In characteristic zero one has
$$L\le (2\delta)^{-1}\mathbb E r_h.$$
It suffices to work over $\mathbb C$: embed the finitely generated field of the action and the subspace into $\mathbb C$. The optimal flag over $\mathbb C$ is unique, hence invariant under automorphisms fixing that finitely generated field. It descends (use reduced echelon forms and the fact that the field fixed by all such automorphisms is precisely the finitely generated field, by extending transcendence bases and conjugating algebraic elements in characteristic zero). Its weights and distances in apartments are unchanged by extension. A descended flag gives an upper bound after extending back to the original field. Alternatively skip descent at cost of factor four: $L\le \mathbb E_{g\in H}2r_g$ by orbit variance, and $2r_g\le4L_{\mathbb C}$ by triangle.

Use the scalar parent layers of `odd-masks.md`. Parent costs add and test ranks dominate sums of induced test ranks by passing intersections to associated gradeds. On one layer write $V=\bigoplus V_\chi$, $N=\dim V$, $d=\dim X$, $p=d/N$, so $L=d(1-p)$. For every character-split subspace $T$ one has $\dim(X\cap T)\le p\dim T$.

One can change bases within character blocks so that the orthogonal projector $P$ onto the transformed $X$ has diagonal **blocks** tending to $pI$. Here are details. Fix an orthonormal character basis and a unit Plücker vector $w$ of $X$. For every block unitary $U$, the coordinate $d$-subsets supporting $Uw$ have incidence vectors with $p\mathbf1$ in their convex hull: for descending real scores $a_i$, greedily choose independent coordinate functionals on $UX$. Every prefix of size $k$ has rank at least $pk$ by applying the hypothesis to its complement. Summation by parts proves the convex hull assertion. There is a uniform $c>0$ such that the supporting coordinates of magnitude at least $c$ suffice, by compactness of the product unitary group (retain each witnessing finite support on an open neighborhood). Thus $\|gw\|\ge c$ for every block invertible $g$ of determinant modulus one: apply singular value decomposition and test scores equal to logarithmic singular values. Exterior powers are implicit here.

Minimize $\log\|gw\|$ along a minimizing sequence. The derivative under left multiplication by $\exp(tA)$ with $A$ block Hermitian traceless is $\mathrm{tr}(AP)$ by differentiating the Gram determinant. For $\|A\|_F\le1$ the second derivative is bounded by $2d^2$ uniformly: in an eigenbasis this is twice a variance of sums of $d$ eigenvalues. Hence all these derivatives tend uniformly to zero, proving the assertion about blocks.

Every sign matrix $h$ preserves the metric on $V$, and $r_h$ is unchanged by these basis adjustments. Thus
$$r_h\ge\tfrac12\|P-hPh^{-1}\|_F^2=2\sum_{\chi(h)\ne\psi(h)}\|P_{\chi\psi}\|_F^2.$$
Indeed the difference has operator norm at most one and rank at most $2r_h$. Average and pass to the limit: the off-block squared mass tends to $d-Np^2=L$, as required. This uses positivity over the complex numbers, not an arbitrary choice of lifts of a modular matroid.

## All odd characteristics: a square-root bound via submodular Gaussian comparison

Let $k$ be the number of **distinct occupied characters**. Then
$$ L\lesssim \delta^{-1}\sqrt{\log(2k)}\,\mathbb E r_h.$$
In particular the general bound is $O((m+1)\sqrt n)$ times mean rank, not sufficient by itself for the threshold loss; but $k\le\exp(n^{1-\epsilon})$ suffices for a power saving. The bound is independent of character multiplicities. The argument is different from balancing and applies also to nonrepresentable symmetric submodular cut functions in its comparison step.

On subsets $S$ of occupied characters put $f(S)=\dim\pi_S X$ (rank of the coordinate projection restricted to $X$) and $\lambda(S)=f(S)+f(S^c)-d$ where $d=\dim X$. This is nonnegative symmetric submodular with endpoints zero. In characteristic different from two it equals $D(X,h_S X)/2$ for the involution negating just $S$: $X+h_S X=\pi_S X\oplus\pi_{S^c} X$. In particular $\lambda$ is subadditive under symmetric difference. Write $F(a)=\int_{\mathbb R}\lambda(\{j:a_j>u\})du$ for its Lovász extension. This is a seminorm by the greedy description: the increments along each ordering of elements sum to zero, have subtotal on every subset at most $\lambda$ by diminishing returns, and the dot product with $a$ is maximized by descending order by summation by parts. Symmetry gives evenness.

For centered Gaussian vectors $Z,W$ on these coordinates,
$$\forall i,j:\quad\mathbb E(Z_i-Z_j)^2\ge\mathbb E(W_i-W_j)^2\quad\Longrightarrow\quad\mathbb EF(Z)\ge\mathbb EF(W).$$
Indeed smooth $F$ by tiny Gaussian convolution. Its Hessian has row sums zero by translation invariance and off-diagonal entries nonpositive by submodularity (integrate the set inequality at each threshold to get the lattice inequality). For independent $Z,W$, differentiate the expectation at $\sqrt t Z+\sqrt{1-t} W$ using Gaussian integration by parts; the derivative is half the contraction of the covariance difference against the expected Hessian, nonnegative by writing the Hessian as a weighted graph Laplacian. Integrate and remove smoothing by Lipschitz continuity.

Sample $s=\lceil C\log(2k)/\delta\rceil$ test signs $a_j=(\chi(h_j))_\chi$. By Chernoff and union bound, choose a realization separating every pair on at least $s\delta/2$ tests and with mean rank at most four times its expectation (Markov). Take $Z=s^{-1/2}\sum_j g_j a_j$ with independent standard normals $g_j$, and $W$ having independent normal entries of variance $\delta$. The hypothesis holds. Thus
$$2\sqrt{2/\pi}\,s^{-1/2}\sum_j r_{h_j}\ge\mathbb EF(Z)\ge\mathbb EF(W)\ge\sqrt{2\delta/\pi}\,\max_S\lambda(S).$$
The last bound follows by comparing to $\sqrt\delta\,g1_S$ for a single normal $g$. Finally $L\le 2\max_S\lambda(S)$ by orbit variance. This proves the claim.

A straightforward thinning of this Gaussian proof cannot save a power for full character support: fewer than $n$ binary tests leave some pair indistinguishable. The use of arbitrary position of $X$ is entirely encoded by the projection rank function; there is no conclusion here that it is a positive sum of cut metrics.

## Characteristic zero: same detector for all flags

In fact over characteristic zero, for every weighted flag $y$,
$$ d(y,\mathrm{Fix}\,H)^2\le(4\delta)^{-1}\mathbb E d(y,hy)^2.$$
Use the same descent as above. The scalar layers work for flags: on the successive quotients for $P_H y$ the weights are the means $p$ of induced flags by varying the scalar weight in the optimization. For every character-split $T$ in such a quotient the sum of weights of the restriction to $T$ is at most $p\dim T$, by infinitesimally increasing the weight just there (automatic when $p=1$). Distances to the scalar flags add in squares, and the test squared distances dominate sums on the layers, since associated graded preserves the total weight multiset and can only increase dimensions of intersections of threshold spaces, hence the inner product.

On a scalar layer write $y=\sum_a b_a1_{X_a}$ for nested spaces and nonnegative successive weight gaps $b_a$. Minimize $\sum_a b_a\log\|gw_a\|$, where $w_a$ are unit Plücker vectors. The same lower bound works: the Minkowski sum of supporting incidence polytopes with coefficients $b_a$ contains $p\mathbf1$, since the weighted sum of greedy prefix ranks dominates $pk$ by testing the complementary coordinate subspace. Compactness again gives a simultaneous positive magnitude threshold for all the required supports. The derivative argument now balances the block diagonal of $Y=\sum_a b_aP_{gX_a}$ towards $pI$.

The squared Hilbert–Schmidt norm of $Y$ equals the sum of squares of weights by nestedness. For any two subspaces the trace of the product of orthogonal projections dominates intersection dimension (start with an orthonormal basis of the intersection). Hence
$$d(y,hy)^2=d(gy,hgy)^2\ge\|Y-hYh^{-1}\|_F^2.$$
Averaging as before gives the asserted bound, because the limiting off-block mass is exactly the scalar layer cost. The same argument works for a finite abelian group in characteristic zero with separation measured by $\inf_{\chi\ne\psi}\mathbb E|\chi(h)-\psi(h)|^2$ in place of $4\delta$.

One cannot immediately use the Gaussian argument for squared distances of general flags. On four coordinates take $X_1=\langle(1,1,1,1)\rangle$, $X_2=\ker(1,-1,1,-1)$, $y=(1_{X_1}+1_{X_2})/2$. For every nonempty proper sign cut, both diagonal intersection losses are one, while the mixed loss $1-\dim(X_1\cap h_S X_2)$ vanishes on $S=\{1,2\},\{2,3\}$ but is one on their intersection and union. Thus the squared-displacement cut function violates submodularity. This example is not a counterexample to a detector.

## Simplified separation, also for order three in characteristic two

The affine-flat separation argument actually needs no difference polynomial. For a nonzero function on $n=2^m$ points with support size $s$, choose dyadic size $a$ so $1/4\le as/n\le1/2$ when $s\le n/2$, otherwise take $a=1$. A uniform affine flat of size $a$ has hit count $J$ with $\mathbb EJ=as/n$ and $\mathbb E J(J-1)=a(a-1)s(s-1)/(n(n-1))\le(\mathbb E J)^2$ by double transitivity (the one-point domain is trivial). Thus $\Pr(J=1)\ge3/16$ in the former case and at least $1/2$ otherwise. A single hit gives nonzero sum in **any** abelian label group. Uniform dimension costs a factor $m+1$.

The Gaussian indicator estimate extends to fixed exponent $q$ prime to the characteristic, including $q=3$ in characteristic two. Pass to a splitting field. Although the sign-flip interpretation may fail, $\lambda$ is unchanged as a symmetric submodular connectivity function. For a union $S$ of color classes of a test $h$ (same eigenvalue means same color), $\lambda(S)=\dim(X+\pi_S X)-\dim X\le\sum_{i=1}^{q-1}r_{h^i}\le q^2 r_h$, since $\pi_S$ is a polynomial in $h$ of degree $<q$. Give each color an independent random sign for each sampled test; separation probability is at least $\delta/2$. Apply the same Gaussian proof. To conclude, for any group element $g$ write it as a linear combination of at most $q$ color projections, so $r_g\le q\max_S\lambda(S)$ and orbit variance works back over the original field. Thus $L\lesssim_q(m+1)\sqrt{\log(2k)}\mathbb E r_h$ for these masks too.
