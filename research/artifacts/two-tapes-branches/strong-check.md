# Fixed prefactor versus strong property (T)

**Verdict.** The same-average perturbation works. It gives central Kazhdan projections with symmetric probability approximants for a prescribed growth prefactor. It does **not** by itself give Lafforgue strong property (T), even for Hilbert spaces. The order of two quantifiers is essential.

## Stability of a finite correction

Let $G$ be a group covered by the finite-average argument, e.g. $2V$. Fix finite symmetric generators $P$, word length $|\cdot|$, and $E(v)=(\sum_{a\in P}\|av-v\|^2)^{1/2}$ for an affine action. For a finitely supported probability $W$ write $Wv=\sum W(g)gv$. Fix a class of spaces with a common positive lower modulus of uniform convexity. Choose the halving measure of `dyadic-check.md` and `uc-affine.md` for the class **including its ultraproducts**: the input lower bound at $u/2$ suffices at separation $u$, by truncating representatives to the unit ball. This qualification matters if the input theorem is merely known on a nonclosed class. On Hilbert spaces it is automatic.

Then for some $s>0$ the **same** $W$ has $E(Wv)\le(3/4)E(v)$ for all affine actions with linear parts satisfying $\|\pi(g)\|\le e^{s|g|}$. Indeed, if this fails at $s=1/j$, take offending points $v_j$ and use actions

$$x\longmapsto \pi_j(g)x+(gv_j-v_j)/E(v_j).$$

Zero displacement is never offending. The translation term is bounded by $|g|e^{|g|/j}$ for each fixed word. The limit action on a free Banach ultraproduct is affine isometric (use inverses), with $E(0)=1$ and $E(W0)\ge3/4$ since only finitely many words occur. This contradicts halving. Taking an unscaled linear limit instead could lose the entire displacement.

More generally fix $C\ge1$ and suppose the spaces admit equivalent uniformly convex norms $\|\cdot\|_0$ of common lower modulus, with $\|x\|\le\|x\|_0\le D\|x\|$ uniformly. Then there are a finite probability $W$ and $s>0$ giving the same $3/4$ estimate under

$$\|\pi(g)\|\le C e^{s|g|}\qquad(g\in G).\tag{1}$$

In the same contradiction the translation bounds acquire a factor $C$ and the limit linear action is uniformly bounded by $C$. The limit has invariant norm $N(x)=\sup_g\|\pi(g)x\|_0$, between $\|x\|$ and $CD\|x\|$. If $N(x-y)\ge u$, then every $\|\pi(g)(x-y)\|_0\ge u/(C^2D)$, by applying the inverse and comparing norms. Thus $N$ has a common positive lower modulus depending only on the data. Choose a halving measure for this latter modulus **before** forming the sequence and take a fixed convolution power with $CD\,2^{-k}\le1/2$. This gives halving in the original limit norm, as required. Affinity makes composition of probabilities agree with convolution.

## Two-sided projection and symmetry

For the same fixed $C$, include the dual spaces in the preceding argument. The uniform renorming hypothesis persists: take the Hilbertian sum of the renormed spaces (one representative of each type under consideration). It is uniformly convex by the uniform $L^2$ modulus argument, so its dual is superreflexive and admits an equivalent uniformly convex norm by the classical superreflexivity and renorming theorems. Restrict it to each coordinate dual, allowing for $D$. To avoid size issues it suffices for the projection argument to take all separable invariant subspaces of the original representations up to isometry: prove the operator identities there, then test on the closed span of the countable orbit of any vector. No assertion that the given dual norms are uniformly convex is needed.

We can replace the common $W$ by a symmetric probability $A=W^{*n}*\check W^{*n}$, where $\check W(g)=W(g^{-1})$. Indeed if $L$ bounds the support lengths of $W$, then

$$E(\check W^{*n}v)\le [1+\sqrt{|P|}(1+Ce^s) CnL e^{snL}]E(v).$$

This follows by telescoping the movement from $v$ and taking generator differences. The left factor gains $(3/4)^n$. Choose $n$ large at $s=0$, then shrink the previously obtained $s>0$ so the product is at most $1/2$. The resulting $A$ works on primal and dual. Its powers converge on each affine orbit to a fixed point because $\|Av-v\|\le 2CnL e^{2snL} E(v)$ and the increments form a geometric series.

For linear actions $E(v)\le\sqrt{|P|}(1+Ce^s)\|v\|$, so $\pi(A^{*j})$ converges in operator norm uniformly in (1), with error $O(2^{-j})$, to a projection $Q_\pi$ onto invariant vectors. For the contragredient $\pi^\vee(g)=\pi(g^{-1})^*$, symmetry gives $Q_{\pi^\vee}=Q_\pi^*$. Thus

$$\pi(g)Q_\pi=Q_\pi=Q_\pi\pi(g).$$

In the completion in the supremum representation seminorm (quotient out its kernel), the powers therefore define a central idempotent of mass one, annihilating differences on both sides. For a $*$-algebra statement include contragredients and conjugate spaces in the family; inversion with coefficient conjugation is then isometric and the idempotent is self-adjoint. Symmetry of finite approximants does not mean centrality of the finite measures; without the dual argument a left fixed projection need not be right fixed. The initial nonsymmetric $W$ also converges to this same projection by right invariance of $Q_\pi$ and identity of $\pi(W)$ on its range (shrink $s$ to satisfy both conclusions).

## Quantifiers and obstructions

* Here we have $\forall C\ge1\ \exists s(C)>0$. Lafforgue strong property (T) requires $\exists s>0\ \forall C\ge1$ for the completions in (1), for the given length and class. Word length suffices for finitely generated groups by comparison. The version using a single sequence of measures testing representations of sufficiently small exponential growth also allows arbitrary multiplicative constants. Even for Hilbert spaces, bounding generator norms by $1+\epsilon$ gives only the prefactor-one case. Replacing length by $|g|+b$ does not fix the dependence on $b$. The sup-orbit renorming in the limit explicitly depends on $C$; doing it with exponential weights before the limit also loses the uniform lower bound on translated separations.
* In fact no single finite probability can strictly contract generator displacement by a uniform factor for **all** uniformly bounded Hilbert representations of an infinite group. Suppose it did. Apply it to $T\lambda T^{-1}$ for every bounded invertible $T$ on $\ell^2(G)$, with $\lambda$ the left regular representation, at $T\delta_1$, and iterate. Let $U$ span $(\lambda(a)-I)\delta_1$ for $a\in P$. Taking $T$ identity on $U$ and arbitrarily large scalar on $U^\perp$ forces all generator differences of $W^{*j}$ to lie in $U$ for every $j$. The simultaneous difference map is injective on $\ell^2(G)$, so these powers belong to one finite-dimensional subspace. Their differences tend to zero at $T=I$, hence so do the powers there, impossible because their span consists of finitely supported functions and mass is a continuous functional on that finite-dimensional span. This rules out a uniform one-step shortcut, **not** strong property (T) itself.
* The class may be a single superreflexive space or any family admitting uniformly equivalent uniformly convex norms with common lower modulus. It cannot mean a single uniform completion over all superreflexive spaces without control of the geometry. Even just the isometric regular actions on $\ell^p(G)$, $1<p<\infty$, have no fixed vectors, whereas the operator norm of every finite mass-one element is at least its $\ell^p$ norm by testing $\delta_1$, tending to its $\ell^1$ norm, at least one, as $p\downarrow1$. This does not exclude separate constants for separate spaces. Nor should superreflexivity be identified with the larger nontrivial-type class in strong Banach property (T).

Thus the finite correction proves a robust fixed-point and Kazhdan-projection theorem for bounded prefactor and sufficiently small slope depending on it. No uniform positive slope for all prefactors follows from this calculation.

## A single sequence at zero slope

One can still obtain a single sequence of symmetric finite probabilities converging for **every uniformly bounded** representation on **every superreflexive** space, with no uniform rate asserted. By the power-type renorming theorem, the nested classes admitting a norm with distortion at most $j$ and modulus at least $(u/2)^j/j$ for $0<u\le2$ exhaust the superreflexive spaces as the integer $j$ increases. At stage $j$ use $C=j$ on that class and take a symmetric convolution power within $2^{-j}$ of the corresponding projection uniformly. Each representation eventually qualifies at every stage, and the projections agree by uniqueness: each is a limit of probabilities and is invariant on both sides, so their product equals both. This diagonalization uses zero slope crucially: a fixed positive slope need not qualify at later stages.
