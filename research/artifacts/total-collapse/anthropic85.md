# A denominator in the tracial version of Reach, and a companion that removes it

15 December 2026. **Partial, not a group obstruction.** The finite-dimensional step of the ISP argument really can force a macroscopic Hilbert–Schmidt discrepancy for *exact* invariant subspaces, including ones chosen after seeing the matrix. But its obstruction to lifting an old invariant cut has an exact amplification threshold. In fact a finite amplification depending only on the old cut gives an exact lift up to a small change of the cut, for **every** bounded perturbation small in normalized HS. The perturbation need not be nilpotent, small in operator norm, or chosen by the source's construction. This defeats a straightforward transfer to `cross84.md`. No Kazhdan input.

## Source read and transfer attempted

`anthropics/formal-math`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, `isp-hilbert-spaces/paper.tex` (Steps, Construction, Fibers and Splitting), `isp-hilbert-spaces/Minimal/Lemma2Reach.lean` (`qual_reach`), `isp-hilbert-spaces/Minimal/Lemma2Split.lean` (`Wop`, `norm_W_sub_aux`, and the file’s description of `split`), `isp-hilbert-spaces/Minimal/Main.lean` (`exists_no_invariant_subspace`). These are mathematical references, not a local build. I use the nilpotent block calculation below, not the final theorem as a black box.

The question was whether Schur flags in every finite matrix, together with compatibility with an old cut, give a contradiction as in the source's Reach argument. The pure-state embedding in the paper puts a vector in the two end slots with equal weights. In normalized trace those two slots have weight only $2/D$; estimates just on them are insufficient. I replace the endpoint by **all suffixes**, using the same power identity. This gives a quantitative trace test, then an obstruction to using that test after amplification.

## The suffix lower bound

Let $t$ be a single nilpotent Jordan block on a Hilbert space of dimension $d$, in any coordinates. Fix $0<r<d$, and let $R$ be the orthogonal projection onto $\ker t^r=\operatorname{ran}t^{d-r}$. In $D$ ordered orthogonal slots let $x$ repeat $t$. Write $P$ for the repeated $R$, including any multiplicity $k$. Suppose $S$ is a cyclic nilpotent of size $N=dD$ and

$$S^d=\epsilon y,\qquad (yv)_j=u_jt v_j+\eta v_{j-1},\qquad v_{-1}=0,\quad \epsilon\ne0.$$

This is precisely the power identity in the proof of Lemma 3.2 in the paper. There $x$ commutes with $y$, the multipliers ensure $y^D=0$, and on the basis $g_{ij}=x^iy^j[e]_0$ the operator $S$ advances $i$, wrapping with weight $\epsilon$ to $(0,j+1)$, finally to zero. In particular $\|S-x\|$ can be made arbitrarily small by decreasing $\epsilon$ with the other data fixed. The lower bound below does **not** depend on how small it is.

Let $Q$ be an orthogonal projection onto an $S\otimes I_k$-invariant subspace of dimension $krD$. Write $f=\{kr/d\}$ for fractional part. With normalized HS norm on size $Nk$,

$$\boxed{\displaystyle \|P-Q\|_2^2\ \ge\ \frac{2}{k}\left(f(1-f)-\frac1D\right)-\frac{2r(d-1)}{dD}.} \tag{1}$$

This works even with an arbitrary fixed rank-$r$ old projection in place of $R$.

**Proof.** Let $\ell_i$ be the Jordan lengths of the restriction to the invariant subspace. They are at most $N$ and sum to $krD$. For $0\le b\le D$ the intersection with $\ker (S\otimes I_k)^{db}$ has dimension $\sum_i\min(db,\ell_i)$. Writing $a=\lfloor kr/d\rfloor$, this is at least

$$a db+\min(db,fN).$$

Indeed moving mass from a smaller nonzero length to a larger until one becomes zero or full cannot increase the sum of the capped lengths. This argument uses only Jordan sizes, not conditioning of a Jordan basis.

By cyclicity $\ker S^{db}=\operatorname{ran}S^{d(D-b)}=\operatorname{ran} y^{D-b}$. Each term of the power of $y$ with $d$ or more diagonal factors vanishes: slot matrices commute with $t$ acting on the old coordinate. For each integer $b$ under consideration, the other terms move forward by at least $D-b-d+1$ slots. Thus this kernel is contained in the last $b+d-1$ slots, capped at $D$. The repeated old cut has dimension at most $kr(b+d-1)$ in those slots and reduces their projection. Consequently the unnormalized trace of $Q(1-P)$ is at least

$$a db+\min(db,fN)-kr(b+d-1)=N[\min(b/D,f)-fb/D]-kr(d-1).$$

Take $b=\lfloor fD\rfloor$, and use equal ranks to double the normalized trace of $Q(1-P)$. This proves (1). For the ordinary weighted shift with a weak connector after each $d$th step, $u_j=0$, $\eta=1$ and the loss $kr(d-1)$ disappears. In any fixed cyclic basis $e,te,\dots,t^{d-1}e$ this example is obtained by letting $S$ send the last basis vector of each slot to $\epsilon e$ in the next slot (or zero in the last), acting like $x$ on the other basis vectors. Even for a nonorthogonal cyclic basis the norm difference from $x$ tends to zero for fixed $t$.

For fixed $d,r,k$ with $d\nmid kr$, the bound stays positive as $D$ grows. For example $r=d/2$ and $k=1$ give limiting squared separation at least $1/2$. This is *not* about the absence of an invariant subspace: the invariant cut cannot be near the old one. At fixed $S,k$ it also gives a positive invariance-error threshold for cuts strictly inside the forbidden ball, by compactness. That threshold is not uniform as $S\to x$, since $P$ itself has invariance error at most $\|S-x\|_2$.

## Universal amplified lifting, including arbitrary HS perturbations

Let $x$ repeat a fixed $t$ as above any number of times, and $P$ repeat $R$. Let $S$ be **any** matrix with $\|S\|,\|x\|\le M$ and $\delta=\|S-x\|_2\le1$. Put

$$g=\gcd(d,r),\quad q=d/g.$$

On $q$ copies there is an exactly $S\otimes I_q$-invariant projection $Q$ of the same rank as $P\otimes I_q$ with

$$\boxed{\displaystyle\|Q-P\otimes I_q\|_2\le C(t,r,M)\delta^{1/q}.}\tag{2}$$

Here and below “invariant projection” refers to invariance of its range, not reduction. For operator norm perturbations sufficiently small there is the same estimate using operator norm throughout. Together with (1), this makes $q$ the **least** amplification guaranteeing arbitrarily close exact cuts uniformly over repeated old blocks and arbitrarily small perturbations. Every multiple works by repetition, and every fixed nonmultiple fails by (1).

**Proof.** Suppress amplification notation. For $\delta=0$ use the old projection. Otherwise write $h=\delta^{1/q}$. On the $q$ copies define $W$ by forward shift with weight $hI$, wrapping the last copy to the first with weight $h^{1-q}S^d$. Then

$$[W,S]=0,\quad W^q=S^d,\qquad \|W^j\|_2\le (1+dM^{d-1})h^j\quad(1\le j<q).$$

Indeed $\|S^d\|_2\le dM^{d-1}\delta$ since $x^d=0$, and each path wraps at most once. This last fact avoids multiplying uncontrolled operator norms of $W$ in HS estimates.

Factor $0=(S^g)^q-W^q=\prod_{\zeta^q=1}(S^g-\zeta W)$. Let $A$ be the product of any $(d-r)/g$ of the factors and $B$ the remaining product. All commute, $BA=0$, and by expanding the products and telescoping the constant terms,

$$\|A-x^{d-r}\|_2+\|B-x^r\|_2\le C_0(d,M)h.$$

Let $Q_0$ project onto $\operatorname{ran} A$. It is invariant and $BQ_0=0$. Using the Moore–Penrose inverse of the indicated fixed powers of $x$ gives

$$\|(1-Q_0)P\|_2\le \|A-x^{d-r}\|_2\|(x^{d-r})^\dagger\|,\qquad
\|(1-P)Q_0\|_2\le \|(x^r)^\dagger\|\|B-x^r\|_2.$$

The squared terms sum to $\|P-Q_0\|_2^2$. The normalized rank discrepancy is at most this sum. If necessary, shrink inside the range of $Q_0$ or enlarge through the quotient using a Schur flag to reach the prescribed rank: this costs at most $\|P-Q_0\|_2$ in normalized HS. This proves (2). In operator norm the same estimates for the two cross terms make both strictly below one for sufficiently small perturbations; then ranks already agree and their sum bounds the distance.

One may lift **the whole old flag simultaneously** using $g=1$, $q=d$, a single $W$ and nested products (first $d-r$ factors in one ordering). Their ranges are nested. To correct ranks, refine that chain to an invariant complete flag by triangularizing each successive quotient, then choose the desired ranks. Each original range is still in the chain, hence each adjustment is nested with the range being adjusted. The estimates hold for each cut with the same sequence of corrected flags.

### Stronger statement: no rank adjustments, and compatibility with other words

In fact the Schur adjustments just discussed are unnecessary. For $h>0$ and a product $A$ with $p$ factors, its range **equals** the kernel of the complementary product $B$, and is a graph over $q-p$ whole copies. To see this identify a tuple of vectors with a vector polynomial in $z$ of degree $<q$ by mapping $z^jv$ to $h^jv$ in slot $j$. In this identification $W$ is multiplication by $z$ modulo $z^q-S^d$, and $A(z),B(z)$ have scalar nonzero leading coefficients and commute as operator polynomials. Modulo $z^q-S^d$, divide an arbitrary input by $B(z)$ before applying $A(z)$. The resulting range consists exactly of the ordinary products $A(z)v(z)$ with $\deg v<q-p$. Conversely $B(z)u(z)$ divisible by $z^q-S^d$ implies $u(z)$ divisible by $A(z)$ by cancellation of $B(z)$ (its leading coefficient is a nonzero scalar). The top $q-p$ coefficients in $A(z)v(z)$ determine the coefficients of $v$ by a triangular invertible map. Thus the range is closed, has the prescribed rank and is preserved by every repeated operator commuting with $S$. In particular the lift does not require breaking any such simultaneous unitary symmetries. This proof works for bounded operators on an arbitrary Hilbert space; over a unital operator C*-algebra containing $S$ the graph projection belongs to its $q$-by-$q$ matrices by the formula $F(F^*F)^{-1}F^*$ for a column graph map $F$. Its normalized trace for every tracial state is $(q-p)/q$ by cyclicity. These are simultaneous assertions, not a different projection selected for each symmetry or trace.

## A check on the actual source tower

The paper's own choice inequalities suffice for a nonreducing invariant projection after a single fixed amplification of the **limit**, not just of a truncation. This illustrates why the tracial obstruction cannot be read off from the pure-state theorem. Let $d=D_1\ge3$. The first nonzero block $T_1=cJ_d$ is a forward shift of weight $0<c\le1/2$: in the first step $t=0$, $d_{\rm old}=1$, $y$ is a scalar times the forward shift, and $S=\epsilon y$. Write $J$ for this shift of weight one repeated under the unital inclusions, $T$ for the norm limit in the inductive limit C*-algebra, $H=T/c$. Using $A=J_d^{d-1}$ in the paper's definition of $L_1$ gives $L_1\ge (d-2)c^{-(d-1)}$. Since $24L_1\tau_2\le 2^{-4}$ and $\|T-T_1\|\le2\tau_2$,

$$s=\|H-J\|\le c^{d-2}/[192(d-2)]\le 2^{-d}/[48(d-2)],\qquad
\|H^d\|\le ds(1+s)^{d-1}\le 2^{-d}.$$

For the last bound use $d/(d-2)\le3$ and $(1+s)^{d-1}\le\exp(ds)<2$. Use $q=d$, $h=1/2$, $H$ in place of $S$ in the companion. Then $\|W\|\le1/2$. The projection $Q$ onto $\ker(H-W)$ has normalized trace $1/d$ by the graph calculation. It is invariant for the repeated $T$. It is **not** a reducing projection: $\|JQ\|\le1/2+s=:a<0.51$. For each unit vector $v$ in its range, $\|J^*v\|^2\ge1-a^2$ (its last slot alone has squared norm at least $1-a^2$) and $\|QJ^*v\|\le a$. Therefore

$$\|(1-Q)H^*v\|\ge\sqrt{1-2a^2}-s>0.66.$$

All statements also hold in the finite towers with the same $d$, using their finite truncations in place of $T$. In particular the invariant cuts are not just an added multiplicity space on which the original operator acts independently. There is no contradiction with the Lean statement, which concerns one unamplified representation. This calculation does not produce a projection in the unamplified tracial algebra.

## A quantitative residual obstruction that survives arbitrary multiplicity

One can partly close the amplification loophole if the cut must be approximately independent of the added multiplicity. The accuracy needed is important. Consider the smallest two-by-two connector example, writing $L=E_{12}$ on two slots (reverse their order if needed),

$$S_e=\begin{pmatrix}0&eL\\I&0\end{pmatrix},\quad P=\begin{pmatrix}0&0\\0&I\end{pmatrix},\qquad 0<e\le1.$$

Repeat both on any multiplicity $k$. Put $E=\mathrm{id}_{4}\otimes\mathrm{tr}_k$ identifying its output with the repeated matrix, and for any orthogonal projection $Q$ put

$$b=\|Q-P\|_2,\qquad v=\|Q-EQ\|_2,\qquad u=\|(1-Q)S_eQ\|_2.$$

There is an absolute $c>0$ such that for $b\le 1/16$,

$$\boxed{\displaystyle u+v^2\ \ge\ c\min(e,e^3/b^4).} \tag{3}$$

The second term in the minimum is interpreted as infinite if $b=0$. This controls a stronger notion of invariance than a single operator flag, but needs no fixed family of expanders: the mean **squared** commutator with all multiplicity unitaries is exactly $2v^2$ by averaging conjugations.

**Quadratic averaging loss.** Put $p=EQ$, $Y=Q-p$. Then $p-p^2=E(Y^2)$ and $(1-p)S_ep=E((1-Q)S_eQ)+E(YS_eY)$. Thus on the four-dimensional base, using normalized trace norm and $\|S_e\|=1$,

$$\|p-p^2\|\le4v^2,\qquad \|(1-p)S_ep\|\le 2u+4v^2.$$

Indeed the trace norm of the second covariance is at most $v^2$ by Cauchy–Schwarz and trace-norm contractivity of the conditional expectation. Rounding $p$ at $1/2$ gives a projection $F$ with $\|F-p\|\le8v^2$. Hence $\|(1-F)S_eF\|\le2u+20v^2$ and $\|F-P\|\le 2b+8b^2<1/4$ since $v\le b$. Its range is a graph $(Xz,z)$ with $X\in M_2$ and $\|X\|\le 4b$ (project onto the bottom coordinate, using the bound on the top). Applying $[I,-X]$ to $S_e[X;I]$ gives

$$a:=\|X^2-eL\|\le(1+\|X\|^2)(2u+20v^2).$$

If $a\ge e/2$ this suffices. Otherwise $|(X^2)_{12}|=|X_{12}\operatorname{Tr} X|\ge e/2$, with ordinary trace. Since $L^2=0$, $\|X^4\|\le 2ea+a^2\le3ea$, so each eigenvalue of $X$ has modulus at most $(3ea)^{1/4}$. Consequently $e/2\le8b(3ea)^{1/4}$, proving (3).

**The two scales are real.** The old projection has $b=v=0$ and $u=O(e)$. For $\sqrt e\le B\ll1$ take the repeated graph of

$$X=\begin{pmatrix}t&B\\-t^2/B&t\end{pmatrix},\qquad t=e/(2B).$$

Then $v=0$, $b\asymp B$, $X^2=eL-e^3 E_{21}/(4B^4)$ and $u\le e^3/(4B^4)$, by comparing the image of each graph vector to the graph vector with the same lower coordinate. Thus the power in (3) is sharp for the invariance error even without multiplicity. Meanwhile, with multiplicity two one can take the graph of $X=\sqrt e\left(\begin{smallmatrix}0&L\\I&0\end{smallmatrix}\right)$ in the multiplicity coordinates, so $X^2=e(L\otimes I_2)$ up to ordering, $u=0$, $b=O(\sqrt e)$ and $v^2=O(e)$. In particular an unscaled $o(1)$ requirement for independence of extra copies would miss the exact lift.

## What would be needed for the marked-word problem

Here is a precise conditional use, and why replacing the condition by fixed-word commutations fails. Add two free letters to a candidate presentation, leaving the mark unchanged. It suffices to treat sequences of approximate representations in which the generated matrices act irreducibly: one can give the added letters simple spectrum and a matrix with no zero entries in that eigenbasis, in every size. One can even require the original tuples to act irreducibly if there are two original generators, by arbitrarily small perturbations making the first simple and all entries of the second nonzero in its eigenbasis. All fixed word errors then change by $o(1)$.

Suppose for a nonidentity mark from every irreducible sequence detecting it (defects tending to zero, marked distance above one, sizes $k$) one could pass to a subsequence and choose $e\downarrow0$ and a cut in four copies with $b=O(\sqrt e)$, $u=o(e)$, and

$$\int_{K}\|[Q,I_4\otimes V]\|_2^2\,dV=o(e),$$

where $K$ is the compact closure of the generated group in each size, with normalized Haar measure. This would suffice for `cross84.md`: irreducibility gives the same expectation $E$ by averaging over $K$ (the integral commutes with the generators, so each base entry averages to a scalar with unchanged trace). Then (3) contradicts the estimates. This criterion is deliberately about the **whole compact closure at each size**, not averaging over a presentation-dependent bounded set of words. There is no assumption or use of a spectral gap. I do not know how to supply this construction from a presentation.

Indeed the exact graph in multiplicity two above commutes with every matrix repeated on that multiplicity. Double any tuple of approximate representations and then perturb the doubled tuple by an arbitrarily small operator-norm amount to make it irreducible, as above. Use the graph on the doubling coordinate, tensor the identity on the original size. The cut still has $u=0$ and $b=O(\sqrt e)$; its commutators with the perturbed generators are $O(\sqrt e)$ times the perturbation size in HS norm, by subtracting $P$, which commutes exactly. These can be made arbitrarily small even simultaneously for all words up to any preassigned finite length in each size by telescoping. Yet the compact average is bounded below by a constant times $e$ by (3). Thus even postselecting exact irreducibility does not bridge the gap.

Finally (3) itself just uses a four-dimensional partial trace and works equally with a finite tracial von Neumann algebra as the second factor. It cannot replace a genuinely matrix-only step: that step would have to be the production of the cut with the strong independence estimate, not the subsequent contradiction. The suffix argument and the graph calculation rule out the naive alternatives of taking a Schur cut without controlling its position, or taking a nearby invariant cut after amplification without controlling its dependence on the new copies. No presentation with the required invisible nonidentity word results here.
