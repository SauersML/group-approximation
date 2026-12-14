# Two tapes: exponentially many low directions, and a density obstruction

Research note for Cairn. **Partial result, not nonhyperlinearity.** No Property (T). I use the geometry of `two-tapes-non-mf.md`. Errors on original matrices are normalized Hilbert–Schmidt. There is a dimension obstruction stronger than merely getting arbitrarily many directions as defect decreases. Conversely the literal positive-fraction goal fails in any hypothetical regular-trace models, even with arbitrary auxiliary tensor actions.

## Result

Fix a finite presentation of ordinary Brin $2V$, and fixed word lifts for the internal half-rectangle group $K$, generators $S$, and three-cycle $b$ of the two-tape construction. On $H=M_d$ use normalized trace inner product. Let $C_s$ act by conjugation by the matrix for $s$ and $L=\sum_{s\in S}(C_s-I)^*(C_s-I)$. For every $\beta>0$ there exist $c,C,\delta_0>0$ such that

$$\max_{r\text{ relator}}\|r-I\|_2\le\delta,\qquad \|b-I\|_2\ge\beta,\qquad 0<\delta<\delta_0
 \quad\Longrightarrow\quad
 \operatorname{rank}1_{[0,C\delta^2]}(L)\ge \exp(c/\delta^2).$$

In particular $\log d\gtrsim_\beta\delta^{-2}$. By simplicity one can replace the mark by a separated fixed generator at a change of constants and for small enough defect. This is a space of dimension $d^2$; the result is **not** a lower bound on relative rank. A binary ensemble of matrix contractions gains entropy from one readable bit at each step. Fixed polynomial smoothing loses only $O(\delta^2)$ of squared norm per step. Counting inside the span reached so far avoids paying $\log d$ for early losses.

## One-step contraction on bounded matrices

Write $E(X)=\sqrt{\langle X,LX\rangle}$. Fix a depth $m$ with $D/\sqrt N<1$ as in the geometric argument: $N=2^m$ disjoint internal copies $a_i$, permuted by internal words, with diagonal words $B_s$ of squared lengths summing to $D^2$. Use word lifts in $S$ for copies and diagonals. Copy 0 is implemented by conjugation with the ambient $t^m$; denote its implementing conjugation on $H$ by $U$. Put $A_{is}=\operatorname{Ad}(a_i(s))$, $d_i=(A_{is}-I)_s$, $L_i=d_i^*d_i$. For a large fixed integer $p$ set

$$R_i=(I-L_i/(4|S|))^p.$$

This is a positive Hilbert space contraction and a convex combination of conjugations, hence preserves the operator-norm unit ball. Also $\|d_i R_i\|_{H\to H^{|S|}}\le \epsilon_p\to0$ by scalar spectral calculus. For every $\|X\|_\infty\le1$,

$$\|d_0R_0 X\|\le \kappa E(X)+C_p\delta,\qquad
 0\le\|X\|_2^2-\|R_0X\|_2^2\le C_p E(X)^2,\qquad \kappa<1. \tag{1}$$

For the second estimate use $1-(1-u)^{2p}\le2pu$ and $\|d_i X\|\le C E(X)$ by telescoping literal $S$-words.

For the first estimate set $y_i=d_iR_i X$, $e=E(X)$. All fixed word identities cost $O(\delta)$ on contractions: telescope in the presentation and apply the ideal inequality on both sides of conjugation. Polynomial expansions with $p$ fixed consequently cost $O_p(\delta)$, including intertwining identities for $d_i R_i$. For a copy permutation intertwiner $W$ replace $WX$ by $X$ after applying $d_j R_j$ at cost $O(\epsilon_p e)$ with coefficient independent of $p$. Thus norms of $y_i$ agree to $O(\epsilon_p e)+O_p(\delta)$; likewise each generator of a different copy fixes $y_i$ to that accuracy. Each $y_i$ and $d_i X$ has norm $O(e)$ independently of $p$, and their $s$ components are odd under $A_{is}$ to $O(\delta)$ by involutivity. Put $Y=\sum y_i$, $Z=((\operatorname{Ad}(B_s)-I)X)_s$. Pair odd components against almost fixed ones and telescope each diagonal with copy $i$ last when pairing with $y_i$. This gives

$$\big|\|Y\|^2-\sum_i\|y_i\|^2\big| +
 \big|\langle Y,Z\rangle-\sum_i\langle y_i,d_i X\rangle\big|
 \le C\epsilon_p e^2+C_p\delta e.$$

Each preceding factor moved to the first argument has the stated invariance error against a displacement of size $O(e)$; the identity replacing the diagonal itself costs $O(\delta)$ against $O(e)$. Since $0\le R_i\le I$ commutes with $L_i$, $\Re\langle y_i,d_iX\rangle\ge\|y_i\|^2$. Apply $2\Re\langle Y,Z\rangle\le\|Y\|^2+D^2e^2$ and compare norms to obtain $N\|y_0\|^2\le(D^2+C\epsilon_p)e^2+C_p\delta e$. Choose $p$ once and absorb the mixed term by Young inequality. This proves (1). No estimate on unbounded HS unit vectors was used.

## Branching and reading one bit

Write $B$ for the unitary lift of $b$, and $h\in S$ for its inverting involution. Both are internal; $b$ commutes with copy 0. Define two linear maps on $H$ by

$$T_j X=U^*(B^j R_0 X),\qquad j=0,1.$$

Multiplication is on the **left only**. Both maps preserve the operator-norm unit ball. The copy identity, commutation with $b$, and (1) show $E(T_jX)\le\kappa E(X)+C_1\delta$ there. Starting at $I$, every binary path therefore has $E(X)\le A\delta$ with $A=C_1/(1-\kappa)$, and squared HS norm at least $1-Jn\delta^2$ after $n$ steps for fixed $J>0$. These estimates apply indefinitely without expanding accumulated words.

Let $Y=R_0X$ just before the last bit. Then $\|Y-X\|_2\le O(\delta)$ by (1) and positivity, and $\|(C_h-I)Y\|_2=O(\delta)$. On the other branch

$$\|(C_h-I)BY\|_2\ge\|(B^{-1}-B)Y\|_2-O(\delta).$$

Here $\|B^{-1}-B\|_2=\|I-B^2\|_2\ge\beta-O(\delta)$ since $B^3\approx I$. For contractions $Y$, the squared norm of $MY$ is at least $\|M\|_2^2-\|M\|_\infty^2(1-\|Y\|_2^2)$ by tracing against $I-YY^*$. Thus for $n\le a/\delta^2$ with $a$ sufficiently small in terms of $J,\beta$, the last display is at least $\beta/2$. Undo $U^*$ and measure the effect $(C_h-I)^*(C_h-I)/4$. It distinguishes branches with a fixed gap, uniformly over past paths. We do not need an exactly odd unitary in the disjoint group algebra.

## Entropy accounting

Let $P_n=\mathbb E |X\rangle\langle X|$ on $H$ with fair independent bits to depth $n$, and $s_n=\operatorname{Tr}_H P_n$, using ordinary trace on operators on $H$. Write $F(P)=-\operatorname{Tr}_H P\log P$. Before the last bit the ensemble operator is $Q=R_0 P_{n-1}R_0$, of trace $s_n\ge1-Jn\delta^2$. Its two unitary images $Q_j$ on $H$ have mean $P_n$. For trace-one states $Q_j/s_n$ the measurement gap is at least a constant $g>0$ by the preceding paragraph. Hence

$$F(P_n)\ge F(Q)+\gamma$$

for fixed $\gamma>0$ and all $n\le a/\delta^2$. Indeed the entropy gap after normalization equals mean quantum relative entropy to the mixture; by data processing to the binary measurement and classical Pinsker it is at least $g^2/2$ in nats. Multiply by $s_n\ge1/2$.

Ordered eigenvalues of $Q$ are pointwise no larger than those of $P_{n-1}$ by singular value contraction. For $f(x)=-x\log x$, $f(x+y)\le f(x)+f(y)$. Apply this to ordered losses whose sum $\ell=s_{n-1}-s_n$ is at most $J\delta^2$ and whose number is at most $2^{n-1}$. Jensen gives

$$ F(P_{n-1})-F(Q)\le \ell\log(2^{n-1}/\ell)\le Ja\log 2+o(1).$$

Shrink $a$ further to get $F(P_n)\ge n\gamma/2$. At $n=\lfloor a/\delta^2\rfloor$ the normalized state $P_n/s_n$ has entropy at least $n\gamma/2-\log 2$. Its mean $L$-energy is at most $2A^2\delta^2$. In the path span of dimension at most $2^n$, spectrally cut the **compression** of $L$ at $C\delta^2$. The upper part has mass $q\le2A^2/C$. If the lower part has rank $k$, pinching to the two blocks bounds the entropy above by $\log 2+\log k+qn\log 2$. Choose $C$ large; this forces $\log k\gtrsim n$. Min–max gives the same rank lower bound for the full cutoff. This finishes the claim.

## Density barrier and limits of the other approaches

Suppose regular-trace microstates exist, indexed by $n$. Even tensoring the original action on $\mathbb C^{d_n}$ with **any** auxiliary unitary tuple $V_{s,n}$ on $\mathbb C^{k_n}$, with no relation or size assumptions on that tuple, leaves a vanishing fraction of low eigenvalues below a fixed positive threshold. Indeed put $W_s=u_{s,n}\otimes V_{s,n}$ and $P=I-\sum_s(W_s-I)^*(W_s-I)/(4|S|)$. For every fixed $j$,

$$\limsup_n\operatorname{tr}_{d_n k_n} P^j\le \Pr(\text{lazy walk on }K\text{ returns at time }j)\le\rho^j,\qquad\rho<1.$$

Expand the positive-coefficient walk: nonreturning words have first trace tending to zero and second trace bounded by one. The return bound is the ordinary regular spectral radius criterion for nonamenability: $K$ contains a free pair (already in $V$, by prefix ping-pong: map the complement of a repelling cylinder onto an attracting cylinder by a prefix table and vice versa for the inverse, with four disjoint proper cylinders for the two pairs, leaving a base point outside all four). Thus for any $\rho<r<1$ the limiting upper fraction above $r$ is bounded by $(\rho/r)^j$ for every $j$, hence zero. In particular the adjoint tuple, arbitrary tensor powers with one original factor, trivial multiplicities, and rectangular left-right models all have this barrier. This is a conditional statement, not an impossibility proof of deriving a contradiction from geometry. One would need input beyond the regular moment limits. It does not apply directly to restricting to a vanishing sector with its own normalized trace. Even without nonamenability, letting the cutoff tend to zero only requires an infinite walk group.

* **Multipliers and invariant tensors.** $I$ is a perfect HS witness but occupies one dimension. A globally invariant ancillary leg multiplies its dimension and the ambient dimension equally. Left-only multipliers do branch, as above; turning the whole copy of $M_d$ into low directions contradicts the moment bound. More concretely, for a full HS orthonormal basis $X_i$ the mean squared displacement by conjugation by $u$ is $2-2|\operatorname{tr}_d u|^2$, not small. A corner selected by an invariant tensor needs separate control of errors relative to its trace.
* **Averaging the entire low space.** For an orthonormal family of matrices $X_i$ of size $q$, the mean squared error from left multiplication by $D$ is $\operatorname{tr}_d(D^*D\,q^{-1}\sum_i X_iX_i^*)$. The density in this formula need not be bounded: a full $k$-corner gives $(d/k)P_k$. To see how singular even the actual low projector can become conditionally on regular models, adjoin a trivial block of size $k=o(d)$ but $k^2$ much larger than the original low rank at a fixed small threshold. The mixed blocks have low rank $o(dk)$ by the same moment argument for the original action alone; take $k$ also much larger than its low rank. Then the trivial corner dominates the enlarged low projector while preserving limiting traces and defects. One can discard this particular added block, but a general flatness lemma for unmodified low projectors is untenable.
* **Stationary recycling.** Averaging the two branch maps on densities has a trace deficit. Replacing the lost mass by the initial vector can cost entropy of order $\ell\log(d^2)$ per step. For example, losing $\ell$ uniformly distributed over $M$ directions and resetting to one direction can remove $\ell\log M$ in entropy even with unchanged remaining spectrum on an orthogonal block. Small trace loss alone cannot give a dimension-free entropy estimate. Normalizing each path instead sacrifices the uniform operator-norm bound that made the HS identities usable. Keeping every random conjugation separately, rather than smoothing the vector, does not give (1): averaging squared displacements does not implement squared displacement of the average.

The construction therefore controls a time window of order $\delta^{-2}$, not arbitrary time at fixed defect. It leaves open whether a different recycling argument exploits the specific overlapping internal and ambient copies of $2V$ to prevent the entropy loss, or a trace on a smaller sector admits simultaneous error control and an angle reversal.
