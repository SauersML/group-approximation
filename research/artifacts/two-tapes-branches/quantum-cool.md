# Cooling bistochastic Kraus lists by reverse defect paths

Partial hyperlinear extension of `two-tapes-atom-game.md`, §§2–3,6. The chart-product step works with **exact** bistochasticity, in arbitrary dimension and alphabet, including for nonsymmetric channels. A buffer between relator precision and the admissibility budget absorbs a final Lipschitz loss. This is not by itself a quantum minimax lemma or a proof of nonhyperlinearity.

## Setup and result

Use the manuscript's actual two halves $K,J$ of Brin $2V$, involutive $S$, mirrored list and cheap words. In unitary lifts let $\delta$ bound normalized HS relator errors. Group words act by simultaneous conjugation on lists. Put

$$ |X|^2=\sum_a\tau(X_a^*X_a),\qquad E_A(X)^2=\sum_{s\in S_A}|sX-X|^2 $$

with normalized trace $\tau$. Call a Kraus list sub-bistochastic if $\sum X_a^*X_a,\sum X_a X_a^*\le I$; equality on both sides is bistochasticity. $XY=(X_aY_b)_{ab}$ in the specified order. This product preserves each class, and left or right multiplication by a sub-bistochastic list is contractive in list HS, isometric for a bistochastic list. Thus $E_A(XY)\le E_A(X)+E_A(Y)$. We allow zero padding, isometric changes of Kraus labels and countable lists (which compress to at most $d^2$ entries in dimension $d$ by taking a basis of the span of the $d^2$ coefficient vectors). Such changes preserve energy and both marginals; compare lists in a common enlargement *before* compression.

For any sufficiently small fixed $0<\eta<1/2$ there are $m,k$ and fixed $p_i=q_i U_A^k$ for each orientation $(A,D)=(K,J),(J,K)$ as in §6, such that for every sufficiently small $\delta$ the following holds. Define good lists for $A$ by bistochasticity and $E_A\le\alpha$, where $\alpha=\sqrt\delta$ (or any positive $\alpha\to0$ with $\delta=o(\alpha)$). For any $i$ and any three good $A$-lists $X_j$, $j\ne i$, the pullback

$$p_i^{-1}\left(\prod_{j\ne i}p_jX_j\right)$$

is within $\sqrt{2\eta}+O(\alpha+k\delta)$ in list HS of a good $D$-list. Order is arbitrary but fixed. Identity factors are allowed. The choice is independent of $X_i$. Also a fixed good $A$ probe, involving just a marked element in $D$, has a commutator witness against $p_4^{-1}p_2X_2$ for **every** good $A$-list $X_2$, assuming regular trace microstates. See below for precise strength.

## Linear cooling survives with no alphabet loss

Fixed word identities cost $O(\delta)$ on a sub-bistochastic list, since for all matrices $H$,

$$ |HX|,|XH|\le\|H\|_2.$$

This uses both marginal bounds, not a separate estimate on each coordinate. A convex combination of conjugates of $X$ is again sub-bistochastic, by convexity of both row and column operator balls. Therefore all estimates of manuscript §2 apply on the direct sum of HS spaces: the smoothed inputs remain bounded, word replacement in the polynomial is on the original list, and Hilbert spectral calculus applies to the direct sum. In particular the same $D_{\rm length}^2=O(m^2)$ against $N=2^m$ (the baker row identity) and then large fixed $p$ give

$$ E_A(U_A R_A X)\le \kappa E_A(X)+C\delta,\quad |R_A X-X|^2\le |X|^2-|R_A X|^2\le C E_A(X)^2,$$

for fixed $\kappa<1/32$. Here $U_K=T^{-1}, U_J=T$, $T=t^m$, with inverse lifts chosen literally, and $R_A$ is the §2 convex averaging polynomial for copy zero (mirrored for $J$). Choose the same $m$ large for both. Left multiplication after $R_A$ by a fixed unitary commuting in the group with that copy also works before $U_A$: the additional commutator error on the list costs $O(\delta)$ by the displayed ideal estimates. For the subsequent argument use no multiplier.

Write $L_A=U_A R_A$. Iterating *without* restoration gives, uniformly in $n$,

$$ E_A(L_A^n X)\le\kappa^n E_A(X)+C_0\delta,\quad |L_A^nX-U_A^nX|\le C_1(E_A(X)+n\delta),$$
$$0\le |X|^2-|L_A^nX|^2\le C_2(E_A(X)^2+n\delta^2).$$

Indeed sum the one-step estimates, using $(a+b)^2\le2a^2+2b^2$ for the last. Literal powers only; no error on growing word substitutions.

## Restoring both marginals, not just the trace

Given any sub-bistochastic $Z$, put $r=\sqrt{1-\eta}$, $Y=rZ$,

$$P=I-\sum Y_a^*Y_a,\qquad Q=I-\sum Y_aY_a^*,\qquad P,Q\ge\eta I.$$

Use the list $\mathcal C_\eta(Z)$ consisting of $Y$ and the following new blocks for $n=0,1,\ldots$ (empty product included):

$$ W_n=Q^{1/2}(Y^*)^n P^{1/2},$$

where powers are independent list products of the adjoint entries. Set $\Phi(H)=\sum Y_a H Y_a^*$, $\Psi(H)=\sum Y_a^* H Y_a$. The sum of $W_n^* W_n$ over its entries is $P^{1/2}\Phi^n(Q)P^{1/2}$, and the other marginal is $Q^{1/2}\Psi^n(P)Q^{1/2}$. Since $Q=I-\Phi(I)$, $P=I-\Psi(I)$ and both maps contract operator norm on positives by $r^2$, summing telescopes to exactly $P$ and $Q$. Thus $\mathcal C_\eta$ is bistochastic. Its squared distance to the zero-padded $Z$ is

$$ (1-r)^2|Z|^2+1-r^2|Z|^2\le 1-|Z|^2+2\eta.$$

This construction is equivariant for conjugation. For sub-bistochastic $Z,Z'$ each of $P,Q$ changes by at most $2|Z-Z'|$ in normalized HS, by contracting a row or column against a list difference, then telescoping. Taking square roots costs at most $1/(2\sqrt\eta)$ by the Sylvester equation (diagonalize the two roots on opposite sides). The list products of $Y^*$ contract by $r$ per factor. Consequently

$$ |W_n-W_n'|\le (2/\sqrt\eta+n)r^n |Z-Z'|.$$

Summing squares, using $\sum n^2 r^{2n}\le2/\eta^3$, gives a Lipschitz bound $L_\eta\le\sqrt{1+8/\eta^2+4/\eta^3}\le4\eta^{-3/2}$, hence $E_A(\mathcal C_\eta Z)\le L_\eta E_A(Z)$. This is a one-time cost, not paid at every cooling step. Compression, if desired, is after this estimate; to compare with a given padded reference, compress both jointly or keep the added blocks separate.

## Four charts with the precision buffer

Pick four fixed charts $q_i$ taking the carrier of $D$ into pairwise disjoint clopens by prefix matching. For $j\ne i$ we have $q_j^{-1}q_iD q_i^{-1}q_j\subset A$. Hence on sub-bistochastic lists

$$ E_D(q_i^{-1}q_j X)\le C_q(E_A(X)+\delta)$$

by fixed-word telescoping. Form $Z$ by first taking $L_A^k X_j$, applying the relative charts, multiplying in order, then applying $L_D^k$. This last step approximates the conjugation by $U_A^{-k}$ literally. For some constant $C_3$ independent of $k,\eta,\alpha$,

$$ E_D(Z)\le C_3(\kappa^{2k}\alpha+\delta),\qquad 1-|Z|^2\le C_3(\alpha^2+k\delta^2)\quad(k\ge1).$$

For the latter use $1-|XY|^2\le(1-|X|^2)+(1-|Y|^2)$, by taking the trace of the product of $\sum X_a^*X_a$ and $\sum Y_bY_b^*$. The comparison distance to the requested pullback is $O(\alpha+k\delta)$ by the drift bound and product contractivity. Crucially none of these comparison errors is fed into the energy bound. Choose $k$ so $L_\eta C_3\kappa^{2k}\le1/2$, then $\delta/\alpha$ so $L_\eta C_3\delta\le\alpha/2$. Now $\mathcal C_\eta Z$ proves the assertion. For a single limiting scheme one may also take $\alpha=\sqrt\delta$, $\eta=\delta^{1/4}$, $k=O(\log(1/\delta))$ meeting the first inequality. Only the *cooled* comparisons, not telescoping a growing chart word, should then be used. The same bounds apply for any fixed number of factors, including adjoints or repetitions of lists at the other charts, changing $C_3$ accordingly.

## Reader witness (not a claim of classical prediction)

Let $b_D,h_D$ be the manuscript's mark and inverter in $D$, and let $B,H$ be lifts. The mirrored mark is conjugate to the original by a fixed finite prefix permutation. If $\tau(B)=o(1)$ and $B^3=I+O_2(\delta)$ then $\|HBH^*-B\|_2=\sqrt2+o(1)$, using $h_D b_D h_D^{-1}=b_D^{-1}$. Put $V=(I,B)/\sqrt2$. It is good for $A$ by disjoint support, and $|HVH^*-V|=1+o(1)$, where the expression means entrywise conjugation. In contrast $Z_0=p_4^{-1}p_2X_2$ is moved by $H$ by at most $O(\alpha+k\delta)$: apply the four-chart argument with identities in the other slots **before completion**, and compare with $Z$. In common coordinates the reader is $p_4 H p_4^{-1}$. In particular the side channel $\Phi_{Z_0}$ approximately fixes $H$ in HS by telescoping, whereas $\Phi_V(H)=(H+BHB^*)/2$ differs from $H$ by $1/\sqrt2+o(1)$. The same separation holds from any bounded-length products of the side and its adjoint. Equivalently the normalized Choi state of the side has expectation $1-o(1)$ on the Hermitian part of $H\otimes\overline H$, whereas the probe has expectation $1/2+o(1)$ (vectorization with left factor the output). No local-cell repair is needed for this witness. **However** an arbitrary quantum predictor may not respect this test. A game has to prove that its notion of approximate prediction transfers a reader estimate, or use an appropriate different notion.

## Failed or insufficient routes

* Polar completion of one contraction is cheap in HS if lost mass is tiny, but may put the full original boundary scale back on kernels with incompatible reader action. For a general list the column polar factor also need not have row marginal $I$.
* A single square-root defect Kraus works for equal marginal defects, not for generic products. Even for equal defects, square root has no uniform Lipschitz constant at zero. Coupling defects by arbitrary matrix units weighted by their eigenvalues restores marginals but can destroy reader invariance even when both defects are scalar. Reverse paths use only the list and functional calculus.
* Paying a fixed attenuation every step would give a nonvanishing accumulated distortion over long cooling. Restoring only once avoids this. Taking $\eta\to0$ with admissible energy exactly the relator scale would also invalidate the argument unless the additive constant improved. The intermediate budget is essential to the estimates given here.
* Products of Kraus lists are not joint classical labels. Size-biased Choi spectra alone need not be stochastically ordered under further bistochastic action: averaging $(.9,.1)$ to $(.5,.5)$ increases the chance to exceed $.2$ while decreasing the chance to exceed $.8$. Convex trace comparisons survive but do not immediately yield a reader estimate. The quantum analogue of §7 remains a separate issue.
