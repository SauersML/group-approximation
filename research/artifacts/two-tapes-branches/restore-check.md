# Audit of cooling, completion and the self-adjoint race interface

I find no obstruction in these steps of `quantum-cool.md` and `quantum-race.md`. In fact **the race application can omit reverse paths altogether**: symmetrize the sub-bistochastic approximation of the *whole* self-adjoint target before restoring, then one square-root defect suffices. The reverse paths also work as written and give the stronger nonsymmetric version. This is a check of the stated interfaces, not a formal verification of the nonhyperlinearity claim.

## 1. Inputs on which smoothing is legal

Denote the column and row marginals of a list by $C_X=\sum X_a^*X_a$ and $D_X=\sum X_a X_a^*$, and write $|X|^2=\tau(C_X)$ with normalized trace. If $C_X,D_X\le I$ then

$$|HX|^2=\tau(H^*H D_X),\qquad |XH|^2=\tau(HH^* C_X).$$

Thus for unitaries $V,W$, $|VXV^*-WXW^*|\le2\|V-W\|_2$ on this class. Bounding the norm of each entry separately and summing individual word errors would **not** justify the claim. The class is convex by the row and column operator balls; it is closed under unitary conjugation and entrywise adjoints. For independent-index product lists $|XY|^2=\tau(C_X D_Y)$ even for arbitrary finite lists. Each outer factor with both marginals at most $r^2 I$ therefore costs at most $r$ in list norm; equality holds for $r$ times a bistochastic list. Products preserve sub-bistochasticity by iterating the positive maps defining the marginals. These proofs also apply to countable lists by monotone summation in finite matrix dimension.

Here is a recheck of the only smoothing input required from `two-tapes-atom-game.md` §§1–2. Use literal words in the half generators for all copies and intertwiners, including inverse letters, and a positive upper bound $\delta$ on the normalized HS relator errors. Equal fixed group words have $O(\delta)$ HS discrepancy by the normal closure argument. Let $e=E_A(X)$. A literal word of length $l$ moves $X$ by at most $le$, with no error term. The baker formula gives $D_{\rm length}^2=O(m^2)$: refine the input second and output first depths to common depths separately. Storing the first $m$ bits after the input second prefix, applying the generator, and recovering them inside the corresponding output rectangle works since those prefixes are read intact. Moving the recovered bits across the common output first depth by the last two rotations needs no common output second depth. Thus only powers of fixed maps and a fixed generator are used, and the number of copies is $2^m$. Complementing the entire first tape exchanges halves, sends $t$ to $t^{-1}$ and preserves the identities. There is no need for a lift of that external automorphism.

On the direct sum of list HS spaces, use the notation $A_{is},d_i,L_i,R_i$ of §2 and $y_i=d_iR_i X$, $z_i=d_iX$. Each $R_i$ is a convex average of conjugations and preserves the class. The estimate $\|d_iR_i\|\le\epsilon_p\to0$ is a genuine Hilbert operator bound; it does not use approximate group identities. Conversely, the error in $W d_iR_i X-d_jR_j W X$ for an intertwiner is bounded by expanding the fixed polynomial and making fixed word replacements **only on the original list**. Hence

$$\|W y_i-y_j\|\le C_{m,p}\delta+C_m\epsilon_p e=:b.$$

The same estimate holds for $j=i$ and $W$ a generator of a different copy. Involutivity costs $O_m(\delta)$ on $X$ and $R_iX$, giving approximate oddness of $z_{is},y_{is}$ under $A_{is}$. No oddness estimate is applied to an unbounded test vector. For $i\ne j$, pair $y_{is}$ with $z_{js}$ or $y_{js}$ using $A_{js}$; the former vector is almost fixed, the latter almost odd. The pairing has magnitude $O_m(e(b+\delta))$, since all these vectors are $O_m(e)$ uniformly in $p$.

For each pairing with a cheap diagonal displacement, arrange its copy product with the paired copy rightmost. The displacement telescopes with preceding prefixes, none involving this copy. Moving those prefixes onto $y_{is}$ costs at most $2^m b$ in norm before pairing with each $z_{js}$. The replacement of the diagonal word on $X$ itself costs $O_m(\delta)$ before pairing with $y_{is}$. Thus if $P=\sum_i\|y_i\|^2$, $Y_*=\sum_i y_i$ and $Z_*$ is the tuple of cheap diagonal displacements, one gets

$$\|Y_*\|^2=P+O_m(e(b+\delta)),\quad P=2^m\|y_0\|^2+O_m(eb),\quad \Re\langle Y_*,Z_*\rangle\ge P-O_m(e(b+\delta)).$$

The last inequality uses $R_i\ge R_i^2$ commuting with $L_i$. Since $\|Z_*\|\le D_{\rm length} e$, this recovers the manuscript estimate on $2^m\|y_0\|^2$. Choosing $m$, then $p$, then applying Young's inequality works for arbitrarily small $e$, including $e=0$. Intertwining copy zero with the half generators costs another $O(\delta)$ on $R_0X$. Finally $1-(1-x/M)^{2p}\le 2px/M$ for $x\in[0,M]$ gives the needed squared norm loss. All constants are independent of the number of labels, including in the intertwiner estimate. Neither permutation rounding nor the optional left multiplier is used.

## 2. Reverse defect paths checked in both orders

Put $r^2=1-\eta$, $Y=rZ$, $P=I-C_Y$, $Q=I-D_Y$, $\Phi(H)=\sum Y_a H Y_a^*$, $\Psi(H)=\sum Y_a^* H Y_a$. In the proposed $W_n=Q^{1/2}(Y^*)^n P^{1/2}$, $Y^*$ means the entrywise adjoint list and every occurrence has its own index. Contracting the innermost pair in $W_n^*W_n$ gives $\Phi(Q)$ for one step, not $\Psi(Q)$. Thus

$$\sum_{n=0}^N C_{W_n}=P^{1/2}(I-\Phi^{N+1}(I))P^{1/2},\qquad \sum_{n=0}^N D_{W_n}=Q^{1/2}(I-\Psi^{N+1}(I))Q^{1/2}.$$

Both remainder operators have norm at most $r^{2N+2}$. This handles singular $Z$ or noncommuting defects. With $Y$ included, the completed list is bistochastic and squared distance to $Z$ padded with zeros equals $1-|Z|^2+2(1-r)|Z|^2\le1-|Z|^2+2\eta$.

For $Z,Z'$ in common labels, let $h=|Z-Z'|$. Viewing the lists as columns of matrices gives $\|P-P'\|_2\le2r^2 h$ by the two-term expansion of the Gram difference (rectangular HS norms use denominator $d$, not the rectangular size). Applying this to adjoint lists gives the row version. Diagonalizing the two roots on opposite sides of the Sylvester equation gives $\|\sqrt P-\sqrt{P'}\|_2\le r^2 h/\sqrt\eta$, and likewise for $Q$. Each changed endpoint in $W_n$ therefore costs at most $r^n h/\sqrt\eta$, and each changed interior factor costs $r^{n-1}rh$. Consequently the squared Lipschitz constant is at most

$$r^2+\sum_{n\ge0}(8/\eta+2n^2)r^{2n}\le1+8/\eta^2+4/\eta^3\le16/\eta^3\qquad(0<\eta<1/2).$$

Equivariance holds on these *same* labels for every conjugation, giving the energy estimate. There is no need to choose continuous compressed Kraus bases: apply all comparisons on full lists. The span of the coefficient vectors of any two lists has dimension at most $2d^2$ and is enough to compress jointly, preserving their inner products and all linear matrix-action comparisons. Alternatively, leave the original finite labels unaltered and compress only the new blocks. Compressing the two lists independently and claiming the same distance in the resulting coordinates would be unjustified.

## 3. A finite alternative tailored to the race

Suppose a bistochastic target list $F$ has self-adjoint channel and has sub-bistochastic approximation $Z$ with an energy bound. Write $X^\dagger$ for the list of entrywise adjoints. Before completion, replace both lists by

$$\widehat X=2^{-1/2}(X\oplus X^\dagger),\qquad X=F,Z.$$

This preserves list distance, norm and energy, and does not change the target channel because its adjoint is itself. The two marginals of $\widehat Z$ now equal $M_Z=(C_Z+D_Z)/2$. The **single** list

$$\widetilde Z=\big(r\widehat Z,\ (I-r^2M_Z)^{1/2}\big)$$

is bistochastic and self-adjoint, with the same distance estimate to padded $\widehat Z$ as above for completion alone. On doubled lists the completion costs at most $\sqrt{r^2+r^4/\eta}\le\eta^{-1/2}$ in Lipschitz constant by the Gram and root estimates, and is conjugation equivariant. Doubling before completion requires that the target be self-adjoint **as a channel**, not as an ordered list. For the race this is automatic after assembling the palindromic mixtures. It would be wrong to symmetrize individual nonsymmetric product terms and require approximation to each term separately. If the approximations are concatenated with the same square-root weights as the targets, squared errors, lost mass and squared energies are weighted averages. Symmetrizing the whole concatenation therefore suffices and avoids infinite lists. For a nonsymmetric target one should instead use §2 above.

## 4. Uniformity in sibling indices, lengths and precisions

Write $L_A=U_A R_A$ for one smoothing step. Direct iteration and summation of the norm losses give, for every sub-bistochastic input $X$ of energy $e$,

$$E_A(L_A^kX)\le\kappa^k e+C\delta,\quad |L_A^kX-U_A^k X|\le C(e+k\delta),\quad |X|^2-|L_A^k X|^2\le C(e^2+k\delta^2).$$

For the middle bound telescope the errors in the isometric bare transports; for the last square the energy recurrence's *solution* using $(a+b)^2\le2a^2+2b^2$ and sum the geometric series. No growing word equality is used.

Fix $n\ge2$ and the $n+1$ charts separately for each orientation. Prefix matching is possible since both carriers and their complements are nonempty clopens, and there are arbitrarily many disjoint proper clopens. For $j\ne i$ the preimage under $q_j$ of the $q_i$-image of the opposite carrier lies in the $A$-carrier. Express each conjugated opposite generator in the half generators, and take the maximum of the finitely many lengths and fixed word error constants over both orientations. This yields $E_D(q_i^{-1}q_j X)\le C_n(E_A(X)+\delta)$ uniformly. These constants precede $k$.

For $p_i=q_iU_A^k$, a target in chart $i$ has the form

$$F=U_D^k\left(\prod_{a=1}^s q_i^{-1}q_{j_a} U_A^k X_a\right),\qquad s\le3,\quad j_a\ne i,$$

where the transports act by conjugation and $U_D=U_A^{-1}$ literally. Indices may repeat and any $X_a$ may be a probe good for $A$. Replace the inner powers by $L_A^k$, then the outer power by $L_D^k$, calling the result $Z$. The intermediate product has energy at most $3 C'_n(\kappa^k\alpha+\delta)$ by product contractivity. Its lost mass is at most the sum of the individual losses because $\tau((I-C_X)(I-D_Y))\ge0$ without any commutation requirement. Applying the three iteration estimates once more gives, increasing $C_n$ as needed,

$$E_D(Z)\le C_n(\kappa^{2k}\alpha+\delta),\quad 1-|Z|^2\le C_n(\alpha^2+k\delta^2),\quad |F-Z|\le C_n(\alpha+k\delta).$$

In particular the comparison error is **not** counted as energy. For the zeroth chart and a single sibling, the reader $H_0$ is a half generator or fixed word in them, so the actual target commutator has norm at most $C'_n(\alpha+k\delta)$ by comparison with $Z$ before restoration. One does not estimate the commutator by expanding a word containing $k$ transports.

For clarity, choose $\eta_n=1/(128n^2)$, $L_n=4\eta_n^{-3/2}$, and then $k_n\ge1$ with $L_n C_n\kappa^{2k_n}\le1/2$. With $\alpha=\sqrt\delta$, require $L_n C_n\sqrt\delta\le1/2$ and shrink the positive upper bound $\delta$ further until

$$C'_n(\alpha+k_n\delta)\le1/(4n),\qquad C_n(\alpha^2+k_n\delta^2)\le1/(16n^2),$$

with $C'_n$ covering comparison and reader constants. Also impose goodness of both probes, $\delta\le1/n^2$ and $|\tau(B)|\le 1/n$ for both marks along the hypothetical sequence. All requirements are simultaneous at a sufficiently late index for each $n$. The restored energy is at most $\alpha$ and comparison distance less than $1/n$, by the triangle inequality and the completion estimate. This works for either restoration method, using §3 only on self-adjoint targets. There is no claim about arbitrary coupled growth rates of $n,k$ with precision.

## 5. Self-adjoint minimax and reader interfaces

On the normalized Choi state the self-adjoint condition is invariance under the conjugate-linear isometry $J:v\mapsto v^*$: $J S_X J=S_{X^\dagger}$, the Choi state of the tracial adjoint channel. It cuts out a real affine condition. Both marginal conditions are linear, and the energy squared is the expectation of $\sum_s(C_s-I)^*(C_s-I)$ with $C_s$ conjugation on matrix HS. Thus each good set is nonempty compact convex in a finite real vector space, identity included. No minimax is taken over ordered factor lists. For the payoff of `quantum-race.md`, convexity in the second slot follows from positive weighted traces of operator convex functions, and concavity in the first from the inversion-symmetric average and swap identity. The continuity estimate (3) is on common factor lists: its projection proof uses $h_a(x)ka/(ka+t)^2\le1/x$ for $x>0$, and Hermitian symmetry charges above-scale entries to the opposite triangle with the *larger* weight. Thus no minimum nonzero spectral scale is needed. In particular the bound survives label concatenation and doubling. The row maximizer secures at least half if the game value is at least half; otherwise the minimizing column secures more than half as row after swapping the sets. The orientation may vary with the model; all chart choices and constants are available on both sides.

Put $X_i=p_i X$ for the winning strategy, $Y$ their channel average over $1\le i\le n$, $Q=p_0 V$ for $V=(B,B^*)/\sqrt2$ and $H=p_0 H_0$. Conjugation preserves self-adjointness. In the list coupling with the same channel blocks, deleting $i$ from the average and renormalizing changes the list by squared distance $2-2\sqrt{1-1/n}\le2/n$. Product telescoping costs at most three times the distance. After deletion the targets $Y^3$, $Y^2$, $YQY$ and $(Y^2+YQY)/2$ remain self-adjoint because the adjoint reverses channel products; all terms use only siblings including index zero. Pull each modified target back by $p_i^{-1}$, approximate by §4, apply minimax against the resulting self-adjoint channel, and compare by (3) and conjugation invariance. The total error is $O(n^{-1/2})$ uniformly in $i$; the two comparisons may use different factorizations at their common intermediate state. Averaging and concavity then give the desired lower bounds at $Y$. In particular the mixture bound is direct, **not** an inference from convexity in the opponent.

With $Z=QY$, left multiplication by $Y$ sends $(Y+Z)/2$ to $(Y^2+YQY)/2$, and left multiplication by $Q$ sends $Y$ to $Z$. Thus the claimed payoff sandwich follows with the monotonicity direction as stated; $Z$ itself never has to be admissible or self-adjoint. Conditional on trace-distance rigidity, the commutator contradiction is valid: $\|L_H-R_H\|\le2$ and its squared norm on lists is the expectation of its positive square in the Choi state. The reader almost commutes with $Y$ by averaging squared list bounds. It moves $Q$ by $\sqrt2+o(1)$ because $H_0BH_0^*=B^*+O_2(\delta)$, $B^3=I+O_2(\delta)$ and $\tau(B)=o(1)$, also for the mirrored mark by finite prefix conjugacy. Both terms of the product commutator have exactly the individual list norms by bistochasticity, so the reverse triangle inequality gives a nonvanishing lower bound for $QY$. This uses neither a common Kraus basis for $Y$ and $QY$ nor a reader estimate for arbitrary predictors.
