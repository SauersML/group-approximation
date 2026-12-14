# Audit of the bistochastic payoff and the reader transfer

**Finding.** I find no error in §§1–4 of `quantum-race.md` as a finite-dimensional argument conditional on the chart and reader estimates in `quantum-cool.md`. Below are checks of the delicate steps, a two-point version of the stability proof and a quantitative alternative to the countable-scale limit. This is not an independent verification of the entire group argument.

## 1. Effect law, ordering and Jensen defect

Use the complex Hilbert space with inner product $\langle u,v\rangle=\tau(u^*v)$, linear in the second variable. Scalar traces on this Hilbert space are **unnormalized**. For $R_e u=ue$, one has $R_e^*=R_{e^*}$ but $R_eR_f=R_{fe}$. In particular $R_e\ge0$ for positive $e$. For any list $X$,

$$\operatorname{Tr}(R_e S_X)=\tau\left(e\sum_i X_i^*X_i\right).$$

This identifies the input marginal of each spectral truncation $xP_x$ without choosing a basis: the effect $E_x$ is uniquely specified by $\tau(e E_x)=\operatorname{Tr}(R_e xP_x)$. Thus $\tau(E_x)=x\operatorname{rank} P_x$. The coupling is positive by $\tau(ef)=\tau(e^{1/2} f e^{1/2})\ge0$, not by positivity of the product. This yields the payoff with exactly one factor of the second eigenvalue from the effect, in addition to its factor in $f_c$. The relation is $U_k(A,D)+U_{1/k}(D,A)=1$; it would be false for general $k$ without reciprocal substitution. Common unitary conjugation conjugates both input effects and preserves the payoff.

For $V_j=L_{Z_j}$, $\sum V_j V_j^*=I$ uses the output marginal and $\sum V_j^*W_a V_j=W_a$ uses the input marginal and left/right commutation. For $V_j=R_{Z_j}$ unitality uses the **input** marginal and in general the adjoint does not fix $W_a$. The right map is used only for an operator upper bound, not for the payoff inequality.

To check (2), put $F_j=f_c(S_j)$ including $j=0$. Expanding the proposed sum of squares gives

$$F_0(S_0+cI)F_0-F_0S_0-S_0F_0+\sum_j V_j g_c(S_j)V_j^*.$$

The first three terms sum to $-g_c(S_0)$; no $V_j$ is moved through $F_0$ or $F_j$. Tracing against $W_a$ leaves a nonnegative sum of squares without commutation with the states. This gives (1) and mixture convexity by the two specified choices of $V_j$. Concavity in the other slot follows from reciprocity, not by differentiating the spectral decomposition. Since every individual Jensen or composition gap is nonnegative, an average tending to zero implies convergence at each positively weighted atom.

## 2. Direct two-point stability

The differential proof is valid, including at rank-deficient factors: all denominators $ka$ involve strictly positive scales of the fixed first argument. Here is a check avoiding differentiation and interpolation. Let $S=BB^*$ and $T=DD^*$ with factors on a common label space and $\operatorname{Tr}S=\operatorname{Tr}T=1$. For fixed $A,k$ put $h_a(t)=ka/(ka+t)$, $C=\sum_a h_a(T)W_a h_a(S)$. The resolvent identity in the order $(S+cI)^{-1}(S-T)(T+cI)^{-1}$ and cyclicity give exactly

$$F(S)-F(T)=\operatorname{Tr}[(I-C)(S-T)].$$

In general $C$ is not Hermitian. For a unit $S$-eigenvector $v$ at $x>0$ and $P=1_{T\le x}$,

$$PCv=P\sum_a h_a(x)W_av-\int_0^x 1_{u\le T\le x}\sum_a h_a(x)\frac{ka}{(ka+u)^2} W_av\,du.$$

The constant term has norm at most one since $0\le\sum h_a(x)W_a\le I$. The integrand has norm at most $1/x$ by $(ka)^2/[(ka+x)(ka+u)^2]\le1/x$ and positivity of the POVM. Thus $\|PCv\|\le2$. The analogous bound holds for $C^*$ with $S,T$ swapped. In separate eigenbases write $C_{ji}=\langle w_j,Cv_i\rangle$ with eigenvalues $y_j,x_i$ respectively. Then

$$\|CB\|_{\rm HS}^2+\|C^*D\|_{\rm HS}^2=\sum_{i,j}(x_i+y_j)|C_{ji}|^2\le8(\operatorname{Tr}S+\operatorname{Tr}T)=16.$$

Indeed on $y_j\le x_i$ charge at most $2x_i$ to the column estimate and on the other triangle charge at most $2y_j$ to the row estimate. Zero-zero pairs cost nothing. Using $S-T=B(B-D)^*+(B-D)D^*$ and Cauchy–Schwarz proves

$$|F(S)-F(T)|\le(2+\sqrt{32})\|B-D\|_{\rm HS}.$$

This is (3) with the same constant. There is no norm estimate here for $C$ on the whole Hilbert space. Estimating each effect separately would accumulate an alphabet factor, and operator-order comparison of $h_a W_a h_a$ with $W_a$ fails when they do not commute. The triangular estimate avoids both problems. It also works for arbitrary POVMs and arbitrary positive parameters $c_a$ in place of $ka$. Averages preserve the modulus. Choosing positive square roots as factors and applying reciprocity gives joint continuity even when eigenvalue multiplicities change. This is a distance of *aligned factors*, not an assertion that arbitrary Kraus representations of identical channels are close.

## 3. Attempts to break rigidity

A possible source of failure is replacement of spectral labels of the product by the labels of the factorized Kraus list. Those labels are not interchangeable. In (6) the factorized list is used only to expand the $S$ part of the positive Jensen defect; the operator on the product remains $f_{ka}(S_{Y^3})$. The sum of rank-one operators from paths with $x_l\le a$ is the image of $S1_{S\le a}$ by a unital right map, so is bounded by $aI$ even if none of the product vectors are orthogonal. Applying the congruence $W_a^{1/2} f_{ka}(S_{Y^3})$ and tracing is legitimate. With $d_k=U_k(Y,Y)-U_k(Y,Y^3)$, the resulting bound on the event in (7) is

$$\Pr\{x_i\ge k x_h,\ x_l\le x_h\}\le(1/\sqrt{k}+2\sqrt{d_k})^2.$$

The path mass at $(h,i,j,l)$ is $\|v_l v_j v_i v_h\|_2^2$. The adjoint of the channel has Kraus list $(v_i^*)$; vectorization identifies its state with $J S J$ for the antiunitary $Jv=v^*$. Equality of channels is equality of Choi states by reshuffling matrix coefficients. An invariant eigenspace has a real orthonormal basis of fixed points by taking the two Hermitian parts and using real Gram–Schmidt. Thus the $v_i$ can be Hermitian, not merely normal, and $\|M^*\|_2=\|M\|_2$ gives exact reversal. After summing $h$ at fixed scale, the weights use $\sum v_h v_h^*=\sum v_h^* v_h$ at that scale, not just at all scales combined.

On the symmetric two-ended event the summand is $\tau[(v_i v_h^2 v_i)(v_j v_l^2 v_j)]$. Restrictions on $(h,i)$ and $(l,j)$ are identical, so the sum is $\tau(P^2)$, not a product of independent probabilities. Reversal keeps this event invariant and swaps $x_h,x_l$; including ties only helps. Consequently for $p_k=\sum_{x\ge ka}\tau(E_a E_x)$,

$$p_k\le\sqrt2(1/\sqrt k+2\sqrt{d_k}).\tag{A}$$

This rules out persistent mass of neighboring scales drifting arbitrarily far apart. It does not require tightness of the unconditional spectrum.

Another possible failure is a component of $T$ at scales invisible to $S$. Let $J_k$ be the mixture gap in (8) for $U_k$. The $kaI$ part of (2) gives

$$H_k:=\sum_a a\|W_a^{1/2}(f_{ka}(S)-f_{ka}(T))\|_{\rm HS}^2\le 4J_k/k.\tag{B}$$

The factor four is from mixture weights $1/2$ and the squared triangle inequality through $f_{ka}(M)$. For the finite lower sum $r$ the reconstructed difference has norm at most $\sum b_k\sqrt{H_k}$. For $B=S,T$, use scalar $(\sqrt t-r(t))^2\le t-r(t)^2$, then functional calculus of $B/a$, then the positive functional $\operatorname{Tr}(W_a\,\cdot)$. This order does not require commuting $B,W_a$. Since both true vectors have norm one, a reconstruction of $S$ with almost full norm forces the reconstruction of $T$ to have almost full norm and therefore small residual as well. A lower sum overshooting $\sqrt t$ outside the compact interval could invalidate this argument; using right endpoints and the exact measure $s^{-1/2}ds/\pi$ avoids that. Finally $S-T=\sqrt S(\sqrt S-\sqrt T)+(\sqrt S-\sqrt T)\sqrt T$ yields $\|S-T\|_1\le2\|\sqrt S-\sqrt T\|_{\rm HS}$. This excludes leakage without a second tightness assumption.

## 4. Minimax and leave-one-out

Good sets are compact convex in the real space of Hermitian Choi matrices. Both marginals and every squared energy are linear there; the adjoint condition is real linear. The identity channel qualifies. Continuous concave-convex minimax gives a maximizing row and a minimizing column, each attaining the common value against its worst opponent. If the value is below $1/2$, the column guarantees at least $1/2$ after swapping by reciprocity. No mixed strategy over already chosen charts is needed. Both orientations must have their estimates available before selecting the winner.

The adjoint of a product reverses its order. The tests $Y^3$ and $(Y^2+YQY)/2$ and their leave-one-out versions are self-adjoint, although their individual expanded summands need not be. If $D$ is a self-adjoint target with list $d$ approximated by a good list $b$, the pair of lists $(d,d^*)/\sqrt2$ and $(b,b^*)/\sqrt2$ has the original distance. Its first state is still $S_D$; its second is good and self-adjoint since conjugation commutes with taking adjoints. This is done **after** concatenating approximants with square-root mixture weights. Requiring each individual summand to admit a self-adjoint approximation would be unjustified.

For deletion of the $i$th chart, the exact squared distance in the joint list is $2-2\sqrt{1-1/n}\le2/n$. Multiplication by bistochastic lists on either side preserves list distance when the other factor is fixed. Thus the deletion error for either test is at most $3\sqrt{2/n}$. If the sibling approximation errors are $\le\rho$ in list norm, the payoff bound for the whole test $D$ is

$$U(Y,D)\ \ge\ \frac1n\sum_i U(X_i,D)\ \ge\ 1/2-(2+\sqrt{32})(\rho+3\sqrt{2/n}).$$

One compares two pairs of aligned factors separately if the cooling comparison uses a different representation from the deletion comparison. Invariance under $p_i$ uses exact conjugation by a lifted unitary, independent of any approximate group relation. This argument cannot be replaced by averaging lower bounds in the convex second slot. The chart estimates are only needed for products of at most three other labels, including repeats, and a single common probe at chart zero. Constants can depend on the fixed finite chart count; no uniformity in that count is asserted.

With $Z=QY$, the second test equals $Y((Y+Z)/2)$. Monotonicity is used twice on the **left**, first to strip that $Y$, then to bound $U(Y,QY)\le U(Y,Y)$. Hence each of the two averaged gaps ($d$ for the cube and $J$ for the mixture) is at most the displayed error. Neither the intermediate $Z$ nor $(Y+Z)/2$ has to be self-adjoint.

The final observable is $C_H^*C_H$, $C_H=L_H-R_H$, of operator norm at most four for unitary $H$. Thus the absolute difference of squared commutator norms is at most $4\|S_Y-S_{QY}\|_1$. On the other hand $[H,QY]=[H,Q]Y+Q[H,Y]$ entrywise; the two summands have norms exactly $\|[H,Q]\|_{\rm list}$ and $\|[H,Y]\|_{\rm list}$. The lower bound follows even if the cross term has its worst possible sign. The probe $(B,B^*)/\sqrt2$ has squared gap $2-2\Re\tau(B^2)+o(1)=2+o(1)$ since $B^3\simeq I$ and $\tau(B)=o(1)$. Both adjoint entries have the same commutator norm by unitary conjugation and taking adjoints. Only *one* reader in common coordinates is used. A separate reader for each sibling would not directly establish this estimate.

## 5. Optional quantitative alternative: one bounded interval of scales

The following change of averaging law is not needed for the proof. It shows directly that neither a limit in the number of charts nor diagonal extraction over rationals is essential to obtain a fixed reader contradiction. Use $K=10^8$, $R=K^2$, $L=\log R$, and reciprocal-invariant probability

$$\nu=\tfrac14(\delta_{K}+\delta_{1/K})+1_{[1/R,R]}(s)\frac{ds}{4Ls},$$

where $\delta$ denotes a Dirac mass. The continuity and minimax arguments hold unchanged. Suppose the two averaged gaps are at most $e=10^{-10}$. Then $d_K\le4e$, so (A) gives $p_K\le\sqrt2(K^{-1/2}+4\sqrt e)<0.0002$. Define

$$r(t)=\frac1\pi\int_{1/R}^R f_s(t)\frac{ds}{\sqrt s}.$$

This is between zero and $\sqrt t$ globally. On $[1/K,K]$ its relative shortfall is at most $4\sqrt{K/R}/\pi$ by integrating $1$ on the lower tail and $t/s$ on the upper tail against $ds/(\pi\sqrt s)$. With $\mathcal R$ as in the race note,

$$1-\|\mathcal R(S)\|^2\le 2p_K+8\sqrt{K/R}/\pi<0.0007.$$

By (B), $\int_{1/R}^R H_s\,ds\le16Le$. The vector triangle inequality and scalar Cauchy–Schwarz give

$$\|\mathcal R(S)-\mathcal R(T)\|\le\pi^{-1}\int_{1/R}^R\sqrt{H_s}\,ds/\sqrt s\le\sqrt{32}L\sqrt e/\pi<0.0008.$$

Thus $1-\|\mathcal R(T)\|^2<0.0023$ and

$$\|S-T\|_1\le2(\sqrt{0.0007}+0.0008+\sqrt{0.0023})<0.16.$$

This is already inconsistent with $\|[H,Q]\|_{\rm list}\ge1.3$ and $\|[H,Y]\|_{\rm list}\le0.1$, since the squared reader difference would be at least $1.2^2-0.1^2>4\cdot0.16$. For example $n=10^{26}$ and $\rho=10^{-12}$ meet the displayed minimax error requirement; the huge constants are only for an existence check. First fix that finite chart count, then restoration tolerance and cooling length, then relator accuracy. No estimate on the resulting group word lengths or microstate dimensions is implicit here.
