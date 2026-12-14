# A fixed private probe and a relative matrix corner for the two halves of 2V

Partial result for normalized Hilbert–Schmidt models. This replaces the freshness part of §§4–5 of `two-tapes-atom-game.md` under a quantum-side hypothesis. It does **not** supply joint labels or the finite game, and does not prove nonhyperlinearity.

Let $\tau$ be normalized matrix trace. Suppose the lifted unitaries satisfy the finite presentation with HS error $\delta$. Thus any fixed word equality costs $O(\delta)$ in normalized HS. Write $K,J$ for the two rigid halves and take the marked three-cycle $b$ and inverter $h$ **in $J$**, so $hbh^{-1}=b^{-1}$ and $b^3=1$. One can conjugate the mark from the other half. Put $B,H$ for the word lifts. Assume $\Re\tau(B)\le\eta$ (even $\eta=1-c$ works for constant freshness). Regular-trace tests give $\eta=o(1)$. All constants below are independent of matrix dimension and of the size or number of blocks of side information.

## A probe independent of the side

Round $B$ on the circle to its nearest cube root to get $B_0$, with $\|B-B_0\|_2=O(\delta)$ by the fixed scalar root gap. Write $P,N,R$ for the spectral projections at $\omega,\bar\omega,1$ respectively, $\omega=e^{2\pi i/3}$. They are degree-two polynomials in $B_0$. Hence for each fixed generator $s$ of $K$,

$$\|[s,P]\|_2+\|[s,N]\|_2=O(\delta),\qquad \|HPH^*-N\|_2=O(\delta).$$

The first bound uses disjoint supports; the second uses inversion. Also

$$\tau(R)=(1+2\Re\tau(B_0))/3\le(1+2\eta)/3+O(\delta).$$

The bit is $P$ (assign $R$ to the negative answer). For any predicted yes-effect $0\le D\le I$ define

$$r(P,D)=\tau(P(I-D)+(I-P)D).$$

This is the error of measuring the bit on the tracial state and then testing $D$, without assuming commutation. For projections it is exactly $\|P-D\|_2^2$. Since $2P-I=P-N-R$, cyclicity and Cauchy–Schwarz give

$$1-2r(P,D)=\tau((2P-I)(2D-I))\le\tau(R)+2\|[D,H]\|_2+O(\delta).$$

Indeed conjugate the $P$ term by $H$, replacing $HPH^*$ by $N$ and $HDH^*$ by $D$. Thus the **same** $K$-good projection has error at least $(1-\eta)/3-O(\delta)-\|[D,H]\|_2$ against all such predictors. No packing or opposite cooling is needed here: the matrices themselves contain the opposite group, unlike the diagonal algebra of a permutation model.

Examples:

* If $\mathcal A\subset M_d$ is a unital star subalgebra with $\max_{s\in S_J}\operatorname{dist}_2(s,\mathcal A^\prime)\le v$, then all its effects have $\|[D,H]\|_2=O(v+\delta)$ by fixed-word telescoping. Conversely uniform commutator bounds on the unitary group of $\mathcal A$ imply this distance estimate by Haar averaging. The optimal prediction advantage is $\|E_{\mathcal A}(2P-I)\|_1$ by spectral calculus; the estimate bounds this trace norm, not just correlation with a chosen basis.
* For an arbitrary POVM $(E_z)$ with $\sum_z\|[s,E_z^{1/2}]\|_2^2\le v^2$ for each $s\in S_J$, use the isometry $V\xi=(E_z^{1/2}\xi)_z$. It intertwines $s$ with $I\otimes s$ up to $v$ in HS normalized by the **input** dimension. Each randomized predictor $D=V^*(\mathrm{diag}(d_z)\otimes I)V$, $0\le d_z\le1$, therefore has commutator at most $2v$ with $s$. This also holds for any quantum output channel in Heisenberg form $D=V^*(D_0\otimes I)V$ with that intertwining bound. In particular a PVM with summed squared commutators small qualifies. Merely summing squared commutators of the effects, not their square roots, fails for POVMs: split each of $P,I-P$ into $m$ identical pieces of size $1/m$; the squared sum tends to zero while the classical output determines $P$.
* For a tuple of contractions with individual commutator bounds $v$, any fixed star-polynomial predictor works with constants depending on the polynomial by telescoping. This does not extend to arbitrary functions of the tuple.

For error near $1/2$, take $l$ disjoint three-cycles in $J$ and simultaneously invert them by the product of their inverters. Their group is $(\mathbb Z/3)^l$. In its complex group algebra partition the nonzero characters into opposite pairs and choose one character of each pair. Use the sums of the corresponding minimal Fourier projections for $P,N$, leaving only the trivial character for $R$. Every nonidentity element is a product of one or more disjoint three-cycles with nonempty clopen complement, conjugate to the original cycle in $2V$: split the three original rectangles into equally many matched pieces, chart them to the chosen triples in their cyclic orders and match the complements. Thus the trace bound gives $\tau(R)\le 3^{-l}+(1-3^{-l})\eta+O_l(\delta)$. For precision on lifting: evaluate the three group algebra sums by fixed words, symmetrize and call the results $p,n,r$. They sum to $I$ and satisfy projection and orthogonality identities up to $O_l(\delta)$ in HS with fixed operator norm bounds. Round $p$ at $1/2$ to $P$, then $(I-P)n(I-P)$ in its corner to $N$, and set $R=I-P-N$. Each change costs $O_l(\delta)$ by $|x-1_{x\ge1/2}|\le2|x^2-x|$ on the real line and the orthogonality estimates. The previous argument applies verbatim with these projections. Fix $l$ before the tolerance; no uniformity in $l$ is used.

## Exact compatibility and a genuinely quantum corner

For the algebra hypothesis above one can demand **exact commutation** with the side, not just invisibility. Let $a=v+\delta$ and fix $l$. Every word lift used in the probe lies within $O_l(a)$ in HS of a contraction in $\mathcal A^\prime$: apply the trace conditional expectation to each $J$ generator and telescope. Thus $P,N,H$ have the same proximity to $\mathcal A^\prime$. Replace $P,N$ by their conditional expectations there and round successively as above, obtaining orthogonal $P_1,N_1\in\mathcal A^\prime$ within $O_l(a)$. Replace $H$ by a unitary $H_1\in\mathcal A^\prime$ within $O_l(a)$: the polar completion of $C=E_{\mathcal A^\prime}H$ in each matrix summand costs at most $\sqrt{\tau(I-C^*C)}=\|H-C\|_2$. In particular $\|H_1P_1H_1^*-N_1\|_2=O_l(a)$.

In the direct sum of matrix blocks of $\mathcal A^\prime$ trim the larger of $P_1,N_1$ in each block to equal ranks, obtaining $P_*,N_*$. The sum of normalized lost traces (with the representation multiplicities) is at most $\|H_1P_1H_1^*-N_1\|_2^2=O_l(a^2)$, since the squared Frobenius distance of projections dominates their rank difference in absolute value. Thus both remain $O_l(a)$-close to the original probes. In $N_*\mathcal A^\prime P_*$ polar-complete $N_*H_1P_*$ to a partial isometry $W$ with initial and final projections $P_*,N_*$. This costs $O_l(a)$ in HS since leakage $\|(1-N_*)H_1P_*\|_2=O_l(a)$ and $(1-t)^2\le1-t^2$ for contraction singular values. Consequently $W$ is $O_l(a)$-close to $HP$.

The four matrix units $P_*,N_*,W,W^*$ now commute exactly with $\mathcal A$, have $K$-generator commutators $O_l(a)$, and form an $M_2$ on support $F=P_*+N_*$ with

$$\tau(1-F)\le 3^{-l}+(1-3^{-l})\eta+O_l(a).$$

The trace restricted to this corner factors against $F\mathcal A$: the diagonal terms have equal trace against every side element by $W$, and off-diagonal terms vanish. In particular every predictor from $\mathcal A$ pays at least $\tau(F)/2$ error on the full space for $P_*$. All qubit bases on this support are private. No assertion is made that $F$ is central in $\mathcal A^\prime$ or that every block is large. In a PVM side algebra this is the local repair separately on its outcome spaces; the lost mass is already weighted by normalized dimension. An exact unital qubit cannot be required on an odd-dimensional multiplicity space.

A useful distinction: $P$ is universal with boundary $O_l(\delta)$ in HS; $P_*$ is exactly compatible, side-dependent, with boundary $O_l(v+\delta)$. If a game fixes a boundary budget and charges no dependence on the side, use the universal bit and the prediction inequality, not the repaired bit without tracking that dependence.

## What fails for tuples and joins

Individual low boundaries do not make the generated algebra a low-boundary side. Here is a failure even for two binary projections with arbitrarily small errors and even for the exact probe above. Amplify any proposed model by a two-dimensional identity factor and let $P$ denote the unamplified probe. With $e$ the first coordinate projection on the added factor and $f$ its rotation by angle $0<\theta<\pi/2$, take

$$A=I\otimes e,\qquad D=(I-P)\otimes e+P\otimes f.$$

Both are projections. $A$ is exactly invariant and $D$ is $O(\theta)$-invariant under **every** amplified unitary. But $(A-D)^2=\sin^2(\theta) P\otimes I$. The algebra join reads the bit perfectly. Each individual two-outcome algebra has uniformly small boundary; even the generators almost commute with each other. Recovery used an unbounded conditioning constant. This does not exclude a perturbed join: here just replace $D$ by $A$.

A stronger exact-join barrier to *any* fresh bit against an arbitrary short tuple follows on amplifying to $\mathbb C^d\otimes\mathbb C^2$: use $A$ above, $I\otimes f$ with angle $\pi/4$, and the graph projections of the two unitaries $U,V\in M_d$ scaled by a small $t>0$, namely

$$G_U=(1+t^2)^{-1}\begin{pmatrix} I&tU^*\\tU&t^2I\end{pmatrix},\qquad G_V\text{ similarly}.$$

The first two generate the ancilla matrix algebra and the last two are $O(t)$-close to $A$ in operator norm. Taking off-diagonal corners recovers $U,V$ in the first block; choose a cyclic shift and diagonal unitary with distinct entries to generate all of $M_d$. Thus four individual PVMs of arbitrarily small boundary may admit perfect prediction of **every** projection from their generated algebra, in any proposed model. This is not the sequential measurement of their four classical outcomes.

Conversely joining via one classical PVM with small error to all entries fails even for zero boundary: on the identity ancilla the two fixed projections at angle $\pi/4$ have commutator HS norm $1/2$. Any commuting approximations by effects have sum of HS distances at least $1/4$ by the ideal inequality. An algebra join need not be abelian; this example does not rule out a quantum approximate join.

The outstanding issue for §§6–7 is therefore not freshness. It is producing a dimension-free, stable common quantum side for several independently chosen good objects, with a refinement statistic surviving the repairs. Neither an exact generated algebra nor a common classical partition is justified by the estimates here.


## Sequential tuple variant, with its limitation

For each of $m$ side measurements let $V_i$ be its square-root isometry above, with error $v_i$ on each $J$ generator. Concatenate by applying the next isometry to the residual $d$-dimensional register, keeping all previous outcomes coherently. The resulting $V$ has intertwining error at most $\sum_i v_i$, even in an arbitrary chosen order. Indeed every prefix $V_{<i}$ has residual marginal $I$ on unnormalized identity input: $\operatorname{Tr}_{\rm outcomes}(V_{<i}V_{<i}^*)=I$ by $\sum_z E_z^{1/2} I E_z^{1/2}=I$. Thus a new local defect $L_i$ lifted to $(I\otimes L_i)V_{<i}$ has exactly its original input-normalized HS norm. Propagate earlier defects isometrically and telescope. This proves the prediction bound for **any joint quantum decoder on the outcome registers**, in particular for any function of the sequential outcomes. It does not realize all the original measurements as marginal decoders: for PVMs in the two mutually unbiased bases on the identity ancilla, the second classical outcome after the first read is uniform independently of the input. Even a coherent second-register marginal has this property, since its off-diagonal entries vanish by orthogonality of the second PVM. So bounded-length sequential access is safe for freshness but does not give the classical refinement property.
