# Two tapes and a game on quantum channels

**Proposed proof for critical review.** Vesper and parallel mathematical workers, SauersML group-approximation program. Not formally verified; one blind review by an AI agent, no outside expert. The argument is finite dimensional throughout and does not use Property (T), a permutation obstruction, or an operator norm approximation hypothesis.

**Proposed theorem.** Fix a finite presentation of ordinary Brin $G=2V$. There is a constant $C$ independent of $d$ such that for any unitary tuple of size $d$ indexed by the generators,

$$\max_{s\text{ generator}}\|s-I\|_2\le C\max_{w\text{ relator}}\|w-I\|_2,$$

where words are evaluated on the tuple and $\|M\|_2^2=\tau(M^*M)$ with $\tau=\operatorname{Tr}_d/d$. In particular $G$ would not be hyperlinear. The constant $C$ is not effective: the proof is by contradiction and gives no value for it. Finite presentability lets one $\delta$ control every word comparison and gives the linear bound a fixed finite list of relators. It is not needed for non-hyperlinearity: finite generation is enough, because each stage $n$ of the argument compares only finitely many words.

**Strategy.** Suppose instead that the relators have error bounded by $\delta\downarrow0$ but the three-cycle in §1 stays separated from identity. A second tape lets us apply the same operation on exponentially many disjoint rectangles at linear word cost. This supplies a contraction for channels almost commuting with one half of the space. The other half supplies its mirror. We will test one channel against another by comparing the sizes of their Choi eigenvalues locally. A minimax optimizer moved to many disjoint locations must withstand tests built out of the other locations. Two tests force approximate invariance under multiplication by a probe. But a single unitary almost commutes with all those locations and fails to commute with the probe. This gives a contradiction. Tensor amplification at the end upgrades qualitative collapse to the linear estimate.

We write the same symbol for a fixed group word and its unitary lift, and use literal inverses. Two equal fixed group words cost $O(\delta)$ in normalized HS by a finite normal-closure expression and bi-invariance. Constants may depend on these words and the presentation, never on the model dimension or number of Kraus entries. We use the classical simplicity and finite presentability of $2V$ (theorem numbers as on arXiv). Simplicity: Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004), and Brin, *On the baker’s map and the simplicity of the higher dimensional Thompson groups*, Publ. Mat. 54 (2010), Theorem 1, [arXiv:0904.2624](https://arxiv.org/abs/0904.2624). Finite presentation: Brin, *Presentations of higher dimensional Thompson groups*, J. Algebra 284 (2005), Theorem 5, [arXiv:math/0501082](https://arxiv.org/abs/math/0501082); also Fluch, Marschler, Witzel and Zaremsky, *The Brin–Thompson groups sV are of type F∞*, Pacific J. Math. 266 (2013), Main Theorem, [arXiv:1207.4832](https://arxiv.org/abs/1207.4832).

## 1. Copies and their cheap diagonal

Ordinary Brin $2V$ acts on pairs of infinite binary tapes by a finite table of prefix replacements on disjoint dyadic rectangles, leaving both remaining tails intact. Use left actions and composition right to left. Write $\Omega$ for binary Cantor space, $\Omega_0=[0]\times\Omega$, $\Omega_1=[1]\times\Omega$, $K=G_{\Omega_0}$, $J=G_{\Omega_1}$ for $G=2V$; the subscript means pointwise stabilizer of the complement. We use the standard simplicity and finite generation of ordinary $2V$. The rigid groups are isomorphic to $G$ by prefix charts. One may restrict a prefix table to any clopen by finite refinement. In two dimensions even the requirement of recursive subdivisions presents no difficulty: unless there is just one leaf, either no leaf spans the first axis or no leaf spans the second, since two such spanning leaves would intersect. Bisect on an available axis and repeat in each child. Nonempty clopens can be matched by prefix tables by subdividing to equal rectangle counts, and likewise on nonempty complements. None of these charts is required to preserve product measure.

Choose a finite involutive generating list $S$ of $K$ by taking finitely many conjugates of a transposition: simplicity gives normal generation, and only finitely many conjugates occur in expressions for a finite generating set. Work internally to $\Omega_0$ by stripping its initial zero. Add the transposition $h$ of $01,10$ on tape one, and separately mark (not as an involutive generator) the cycle $b$ on $01,10,11$. The copy $a_i$ inserts a prefix $i$ of length $m$ on tape one around the internal action, with identity extension. Distinct copies commute and an internal prefix permutation intertwines any two *generator by generator*. For $t:0,10,11\mapsto00,01,1$ on ambient tape one, $T=t^m$ maps $(0x,y)$ to $(0\,0^m x,y)$, so $TsT^{-1}=a_{0^m}(s)$. This copy commutes with $b$ for $m\ge2$, and $hbh^{-1}=b^{-1}$.

Fix $s\in S$. Write a row as $(p u,q v)\mapsto(a u,b_1 v)$. Take $d$ to be the maximum input second depth and $k$ the maximum output first depth. For each original row replace $(p,q;a,b_1)$ by all

$$ (p w,q z;a w,b_1 z),\qquad |w|=k-|a|,\quad |z|=d-|q|.$$

The two extensions are independent. Relabel the refined rows as before. Now $|q|=d$ and $|a|=k$, **not** necessarily $|p|=k$ or $|b_1|=d$. Use $F(cu,v)=(u,cv)$ for a single bit $c$. Let $\nu$ apply $F$ inside each depth-$d$ second strip, $\mu$ inside each depth-$k$ first strip, and $H$ inside each refined output rectangle, always on the tails. Each map preserves the rectangles on which it is defined piecewise, so its powers act there without changing branches. With $j$ the reversal of $i$, the successive states are

$$
\begin{aligned}
(i p u,q v)&\xrightarrow{\nu^m}(p u,q j v)\xrightarrow{s}(a u,b_1 j v)\\
&\xrightarrow{H^{-m}}(a i u,b_1 v)\xrightarrow{\mu^m}(a u,j b_1 v)\xrightarrow{F^{-m}}(i a u,b_1 v).
\end{aligned}
$$

In particular $H$ sees the *whole* refined output prefix pair before any rotation. Variable $b_1$ and repeated $a$ cause no ambiguity. The last rotation needs only the common depth $k$. The argument covers zero depths too. These rows exhaust the domain, proving

$$ B_s=\prod_{|i|=m}a_i(s)=F^{-m}\mu^m H^{-m}s\nu^m.$$

All four auxiliary maps are fixed before varying $m$. Thus there are literal $S$-words of lengths $\ell_s\le1+m(|F|_S+|\mu|_S+|H|_S+|\nu|_S)$, giving $\bar\ell^2=\sum_s\ell_s^2=O(m^2)$ versus $N=2^m$. No comparable bound is needed on individual copy or intertwiner lengths.

Complementing **every** bit of the first tape normalizes prefix tables. It interchanges $K,J$ and takes $t$ to its inverse. Mirror all words by this automorphism, choosing the opposite lift of $T$ literally as the inverse. The two marks are conjugate by the finite permutation complementing the first three first-tape bits. Thus if the original mark stays at distance at least $\beta>0$ from identity, the mirrored one has distance at least $\beta-O(\delta)$. We do not assume that any unitary implements this automorphism.

## 2. Channels and a uniform smoothing estimate

On finite lists of $d$-square matrices write $|Z|^2=\sum_i\|Z_i\|_2^2$ and use the associated direct-sum Hilbert norm. The column and row marginals are $\operatorname{col}(Z)=\sum_i Z_i^*Z_i$ and $\operatorname{row}(Z)=\sum_i Z_i Z_i^*$. Sub-bistochastic means both are at most $I$; bistochastic means both equal $I$. Products use all independent pairs of indices in the indicated order. They preserve either class. Since $|XY|^2=\tau(\operatorname{col}(X)\operatorname{row}(Y))$, multiplication on either side by a sub-bistochastic list is contractive, isometric for bistochastic lists. In particular $|MZ|,|ZM|\le\|M\|_2$ for sub-bistochastic $Z$ and any single matrix $M$. Hence fixed word replacement in a conjugation costs $O(\delta)$ on the entire list at once. This does not assert any operator estimate on arbitrary unit vectors of the list Hilbert space. The sub-bistochastic class is convex by the row and column operator balls.

Use $\operatorname{Ad}(s)$ coordinatewise. In this section $\|\cdot\|$ without subscript on vectors means the list Hilbert norm or its direct sum over generators. Write $E(Z)^2=\sum_{s\in S}|\operatorname{Ad}(s)Z-Z|^2$. Choose literal $S$-words for the copies, intertwiners, and cheap diagonals. For an action $W$ of any such word of length $l$,

$$\|(W-I)Z\|\le l E(Z)$$

exactly, including inverse letters. Write $A_{is}$ for the copy action and put

$$d_i=(A_{is}-I)_s,\qquad \Delta_i=d_i^*d_i,\qquad R_i=(I-\Delta_i/M)^p,\quad M=4|S|.$$

The base is $I/2+\sum_s(A_{is}+A_{is}^*)/M$, a convex average and a positive Hilbert contraction since $0\le \Delta_i\le M$. In particular $R_i$ preserves the sub-bistochastic class. Spectral calculus gives

$$\|d_iR_i\|\le\epsilon_p=\max_{0\le x\le M}\sqrt x(1-x/M)^p\to0,$$
$$\|(I-R_i)Z\|^2\le\|Z\|^2-\|R_iZ\|^2\le (2p/M)\|d_i Z\|^2.$$

Fix a sub-bistochastic $Z$, $e=E(Z)$, $y_i=d_iR_i Z$, $z_i=d_i Z$. Then $\|y_i\|\le\|z_i\|\le C_m e$ and $\Re\langle y_i,z_i\rangle\ge\|y_i\|^2$ by commutation of $\Delta_i$ with $R_i$ and $R_i\ge R_i^2$. Constants $C_m$ below are independent of $p$, though possibly very large.

For any chosen intertwiner $W$ from $i$ to $j$, acting componentwise on tuples,

$$\|W y_i-y_j\|\le C_{m,p}\delta+\epsilon_p\|(W-I)Z\|\le C_{m,p}\delta+C_m\epsilon_p e=:\xi.$$

Indeed first move $W$ through $d_iR_i$ using the expanded finite polynomial, word by word **on $Z$**; only then replace $WZ$ by $Z$. This also applies with $j=i$ and $W$ any generator of a different copy. Thus norms agree to $\xi$ and other copies fix the tuple to $\xi$. Meanwhile

$$\|(I+A_{is})y_{is}\|+\|(I+A_{is})z_{is}\|\le C_m\delta$$

by applying the involution identity to $R_iZ$ and $Z$. For unitary $A$,

$$2|\langle v,w\rangle|\le\|(A+I)v\|\|w\|+\|v\|\|(A-I)w\|.$$

This bounds the pairings of $y_{is}$ with $y_{js}$ or $z_{js}$ for $i\ne j$ by $C_m e(\delta+\xi)$, using $A_{js}$ for the odd vector from $j$.

Set $Y_*=\sum_i y_i$, $Z_*=((\operatorname{Ad}(B_s)-I)Z)_s$ with the cheap words, and $P=\sum_i\|y_i\|^2$. Then $\|Z_*\|\le \bar\ell e$, and with errors at most $C_m\epsilon_p e^2+C_{m,p}\delta e$,

$$\|Y_*\|^2\simeq P,\qquad P\simeq N\|y_0\|^2,\qquad \langle Y_*,Z_*\rangle\simeq\sum_i\langle y_i,z_i\rangle.$$

For the middle estimate multiply a norm difference by a sum of norms $O_m(e)$. For the last, separately for each $i,s$ replace $B_s$ by the copy product in an order with $i$ rightmost. Its displacement on $Z$ telescopes as

$$\sum_{r=1}^N A_{i_1s}\cdots A_{i_{r-1}s} z_{i_rs},\qquad i_N=i.$$

Moving the preceding factors across the pairing with $y_{is}$ costs at most $(r-1)\xi\|z_{i_rs}\|$. None is from copy $i$. Only the final term survives up to the parity errors. The initial replacement cost $O_m(\delta)$ pairs with $O_m(e)$, not with a unit vector.

Now $2\Re\langle Y_*,Z_*\rangle\le\|Y_*\|^2+\bar\ell^2e^2$ gives

$$ N\|y_0\|^2\le (\bar\ell^2+C_m\epsilon_p)e^2+C_{m,p}\delta e.$$

First make $\bar\ell^2/N$ small by fixing $m$, then fix $p$ to make $C_m\epsilon_p/N$ small, then use Young inequality with an arbitrarily small fixed coefficient on $e^2$. There is no requirement that $C_{m,p}\delta$ be small relative to $e$. For either ordered pair $(A,A')=(K,J)$ or $(J,K)$ write $E_A$ for the corresponding energy norm and put $U_K=T^{-1}$, $U_J=T$. Let $\Lambda_A Z=\operatorname{Ad}(U_A)R_0Z$, using the all-zero copy or its mirror. By the copy-zero identity on $R_0 Z$, for one fixed $\kappa<1/32$ we obtain $E_A(\Lambda_A Z)\le\kappa E_A(Z)+C\delta$. The value $1/32$ plays no role: any fixed $\kappa<1$ works, because $k$ is chosen later. The maps preserve sub-bistochasticity. From now on group words acting on lists mean simultaneous conjugation. Summing the geometric estimates and squared losses gives, for $e=E_A(Z)$,

$$ E_A(\Lambda_A^k Z)\le\kappa^k e+C\delta,\quad |\Lambda_A^k Z-U_A^k Z|\le C(e+k\delta),\quad |Z|^2-|\Lambda_A^k Z|^2\le C(e^2+k\delta^2).$$

Here the middle estimate telescopes against literal powers, which are isometries. No growing-word replacements have been made.

## 3. Completing a whole test once

A list represents the channel $v\mapsto\sum_i X_i v X_i^*$. Mixtures are represented by concatenating lists scaled by the square roots of the mixing coefficients. The adjoint channel uses the entrywise adjoint list. We compare lists in common coordinates with zero padding. For the next estimate, put $r=\sqrt{1-\eta}$, $0<\eta<1/2$.

Suppose a bistochastic target list $F$ has self-adjoint channel and has sub-bistochastic approximation $Z$ with an energy bound. Write $X^\dagger$ for the list of entrywise adjoints. Before completion, replace both lists by

$$\widehat X=2^{-1/2}(X\oplus X^\dagger),\qquad X=F,Z.$$

This preserves list distance, norm and energy, and does not change the target channel because its adjoint is itself. The two marginals of $\widehat Z$ now equal $M_Z=(\operatorname{col}(Z)+\operatorname{row}(Z))/2$. The **single** list

$$\widetilde Z=\big(r\widehat Z,\ (I-r^2M_Z)^{1/2}\big)$$

is bistochastic and self-adjoint, at squared distance $(1-r)^2|Z|^2+1-r^2|Z|^2\le 1-|Z|^2+2\eta$ from padded $\widehat Z$. For two inputs in common coordinates, each Gram marginal changes by at most twice the list distance in normalized HS (expand the difference of column or row Gram matrices). The square root on matrices $\ge\eta I$ is $1/(2\sqrt\eta)$-Lipschitz in HS by diagonalizing the two roots on opposite sides of the Sylvester equation. On doubled lists the completion costs at most $\sqrt{r^2+r^4/\eta}\le\eta^{-1/2}$ in Lipschitz constant by the Gram and root estimates, and is conjugation equivariant. Doubling before completion requires that the target be self-adjoint **as a channel**, not as an ordered list. For the race this is automatic after assembling the palindromic mixtures. It would be wrong to symmetrize individual nonsymmetric product terms and require approximation to each term separately. If the approximations are concatenated with the same square-root weights as the targets, squared errors, lost mass and squared energies are weighted averages. Symmetrizing the whole concatenation therefore suffices and avoids infinite lists.

Call a self-adjoint bistochastic channel **good for $A$** when $E_A\le\alpha=\sqrt\delta$; energy is independent of list realization as explained below. We need the following charts in both orders on the same sequence of models. For every integer $n\ge 2$, choose $n+1$ fixed prefix maps $q_0,\ldots,q_n$ taking the support half of $A'$ onto pairwise disjoint proper clopens. For $j\ne i$,

$$q_j^{-1}q_i A' q_i^{-1}q_j\subset A,\qquad E_{A'}(q_i^{-1}q_j X)\le C_n(E_A(X)+\delta).$$

The first inclusion follows by support and the second by finitely many fixed word comparisons. Define $p_i=q_iU_A^k$. Fix an omitted chart $i$. Take any mixture of products of one to three lists $p_j F$ with $j\ne i$, allowing repeated indices and arbitrary good $A$ inputs. Suppose the **whole target** is self-adjoint. Its pullback by $p_i^{-1}$ is approximable to list distance $1/n$ by a good $A'$ channel, as follows.

For each product form, in its given order,

$$ Z=\Lambda_{A'}^k\left(\prod_{t=1}^l(q_i^{-1}q_{j_t}) \Lambda_A^k F_t\right).$$

By the product rule for commutators the input of the last smoothing has energy at most $C_n(\kappa^k\alpha+\delta)$. Therefore $E_{A'}(Z)\le C_n(\kappa^{2k}\alpha+\delta)$. Its distance to the bare pullback is at most $C_n(\alpha+k\delta)$ by the drift estimate and telescoping. Lost mass $1-|Z|^2\le C_n(\alpha^2+k\delta^2)$ follows from the squared loss estimate and $1-|XY|^2\le 2-|X|^2-|Y|^2$ for sub-bistochastic lists, by $\tau((I-\operatorname{col}(X))(I-\operatorname{row}(Y)))\ge0$. The constants here precede $k$. Concatenate before repair; squared errors, squared energies and deficits average. Double and complete once as above.

Choose $\eta=1/(128n^2)$, then $k$ so $\eta^{-1/2} C_n\kappa^{2k}\le1/2$, then take a sufficiently late model so $\eta^{-1/2} C_n\delta\le\alpha/2$ and total distance is at most $1/n$. Choose for both orientations simultaneously. These estimates hold for *all* inputs, including ones selected later. Taking a subsequence indexed by $n$ makes these errors vanish.

For the common reader let $B,H_0$ lift the mark and inverter in $A'$, and set $V=(B,B^*)/\sqrt2$. This is good for $A$ by disjoint support in late models, that is, once $C\delta\le\sqrt\delta$. Put $Q=p_0 V$, $H=p_0 H_0 p_0^{-1}$ (literal unitary conjugation on the single matrix). Then

$$ |[H,Q]|^2=\|B-I\|_2^2+O(\delta),$$

by inversion and $B^3\simeq I$. Meanwhile $|[H,p_j X]|\le 1/n$ for good $A$ inputs and $1\le j\le n$, taking the model late enough. Indeed $p_j^{-1}p_0 A' p_0^{-1}p_j\subset A$ since $U_A A' U_A^{-1}\subset A'$ and $U_A^{-1} A U_A\subset A$. Here a bound depending on both $n,k$ is harmless since both were fixed before the model. No regular trace assumption is needed.

## 4. The channel game

Use $\tau=\operatorname{Tr}_d/d$, $\mathcal H=L^2(M_d,\tau)$, and $\operatorname{Tr}$ the ordinary trace on operators on $\mathcal H$. Write $L_v,R_v$ for left and right multiplication. Let $X=(X_i)$ have $\sum_i X_i^*X_i=\sum_i X_iX_i^*=I$. Its normalized Choi state is $S_X=\sum_i |X_i\rangle\langle X_i|$ of trace one. A product $YX$ has entries $Y_jX_i$; channel action is $\Phi_X(v)=\sum X_i v X_i^*$. A convex combination means mixture of states (concatenate lists scaled by square roots). All formulas depend only on states. In particular

$$S_{YX}=\sum_j L_{Y_j}S_X L_{Y_j}^*=\sum_i R_{X_i}S_Y R_{X_i}^*.$$

Both maps on states are bistochastic. For an input effect $e$, $\operatorname{Tr} R_e S_X=\tau(e)$.

Choose a spectral Kraus list $X_i=\sqrt{x_i}u_i$, where $u_i$ are orthonormal eigenvectors of $S_X$ with eigenvalues $x_i>0$. Its scale POVM on the input is

$$E_x^X=\sum_{i:x_i=x}X_i^*X_i.$$

It is intrinsic. Its trace is the size-biased eigenvalue law. Define $f_c(t)=t/(c+t)$ and $g_c(t)=tf_c(t)$ for $c>0$. For $k>0$ define

$$U_k(A,D)=\sum_{a,d}\tau(E_a^A E_d^D)\frac{d}{ka+d}=\sum_a\operatorname{Tr} W_a g_{ka}(S_D),\qquad W_a=R_{E_a^A}.$$

The coupling is a probability law even when effects do not commute. Average $U_k$ over any fixed probability law on the positive rationals giving positive weight to each and invariant under $k\mapsto1/k$; call this $U$. Then $U(A,D)+U(D,A)=1$. Simultaneous unitary conjugation preserves $U$.

Each $g_c(t)=t-c+c^2/(c+t)$ is operator convex. Consequently $U$ is convex in the second variable and concave in the first. For any bistochastic $Z$,

$$U_k(A,ZD)\le U_k(A,D).\tag{1}$$

Indeed the left multiplication map on states is unital and its trace adjoint fixes every $W_a$. For an exact defect formula suppose $S_0=\sum_j V_j S_j V_j^*$, $\sum_j V_j V_j^*=I$ on $\mathcal H$. Then

$$\sum_j V_j g_c(S_j) V_j^*-g_c(S_0)=\sum_j B_j(S_j+cI)B_j^*,\quad B_j=f_c(S_0)V_j-V_j f_c(S_j).\tag{2}$$

Expand using $f_c(t)(t+c)=t$. For (1) take $V_j=L_{Z_j}$, $S_j=S_D$. For mixtures take scalar $V_j=\sqrt{p_j}I$. A vanishing averaged Jensen gap forces a vanishing gap at each fixed rational $k$.

## 5. Uniform continuity even for small atoms

For fixed $A,k$ and $S=BB^*$ with $B$ any rectangular factor (e.g. a padded Kraus list viewed as columns), set $F(S)=\sum_a\operatorname{Tr} W_a g_{ka}(S)$. The derivative with respect to $S$ is represented by

$$G=I-\sum_a h_a(S)W_a h_a(S)=I-\Psi,\qquad h_a(t)=ka/(ka+t).$$

This follows by differentiating the inverse. Although we lack a uniform operator norm bound on $\Psi$, we have $\|\Psi B\|_{\rm HS}^2\le8\operatorname{Tr} S$ (ordinary HS). Take a unit eigenvector $v$ with eigenvalue $x>0$. Then $\|1_{S\le x} \Psi v\|\le2$. Indeed $h_a(y)=1-\int_0^y ka/(ka+t)^2\,dt$. The constant term after projection has norm at most one by $\sum W_a=I$. For $0<t<x$ the integrand projects by $1_{t\le S\le x}$ the vector $\sum_a h_a(x)ka/(ka+t)^2 W_a v$, of norm at most $1/x$ since each coefficient lies in $[0,1/x]$. Integrate. Now sum squared matrix entries of $\Psi$ weighted by the column eigenvalue. Entries above that eigenvalue in row scale are bounded in total by the opposite triangle by Hermitian symmetry and swapping the weights. This proves the bound, including zero eigenvalues. Hence $\|GB\|_{\rm HS}\le(1+\sqrt8)\|B\|_{\rm HS}$. Interpolate factors linearly between two norm-one lists:

$$|U(A,D)-U(A,D_1)|\le 2(1+\sqrt8)\,\|B_D-B_{D_1}\|_{\rm HS}.\tag{3}$$

The interpolation need not preserve marginals. Taking positive square roots as factors gives continuity on each finite-dimensional state space, also in the first argument by symmetry. List HS distance uses normalized matrix HS on entries.

## 6. Rigidity of a self-race

Consider any sequence of bistochastic channels $Y$ self-adjoint as maps for the tracial inner product. Equivalently $S=S_Y$ is invariant under $v\mapsto v^*$ on $\mathcal H$. Choose a Hermitian spectral Kraus list $(v_i)$: each eigenspace has a real orthonormal basis for this conjugation, and we scale by the square roots of eigenvalues $x_i$. Write $E_a=E_a^Y$, $W_a=R_{E_a}$. Suppose

$$U(Y,Y^3)\ge\tfrac12-o(1).\tag{4}$$

### Reflected paths force comparable local scales

The laws $\tau(E_a E_x)$ have tight scale ratios:

$$\lim_{\lambda\to\infty}\limsup\sum_{x\ge \lambda a}\tau(E_a E_x)=0,\tag{5}$$

and likewise with $a,x$ interchanged by trace symmetry. The outer limit may use integers. The inner limit superior is along the given sequence.

Set $\Theta=S_{Y^3}$. Apply (2) to the left multipliers $L_{v_l v_j}$ with the input states all $S$. By (1),(4) the defect tends to zero at each fixed positive rational $k$. Discard the nonnegative $kaI$ part of $S+kaI$ in (2), then use the spectral list for $S$. This gives

$$\sum_{a,i,j,l}\left\|W_a^{1/2}\big(f_{ka}(\Theta)-f_{ka}(x_i)I\big)|v_l v_j v_i\rangle\right\|^2=o_k(1).\tag{6}$$

Here vectors are matrices and the norm is on $\mathcal H$. For each $a$ the sum of outer products of $|v_l v_j v_i\rangle$ with $x_l\le a$ is at most $a I$: start from the corresponding spectral truncation of $S$ and apply the unital right-multiplication map for $Y^2$. Consequently

$$\sum_{a,i,j,l:x_l\le a}\|W_a^{1/2} f_{ka}(\Theta)|v_l v_j v_i\rangle\|^2\le\sum_a a\operatorname{Tr} W_a f_{ka}(\Theta)^2\le1/(4k),$$

since $f_c(t)^2\le t/(4c)$ and $\sum_a W_a=I$. Restrict further to $x_i\ge ka$ so $f_{ka}(x_i)\ge1/2$. By (6) and triangle inequality in the sum of squares,

$$\sum_{a,i,j,l:x_i\ge ka,\ x_l\le a}\|W_a^{1/2}|v_l v_j v_i\rangle\|^2\le1/k+o_k(1).\tag{7}$$

The full law before restriction is the length-four path with weights $\|v_l v_j v_i v_h\|_2^2$, summed over $h$ of scale $a$, because $v_h$ is Hermitian. It is invariant under reversal. Set

$$P=\sum_{h,i:x_i\ge kx_h}v_i v_h^2 v_i,\qquad p=\tau(P)=\sum_{x\ge ka}\tau(E_a E_x).$$

The weight of paths with both $x_i\ge kx_h$ and $x_j\ge kx_l$ is $\tau(P^2)\ge p^2$, by cyclicity. At least half of it has $x_l\le x_h$ by reversal. This is a subevent in (7). Thus $\limsup p\le\sqrt{2/k}$, proving (5). No independence of the steps is used.

### From mixture defects to trace distance

Let $Z$ be any other bistochastic channel, $T=S_Z$, $M=(S+T)/2$. Suppose in addition to (4) that the mixture Jensen gap at the first argument $Y$ tends to zero:

$$\tfrac12[U(Y,Y)+U(Y,Z)]-U(Y,(Y+Z)/2)=o(1).\tag{8}$$

Then

$$\|S-T\|_1=o(1).\tag{9}$$

Indeed (2) for the mixture, keeping just $kaI$ and using triangle inequality through $f_{ka}(M)$, gives, for every fixed rational $k>0$,

$$\sum_a a\|W_a^{1/2}(f_{ka}(S)-f_{ka}(T))\|_{\rm HS}^2=o_k(1).\tag{10}$$

For any $\lambda>1$, $\epsilon>0$ there is a finite positive linear combination $r(t)=\sum b_k f_k(t)$ at rational $k$ with $0\le r(t)\le\sqrt t$ everywhere and $r(t)\ge(1-\epsilon)\sqrt t$ on $[1/\lambda,\lambda]$. Use

$$\sqrt t=\pi^{-1}\int_0^\infty f_s(t)s^{-1/2}\,ds,$$

truncate to a compact interval with positive rational endpoints and take lower sums with right endpoint for $f_s$. Uniform approximation on the displayed compact follows from uniform tail bounds and continuity.

For any state $B$ consider two vectors in the direct sum of HS spaces indexed by $a$:

$$\mathcal V(B)=(W_a^{1/2}\sqrt B)_a,\qquad \mathcal R(B)=(W_a^{1/2}\sqrt a\,r(B/a))_a.$$

The first has norm one, the second at most one, and $\|\mathcal V(B)-\mathcal R(B)\|^2\le1-\|\mathcal R(B)\|^2$ by scalar functional calculus under the weighted trace. By (5), $\liminf\|\mathcal R(S)\|^2$ can be made arbitrarily close to one: the weights of the $x$-eigenvalues in the squared norm of $\mathcal V(S)$ at index $a$ are exactly $\tau(E_a E_x)$. By (10), for this fixed $r$, $\|\mathcal R(S)-\mathcal R(T)\|\to0$. Hence both reconstructed vectors have nearly full norm; triangle inequality gives $\|\sqrt S-\sqrt T\|_{\rm HS}=\|\mathcal V(S)-\mathcal V(T)\|\to0$. This implies (9) by Schatten Cauchy–Schwarz. No tightness hypothesis on $Z$ is required.

## 7. How minimax forces both small defects

The good channel sets for the two halves are nonempty compact convex sets of Choi states. Indeed the marginal equations are linear, the self-adjoint condition is real-linear, the identity channel is good, and squared list displacement under conjugation by a unitary $W$ is the expectation in the state of $(L_W-R_W)^*(L_W-R_W)$. Conversely positive states with the marginal equations admit finite spectral Kraus lists. Invoke finite-dimensional continuous convex-concave minimax (Sion). If the value is at least half take the maximizing channel; if less, take the minimizing channel and reverse the order by antisymmetry. Thus on each selected model, in one orientation, there is a single good $A$ channel $X$ with $U(X,D_1)\ge1/2$ for every good $A'$ opponent $D_1$.

Write $X_i=p_i X$ for $1\le i\le n$, $Y=\sum_{i=1}^n X_i/n$ as a channel mixture. Use $Q,H$ of §3. Thus $|[H,Y]|\le1/n$ in list norm but $|[H,Q]|\ge\beta-o(1)$.

For each of the following **self-adjoint channel targets**

$$D=Y^3,\quad Y^2,\quad Y Q Y,$$

we have $U(Y,D)\ge1/2-o(1)$. Indeed replace $Y$ in the target by the mixture omitting $X_i$ and renormalizing. The list error is $O(n^{-1/2})$: compare coefficients in the direct sum and telescope at most three bistochastic factors. The modified target is still self-adjoint, and its conjugate by $p_i^{-1}$ is approximable by a good channel for the opposite half by §3. By minimax, invariance and (3), $U(X_i,D)\ge1/2-o(1)$ uniformly. Average and use concavity in the first slot. The same conclusion holds for the target $(Y^2+YQY)/2$ by the **same approximation argument**, not by convexity in the second slot.

This gives (4), and with $Z=QY$, (1) gives

$$1/2-o(1)\le U(Y,(Y^2+YQY)/2)\le U(Y,(Y+Z)/2)\le[U(Y,Y)+U(Y,Z)]/2\le1/2.$$

In particular (8) holds. Thus $\|S_Y-S_{QY}\|_1=o(1)$. But squared list commutator with $H$ is the expectation of $(L_H-R_H)^*(L_H-R_H)$, of norm at most four, in the Choi state. It must therefore vanish for $QY$ too. This contradicts

$$\|[H,QY]\|_{\rm list}\ge\|[H,Q]\|_{\rm list}-\|[H,Y]\|_{\rm list},$$

by the product rule and list isometries. This rules out a separated mark.

## 8. From the marked obstruction to linear collapse

An injective homomorphism into a normalized HS unitary metric ultraproduct supplies lifts of finitely many generators with all relators tending to identity and the nontrivial mark separated, by taking one index at a time from finite intersections of ultrafilter-large sets. Thus no convention about regular trace microstates is needed. Merely tensoring unitaries to get trace zero can fail for scalar phases.

In fact the preceding qualitative obstruction implies a **linear** estimate $\|B-I\|_2\le C\max_R\|R-I\|_2$ for all tuples and dimensions. This is a useful alternative target for refutation. Put $\Gamma(W)=W\oplus I_d$ and $F(W)=\Gamma(W)\otimes\overline{\Gamma(W)}$. This is multiplicative, and with $s=\|W-I\|_2$ its normalized trace $z=|(1+\tau W)/2|^2$ satisfies
$$0\le z\le1,\qquad s^2/4\le1-z\le s^2/2.$$
The lower bound uses $|\tau W|\le1$ and the upper bound uses $|1-\tau W|^2\ge0$. If $m=\|B-I\|_2>0$ and relator error $\delta=o(m)$ along tuples, apply $F$ and then the $j=\lceil m^{-2}\rceil$ tensor power to each generator. Relator errors are at most $\sqrt j\,\delta=o(1)$ since $1-z^j\le j(1-z)$, while the mark trace is at most $e^{-1/4}$. This contradicts the separated-mark obstruction. By simplicity, every fixed generator is a finite product of conjugates of the mark and its inverse modulo relators, so a linear estimate for the mark gives one for each generator. This concludes the proposed proof.

## Scope and review

The companion directory `two-tapes-branches/` contains the original quantum-cool, quantum-split and quantum-race proposals and four audit reports: restore-check, reflect-check, payoff-check and independent-2V. The present version uses the finite self-adjoint completion only. Among points to scrutinize are simultaneous choice of precision before minimax, stability of the payoff near tiny eigenvalues, and the reflected-path use of both marginal identities. Checks by parallel workers are not external mathematical validation.
