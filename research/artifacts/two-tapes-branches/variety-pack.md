# Packing varieties by logarithmic design and sliced tangents

**Partial.** This bridge needs neither linearity nor irreducibility. One optimum gives a single flag controlling arbitrarily many target components, and the source comparison uses independent generic tangents. For unrestricted good relations it forces a collapse under small cuts, moving tangent tests or a change of graph scale. It is not a contradiction. Work over the complex numbers with unnormalized dimensions. Use the strict packing lemma and notation $b(A,B)$ of `rank-coupled.md`, the principal flag of `packing-audit.md` and the chart inputs of `relation-game.md`.

## Design lemma

For a positive flag $B$ set
$$J_B(f)=\sum_t [f(B(t))-f(B(<t))]/t=\sum_t \Delta(1/t)f(B(t)),$$
where the drop is to the next reciprocal, finally zero, and $f(0)=0$. For induced price sums $w_A$, this gives $J_B(w_A)=\sum a/b$ in a common basis.

Take any finite collection of irreducible matrix varieties $X_i$ including the scalar line. Dense constructible pieces suffice, using closures. Put
$$f_i(T)=\dim\overline{\{x|_T:x\in X_i\}}.$$
It is monotone submodular: at a common generic smooth point for four fixed tests the dimensions are ranks of the restrictions of the tangent pencil by characteristic-zero generic smoothness. At **every** smooth point each tangent restriction rank is at most this number by maximality of generic rank. There need not be one point simultaneously attaining equality for all tests.

For probability vectors $p$ form $f_p=\sum p_i f_i$ and its principal flag $A_p$ (largest minimizers of $f_p(T)-t\dim T$). We have $f_p\ge w_{A_p}$, equality on the flag. Maximize
$$\Phi(p)=\sum_{a\in A_p}\log a$$
with multiplicities and $\log0=-\infty$. An optimum exists with positive prices, and every optimum with $A=A_p$ satisfies
$$ J_A(f_i)\le d\quad\text{for every }i,\qquad J_B(f_p)\ge\sum a/b\quad\text{for every positive }B.\tag{1}$$
Indeed
$$\Phi(p)=\inf_B\{J_B(f_p)+\textstyle\sum\log b-d\}.$$
For positive prices use $x-1-\log x\ge0$ on the coupled ratios and equality at $A_p$. The equality flag is unique since matching all prices on a common basis identifies filtrations. At zero prices replace zeros by a positive number tending to zero. This proves upper semicontinuity; the scalar line gives a finite competitor. Toward component $i$ let $p_s=(1-s)p+s e_i$. Prices stay in a compact positive interval near $s=0$ since $f_{p_s}(T)\ge(1-s)\min(A_p)\dim T$ and the total is bounded. Along any sequence $s\downarrow0$ take a subsequence with constant layer dimensions and all integer $f_j$ values on the optimizing chain fixed. There are finitely many such data in fixed dimension. Replace the chain by any realizing those data and take a limit of the prices, coalescing ties. By comparison with $A_p$ the limiting weighted chain is optimal at $p$, hence equals $A_p$. Thus $J_{A_{p_s}}(f_i-f_p)\to J_{A_p}(f_i-f_p)$. The difference quotient lies between the varying and fixed evaluations by the infimum formula. Optimality proves (1), with equality on the support for the first inequality.

## Sliced tangent comparison

In one transported cross pair write $A,p$ for a source design, $B$ for a target design. Assume exact fixed finite reader $H$, normalized source commutator errors $o(1)$, and that every fixed sum $\sum_k u_k x_k$ with $u_k\in\mathbb C[H]$ and independent inputs in any one source piece is within rank $o(d)$ of the target union. Dense constructible inputs suffice. Errors uniform over components for each fixed list. Put $V=\bigoplus_\pi E_\pi\otimes U_\pi$, $n_\pi=\dim E_\pi$. Use one unit $u_k=e^\pi_{rs}$ per triple $(\pi,r,s)$ of degree $n_\pi\ge R$. Let $P$ denote averaging by reader conjugation.

For **each** source component $i$ independently the following construction works. Use as sum $\sum_k u_k P(x_k)$, still rank-close by commutation. A component of the incidence of nearby target matrices dominates the product of source pieces, by irreducibility and finiteness. Its target image closure $Y$ lies in some target component $j$. At a smooth submersive incidence point of maximal difference rank, with smooth image in $Y$ and generic smooth input tuple, differentiation gives
$$ D=\sum_k u_k P(L_k),\quad L_k=T_{x_k}X_i,\qquad D|_{W\times C}\subset (T_yY)|_{W\times C}.$$
Here $W,C$ can be taken invariant by intersecting the kernel and image annihilator of the difference with all reader translates; further restrict $W$ to types of degree at least $R$. Thus $C$ loses $o(d)$ and $W$ loses at most $d\Pr_V(n_\pi<R)+o(d)$. Also require $L_k$ and $P(L_k)$ to agree on this corner for all $k$: differentiate $x_k-P(x_k)$ at maximal rank on $X_i$ and intersect all the corresponding kernels, annihilators and translates. All extra losses are $o(d)$ for fixed reader. Generic here allows any prescribed dense open of tuples. The use of $Y$ avoids any smoothness assumption at the target point in the larger component.

Let $G$ be the principal flag on $W$ of $f(T)=\dim D|_{T\times C}$. The pencil is stable under right diagonal reader units (independent variables at every unit), so the thresholds of $G$ split as $\bigoplus_{\pi,s}e_s\otimes T_{\pi s}$. Indeed they are fixed by invertible diagonal matrices by uniqueness. They need not be invariant under permutations. By the incidence and (1),
$$ J_B(T\mapsto w_G(T\cap W))\le J_B(f_j^{\rm target})\le d.$$
Thus for $z>0$ a subspace $Q_i\le W$ of loss at most $d/z$ inside $W$ carries $B(t)$ into $G(<zt)$ for every $t$, by common basis and Markov, allowing zero $G$ prices.

For a split space $S=\bigoplus S_{\pi s}\le W$ define
$$ h_i(S)=\sum_{\pi,s}\frac1{n_\pi}\sum_r \dim L_{\pi rs}|_{S_{\pi s}\times C}.$$
On a single input slice the averaged pencil acts by one multiplicity matrix, and routing its output from $s$ to $r$ preserves the dimension since $C$ is invariant. Distinct units give independent matrix blocks on split inputs. Hence $h_i(S)\le f(S)/R$. In particular, writing $S_i(t)=G(zt)$,
$$ \sum_t\Delta(1/t) h_i(S_i(t))\le zd/R.\tag{2}$$
Indeed $f(G(zt))=w_G(G(zt))$ and each positive price $g$ contributes at most $g/(g/z)=z$ to the reciprocal sum before division by $R$. Zero prices contribute nothing.

## What must collapse

Compare the ideal projected dimensions on $B$ with the following explicit weakened test. For each component separately take generic tangent tuples, an invariant output deletion $o(d)$, an input subspace $Q_i$ losing at most $d(\Pr_V(n_\pi<R)+1/z)+o(d)$, and nested split spaces $S_i(t)$ containing $B(t)\cap Q_i$ supported on the large types. Allow the agreement corner above for averaging. Then some such choices satisfy
$$\sum_i p_i\sum_t\Delta(1/t)h_i(S_i(t))\le zd/R.$$
With $z=\sqrt R$ and regular $S_3^m$ readers, first take $R$ large then $m$ large, models late. In contrast, if $b(A,B)\ge\eta$ the ideal test $J_B(f_p)$ is at least $\eta d$ by (1). Thus **any** lower bound by a fixed positive fraction of $d$ for the weakened test whenever $b(A,B)\ge\eta$ excludes such a pair. For the same families in both roles, $\eta=1/12$ suffices by three-chart packing. One may let reader sizes grow arbitrarily slowly by diagonal selection, making both relative cuts and the weakened test tend to zero. This condition is weaker than requiring a multiplicative bound against $J_B(f_p)$, which can be arbitrarily large due to a tiny exceptional set.

For a single linear pencil all tangents coincide and $h_i(S)\ge\dim L|_{S\times C}$ by subadditivity across input slices. This recovers the robust linear criterion: apply its lower bound to $B(t)\cap Q_i\cap U$ and sum reciprocals, losing only the missing dimensions and exceptions in the bad count. For a bounded number of linear pieces intersect all $Q_i$ first; one still needs output robustness of the mixture. Unboundedly many pieces need not share an input cut.

## Application without graph restoration

For each half let $\mathcal X(s)$ consist of matrices whose graphs are within $D$-distance $s$ of some good relation of energy at most $\alpha$ as in `relation-game.md`. These sets are constructible by finite rank tests and projection, and include the scalar line. Use dense irreducible pieces and that line. Take $\alpha=o(s)$, $s=o(s^+)$, $s^+=o(1)$. The cross comparison holds from $\mathcal X(s)$ to $\mathcal X(s^+)$. Indeed source commutator rank is $O_H(s+\alpha)$ normalized. For a fixed finite sum choose the cooling depth so each transported relation has target energy at most $\alpha$ divided by twice the number of group terms in the expanded sum, including the reader contributions as in `packing-audit.md`. Compose and sum these relations, scaling outputs for nonzero coefficients (skip zero terms). The result is good by subadditivity and within $O_H(s+\alpha)$ of the desired graph, hence that very graph qualifies at the larger scale. Reader repair costs are absorbed here taking the scales sufficiently slowly, or with repairs of order relator error for a fixed group. One may equally use constructible skeletons inside these sets covering them up to rank $o(s^+d)$ at the target and $o(sd)$ at the source. That small target covering error for the larger set is only needed on the generated sums. No uniformity in reader size is required.

Use small-scale designs in both orientations for the packing lemma. Somewhere $b(A,B_{\rm small})\ge1/12$. For any fixed $K>1$, use
$$ b(A,B_{\rm small})\le b(K A,B_{\rm large})+b(B_{\rm large}, K B_{\rm small}).$$
This follows by composing strict witnesses. Thus either a half has growth by factor at least $K$ on mass $1/24$ or the ideal source test against the large target is at least $d/(24K)$ while the weakened test tends to zero. This alternative holds for arbitrary fixed $K$ with readers taken sufficiently large. It is not a dichotomy of mutually exclusive possibilities.

## Failures to keep in view

* Generic tangent equality for each fixed test does not imply uniform equality. For rank-one matrices $x=uv^t$, the tangent has form $u a^t+b v^t$. On the moving hyperplane $\ker v^t$ it only gives $d-1$ parameters instead of the fixed-test $2d-2$. Cutting the output by $u^\perp$ as well kills it entirely. More generally a determinantal ball of radius $r=o(d)$ is annihilated tangentially on the kernel and image-annihilator corner at a rank-$r$ point. Such noise is built into raw graph neighborhoods. Even with a scalar line added by Minkowski sum one keeps only that line on the corner. For $1\le r<d$ the uncut dimension on $V$ is then $r(2d-r)+1$, whereas after the cut at most one parameter remains.
* Do not specialize all independent incidence points to the same source point. Restricted target inclusion is not closed when the right side loses rank. Even replacing inclusion by dimension inequalities on $B(t)\cap W$ is unsafe when the intersections jump. For instance let $B_j$ be the coordinate prefix and take moving hyperplanes with normal $(\epsilon^{d-1},\epsilon^{d-2},\ldots,1)$. The limits of their intersections with $B_j$ are $B_{j-1}$; requiring one new subspace whose intersections are contained in all these limits forces the zero subspace. The sliced proof avoids this specialization entirely.
* Taking the maximum of projected dimensions over components need not be submodular. On three coordinate inputs use one independent variable in column 2 in one piece, and two independent variables in columns 1 and 3 in another. On $12,23,2,123$ the maxima are $1,1,1,2$. This is why the design uses a mixture, and why its upper bound is integrated on the price flag rather than pointwise.
