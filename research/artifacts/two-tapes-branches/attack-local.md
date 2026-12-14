# Local audit and a finite sums-of-squares route for the two-tape Kazhdan estimate

**Finding.** I found no failure in the cheap diagonal, smoothing, or averaging in `kazhdan-angle.md`. Here is an alternative finite certificate recipe. It replaces the approximate orthogonality arguments at both scales by exact orthogonal projections onto mutually exclusive sign patterns. In particular it gives a proposed group-ring proof, not just a statement about finite-dimensional representations. This is a symbolic construction, not a claim that a huge expanded certificate has been generated or machine-checked.

## Geometry and attempted obstructions

Use ordinary Brin $G=2V$, $R=[0]\times C$, $D=[1]\times C$, $K=G_R$ acting internally after stripping the zero. Use finite involutive generators $S$ of $K$ and $P\supset S$ of $G$, obtainable by finite generation and simplicity as in `two-tapes-choi-game.md` §1. All lengths below can use specific words, not geodesics. Internal prefix maps are always extended by identity outside $R$.

I checked the diagonal against variable row depths, repeated prefixes, the order of transfer of bits, and the possibility of powers crossing a boundary. In an internal row $(pu,qv)\mapsto(au,bv)$ extend the first tails on both sides by the same $k-|a|$ bits, the second tails by the same $d-|q|$ bits, for maximum output-first and input-second depths $k,d$. These two extensions are independent even if the original map changes area. Relabel; now only $|q|=d$ and $|a|=k$ are guaranteed. Let $F(cu,v)=(u,cv)$ for one bit $c$, and let $Y,H,X$ apply $F$ on tails respectively in the depth-$d$ second strips, refined output rectangles, and depth-$k$ first strips. These are fixed bijections preserving each cell of their own defining partition. For $i$ of length $m$ and $j$ its reversal the successive pairs are

$$ (ipu,qv)\to(pu,qjv)\to(au,bjv)\to(aiu,bv)\to(au,jbv)\to(iau,bv). $$

The operators are $Y^m,s,H^{-m},X^m,F^{-m}$ in that temporal order. In particular the variable $b$ matters at $H$ but not at $X$; $H$ has the full refined output address available. No strip operation is being implemented by $2^m$ calls. This proves $B_s=\prod_i a_i(s)=F^{-m}X^m H^{-m}sY^m$, where $a_i$ localizes an internal action behind the first-tape address $i$. Consequently $D_m^2=\sum_s |B_s|_S^2=O((1+m)^2)$ using these words. The outer map $t:0,10,11\mapsto00,01,1$ sends $R$ strictly inside itself, not onto itself. Thus $U=t^{-m}$ satisfies $sU=U a_0(s)$, where $0$ as a copy index means $0^m$. This direction is essential.

The one-tape Haagerup example $V$ does not inherit the cheap diagonal argument: there is no spare tail. Indeed a nonidentity prefix flip applied after $m$ bits in $V$ needs at least $2^{m+1}$ leaves (a shorter row cannot fix all initial $m$ bits and change the next one for every tail); one-tape word products grow at most linearly in leaf count by common tree refinement. In two dimensions transverse cuts invalidate that linear bound. Nor would an almost-invariant sequence for a subgroup contradict a gap in $G$; the estimate below requires displacement for the outer $t$ and the charts. I did not obtain a contradiction from these comparisons. A direct shortcut projecting $R_i v$ onto a single generator's odd space and invoking contractivity there would be invalid: $R_i$ need not commute with its own individual generators. The proof uses positivity only after summing over $s$.

## Algebraic conventions

Write $|x|^2=x^*x$ with summation over entries for columns, $2\Re\langle x,y\rangle=x^*y+y^*x$. All inequalities mean that right minus left is a finite sum of hermitian squares in $\mathbb R[G]$. A formal $v$ denotes right multiplication (set $v=1$ for the actual identity). Put $e(v)^2=\sum_{s\in S}|(s-1)v|^2$, $E(v)^2=\sum_{g\in P}|(g-1)v|^2$. For an $S$-word $w$ of length $l$, $|(w-1)v|^2\le l^2 e(v)^2$: telescope into $l$ unitary translates and use $l\sum |x_i|^2-|\sum x_i|^2=\sum_{i<j}|x_i-x_j|^2$. Likewise for $P$. Convex averages satisfy the corresponding Jensen inequality by weighted pairwise differences. Young's inequality uses $|\sqrt\delta x- y/\sqrt\delta|^2$. All coefficients in expanded inequalities can be taken rational, with positive rational weights on squares.

For commuting involutions $A_i$, set $P_i^-=(1-A_i)/2$, $Q_i=P_i^-\prod_{j\ne i}(1-P_j^-)$. These are mutually orthogonal $Q_i$, so $1-\sum Q_i$ is also a projection. Two useful identities/inequalities are

$$ Q_i(\prod_j A_j-1)=Q_i(A_i-1),\qquad 1-Q_i\le (1-P_i^-)+\sum_{j\ne i}P_j^-.$$

The second has an explicit squares expansion: decompose into all products of the commuting sign projections, each equal to its own square; on each pattern the difference is the number of wrong signs minus the indicator of any wrong sign.

## Local certificate

Set $N=2^m$, $A_{is}=a_i(s)$, $d_i=(A_{is}-1)_{s\in S}$ a column, $M=4|S|$, $h_i=1-d_i^*d_i/M$, $R_i=h_i^p$, $y_i=d_iR_i v$, $z_i=d_i v$, $Z=((B_s-1)v)_s$. Fix internal words $w_i$ permuting addresses and carrying copy zero to $i$ with identical tails. Keep the finite constants

$$ A=\sum_{i,s}|A_{is}|_S^2,\qquad B=\sum_i |w_i|_S^2,\qquad \eta=M/(2p+1). $$

For $h=h_i$, both $h$ and $1-h$ are averages of projections $(1\pm A_{is})/2$. Every nonnegative integer power of $h$ is SOS (use a middle $h$ for odd powers). The following identities give the two smoothing estimates without functional calculus:

$$ 1-(2p+1)(1-h)h^{2p}=h^{2p+1}+\sum_{j=0}^{2p-1}(1-h)(h^j-h^{2p}), $$
$$ (1-h)(h^p-h^{2p})=\sum_{j=p}^{2p-1}(1-h)h^j(1-h). $$

Each summand in the first sum expands in the same sandwiched form. Hence $|d_iR_i x|^2\le\eta|x|^2$ and $\Re\langle y_i,z_i\rangle\ge |y_i|^2$. These are direct-sum estimates with no dimension, trace, or spectral-gap parameter.

For each $s$ use $Q_{is}$ from the sign construction on $(A_{js})_j$; $Q_i$ acts diagonally on the column. Then $Q_i z_i=Q_i Z$. The $i$ sign of $y_{is}$ is exactly odd. For $j\ne i$, $A_{js}$ commutes with the entire $i$ column and the smoother. Bounding a single coordinate by the full column gives

$$ |(A_{js}-1)y_{is}|^2\le |d_iR_i(A_{js}-1)v|^2\le\eta |z_{js}|^2. $$

Thus $\sum_i |(1-Q_i)y_i|^2\le \eta(N-1)A e(v)^2/4$. For rational $\delta>0$,

$$ 2|y_i|^2\le 2\Re\langle y_i,z_i\rangle\le |y_i|^2+|Q_i Z|^2+\delta |z_i|^2+\delta^{-1}|(1-Q_i)y_i|^2. $$

Summing uses $\sum_i|Q_i Z|^2\le |Z|^2\le D_m^2e(v)^2$. Also $w_i y_0-y_i=d_iR_i(w_i-1)v$ entrywise, so $N|y_0|^2\le 2\sum_i |y_i|^2+2\eta B e(v)^2$. With $L=UR_0$ this proves

$$ e(Lv)^2=|y_0|^2\le \frac{2}{N}\left[D_m^2+\delta A+\eta\left(B+\frac{(N-1)A}{4\delta}\right)\right] e(v)^2. $$

Choose $m$ with $D_m^2\le N/32$, then $\delta=N/[32(A+1)]$, then $p$ so the term multiplied by $\eta$ including that factor is at most $N/32$. The coefficient is at most $3/16<1/4$. No length of a copy or intertwiner must be uniform in $m$; their words are frozen before $p$. The operator $L$ is a finite rational convex average supported on words of $P$-length at most $J=m|t|_P+p\max_s |A_{0s}|_S$. In particular $e(L^k v)^2\le4^{-k}E(v)^2$ by substitution. The stronger drift comparison with $U^k$ is not required.

## Global certificate

Take a common small rectangle $B_0$ for $P$ as in `kazhdan-angle.md`: choose a point off the finite union of boundaries of closed fixed sets, then shrink to a single row per generator, fixed pointwise or disjoint from its image. Take $n=2^r$ first-tape descendants $D_i$ and charts $q_i:D\to D_i$ extended to $G$. Their $P$-lengths are $O(1+r)$ by a fixed chart to $B_0$ followed by fixed child insertions in reverse bit order. Put $k=r^2$, $H=1+kJ+\max_i |q_i|_P$, $v_i=q_i L^k v$, $W=n^{-1}\sum_i q_i L^k$. Then $|v_i-v|^2,|(W-1)v|^2\le H^2 E(v)^2$ by word support. For each $g\in P$, $x_i=(g-1)v_i$ satisfies $|x_i|^2\le T E(v)^2$, $T=2+8H^2$, by splitting at $v$.

If $g$ moves $B_0$ disjointly, let $\tau_i$ exchange $D_i$ and $gD_i$ along $g$ and its inverse. The supports are pairwise disjoint, and **$g$ commutes with each $\tau_i$** because $g$ is involutive and preserves the union of the exchanged pieces, acting there by the exchange. Let $b_r\ge1$ bound the internal $S$-lengths, over all generators, of

* $q_i^{-1}gq_i$ in the fixed case;
* $q_i^{-1}g^{-1}\tau_i q_i$ and $q_i^{-1}\tau_j q_i$ for $j\ne i$ in the moving case.

They fix $D$ pointwise. One can take $b_r=2^{O(1+r)}$: all tables have depth $O(1+r)$ by word composition, including the swap using its two rows and an identity grid; restriction to $R$ costs at most one extra bit. A depth-$h$ table has at most $4^h$ leaves. The two-dimensional recursive split works since a first-spanning leaf would intersect a distinct second-spanning leaf. Convert splits top down to first-tape splits by localized second-to-first transfers, then rotate to combs and permute adjacent leaves. This uses $O(n'^2)$ operations for $n'$ leaves at depth at most $n'$, each costing $O(1+n')$ by fixed child insertion charts. Thus the bound is intrinsic, not an undistortion assertion. For an enumeration recipe one can use shortest internal lengths by breadth-first search and prefix-table equality.

Put $a^2=b_r^2 4^{-k}$. In the fixed case $|x_i|^2\le a^2 E(v)^2$. Otherwise $|(\tau_i-g)v_i|^2\le a^2 E(v)^2$ and $|(\tau_j-1)v_i|^2\le a^2 E(v)^2$ for $j\ne i$. Hence $|(1+\tau_i)x_i|^2\le4a^2 E(v)^2$ by $(1+\tau_i)(g-1)=(1+\tau_i)(g-\tau_i)$, and $|(1-\tau_j)x_i|^2\le4a^2 E(v)^2$ by commutation. Now use the exclusive projections $Q_i$ for the $\tau_i$ to get $|(1-Q_i)x_i|^2\le n a^2 E(v)^2$. Split the average of the $x_i$ into projected terms (exact orthogonality) and errors (Jensen). In either case

$$ E(Wv)^2\le |P|\left(2T/n+2n b_r^2 4^{-k}\right)E(v)^2. $$

Take the first positive $r$ making the coefficient at most $1/4$; such $r$ exists by the growth bounds. The geometry uses no global walk symmetry: each step first smooths in the deep copy then applies $U$, repeated $k$ times, and finally applies one random chart on the left. Orthogonality is per fixed generator, not between different generators. The $n$ loss in the error is harmless.

## Laplacian identity

Let $d=(g-1)_{g\in P}$, $\Delta=d^*d$. The preceding calculation gives $W^*\Delta W\le\Delta/4$, $(1-W)^*(1-W)\le H^2\Delta$. Complete two squares:

$$ 2\Delta=2\Re\langle d,dW\rangle+2\Re\langle \Delta,1-W\rangle\le \Delta+\Delta/4+4H^2\Delta^2+\Delta/4. $$

Thus $\Delta^2-(8H^2)^{-1}\Delta$ is a finite sum of hermitian squares by the displayed rules. The normalization here is $\Delta=2\sum_{g\in P}(1-g)$, twice the usual involutive unnormalized Laplacian. This is an algorithm with exact stopping tests given the finite generating tables; it is not intended to yield a competitive numerical gap. In any unitary representation it excludes spectrum of $\Delta$ in $(0,1/(8H^2))$, and the kernel is exactly the invariant space.
