# From the cheap diagonal to a Kazhdan estimate for ordinary Brin 2V

**Proposed positive solution for critical review.** No Kazhdan input. The local smoothing of `two-tapes-choi-game.md` §§1–2 extends to arbitrary unitary representations. The additional step is to place the remaining support in many disjoint rectangles. For each generator the displacements in different locations are almost orthogonal by local swaps. Exponential decay of local energy pays for intrinsic word lengths while global drift grows only polynomially in the logarithm of the number of locations.

Use the group, copies, finite involutive set $S$ for $K=G_R$ and cheap diagonal identity of §1 there. Write $X=C^2$, $D=X\setminus R$. Choose a finite involutive generating set $P$ of $G$, including $S$ (finite generation and simplicity as in §1). Write $gv=\pi(g)v$ in an arbitrary unitary representation, $E(v)^2=\sum_{g\in P}\|gv-v\|^2$, $e(v)^2=\sum_{s\in S}\|sv-v\|^2$. Constants are independent of representation and vector.

## 1. Local input

There is a fixed finite convex combination $L$ of group elements with

$$e(Lv)\le\kappa e(v),\qquad \|Lv-Uv\|\le C e(v),\quad U=t^{-m},\quad 0<\kappa<1.$$

Here is the verification, to make explicit that §2 there works without trace assumptions. Use $N=2^m$, $d_i=(a_i(s)-I)_{s\in S}$, $M=4|S|$, $R_i=(I-d_i^*d_i/M)^p$, $y_i=d_iR_i v$, $z_i=d_i v$. The base of the power is a convex average of group elements and a positive contraction. We have $\Re\langle y_i,z_i\rangle\ge\|y_i\|^2$, $\|y_i\|\le\|z_i\|\le C_m e(v)$ and $\|d_iR_i\|\le\epsilon_p\to0$ by spectral calculus. A fixed intertwiner $w\in K$ taking copy $i$ to $j$ generator by generator satisfies

$$\|w y_i-y_j\|=\|d_jR_j(wv-v)\|\le C_m\epsilon_p e(v).$$

This includes generators of other copies with $j=i$. Components $y_{is},z_{is}$ are odd for $a_i(s)$, so $y_{is}$ pairs with $y_{js}$ or $z_{js}$ for $i\ne j$ to $O_m(\epsilon_p e(v)^2)$ by applying $a_j(s)$ to both. Write $Y=\sum y_i$, $Z=((B_s-I)v)_s$ for the cheap diagonals. Then

$$\|Y\|^2=\sum_i\|y_i\|^2+O_m(\epsilon_p e(v)^2),\qquad
\Re\langle Y,Z\rangle\ge\sum_i\|y_i\|^2-O_m(\epsilon_p e(v)^2).$$

Indeed telescope $B_s$ in each pairing with $y_{is}$ with copy $i$ last, and drop all preceding factors against that almost fixed vector. Since $\|Z\|^2\le O(m^2)e(v)^2$ by §1, twice the real pairing is at most $\|Y\|^2+\|Z\|^2$, and all $\|y_i\|$ agree within $C_m\epsilon_p e(v)$, we get $N\|y_0\|^2\le(O(m^2)+C_m\epsilon_p)e(v)^2$. Fix $m$ then $p$. Take $L=UR_0$; $e(Lv)=\|y_0\|$ by the copy-zero identity. The drift bound follows since $R_0$ is a fixed convex combination in $K$.

Consequently for $u=L^k v$,

$$e(u)\le\kappa^k E(v),\qquad \|u-v\|\le C(1+k)E(v).\tag{1}$$

Indeed compare first to $U^kv$ by the geometric sum, then use the global word length of $U^k$.

## 2. Word costs

A prefix table of maximum individual prefix depth $h$ on either side has word length $\le C 2^{Ch}$ in any fixed finite generating set of $2V$. Here are details to avoid a subgroup distortion assumption. There are $n\le 4^h$ leaves by area. On each side recursively split into a binary tree as in §1 of the cited note. Change this subdivision to a first-tape prefix tree of the same abstract shape by working top down: at each second-tape split move one second-tape bit to the first tape on the tails inside the current first-tape cylinder. This leaves both residual tails unchanged in each child. A fixed operation localized inside a first-tape cylinder of length $l$ costs $O(1+l)$: conjugate its version inside $[0]$ by a chart sending $0x$ to the desired prefix followed by $x$. Such charts cost $O(1+l)$ by composing fixed maps $0x\mapsto 0b x$ ($b=0,1$) in reverse bit order and a possible first-bit flip. The whole-space operation is fixed too. Rotate each resulting tree into a right comb using localized $((a,b),c)\mapsto(a,(b,c))$ at successive right-spine nodes until each left child is a leaf (at most $n^2$ moves as each rotation there decreases the size of that left subtree). These are fixed localized prefix maps. Finally sort comb leaves by at most $n^2$ adjacent swaps, localized swaps of $0,10$ or at the end $0,1$. Every localization depth is at most $n$. This proves polynomial cost in $n$, hence the depth bound. It applies internally in $K$ after stripping the zero. A word of length $l$ in fixed tables has depth $O(l)$: when composing two rows refine their intermediate rectangles by intersection, adding at most the other table depth on either tape.

## 3. Quantitative averaging

Choose a proper rectangle $B_0$ such that each $g\in P$ either fixes it pointwise or moves it disjointly: avoid the finitely many nowhere dense boundaries of fixed sets and shrink to a single prefix row for every generator. For $n=2^r$ take $n$ disjoint rectangles $D_i$ by appending $r$ first-tape bits to $B_0$. Choose charts $q_i$ taking $D$ onto $D_i$ with $|q_i|_P=O(1+r)$: first use a fixed match to $B_0$, then a composition of fixed prefix charts sending $B_0$ onto either first-tape child, in reverse bit order. Such charts extend globally by matching nonempty complements.

Let $v_i=q_i u$, $x_i=gv_i-v_i$ for one $g\in P$. By (1), $\|v_i-v\|,\|x_i\|\le C(1+k+r)E(v)$. If $g$ fixes $B_0$ pointwise then $q_i^{-1}gq_i\in K$. Otherwise let $\tau_i$ exchange $D_i$ and $gD_i$ by $g$ and its inverse, fixing the rest. We have

$$q_i^{-1}g^{-1}\tau_i q_i\in K,\qquad q_j^{-1}\tau_i q_j,\ q_j^{-1}g^{-1}\tau_i g q_j\in K\quad(j\ne i).$$

All inclusions follow by fixing $D$ pointwise; the two families $D_i,gD_i$ are jointly disjoint. All displayed elements, and the fixed-case conjugate, have intrinsic $S$-length $\le C 2^{Cr}$. Indeed the swap itself has depth $O(1+r)$ by using the two rows and a grid on the remainder, and all other factors have that depth by word length. Restrict to $R$ and strip its prefix (refine once if needed), then use §2.

Put $a=C2^{Cr}\kappa^k E(v)$. In the fixed case $\|x_i\|\le a$. In the moving case $\|\tau_i v_i-gv_i\|\le a$ and since $\tau_i^2=1$, $\|(\tau_i+I)x_i\|\le 2a$. For $j\ne i$, $\|(\tau_i-I)x_j\|\le2a$. Therefore $|\langle x_i,x_j\rangle|\le C a(1+k+r)E(v)$ in either case. With $Wv=n^{-1}\sum_i v_i$,

$$E(Wv)^2\le C\left[(1+k+r)^2 2^{-r}+(1+k+r)2^{Cr}\kappa^k\right]E(v)^2,\quad \|Wv-v\|\le C(1+k+r)E(v).$$

Take $k=r^2$, then fix $r$ sufficiently large that the first bound gives $E(Wv)\le E(v)/2$. Iterating this **one fixed averaging operator** gives a norm-Cauchy sequence converging to an invariant vector within $C_* E(v)$ of $v$. Thus $\operatorname{dist}(v,\mathcal H^G)\le C_*E(v)$ uniformly, proving Property (T) directly by its definition. No finite-dimensionality, cocycle theorem or reduced-to-unreduced inference is needed.

## 4. Exact angle and failed paths

For overlapping clopens $A,B$ with union $X$, rigid fixed projections satisfy $P_AP_B=P_G$. Assume neither is full. For $v$ fixed by $G_A$, place $D=X\setminus A$ by charts $q_i$ in disjoint rectangles inside a $B_0$ chosen as in §3 but inside a proper subrectangle of $B$. The same local swap argument with zero errors shows $n^{-1}\sum q_i v$ has energy $O(\|v\|/\sqrt n)$ because distinct displacements are exactly orthogonal. Each chart can be replaced on $v$ by an element of $G_B$: extend its restriction on $D$ within $B$, possible since $A\cap B$ and $B\setminus q_iD$ are nonempty. Thus the average has unchanged pairing with any $G_B$-fixed vector. Any weak cluster point is invariant with invariant projection $P_Gv$, proving the identity by adjoints. Inside $A\cup B$ the same proof gives $P_AP_B=P_{A\cup B}$ by a prefix chart.

Exact angle alone does not show small generator displacement implies proximity to a rigid fixed space. Nor does pulling (1) back by $U^{-k}$ give small energy on the original half: the support has shrunk. The reduced-cocycle dilution in `attackTilt.md` / `nolamps-audit.md` by itself kills only the reduced restriction to a proper clopen (transport the very deep copy by inner conjugacy, changing the cocycle by a coboundary and a unitary). It does not give a bounded correcting vector or global reduced vanishing. A penalized affine minimizer could have norm overwhelming any prechosen chart count. Equation (1) controls movement at linear cost in the iteration count, and the quantitative angle argument uses only displacement differences, never the initial norm. Merely increasing the chart count without a word bound would also leave a gap: intrinsic costs must be compared with the local exponential gain.
