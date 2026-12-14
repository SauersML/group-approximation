# Propagating the Kazhdan estimate: ordinary and twisted tapes

Proposed proof for review. We transfer the mechanism of `kazhdan-angle.md`, not property (T) from a subgroup. The two extra observations are a two-grid refinement and polynomial-cost replication of twists.

**Claim.** Every ordinary Brin $nV$, $2\le n<\infty$, has property (T). More generally let $I$ be a finite or countable set with at least two elements, and $\Gamma\le\operatorname{Sym}(I)$. The binary twisted Brin–Thompson group $G=I V_\Gamma$ has (T) precisely when finitely generated, i.e. $\Gamma$ is finitely generated with finitely many orbits on $I$.

Use Belk–Zaremsky, *Twisted Brin–Thompson groups*, arXiv:2001.04579v2, Theorems A and 3.4 (finite generation criterion and simplicity; checked against local text). For ordinary groups only classical finite generation and simplicity of $nV$ are needed. Discrete (T) requires finite generation: if not finitely generated, the direct sum of quasi-regular representations on cosets of finitely generated subgroups has almost invariant unit vectors but no invariant vector, since every such subgroup has infinite index.

## Geometry

Let $X=(\{0,1\}^{\mathbb N})^I$. A brick (rectangle) specifies prefixes empty except at finitely many coordinates. A row replaces these prefixes and leaves tails intact, except that in the twisted case it may permute tails by a label $\gamma\in\Gamma$ (input $j$ goes to output $\gamma j$). Tables bijectively match finite brick partitions by rows. Extending an input prefix by a word extends the corresponding output prefix by that word on the transported coordinate. Nonempty clopens can be matched by untwisted charts: split leaves to equalize counts. A prescribed match between proper nonempty clopens extends globally. Fix coordinates 1 and 2. Let $R=[0]_1$, $D=[1]_1$, $K$ the subgroup fixing $D$ pointwise, a copy of $G$ by stripping the zero. Fix finite involutive generators $S$ of $K$ (simplicity gives normal generation by a nontrivial swap; finite generation takes a finite sublist of conjugates). Choose finite generators $P$ of $G$ including $S$.

**Depth lemma.** Tables with prefixes in a fixed finite set $J$ of coordinates, labels in a fixed finite set, and maximum individual prefix depth $h$ have length $\le C2^{Ch}$ in any fixed finite generators. This applies internally to $K$ too.

Remove labels by factoring off the product of localized tail permutations on original output bricks. Each costs $O(1+h)$: a chart from $R$ to a proper brick with unchanged tails costs $O(1+h)$. Reserve the first bit on some nonempty target coordinate, prepend all remaining desired bits on the tails in reverse order by fixed charts from $R$ onto its children in the various directions, then send $R$ to the reserved one-bit brick. Only finitely many types are needed. Whole-space labels cost a constant. There are at most $2^{h|J|}$ rows.

For the untwisted table refine the **source** to the full grid of depth $h$ in $J$. The image depths are now at most $2h$. Refine the **target** to its full grid of depth $2h$ in $J$. Pulled back, this step merely subdivides each previous source grid cell by a rectangular grid with coordinate depths possibly depending on the cell. Both sides are now recursive binary subdivisions with $N=2^{2h|J|}$ leaves. Not every initial partition was recursive: in dimension three the disjoint bricks $(*,0,0),(0,*,1),(1,1,*)$, completed by remaining unit-depth cells, admit no first split.

Convert each tree top down to one splitting only on tape 1: at a node splitting on $j\ne1$ move the first remaining bit of $j$ to the front of the remaining first tape, locally in the current first-tape cylinder. Child tails are unchanged relative to the new prefixes. These are fixed operations localized at depth $\le N$, costing $O(1+N)$ each. Rotate each tree into a right comb using at most $N^2$ localized rotations $((a,b),c)\to(a,(b,c))$ (reduce the left subtree at each successive spine vertex). Sort comb leaves with at most $N^2$ adjacent swaps, localized exchanges of $0,10$ or finally $0,1$. This gives polynomial length in $N$.

**Replication lemma.** Internally in $K$, let $a_i(s)$ act as $s$ below prefix $i$ on tape 1 and trivially elsewhere, $|i|=m$. These commuting copies give a homomorphism $B_s=\prod_i a_i(s)$ in the variable $s$, of length $O_s(1+m^3)$ for fixed $s$, and $O_s(1+m)$ for untwisted $s$.

For untwisted tables ignore all additional coordinates except in row tests. Refine every row $(p,q)\to(a,b)$ on tapes 1 and 2 to common **output first** depth $k$ and **input second** depth $d$ by extending the respective tails independently. Let $F$ transfer the leading bit from 1 to 2, and let $Y,H,Z$ apply $F$ to the tails inside respectively the depth-$d$ second strips, the full refined output bricks, and the depth-$k$ first strips. All four are fixed. With $j$ the reverse of $i$,

$$ (ipu,qv)\xrightarrow{Y^m}(pu,qjv)\xrightarrow{s}(au,bjv)\xrightarrow{H^{-m}}(aiu,bv)\xrightarrow{Z^m}(au,jbv)\xrightarrow{F^{-m}}(iau,bv). $$

Other tapes undergo exactly the prescribed row replacement. Thus this word gives $B_s$.

For twists one cannot assume that the second buffer comes out on tape 2. Instead consider a global tail permutation $\gamma$. After applying it to an input with leading block $i$ on tape 1, that block is on tape $\gamma 1$. If this is 1 we are done. Otherwise transfer $m$ bits from there to 1, reversing their order, then reverse the first $m$ bits on 1 in place. This costs $O(m^3)$: an adjacent bit exchange after $l$ bits costs $O(1+l)$ by parking those $l$ bits on tape 2 via $F^l$, exchanging the next two bits and restoring the parked bits. This works even if tape 2 was the donor. To replicate a twist localized on the first half (in internal coordinates), first move bit $m+1$ to the front by adjacent exchanges, apply the replicated global twist localized below zero, then undo the bit move. Localizing a word costs at most a fixed multiple of its length by localizing each generator. For any other proper brick use conjugation by a fixed untwisted chart from the first half and replicate that conjugacy homomorphically. Factoring off labels finishes the proof.

The ambient map $t:0,10,11\mapsto00,01,1$ on tape 1 satisfies $t^mst^{-m}=a_{0^m}(s)$ for $s\in S$; write $0$ for this copy index below. In any unitary representation abbreviate $\pi(g)v=gv$, $E(v)^2=\sum_{g\in P}\|gv-v\|^2$, $e(v)^2=\sum_{s\in S}\|sv-v\|^2$. Here are the analytic steps adapted directly from `kazhdan-angle.md`.

## 1. Local input

There is a fixed finite convex combination $L$ of group elements with

$$e(Lv)\le\kappa e(v),\qquad \|Lv-Uv\|\le C e(v),\quad U=t^{-m},\quad 0<\kappa<1.$$

Here is the verification. Use $N=2^m$, $d_i=(a_i(s)-I)_{s\in S}$, $M=4|S|$, $R_i=(I-d_i^*d_i/M)^p$, $y_i=d_iR_i v$, $z_i=d_i v$. The base of the power is a convex average of group elements and a positive contraction. We have $\Re\langle y_i,z_i\rangle\ge\|y_i\|^2$, $\|y_i\|\le\|z_i\|\le C_m e(v)$ and $\|d_iR_i\|\le\epsilon_p\to0$ by spectral calculus. Exchanging first-tape prefixes internally intertwines any two copies. A fixed intertwiner $w\in K$ taking copy $i$ to $j$ generator by generator satisfies

$$\|w y_i-y_j\|=\|d_jR_j(wv-v)\|\le C_m\epsilon_p e(v).$$

This includes generators of other copies with $j=i$. Components $y_{is},z_{is}$ are odd for $a_i(s)$, so $y_{is}$ pairs with $y_{js}$ or $z_{js}$ for $i\ne j$ to $O_m(\epsilon_p e(v)^2)$ by applying $a_j(s)$ to both. Write $Y=\sum y_i$, $Z=((B_s-I)v)_s$ for the cheap diagonals. Then

$$\|Y\|^2=\sum_i\|y_i\|^2+O_m(\epsilon_p e(v)^2),\qquad
\Re\langle Y,Z\rangle\ge\sum_i\|y_i\|^2-O_m(\epsilon_p e(v)^2).$$

Indeed telescope $B_s$ in each pairing with $y_{is}$ with copy $i$ last, and drop all preceding factors against that almost fixed vector. Since $\|Z\|^2\le O(m^6)e(v)^2$ by the replication lemma, twice the real pairing is at most $\|Y\|^2+\|Z\|^2$, and all $\|y_i\|$ agree within $C_m\epsilon_p e(v)$, we get $N\|y_0\|^2\le(O(m^6)+C_m\epsilon_p)e(v)^2$. Fix $m$ large enough for the polynomial term divided by $2^m$ to be below $1/4$, then $p$ large enough for the remaining term after division to be below $1/4$. Take $L=UR_0$; $e(Lv)=\|y_0\|$ by the copy-zero identity. The drift bound follows since $R_0$ is a fixed convex combination in $K$.

Consequently for $u=L^k v$,

$$e(u)\le\kappa^k E(v),\qquad \|u-v\|\le C(1+k)E(v).\tag{1}$$

Indeed compare first to $U^kv$ by the geometric sum, then use the global word length of $U^k$.

## 2. Quantitative averaging

Choose a proper rectangle $B_0$ such that each $g\in P$ either fixes it pointwise or moves it disjointly: avoid the finitely many nowhere dense boundaries of fixed sets and shrink to a single prefix row for every generator. For $n=2^r$ take $n$ disjoint rectangles $D_i$ by appending $r$ first-tape bits to $B_0$. Choose charts $q_i$ taking $D$ onto $D_i$ with $|q_i|_P=O(1+r)$: first use a fixed match to $B_0$, then a composition of fixed prefix charts sending $B_0$ onto either first-tape child, in reverse bit order. Such charts extend globally by matching nonempty complements.

Let $v_i=q_i u$, $x_i=gv_i-v_i$ for one $g\in P$. By (1), $\|v_i-v\|,\|x_i\|\le C(1+k+r)E(v)$. If $g$ fixes $B_0$ pointwise then $q_i^{-1}gq_i\in K$. Otherwise let $\tau_i$ exchange $D_i$ and $gD_i$ by $g$ and its inverse, fixing the rest. We have

$$q_i^{-1}g^{-1}\tau_i q_i\in K,\qquad q_j^{-1}\tau_i q_j,\ q_j^{-1}g^{-1}\tau_i g q_j\in K\quad(j\ne i).$$

All inclusions follow by fixing $D$ pointwise; the two families $D_i,gD_i$ are jointly disjoint. All displayed elements, and the fixed-case conjugate, have intrinsic $S$-length $\le C2^{Cr}$. Here is the uniformity point for infinitely many coordinates. The $q_i$ are words of length $O(1+r)$ in fixed **untwisted** charts, hence use prefixes on a fixed finite set of coordinates. Swaps have two nontrivial rows, and the remainder can be gridded on a fixed finite set too. Depths add at most under composition by intermediate intersection; coordinate supports are combined after transport by row permutations. Only boundedly many factors with nonidentity labels occur, drawn from a fixed finite list, so possible transported coordinates and labels form fixed finite sets independently of $r$. Restricting to $R$ and stripping the zero preserves these bounds up to constants. Apply the depth lemma. No arbitrary-word distortion estimate for infinitely many tapes is needed.

Put $a=C2^{Cr}\kappa^k E(v)$. In the fixed case $\|x_i\|\le a$. In the moving case $\|\tau_i v_i-gv_i\|\le a$ and since $\tau_i^2=1$, $\|(\tau_i+I)x_i\|\le 2a$. For $j\ne i$, $\|(\tau_i-I)x_j\|\le2a$. Therefore $|\langle x_i,x_j\rangle|\le C a(1+k+r)E(v)$ in either case. With $Wv=n^{-1}\sum_i v_i$,

$$E(Wv)^2\le C\left[(1+k+r)^2 2^{-r}+(1+k+r)2^{Cr}\kappa^k\right]E(v)^2,\quad \|Wv-v\|\le C(1+k+r)E(v).$$

Take $k=r^2$, then fix $r$ sufficiently large that the first bound gives $E(Wv)\le E(v)/2$. Iterating this **one fixed averaging operator** gives a norm-Cauchy sequence converging to an invariant vector within $C_* E(v)$ of $v$. Thus $\operatorname{dist}(v,\mathcal H^G)\le C_*E(v)$ uniformly, proving Property (T) directly by its definition. No finite-dimensionality, cocycle theorem or reduced-to-unreduced inference is needed.

## Scope and failed shortcuts

* For one tape this is $V$, not (T). In the $V$-set of all postcomposites of prefix charts $x\mapsto wx$ by elements of $V$, the subset of prefix charts is commensurated: sufficiently long prefixes lie in one row, and likewise for the inverse. Symmetric differences are unbounded: complement each of the first $h$ bits. Every shorter prefix chart is sent outside this subset (the next bit changes). Differences of indicators give an unbounded Hilbert cocycle, incompatible with (T). Infinite untwisted tape sets fail finite generation.
* Finite products, quotients, finite-index changes, and extensions with Kazhdan kernel and quotient give the usual transfers. Global coordinate symmetries on finitely many tapes alone give only a finite extension; allowing **rowwise** symmetries is different and handled above. By Belk–Zaremsky Theorem B every finitely generated group thus embeds quasi-isometrically in a finitely generated simple candidate Kazhdan group (take its regular action, adding a second point if trivial). There is no implication back to the subgroup.
* Generation by Kazhdan pair subgroups does not itself give a spectral gap; even normal generation by one Kazhdan subgroup fails in general. In $A_5*_{C_2}A_5$ killing the first vertex kills a nontrivial subgroup of the second simple vertex, while the nondegenerate tree action rules out (T). The same construction works with two copies of $2V$ sharing a swap, given the claim. Normal-closure transfer of matrix collapse is different from a Kazhdan estimate.
* The calculation is binary. For other arities arbitrary nonempty complementary clopens need not match (leaf counts modulo arity minus one), and simplicity or involutive generation must not be assumed. With unequal alphabets even a one-symbol transfer may fail. No conclusion here for those generalizations or arbitrary full groups, central extensions with infinite kernel, or nonunitary targets. The proof uses exact relations; it does not by itself establish a matrix approximation obstruction.
