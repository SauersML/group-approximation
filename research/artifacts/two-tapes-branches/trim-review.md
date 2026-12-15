# Output transfer and simultaneous soft cuts

**Verdict.** The one-edge transfer in `robust-trim.md` passes, including coefficient one on arbitrary target codimension. I get simultaneous *weighted* cuts for both orientations and a quantitative obstruction: if every fixed reader has errors with a common inverse-power rate in dimension, the diagrams are impossible. This does not settle unrestricted vanishing errors.

## Audit

Use the exact representation from (3) in `packing-audit.md` and write $a_\pi=\dim E_\pi$. Take agreement and inclusion on invariant corners **before** cutting. For each output dual row $r=(\pi,i)$ let $C_r$ be the image in that row of $C=C_0\cap B$ intersected with the prefix through $r$. Then $J(C)=\bigoplus_r e_r^*\otimes C_r$ has dimension $\dim C$ by telescoping and lies in $C_0$ by isotypic splitting. This map preserves inclusions. On invariant $T\le W$, test lifts at row $r$ against pure inputs of type $\pi$ and copy $j$. Modulo evaluations supported on earlier output rows, their span has dimension $f_{L_\pi,C_r}(T_\pi)$ for each $j$, independently, by the independent matrix entries in $D_0$. Thus
$$ f_{D_0,C}(T)\ge\sum_{\pi,i} a_\pi f_{L_\pi,C_{\pi i}}(T_\pi)\ge R f_{L,J(C)}(T). $$
The second inequality uses $T_\pi=0$ on small types and only an upper bound by a sum for the correlated tuple. Right stability makes the intermediate thresholds invariant regardless of $C$. Reciprocal comparisons indeed cost $\sqrt{S/R}$ each: the weighted ratio sums for source over intermediate and intermediate over target are at most $d/R$ and $d$. At zero intermediate price the source restriction vanishes, and a near-invertible element bounds this dimension by its nullity plus $\operatorname{codim}J(C)$. Similarly for the zero target layer. Exceptional input fraction may depend on $h/d$, but extra output codimension involves only $C_0$.

The staircase also passes: evaluations from one pivot lift are independent modulo earlier columns by projection to that column regardless of correlations with other output levels. Passing to the subpencil without scalar identity suffices for the lower bound. The radical variant discounts at most the first half, leaving the claimed half-mass conclusion.

## A coupled quantitative obstruction

Use three ordinary charts in each orientation and thus $m=6$ directed cross edges per orientation. Suppose fixed-reader invariant output corners have codimension at most $ud$ on every edge, and input corners lose $o(d)$ besides a low-type fraction at most $p$. Each base pencil has an element of nullity $o(d)$. For an edge $e:X\to Y$ define $J_e(B)$ by transporting a cut $B$ from $Y$ to that world, intersecting with $C_{0,e}$, applying $J$ there, and pulling back to $X$. Thus $\operatorname{codim}J_e(B)\le \operatorname{codim}B+ud$. Iterate on both sides at once from $B_{X,0}=V^*$ by
$$ B_{X,k+1}=\bigcap_{e:X\to Y}J_e(B_{Y,k}). $$
These are decreasing and $\operatorname{codim}B_{X,k}\le ud\sum_{j=1}^k m^j$. Fix $q>1$ and an integer $K$ with $u m^K=o(1)$ and $d^2 q^{-K}=o(1)$. Use on each side one principal flag for the submodular function
$$ F_X(T)=\sum_{k=0}^K q^k f_{L_X,B_{X,k}}(T). $$
This construction is relative to the diagram and its choices, not a canonical statistic of one pencil. The resulting flags are common to both orientations.

On each edge, suppressing transports, take the intermediate principal flag $G$ on $W$ for
$$ g(T)=\sum_{k=0}^{K-1} q^k f_{D_0,C_0\cap B_{Y,k}}(T). $$
It has invariant thresholds. For invariant $T\le W$ the audited comparison gives
$$ F_X(T)\le d^2+(q/R)g(T), $$
whereas $g(T)\le F_Y(T)$ for every $T\le W$. Remove the zero layer of the final summand of $g$; it is invariant and of dimension $o(d)$ by the one-edge inequality and the near-invertible source element. Call its complement in $W$ $U$. Whenever $G(t)\cap U\ne0$, we have $g(G(t))\ge q^{K-1}$ by integrality of the final restriction dimension. Thus on all thresholds
$$ F_X(G(t)\cap U)\le (q/R+d^2 q^{1-K}) w_G(G(t)). $$
No need for $U$ to be invariant: apply the upper bound to all of $G(t)$ in the nontrivial case. Reciprocal summation as in `packing-audit.md` now gives, writing $A_X,A_Y$ for the base flags,
$$ b(A_X,A_Y)\le p+2\sqrt{q/R}+o(1) $$
in edge coordinates. Indeed compare $A_X<\sqrt{q/R}\,G$ and $G<\sqrt{R/q}\,A_Y$ on intersected witnesses. Discard a zero target layer by near-invertibility. Errors here are for fixed $q,R$ and fixed reader, even if $K$ grows.

For $p+2\sqrt{q/R}<1/12$ this contradicts `rank-coupled.md`. In particular if $u=O_H(d^{-\delta})$ for some $\delta>0$, take $q>m^{2/\delta}$, then $R$, then sufficiently strong regular readers, and $K=\lfloor c\log d\rfloor$ with $2/\log q<c<\delta/\log m$. The same conclusion holds if the raw rank errors in (3) have this rate, since agreement, incidence and invariant intersections only enlarge them by fixed-reader factors. More generally the leading remainder $d^2$ can be replaced by the maximum dimension of the two pencils, and $m^K$ by an actual bound on growth of the cut recursion if better.

## Failures

Geometrically increasing weights suppress the uncontrolled initial summand while keeping a bounded shift ratio. If $u$ vanishes slowly, the guaranteed depth is only of order $\log(1/u)$, not $\log d$. Taking $q$ to grow with dimension would require corresponding quantitative reader control. Starting from already-trimmed cuts can reduce the uncontrolled term but uses up permissible depth. Nor does direct joint lattice minimization follow: even the scalar pencil on two coordinates has $f(T,C)=0$ on the pair of perpendicular lines and $1$ on enlarging either or both to full space, violating submodularity in the product with one order reversed. I do not have a coherent hard-cut selection, or a minimax replacement for the initial error, in the unrestricted regime.

## Why direct edge closure can run out of room

Even allowing arbitrary (not necessarily coordinate) cuts, the sufficient hard-cut constraints $B_X\subseteq J_e(B_Y)$ themselves can force $B_X=0$ in both orientations for purely geometric data of the indicated form. Use $V=E\otimes \mathbb C^{N}$ with $E$ the regular reader and the second basis indexed by all binary strings through depth $l$ ($N=2^{l+1}-1$). Use in both orientations three charts identity and two permutations $p_b$ acting on the second factor with $p_b(bw)=w$ for $|w|<l$, arbitrarily extending these partial bijections. Use the common invariant output corner annihilating the entire root fiber. Its codimension fraction is $1/N$. Include the edges from each nonidentity source chart to the identity target. If $B_Y$ annihilates all fibers through depth $j$, then $J_e(B_Y)$ annihilates the corresponding inverse chart images, since row degeneration preserves inclusion in a row-split space. Thus $B_X$ annihilates fibers of depths $1$ through $j+1$. To force root annihilation in the base frame as well, use an edge with identity source chart. Induction simultaneously on both sides gives zero at depth $l$. The same proof allows arbitrary equal additional multiplicities, so $1/N$ can vanish very slowly compared with total dimension. This is an obstruction to universal closure of prescribed output corners, **not** a two-pencil example satisfying reader amplification. A successful hard-cut selection may need to exploit the pencils or alter the agreement corners.
