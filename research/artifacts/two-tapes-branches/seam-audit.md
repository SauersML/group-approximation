# Independent audit: Cauchy seams

The construction in `hankel-increment.md` checks out, including the dimension, arbitrary-size padding, and stated growing-radius bounds. The old sharp local and general patch conjectures fail. This does not refute bounds under a monomial or commuting-plane hypothesis. In fact the two shift operators really fail to commute. Below are exact ranks, and a limitation on improving the radius dependence for these words.

## Exact generator ranks

With $n$ sheets and $d$ axes put $m=n^{d+1}$. The ranks are

* $n^d-(n-1)^d$ for each within-pair defect;
* $4(n-1)^{d-1}$ for each pair of distinct shifts;
* zero for the remaining pairs.

Indeed each transverse tuple $z$ of $k$ coordinates belongs to $b(z)$ sheets, where the active set is $S(z)=\{t:z\in I_t^k\}$. The occupied tuple count is
$$N_k=n^k+(n-1)(n^k-(n-1)^k)=n^{k+1}-(n-1)^{k+1}.$$
Each new cube meets the union of the preceding ones exactly in its intersection with the previous cube. This includes $N_0=1$. Also $\sum_z b(z)=n^{k+1}$. For $k=d-1$ every nonempty fiber has one all-ones displacement block and no other defect. The invertibility check uses the square Cauchy submatrix on the same active set on both ends (all nodes and poles disjoint since $q$ has infinite order). Other axes are unchanged by this transfer.

For the shift pair freeze $k=d-2$ coordinates. We show that for **any** remaining set $S$ of $b\ge1$ sheets the commutator $F=YD-DY$ has rank $4(b-1)$, using only that every seam entry is nonzero and constant along the edge. Summing gives $4(n^{d-1}-N_{d-2})$. Write $P$ for the coordinate flip and define
$$B_s=v_{s,s,s},\qquad H_s=\sum_{a\in S,\ a\le s} K_{as} v_{a,s,a}.$$
The latter is the result of wrapping upward from the top-left corner of sheet $s$. For $t\in S$ and $t\le y<t+n-1$ one has
$$Fv_{t,t+n-1,y}=K_{y+1,t}B_{y+1}-K_{y-n+1,t}H_{y-n+1},$$
where terms outside $S$ are omitted. The first term is a newly available sheet after the ordinary upward step; the second is a sheet on which the upward step after the horizontal wrap must itself wrap. The indices differ by $n$, so at most one term occurs. The top-edge noncorner columns are negative flips, and interior columns vanish.

Let $u=\min S$, $w=\max S$. For $b>1$ the noncorner span is precisely the span of $B_s$ for $s>u$, and $H_s,PH_s$ for $s<w$ (all indices in $S$). To obtain the former take $t=u,y=s-1$; for the latter take $t=w,y=s+n-1$ and flip as needed. Since $H_u=PH_u=K_{uu}B_u$ and for $u<s<w$ each $H_s,PH_s$ has its own off-diagonal pivot on sheet $u$, the dimension is $b+2(b-2)=3b-4$.

For the right-top corners the formula is
$$Fv_{t,t+n-1,t+n-1}=(1-P)\left(K_{tt}H_t+\sum_{s\in S,\ s>t}K_{st}v_{s,t+n,s}\right).$$
For $t<w$ these have distinct pivots $v_{w,t+n,w}$ outside the previous span (one coordinate at least $n$). For $t=w$ the off-diagonal pivot $v_{u,w,u}$ is new. Thus all $b$ columns add, proving the formula; for $b=1$ the shifts plainly commute. As a check, sparse elimination modulo $1000003$ at $q=2$ gave this rank for every nonempty subset for $1\le n\le8$.

## Scope and radii

In $d=2$ only three swaps incur cost, so a $Q_1$ error block has rank at most $2(2n-1)+4(n-1)=8n-6$. Inverse swaps preserve defect rank by left/right multiplication by invertible matrices and a nonzero scalar. The normalized cocycle only affects the converting scalars. The Schur complement argument is valid for $Q_2$ data; it does not need a large-radius extension. In general $d$ the same argument costs $O_d(R^2 n^{d-1})$ per patch test. For arbitrary $m$, the stated padding works since $h=O_d(n^d)$, $k=O_d(n)$, and $h-k^d=O_d(k^{d-1})$ when $h>0$. For $n=1$ take the singleton version. The minimum bound means a choice of construction depending on $R,m$, not necessarily a simultaneous bound for the same words. The exponent of the crossover $R$ is $2/(d+1)-1/d=(d-1)/(d(d+1))$. The wrapping inference is valid from the two stated means in §2 of `magnetic-volume.md`: minimize the sum of the two nonnegative losses. It concerns some $L$, not necessarily the ordered words themselves.

**Quadratic accumulation is intrinsic for these words.** On a transverse fiber with $b\ge R$ active sheets, $1\le R\le n$, the defect $X^R Y^R-q^{R^2}Y^R X^R$ has rank exactly $R^2$. Only the last $R$ layers of the input wrap, each once. Input coordinate $t+n-R+j$ lands at $s+j$ for $0\le j<R$, and the $j$-block of the defect is
$$q^{Rj}\left[\frac{(q^s)^R-(q^{t+n})^R}{q^s-q^{t+n}}\right]_{s,t\in S}.$$
This is a product of two rectangular Vandermonde matrices of inner dimension $R$, one with reversed powers, both full rank $R$. Layers have disjoint inputs and outputs. For $R\le n/2$ at least $(n-R+1)^{d-1}$ transverse tuples belong to the first $R$ sheets simultaneously. Thus the ordered-word patch has worst defect $\Theta_d(R^2 n^{d-1})$ here, witnessed by multiplying the positive shift power by the diagonal power in reverse order. For larger $R$ take a smaller test of radius $\lfloor n/2\rfloor$ and use monotonicity: the worst defect is $\Theta_d(m)$ for this construction. This is not a lower bound for alternative patches. In particular the generator improvement does not itself reach the threshold radius $m^{1/d}$.

A direct attempt to bound the full growing-radius Hankel array by rearranging powers faces a separate issue: after telescoping, multipliers of a fixed commutator can depend on both row and column exponents, so low individual ranks alone do not factor the array. No direct bound of the same order on the ordered-word array is claimed here.
