# Star tests: every graph optimum can cost a factor of the group order

**Obstruction, not a counterexample to stability.** On an explicit family of defect at most $3/n$, the ordinary projective and injective medians give no constraints at all. If one instead optimizes over graphs on either star, *every* optimum (including arbitrary mixing of channels) forces constant normalized rank error on the balanced universal test. Even capturing a constant fraction of the attainable graph agreement is fatal.

## Example and star geometry

Take any group of order $n>2$, $c=1$, $V=\mathbb C^G$, $m=n$, $E_j$ the coordinate projections and $T_j=I+E_j$. Every product error has rank at most three and the trivial representation is a rank-one repair. If desired replace every $T_j$ by $T_jT_1^{-1}$ to normalize; all kernel samples are unchanged, and the defect bound becomes $4/n$.

On the source projective at $1$ the $r$-th sample is the column $S_r=(T_{gr}T_r^{-1})_{g\in G}$. Its $n$ graphs in $V\oplus V^G$ are in direct sum. Indeed the columns themselves have independent images: in channel $j$ their vectors are proportional to $\mathbf 1+e_{jr^{-1}}$, a basis. For any relation $R$ the mean subspace distance is
$$m+\dim R-(2/n)\sum_r\dim(R\cap\Gamma S_r)\ge m+(1-2/n)\dim R.$$
Thus zero uniquely minimizes. On the target injective at $1$ take annihilators and change sign in one summand: the sample columns, indexed by $g=y^{-1}$, now have entries $(T_rT_{g^{-1}r}^{-1})^t$. In channel $j$ these are proportional to $\mathbf 1-\tfrac12 e_{rj^{-1}}$, again a basis, so the original injective median is the whole space.

## Quantitative lower bound for arbitrary graph choices

A translation-equivariant natural graph has projective column $B=(L_g)_g$. Write
$$d=\sum_r\dim K_r,\quad K_r=\ker(B-S_r).$$
The $K_r$ sum directly by the graph calculation, so $d\le m$; mean rank distance to the samples is $m-d/n$, minimized at $d=m$ (take one sample). Let $k$ be the least $\operatorname{codim}U+\dim W$ for which $(L_g-I)U\subset W$ for every $g$. Then
$$d\le3k.$$
Indeed on $K=\bigoplus K_r$ define $F(v)=\sum E_r v_r$ for $v=\sum v_r$. Summing $L_g-I$ over $g\ne1$ on this space gives $v-\tfrac{n+1}2F(v)$, of rank at most $k$. Hence $F$ has rank at least $d-k$: at least this many indices $r$ admit $v_r\in K_r$ with nonzero $r$-coordinate. For fixed $g\ne1$, each such vector has
$$(L_g-I)v_r=E_{gr}v_r-\tfrac12E_rv_r.$$
These columns have rank at least half the number of active indices: on each cycle of $r\mapsto gr$ a dependence is determined by a single coefficient using the nonzero diagonal, with no dependence on a partially occupied cycle. Every cycle has length at least two. This proves the bound. Dually the same bound holds for agreement of the transposed row $(L_g^t)_g$ on the injective: on a kernel vector the difference is $E_rv_r-\tfrac12 E_{g^{-1}r}v_r$, with cycle permutation $r\mapsto g^{-1}r$; the sum is $-\tfrac12 v+(n-\tfrac12)F(v)$. The compression cost $k$ is unchanged by transpose and duality.

## Why the lower bound survives the universal blowup

For the homogeneous family $L_{xy^{-1}}-I$ the minimum **total** split compression cost over vertexwise $U_y,W_x$ equals $nk$. The feasible families are closed under componentwise sums and intersections and the objective is modular. The largest minimizer is therefore fixed by simultaneous right translations and has constant fibers. Consequently the generic rank of $[z_{xy}(L_{xy^{-1}}-I)]$ is at least $nk/2$: differentiation at a maximum-rank evaluation gives a split compression at twice the rank (project the kernel to each source and intersect the image with each target). The pencil for $D_{xy}-I$ has rank at most $2n$ by its diagonal left/right factors. Thus the generic discrepancy from $D$ has rank at least
$$nd/6-2n.$$
On the balanced universal test with a half-mass grid in `quiver-rank.md`, normalized rank is therefore at least $d/(24m)-1/(2m)$. In particular a graph minimizing the projective loss forces constant normalized error, whereas the family $L_g=I$ costs at most $2/m$ on **every** balanced blowup and has zero projective agreement. The same holds via the injective. The optimum star gain is only $m/n=1$ in absolute mean rank; a method using additive slack of order $\epsilon m$ could ignore it, but a tie-break in favor of exact star optimization cannot.

## Vertical and domain prices cannot rescue exact optimization

More generally set $s=\sum_r\dim(R\cap\Gamma S_r)$, $u=\dim\operatorname{dom}R$, $w=\dim\operatorname{vert}R$. At fixed $u,w$ any mean-distance optimizer has $s\ge u$ by taking a sample graph restricted to $u$ inputs and adding any vertical $w$-plane. This also applies with arbitrary additive prices depending on $u,w$ alone. If $B$ lifts the relation on its domain modulo the vertical space, then
$$s\le 3(k+w)+w.$$
To see this, take bases of the intersections; their union is independent. Retain a subset whose inputs form a basis of the projected span, losing at most $w$ vectors. On those inputs change $B$ to match the corresponding output, using a correction with image in the vertical space, extended by zero on a complement. Its common input deficiency is at most $w$, so the corrected graph has compression cost at most $k+w$ and agreement at least $s-w$. Apply the previous bound. Thus if $u=m-o(m)$ and $w=o(m)$ the cost remains macroscopic. The dual statement follows by annihilators. Repetitions of projective summands with arbitrary positive summand weights do not change this problem when optimizing them separately.

This leaves open a genuinely coupled approximation that does not insist on exact star objectives. The example shows why these unbalanced probes must be allowed to sacrifice even all of their attainable graph agreement while still supplying coherent coefficients to the balanced probes.

## An alternative sufficient condition: fill the triangle defect with both star ranks small

Here is a different possible route, with a conditional positive result. For an array $A$ use output width $a(A)=\max_x\operatorname{rank}[A(x,y)]_y$ (horizontal) and input width $b(A)=\max_y\operatorname{rank}[A(x,y)]_x$ (vertical). After mean-to-uniform correction let $h$ be the absolute uniform defect. Set $D_i(x,y)=D_{xi,yi}$. Choose skew arrays
$$D_i-D_j=A_{ij}+B_{ij},\qquad a(A_{ij}), b(B_{ij})\le 2h,$$
equivariantly under $(i,j)\mapsto(ti,tj)$ and substitution $(x,y)\mapsto(xt,yt)$. Indeed for $j=1$ write $D_i(x,y)=c(xy^{-1},y)U_i(x)U_i(y)^{-1}$ with $U_i(x)=c(x,i)T_{xi}$ and compare with the same formula using $T_xT_i$. Telescope the two factors, extend by translation and antisymmetrize. Then
$$C_{ijk}=A_{ij}+A_{jk}+A_{ki}=-(B_{ij}+B_{jk}+B_{ki})$$
has both widths at most $6h$. It suffices to find an equivariant skew primitive $H_{ij}$ with both widths $O(h)$ and $\delta H=C$. Indeed $A-H$ and $B+H$ are now cocycles. Take their primitives by anchoring the former at $j=x^{-1}$ separately in each row and the latter at $j=y^{-1}$ separately in each column. These primitives $P_i,Q_i$ retain the respective width bounds and are equivariant by the choice of anchors. Then $D_i-P_i-Q_i$ is independent of $i$ and so is $L_{xy^{-1}}$. This gives the desired split compression. Anchoring $C$ itself in this way keeps only one width.

**A sufficient transversality hypothesis.** Write $E_{ij}(x)=\sum_y\operatorname{im}A_{ij}(x,y)$. Suppose for every four distinct labels and every $x$ the six spaces $E_{ij}(x)$ on their edges form a direct sum ($n\ge4$). Then the bounded primitive exists. In each row project $C_{ijk}$ to its $E_{ij}$ component along $E_{jk}+E_{ki}$ and define this as $H_{ij}$. It is independent of $k$ by taking the $ij$ component of the tetrahedron identity $C_{ijk}-C_{ijl}+C_{ikl}-C_{jkl}=0$. It is skew and equivariant, and the triangle decomposition gives $\delta H=C$. The output bound is immediate; the input bound follows since for a *fixed* $k$ the whole column of $H_{ij}$ is a block-diagonal postcomposition of the corresponding column of $C_{ijk}$. In this strictly transverse case in fact $H=A$ by uniqueness of the component, so the content is that output transversality forces the missing input bound for $A$. The tetrahedron proof also allows arbitrary prescribed equivariant edge spaces of width $O(h)$ with direct sums on tetrahedra and containing $C_{ijk}$ rowwise in the triangle sums, without requiring that they contain $A_{ij}$.

The unresolved case is when edge supports are correlated. An example of why throwing out high-frequency intersections alone does not guarantee transversality is the family of lines spanned by $e_i-e_j$: pair intersections vanish but every triangle is dependent. Such dependencies may be coming from an actual low-cost primitive at vertices, and one would want to remove those *before* projecting onto edges.

**Necessity for linear repair as well.** If a flexible repair of the uniformly corrected sample has absolute cost $O(h)$, its intertwining ranks are uniformly $O(h)$ by comparing at $(g,t)$ and averaging $t$. The converse in `nonabelian-diff.md` then yields $D_1-L=P_1+Q_1$ with the two max widths $a(P_1),b(Q_1)=O(h)$ (split the error by projections to the exceptional output spaces, with complementary pieces vanishing on the good input spaces). Translate to all $i$. Now $H_{ij}=A_{ij}-(P_i-P_j)=(Q_i-Q_j)-B_{ij}$ has both bounds and fills $C$. Thus for the group-kernel samples the bounded filling problem is equivalent up to absolute constants, even for any fixed choice of initial skew decomposition.
