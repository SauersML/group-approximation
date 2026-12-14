# A strict binary gain for indicators in characteristic different from two

**Claim.** There is an absolute $\delta>0$ such that for every finite elementary abelian two-group $K$, every linear action of $G=K\times K$ over any field of characteristic other than two, and every subspace indicator $x=1_X$,
$$
 \ell_A(x)+\ell_B(x)+\ell_C(x)\ \ge\ (3/2+\delta)\ell_G(x),
 \qquad A=K\times0,\quad B=0\times K,\quad C=\operatorname{diag} K.
$$
Here $\ell_D$ is squared distance to the $D$-fixed **flags**, not to fixed indicators. In particular the maximum version has constant $3/(3/2+\delta)<2$. This includes arbitrary graphs, also when both coordinates are acted upon. No freeness assumption. The argument gives no useful numerical constant. It is a projection result, not by itself a theorem on approximations of groups.

The key step is to treat the extreme-density case separately. There, near equality forces three families of subspaces with the addition table of an elementary two-group as incidences. The variance inequality supplies enough independent subspaces to make those incidences impossible in odd characteristic. Two independent labels alone would not give the contradiction.

## Conventions and audit of the one-sided graph calculation

Use the complete CAT(0) building of real weighted flags, weights in $[0,1]$, with the sum of coordinate squares in apartments (the usual Euclidean-building theorem, as in `rank-intersection.md`). Two flags have a simultaneous adapted basis. The inner product in such a basis equals the integral over two independent thresholds of the dimension of the intersection of the two threshold spaces. Squared distance of indicators is $\dim X+\dim Y-2\dim(X\cap Y)$. Projection $P_D$ onto the closed convex fixed set is the barycenter of the uniform orbit: the unique barycenter is fixed, and on fixed points the orbit loss is distance squared to the starting point. Use the CAT(0) variance inequality $\mathbb E d(Z,T)^2\ge\mathbb E d(Z,b)^2+d(b,T)^2$ for barycenter $b$, immediate by interpolating toward $T$.

I get the same one-sided formula as `three-masks.md`. With an invertible graph and action on output only, change the input coordinate to reduce to the diagonal. Direct sums of flags in specified summands give a closed convex isometric product by concatenating adapted bases and geodesic uniqueness; orbit barycenters stay there by nearest-point projection. On a regular copy of $C_2^m$, off characteristic two each nontrivial character therefore contributes $1/2$ (two distinct equiprobable lines), the trivial one zero. In characteristic two put $R=F[x_1,\ldots,x_m]/(x_i^2)$, $I=(x_i)$, with $x_i$ generator minus identity. For an invariant $T$ let $Y=\{u:(u,u)\in T\}$. Then $T$ contains $\operatorname{diag}Y$ and $0\oplus IY$, since differences of group elements from the identity span $I$. Write $b_j=\binom mj$, $b_{m+1}=0$, and $f_j$ the proportion of degree-$j$ monomials among the pivots of $Y$. The upper shadow of the pivots consists of pivots of $IY$: use a multiplicative monomial order before squarefree truncation and multiply by a missing variable. Counting consecutive-level edges gives $\dim T\ge\sum_j(b_j+b_{j+1})f_j$, while $\dim Y=\sum_j b_jf_j$. Thus the decreasing list with multiplicities $b_j+b_{j+1}$ of $(j+1)/(m+1)$, plus one zero, bounds $\dim Y$ by the sum of its first $\dim T$ entries (fractional knapsack). All endpoints are attained simultaneously by $\operatorname{diag}(I^j)+(0\oplus I^{j+1})$, then the whole space. Integrating this bound for fixed flags and completing squares proves that this list gives the optimal weights. Its squared norm is $\sum_j b_j(j+1)/(m+1)$. Consequently in underlying dimension $d$ of a free module the costs are $d(1-2^{-m})/2$ off characteristic two and $dm/(2(m+1))$ in characteristic two. This calculation does not authorize changing a conjugation graph to a one-sided action.

## Reduction to one parent slope

For a finite action $D$ write $Q=P_Dx$. On each successive layer of its descending-weight filtration (include weight zero), the weight equals the dimension fraction of the induced $X$ there: vary that weight slightly and minimize a quadratic in a common adapted basis; at endpoints the same conclusion follows by one-sided variation. In particular
$$
 \operatorname{tr}Q=\dim X,\quad \langle x,Q\rangle=\|Q\|^2,\quad \ell_D(x)=\dim X-\|Q\|^2.
$$
For $D=G$ each layer $E_i=F_i/F_{i-1}$ is a representation, and the induced $X_i=((X\cap F_i)+F_{i-1})/F_{i-1}$ has parent projection the scalar $p_i=\dim X_i/\dim E_i$. Indeed for any invariant $T\le E_i$, slightly increasing the weight just on $T$ shows $\dim(X_i\cap T)\le p_i\dim T$ (trivial if $p_i=1$). Integration and completing squares give scalar optimality. In the semisimple description this rank test runs over all direct sums of subspaces of the character coordinates. Equivalently $\dim Y\le p_i\sum_\chi\dim \pi_\chi Y$ for every $Y\le X_i$ by taking its invariant span. For a finite coefficient field these dimensions are entropies in field units, with $Y$ uniform.

Parent costs add over these layers. Child costs are **at least** the sum of their induced costs: pass any child-fixed flag to its induced flags in the parent filtration, preserving the weight multiset in aggregate. The associated graded of an intersection embeds in the intersection of associated gradeds. Thus the integrated inner product with the indicator can only increase, proving the assertion. This explains why we prove a **sum** bound. It suffices to handle scalar parent projection. Dualizing via annihilators and complementary weights is an equivariant isometry to the dual action, so assume $0<p\le1/2$ (zero cost is trivial). Write $n=\dim E$, $d=\dim X=pn$, $L=\ell_G=d(1-p)$, $o=p\mathbf 1$.

## Near equality at an indicator

Here are the metric details of the pair bound used below. For commuting finite actions $D,J$ in a complete CAT(0) space,
$$\ell_{DJ}\le\ell_D+\ell_J.$$
Indeed along the segment from $z$ to $P_Dz$ the distance to $\operatorname{Fix}J$ does not increase above its initial value, by convexity, equivariance and nonexpansion. Thus the angle between the two projection segments is at most $\pi/2$ if their lengths $a,b$ are positive. For the first variation used here, along a segment $z_t$ the increment of squared distance to a convex set equals the increment of squared distance to the initial projection up to $O(d(z,z_t)^2)$: test with the old and new projections and use CAT(0) quadrilateral Cauchy–Schwarz and nonexpansion. With $c=ab\cos\theta\ge0$, take the midpoint of the two points at fraction $t$ on the segments. Its distance from $z$ is at most $t\sqrt{a^2+b^2+2c}/2+o(t)$ by the angle formula and midpoint inequality, and $f^2=\ell_D+\ell_J$ drops by at least $t(a^2+b^2+2c)+o(t)$ by convexity and first variation. Thus the descending slope of $f$ is at least one wherever positive (if one vanishes, use the other segment). Ekeland's variational principle gives $d(z,\{f=0\})\le f(z)$: otherwise choose an intermediate radius $R$ to obtain a positive-value point within $R$ of slope at most $f(z)/R<1$.

Suppose the claim fails on scalar layers. Take a sequence with the sum divided by $L$ tending to $3/2$. Every pair generates $G$, so all three costs $a_D=\ell_D$ are $L/2+o(d)$. Pass to a subsequence with $p$ convergent. All $o(d)$ below refer to this sequence, without any assumption that $n/d$ stays bounded.

For $D=A,B,C$ write $Q_D=P_Dx$. In the initial direction from $x$ toward $Q_D$, record two nonnegative flags: the deficits $u_D$ on $X$ (one minus the restricted weights, interpreted as a decreasing flag on $X^*$ by duality), and the gains $v_D$ on $E/X$ (induced weights). Each has trace $a_D$, and their squared norms sum to $a_D$, by the trace identities above. For a pair $D,J$ use common adapted bases for the two deficit flags and for the two gain flags. Then for fractions $0\le s,t<1/2$ of the two segments the distance squared is
$$
 s^2a_D+t^2a_J-2st c_{DJ},\qquad c_{DJ}=u_D\cdot u_J+v_D\cdot v_J\ge0.
$$
Indeed the initial segments have $X$ as a separating threshold, so both are obtained by concatenating the flags inside $X$ with the inverse images of the quotient flags. A basis and dual basis give the same coordinate calculation for deficits. The formula extends by continuity to $1/2$.

In fact $c_{DJ}=o(d)$. Take $y$ at fraction $s$ toward $Q_D$. Then $\ell_D(y)=(1-s)^2a_D$. Via the halfway point toward $Q_J$ and $(r+t)^2\le2r^2+2t^2$ we have $\ell_J(y)\le a_J+2s^2a_D-2s c_{DJ}$. On the other hand
$$
 \ell_G(y)\ge d(y,o)^2-d(x,y)^2=L-2sa_D.
$$
For the inequality, test each fixed $z$ using $d(x,z)^2\ge d(x,o)^2+d(o,z)^2$ and quadrilateral Cauchy–Schwarz, then minimize $d(o,z)^2-2d(x,y)d(o,z)$. The equality uses that $o$ is scalar and $\operatorname{tr} Q_D=d$. The pair bound now gives $2s c_{DJ}\le a_D+a_J-L+3s^2a_D$; first take the sequence limit after division by $d$, then $s\downarrow0$.

In those same pairwise bases, using the two trace identities,
$$
 \|u_D+u_J-(1-p)\mathbf1\|^2+\|v_D+v_J-p\mathbf1\|^2
 =L-a_D-a_J+2c_{DJ}=o(d). \tag{1}
$$
In particular with $q=1-p\ge1/2$, $u_D$ is within squared error $o(d)$ of $q$ times a zero-one list: in each coordinate $\min(u_D,u_J)^2\le u_Du_J$ and $\max(u_D,u_J)$ is close to $q$. The threshold $u_D>q/2$ therefore picks $d/2+o(d)$ coordinates by the trace, and the corresponding sets for each pair are complementary up to $o(d)$ entries. Define
$$
 T_D=Q_D[\text{weight}\ge1-q/2],\qquad U_D=X\cap T_D.
$$
These are genuine invariant $T_D$ and possibly noninvariant $U_D$. We have $\dim U_D=d/2+o(d)$ and $\dim(U_D\cap U_J)=o(d)$, by the common bases on $X$. Also $\dim(T_D/U_D)=o(d)$: its coordinates on the quotient have gain at least $p+q/2$, and (1) bounds their count. In particular $U_D$ differs by $o(d)$ dimensions from a $D$-invariant space, uniformly for the action of every element of $D$.

## Density bounded away from zero

Suppose first $\lim p>0$. The gain part of (1) gives pairwise almost disjoint subspaces $M_D\le E/X$ at threshold $v_D\ge p/2$ (overlap $o(d)$ by the product bound). Put $S_D=Q_D[\text{weight}\ge p/2]$, so $(X+S_D)/X=M_D$. We have $\dim X-\dim(X\cap S_D)=o(d)$, since the restricted weights on $X$ are within squared error $o(d)$ of a list with entries $1,p$. Hence for every $g\in D$ the image of $gX$ in $E/X$ lies in $M_D$ up to $o(d)$ dimensions, by invariance of $S_D$. Meanwhile $K_g=X\cap gX$ contains all but $o(d)$ dimensions of $U_D$, since $U_D,gU_D\subset T_D$ and each has codimension $o(d)$ there.

Set $r(g)=d-\dim K_g$. For $g\in D,h\in J$ from distinct children, the quotient images of $gX,hX$ intersect in $o(d)$ dimensions, while $K_g+K_h$ has codimension $o(d)$ in $X$. Thus
$$
 \dim(gX\cap hX)=\dim(K_g\cap K_h)+o(d)=d-r(g)-r(h)+o(d),
$$
so $r(gh)=r(g)+r(h)+o(d)$, uniformly. For matching $g=(t,0),h=(0,t)$ the same applies to each pair among $g,h,gh$. Cycling gives $r(g),r(h)=o(d)$ uniformly, whence all products in $G$ have $r=o(d)$ by the triangle inequality for the subspace dimension distance (or the same formula). Impossible since $L\le\mathbb E_{g\in G}2r(g)$ and $L\ge d/2$.

## The sparse case and an incidence obstruction

Now $p\to0$. Use $P\simeq Q$ for subspaces differing by $o(d)$ in the dimension distance, and $P\lesssim Q$ for $\dim P-\dim(P\cap Q)=o(d)$. These relations respect finite sums and intersections in the corresponding monotone sense: changing one subspace by codimension $b$ changes a sum or intersection by at most $b$ dimensions. In particular all calculations below are valid for bounded $d$ as well, in which case vanishing errors eventually mean exact equalities.

Write, for $a,b,t\in K$,
$$
 U_b=(0,b)U_A,\qquad V_a=(a,0)U_B,\qquad W_t=(t,0)U_C.
$$
Each has dimension $d/2+o(d)$. Since $U_A,U_B,U_C$ are within $o(d)$ of invariant spaces for their respective children, translating by $(a,b)$ gives the following rule:
$$
 \text{any two of } U_b,V_a,W_{a+b}\text{ are almost disjoint and sum to }(a,b)X\text{ up to }\simeq. \tag{2}
$$
The errors are uniform. In particular each is almost contained in the sum of the other two.

For **every** test subspace $T$, the orbit variance inequality at $1_T$ gives
$$
 \mathbb E_{g\in G}\dim(gX\cap T)\le p\dim T. \tag{3}
$$
Indeed expand $\mathbb E d(gx,1_T)^2\ge L+d(o,1_T)^2$. Since $U_b\lesssim(a,b)X$ uniformly, $\mathbb E_b\dim(U_b\cap T)=o(d)$ whenever $\dim T=O(d)$. Starting with $U_0,V_0$, select in turn $U_i,U_j,U_k$, each meeting the preceding sum in $o(d)$ dimensions. This is the only independence selection needed. The five spaces are jointly independent up to $o(d)$ dimensions. We only use the incidence rule (2), not independence of translates indexed by all sums of these labels.

Here are details to keep the approximate coordinates rigorous. Shrink the five spaces to a direct sum with equal dimensions $m=d/2+o(d)$, losing only $o(d)$ dimensions each (successively take complements of overlaps, then truncate to the minimum). Denote the resulting summands by coordinates $0,*,i,j,k$ respectively. For $l=0,i,j,k$, $W_l$ is almost in the sum of coordinates $l,*$, and almost transverse to each by (2); intersect with that sum and take a subspace of codimension $o(d)$ avoiding the two projection kernels, e.g. a complement of their sum. Its graph is a partial isomorphism, extendible to an isomorphism of the two summands. Identify each coordinate $l$ with the common $*$ coordinate by that isomorphism. In these coordinates $W_l\simeq [e_l+e_*]$, where for a scalar column $v$, $[v]=\{(v_s x)_s:x\in F^m\}$. The original $U_l\simeq[e_l]$ and $V_0\simeq[e_*]$. All the following intersections of exact model spaces are just intersections of the scalar spans tensored with $F^m$. Whenever an actual space of dimension $m+o(d)$ is almost contained in a model space of dimension $m$, they are $\simeq$.

For $l=i,j,k$, (2) puts $V_l$ almost in $(U_0+W_l)\cap(W_0+U_l)$, giving
$$V_l\simeq[e_0+e_*+e_l].$$
For distinct $l,r\in\{i,j,k\}$, intersect $U_l+V_r$ with $U_r+V_l$ to obtain
$$W_{l+r}\simeq[e_0+e_*+e_l+e_r].$$
Then intersect $V_0+W_{l+r}$ with $W_l+V_r$ for $U_{l+r}$, and $U_0+W_{l+r}$ with $W_l+U_r$ for $V_{l+r}$. This gives
$$
 U_{l+r}\simeq[e_0+2e_*+e_l+e_r],\qquad V_{l+r}\simeq[e_*+e_l+e_r].
$$
Finally $W_{i+j+k}$ is almost in both $U_{i+j}+V_k$ and $U_i+V_{j+k}$. In coordinate order $0,*,i,j,k$ the model intersection requires
$$
 (x+y,2x+y,x,x,y)=(0,z,t,z,z).
$$
Thus $x+y=0$ and $x=y=z$. In characteristic other than two the intersection is zero, contradicting $\dim W_{i+j+k}=d/2+o(d)$. This exhausts the subsequences, proving a uniform strict gain. The coefficient $2$ is essential; the incidence contradiction disappears in the shear characteristic.

## Extension: use order-three masks in characteristic two

In fact the proof gives the following broader result. Fix an integer $s\ge2$. Let $K$ be a finite abelian group killed by $s$, assume $s$ is invertible in the coefficient field, and take the two axes and either diagonal or anti-diagonal. Then the same strict sum bound holds with $\delta_s>0$. In particular one can use $s=3$ in characteristic two. This is still a binary split in the number of copies. Taking the ordinary diagonal gives leaves with equal, not inverse, exponents on the free coordinates.

It suffices to use the anti-diagonal $C=\{(t,-t)\}$ by precomposing the action with $(a,b)\mapsto(a,-b)$. Everything through (1) used only commutativity, finite actions and pairwise generation, not the semisimple description of invariant spaces. In the positive-density case use $r(g^{-1}h)=r(g)+r(h)+o(d)$ instead of $r(gh)$; also $r(g^{-1})=r(g)$. If $g=(t,0), h=(0,t)$ and $c=g^{-1}h$, apply that rule to $g,h$ then $g^{-1},c$ and $h^{-1},c^{-1}$. This gives the same cyclic contradiction. In the sparse case (2) still holds because $(a,b)-(a+b,0)\in C$, and (3) still holds. Replace the characteristic-specific coordinate contradiction by the following argument.

**Random-label convention.** Draw a bounded list of independent uniform labels in $K$, and form a fixed finite list of sums of them. For every specified tuple of labels that is jointly uniform independent, the corresponding $U$ spaces together with $U_0,V_0$ have direct sum up to $o(d)$ loss. Indeed the expected successive overlap is $o(d)$ by (3), conditioning on the preceding labels. For a fixed finite collection of such requirements choose one realization with total overlap $o(d)$, by averaging. We will only require this for singletons, pairs and triples; each requirement is checked below. All spaces and maps in the following argument thus refer to deterministic choices along the sequence. The number of requirements may depend on $s$, not on the sequence index.

**Coordinates.** Take a finite list of uniform labels $t$, including all labels to be used in the computations, and an additional independent uniform hub. Include requirements for each singleton and each pair with the hub. Fix $m=d/2+o(d)$, and choose injections $R,T:F^m\to E$ with independent images approximating $U_0,V_0$ respectively (shrink as before). Write $[P]=\operatorname{im}P$ for a matrix with $m$ columns, and $P\equiv Q$ if their difference has rank $o(d)$. For each $t$ separately choose an injection $L_t$ approximating $U_t$ with $[R],[T],[L_t]$ independent: a loss of $o(d)$ suffices and $m$ may be decreased initially to handle the finite list. By the two graph constructions from (2), normalize so that
$$
 W_t\simeq[T+L_t],\qquad V_t\simeq[R M_t+T+L_t]
$$
with $M_t$ invertible. Namely $W_t$ is almost a graph between $V_0,U_t$, which fixes the parametrization of $L_t$ using $T$; then $V_t$ is almost a graph between $W_t,U_0$, which gives $M_t$. In each step restrict to the desired direct sum, remove both projection kernels and extend the partial isomorphism, as above. Every jointly independent tuple required in the random-label convention gives a concatenated matrix $(R,T,L_{t_1},\ldots,L_{t_j})$ with kernel of dimension $o(d)$. Thus comparing coefficients in these matrices is valid modulo $\equiv$: any error of rank $o(d)$ after concatenation can increase in rank by at most the kernel dimension when read in coordinates.

For a required independent pair $a,b$, (2) puts $W_{a+b}$ almost in both $U_a+V_b$ and $U_b+V_a$. In the coordinates $R,T,L_a,L_b$ the model intersection reads
$$
 (M_b x,x,y,x)=(M_a z,z,z,w).
$$
Hence $x=y=z=w$ and $(M_b-M_a)x=0$. This gives $M_b\equiv M_a$: indeed in the formal coordinate space the intersection has dimension $m-\operatorname{rank}(M_b-M_a)$, and projecting by a matrix with kernel $o(d)$ can increase intersection dimension by at most $o(d)$. The hub therefore identifies all $M_t$ up to $\equiv$. Absorb the common invertible matrix into $R$. For every required independent pair we now have
$$ W_{a+b}\simeq[R+T+L_a+L_b]. \tag{4}$$
This follows from the same intersection computation with both matrices the identity, modulo the kernel error.

**Associativity fixes the normalization.** For a required independent triple $a,b,c$, include also the independent pairs $(a,b),(b,c),(a+b,c),(a,b+c)$. From (4) and the normalization,
$$
 T+L_{a+b}\equiv(R+T+L_a+L_b)D,\qquad T+L_{b+c}\equiv(R+T+L_b+L_c)E'
$$
for invertible $m\times m$ matrices $D,E'$. Here and below two parametrizations of almost the same $m$-space with kernels of dimension $o(d)$ differ by invertible reparametrization up to rank $o(d)$: identify lifts of a basis of the common image, then complete bases arbitrarily. Applying (4) twice to $W_{a+b+c}$ gives, for invertible $H$,
$$
 R+(R+T+L_a+L_b)D+L_c
 \equiv \big(R+L_a+(R+T+L_b+L_c)E'\big)H.
$$
Both parametrizations have rank $m-o(d)$ by the pair independence requirements. Read off the $L_a,L_b,L_c$ coefficients in the independent triple: $D\equiv H$, $D\equiv E'H$, $I\equiv E'H$. In particular $D\equiv I$, hence
$$ L_{a+b}\equiv R+L_a+L_b. \tag{5}$$

Finally draw independent uniform $i,h,c$ and apply the triple argument to $(h+ri,i,c)$ for $r=0,\ldots,s-1$. Each triple really is uniform independent by the invertible triangular change of labels, as are the indicated pairs within its computation. Include all the needed individual labels and use a fresh common independent hub. Repeated application of (5) yields $L_{h+si}\equiv L_h+s(R+L_i)$. The left side is $L_h$ (use the same parametrization for this label), whereas $R+L_i$ is injective and $s$ is invertible. This is impossible. The proof avoids demanding independence of $U_i$ and $U_{-i}$ conditional on the base spaces, which (3) alone did not justify.

## Failed shortcuts and scope

* A direct entropy proof using just the ranks of projections of $X$ onto unions of character cells would miss possibly better child flags inside a block. A pivot order within every cell gives an upper bound on intersections after degeneration, not a simultaneous optimizer for the three children. I did not get a sharp constant from this. Instead the reduction uses **all** subspaces in the rank profile and (3) is the resulting average intersection bound from the metric variance inequality.
* The initial idea of deriving rank additivity from angles alone fails if $p\to0$: the gains can have vanishing squared norm while their trace stays macroscopic on the $d$ scale. Duality handles the mirror case $p\to1$, but cannot remove both. This is why the sparse incidence argument is necessary. Trying just two new independent labels $i,j$ also stalls: the displayed model formulas through $i+j$ are consistent, including $W_0\subset U_{i+j}+V_{i+j}$; the third new label forces the incompatible sign.
* The proof is for exact finite linear actions and indicator inputs. It uses neither a Hilbert realization of finite-field ranks nor a simultaneous apartment for all three flags. It does not by itself treat arbitrary flags, correction errors comparable to the measurement scale, or full group approximation arguments. Iterating the maximum version down the axis/diagonal tree keeps the original indicator throughout, so on $2^m$ generators the root cost is bounded by $(3/(3/2+\delta))^m$ times the largest leaf cost.
