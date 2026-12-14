# Tangent descent and a compressed dimension profile

**Partial only.** Finite flag smoothing descends to rational function fields, and differentiation carries a whole linear family through one small Grassmann error on common row and column spaces. A compressed dimension profile has exact tensor scaling. But even on split semisimple algebras a fresh noncommuting reader can be absorbed at all scales, indeed up to similarity and negligible compression of the *whole* tangent family. This is an obstruction to a single-family statistic, not a 2V model.

The local setup is `rank-round.md`, with active-space normalization as in `rank-characters.md`. The transport deductions below require whatever finite relation cooling is used as input. I do not assume the characteristic-zero detector of `balance-audit.md` in other characteristics or upgrade the bounded-level result of `coprime-allflags.md` to all flags.

## Descent, including inseparability

The squared-distance barycenter of a finite list of weighted flags (Euclidean building metric including scalar line) commutes with arbitrary field extension. First take $E/K$ of degree $m$. Restriction of scalars multiplies squared distances by $m$, since intersection dimensions scale so. The original list extended and then restricted is $m$ identical direct summands. Its $K$-barycenter is the sum of $m$ copies of the old barycenter: uniqueness makes every threshold invariant under the multiplicity $GL_m(K)$. For $m>1$ the elementary shears minus identity and their products give all matrix units even over the two-element field. Hence thresholds are repeated identical subspaces, and one minimizes among those. No $E$-competitor can improve this. For any extension a strictly better competitor has a finite incidence pattern of dimensions and intersections with input flags, witnessed by basis matrices and minor tests. The same pattern exists over a finite extension by the weak Nullstellensatz, retaining the real weights as external labels. Uniqueness proves the assertion. This includes projection onto finite-group fixed flags via the orbit barycenter.

Thus run any finite chain of such projections over $F=K(z_1,\ldots,z_m)$ with independent parameters, on a rational input. At the generic point choose addresses, projection order and thresholds; outputs have bases rational over $F$, with no inseparable parameter lift. This says nothing about degrees or exceptional specializations. With rational weights the possible optimal layer weights are finite in each fixed dimension (means of induced weights on the layer by varying its strict weight); optimizer comparisons can also be expressed by finite rank tests. This is not transfer between characteristics uniform in dimension.

## Tangent comparison on one common corner

Use ordinary dimensions and $D(P,Q)=\dim P+\dim Q-2\dim(P\cap Q)$. For a varying subspace $P\le W_F$, its derivative $d_vP:P\to W_F/P$ is computed by differentiating sections in direction $v\in F^m$ and reducing modulo $P$. It is linear in both the section value and the direction by Leibniz. For another varying subspace $Q$,

$$d_vP|_{P\cap Q}=d_vQ|_{P\cap Q}\pmod{P+Q}.$$

Just differentiate a rational section in the intersection. **The same** input restriction and output quotient work for every direction; the losses from either side sum to $D(P,Q)$. Taking $Q=sP$ for a constant invertible $s$ gives a compressed intertwining identity for the actual tangent spaces, not invariance of the common intersection.

For $P=\Gamma T\subset V^2$, identify the graph by $x\mapsto(x,Tx)$ and quotient by $(x,y)\mapsto y-Tx$. The common corner becomes $A\to V/B$ with $\mathrm{codim}A+\dim B=D(P,Q)$. The full derivative pencil $L=\{d_vT:v\in F^m\}$ agrees there with the corresponding corner of the tangent pencil of $Q$. For two graphs $T,U$ the corner uses $A=\ker(T-U), B=\operatorname{im}(T-U)$. Thus a rank-$r$ error has derivative supported on $r$ common rows plus $r$ common columns. In characteristic $p$ derivatives need not span the geometric tangent of the image (e.g. $z^p$), but this comparison still retains the generic *linear* input on the corner.

Specifically take independent generic linear combinations $T_j$ in families $L_j$ and $T=\sum_j p_j T_j p_j^{-1}$ for fixed chart matrices. The derivative is the sum of the transported spaces. Under the sibling support inclusions, commutator rank of the generic sum costs the sum of the generic bounds plus fixed-word errors (a word replacement contributes at most twice its rank). Cooling this graph with drift $k$ carries the entire sum to one common corner at cost $k$ independent of parameter count. Independent coefficients for products by fixed reader matrix units similarly give the span of reader multiples. If $D(Q,sQ)\le e_s$, however, returning to $P$ gives only $D(P,sP)\le2k+e_s$, hence that same loss for the matrix derivative test. Keeping $O(e_s)$ on $Q\to V^2/Q$ does not identify those two spaces equivariantly with the old copies of $V$. The drift can swamp contraction; `rank-cooling.md` and `recursive-complement.md` preclude simply choosing invariant complements in the abstract diagram.

## Compressed parameter count

For $L\le\operatorname{Hom}(P,R)$ and $t>0$ set

$$h_L(t)=\min_{A\le P,\ C\le R^*}\left(\dim(L|_{A\times C})+t(\operatorname{codim} A+\operatorname{codim} C)\right),$$

viewing matrices as bilinear functions on input and output dual. Work over the same field throughout. This concave nondecreasing function is monotone in $L$, invariant under independent base changes and bounded by $t\min(\dim P,\dim R)$. A fixed corner restriction of total codimension $k$ decreases $h$ by between zero and $tk$: intersect candidate spaces with the corner in one direction, use the corner's candidates upstairs in the other. Hence for the two rational tangent pencils,

$$|h_{L_P}(t)-h_{L_Q}(t)|\le tD(P,Q).$$

The shared family is literally identical on $(P\cap Q)\times(P+Q)^\perp$. One-sided inclusion on the corner gives the corresponding one-sided bound. With ambient size $d$ the entire profile $h/(td)$ is stable in supremum norm.

**Tensor laws.** For independent block entries or repeated identical diagonal blocks respectively,

$$h_{M_a\otimes L}(t)=a^2h_L(t/a),\qquad h_{I_a\otimes L}(t)=h_L(at).$$

For the first upper bound repeat minimizing test spaces. For the lower bound filter arbitrary test spaces by block index, taking vectors supported on indices $\ge i$ and their leading coordinates $A_i,C_i$. The codimensions add to the respective total codimensions. The space of evaluations on independent block variables has dimension at least $\sum_{ij}\dim L|_{A_i\times C_j}$: lift independent evaluations at each leading pair, all other terms having strictly larger sum of indices, and eliminate triangularly. Add penalties and apply the definition to each pair. For repeated diagonal blocks filter the output dual instead in reverse. Pairs with equal leading index $i$ evaluate exactly on $A_i\times C_i$, all other diagonal contributions vanishing. Dimension dominates the maximum, hence average, of the restriction dimensions. Adding penalties gives $h_L(at)$, attained by repeated tests. Likewise $h$ adds under independent block diagonal direct sums by opposite filtrations and independent diagonal variables.

Consequently a fresh matrix reader changing $I_a\otimes L$ to $M_a\otimes L$ shifts the horizontal scale by $a^2$: for $f=h/(td)$ with common ambient size, $f_{new}(t)=f_{old}(t/a^2)$. This is a definite gain if a definite fraction of the drop lies within one such interval. For instance $h_{I_b\otimes M_c}=\min(c^2,tbc)$ by the formulas (on a full matrix space the objective is bilinear in test dimensions, so a corner minimizes). The scale is the density $c/b$, not the simple degree alone.

## Exact obstruction for a single-family comparison

Take $N$ blocks of size $a^N$, $a\ge2$, each written as $N$ tensor factors, and

$$L=\bigoplus_{j=0}^{N-1} I_{a^{N-j}}\otimes M_{a^j}.$$

The first factor across all blocks supplies a common fresh $M_a$ commuting with $L$. Write $L^+$ for its span of products with $L$. Permuting tensor factors separately on each block yields the same list of algebras indexed by $j=1,\ldots,N$. Up to a single similarity the families agree after deleting just **one input block** of fraction $1/N$. So $0\le f_{L^+}(t)-f_L(t)\le1/N$ at every scale, also directly by telescoping. Any similarity-invariant scalar statistic uniformly continuous under such compressions has vanishing gap. Both pencils are derivatives at generic invertible graphs (take independent coefficients in the unital algebras) and commutants of complementary split algebras before and after removing the first tensor factor from the constraints.

There is an exact **regular finite group** variant. Take any fixed nonabelian finite $H$, $U=K[H]$, $A\le\operatorname{End}(U)$ its left regular algebra. Use $N$ blocks $U^{\otimes N}$ replacing each active matrix factor by $A$ and each spectator by the identity line. The reader acts regularly with multiplicity on the first factor throughout. The same cyclic block shift after a tensor permutation identifies the two pencils off one block in every characteristic. For $xy\ne yx$ the normalized rank of $xy-yx$ on this reader is at least $1/2$ by the cycle count. Split semisimplicity holds over splitting fields in coprime characteristic but is not needed. This variant asserts the compression obstruction, not the full-matrix scaling formula for $a=|H|$.

This does not realize the adjacent two-orientation diagram. Simultaneous comparison in the **same coordinates** with the opposite family may still work: that family need not be preserved by the displayed similarity.

## Other attempts and failures

* Absolute dimensions and finite-field log counts lose order $kd$ parameters under $k$ common rows/columns, whereas a reader can add only a fixed number on arbitrarily large multiplicity. Positive-radius packing avoids this additive loss but drift changes the radius and multiplexing rescales it. Growth bounds depending on $d$ do not exclude models.
* A canonical local density flag via joint submodular minimization fails naively. For scalars the two opposite corners $(0,K),(K,0)$ of the restriction dimension have cost zero and join of cost one. Reversing one lattice does not work either: for $L=K I_2$, increase input from the first coordinate to both and output dual from second coordinate to both. Values $0,1,1,1$ have negative mixed difference. Minimum common row-column covering cost of a parameter subspace is not submodular: one matrix unit and a second in its row, or that same first unit and a second in its column, each cost one, intersection costs one, sum costs two since it contains an invertible two-by-two matrix.
* Exponential weights on row and column flags suggest balancing pivot evaluations. Even on coordinate graphs row and column prices can shift oppositely on each connected component, making individual logistic price comparisons gauge dependent. Exact uniform marginal edge weights also lack stability: with diagonal edges and $(i,i+1)$ the only doubly stochastic assignment is diagonal; adding the single wrap edge makes the entropy-maximizing assignment half diagonal, half cyclic. One row of change moved a constant mass. Slack marginals or a simultaneous game remain unproved.
* Joining multiple tangent witnesses without summing their relations: each naturally specifies forms only on $Q\times Q^\perp$. Lifting to ambient spaces creates arbitrary parameters; intersecting all corners can exhaust the test. Charging displacement per witness charges the relator floor once per witness. Summing relations directly can sum domain and vertical deficiencies even if the energy is tiny. Thus I lack iterably closed moves with a common compression budget. Testing orbits of individual small simple submodules also fails: one small-codimension common input cut may intersect every one of many chosen small coordinate copies trivially. The leading-coordinate argument above uses one prescribed decomposition, not simultaneous alignment of several unrelated ones.
