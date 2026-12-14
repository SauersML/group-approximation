# Shuffled masks: simultaneous conditional stationarity

**Partial results.** The later monomial-star and mixed-block arguments give a power saving for characteristic-two shears and, more generally, actions of sublinear-in-$m$ augmentation length. First, a weaker bound without any representation hypothesis. For $n=2^m$ commuting isometric involutions indexed by the Boolean cube, suppose every affine-flat product moves $x$ by squared distance at most $R$. Write $H$ for their full group. In any complete CAT(0) space,
$$d(x,\mathrm{Fix}(H))^2\lesssim nR\,\frac{\log(m+2)}{m+1}.$$
This saves a growing factor over summing singleton costs. It does **not** reach $o(n)$ for arbitrary polynomial $R=R(m)$; I have no counterexample for that assertion. Only a restricted class of affine flats is needed, described below. Distances are those of `rank-intersection.md` when applied to weighted flags. No transfer back to ordinary graphs is asserted.

## Simultaneous stationarity for commuting actions

Take $M$ finite probability measures $\mu$ on the involutions (including the identity and products) and set
$$F_\mu(y)=\mathbb E_{g\sim\mu}d(y,gy)^2,\quad V_\mu(y)=\min_z\mathbb E_g d(z,gy)^2.$$
Suppose $F_\mu(x)\le R$ for all the measures, $R>0$. For $0<\epsilon<1$ there exists $y$ such that
$$d(y,x)^2\le C M R/\epsilon^2,\qquad F_\mu(y)-V_\mu(y)\le\epsilon R \quad(\text{every }\mu),$$
while **all** individual group displacements are nonincreased from $x$.

Indeed whenever a gap is too large at $u$, apply the resolvent $z=\arg\min_w(F_\mu(w)+d(w,u)^2)$. This map is nonexpanding (add the two strong convexity inequalities and use quadrilateral Cauchy–Schwarz), equivariant under every commuting group element. Thus all individual displacements decrease weakly. Strong convexity with competitor $x$ gives $d(z,x)^2\le d(u,x)^2+R$ and with competitor $u$ gives $2d(z,u)^2\le F_\mu(u)-F_\mu(z)$.

Here is the bound on the gap at $z$. Let $b$ minimize the variance there. Along $z_t=[z,b]_t$ the derivative at zero of $d(z_t,gz_t)^2$ is twice that of $d(z_t,gz)^2$, by involutivity and quadrilateral Cauchy–Schwarz (varying both slots has a mixed error at most $2t^2d(z,b)^2$). By convexity the derivative of $F_\mu$ is therefore at most $-2(F_\mu(z)-V_\mu(z))$. Testing the resolvent along this path gives
$$F_\mu(z)-V_\mu(z)\le d(z,u)d(z,b)\le\sqrt R\, d(z,u).$$
Both square roots $\sqrt F,\sqrt V$ are respectively 2- and 1-Lipschitz by Minkowski, so the original gap is at most $7\sqrt R\,d(z,u)$. Each update decreases $\sum_\mu F_\mu$ by at least $2\epsilon^2R/49$. This proves the lemma, with drift accumulating in **squared** distance via the fixed competitor $x$.

At this one point $y$, independent $g,h$ from *any one* of the prescribed measures satisfy
$$\mathbb E d(y,ghy)^2=\mathbb E d(gy,hy)^2\ge 2 V_\mu(y)\ge 2F_\mu(y)-2\epsilon R,$$
by the variance inequality. No exchange of conditional barycenters is needed.

## The address schedule

Use disjoint blocks $B_j$ of $2^j a$ bits, $0\le j<k$, where $(2^k-1)a\le m$, leaving any excess bits unused. Let $q_j=2^{2^j a}$. Start with a uniform singleton mask. At stage $j$ the random mask is a uniform translate of the span of independent uniform nonzero vectors $v_i$ supported in $B_i$ for $i<j$. Condition on these vectors and on the translate outside $B_j$ (modulo their span). Inside this conditional list, the translate in $B_j$ is uniform. Two iid draws give the empty product if the translates agree, and otherwise their union is a random next-stage mask: the difference is uniform nonzero on $B_j$, independent of the first translate. This is precisely why one should allow more than a fixed binary tree.

The number of conditional lists at stage $j$ is
$$\frac{n}{2^j q_j}\prod_{i<j}(q_i-1)\le\frac{n}{2^{j+a}}.$$
Apply the simultaneous lemma once to all stages, $M\le 2n/2^a$. Let $E_j$ denote the stage mean squared displacement at its output, including the final stage $k$. Every $E_j\le R$. Hence
$$(1-q_j^{-1})E_{j+1}\ge 2E_j-2\epsilon R,\qquad E_0\le R(2^{-k}+2\epsilon).$$
By the commuting fixed-set inequality of `rank-transport.md`, the square of the full projection cost at $y$ is at most $nE_0/4$ (single involution projection is the midpoint). Therefore
$$d(x,\mathrm{Fix}(H))^2\lesssim nR\left(2^{-k}+\epsilon+2^{-a}\epsilon^{-2}\right).$$
Taking $a=\lceil 4\log_2(m+2)\rceil$, maximal $k$, and $\epsilon=1/(m+2)$ proves the claim, increasing constants for bounded $m$.

## Stronger result for additive shears with cheap block rearrangements

Here the polynomial overhead *can* be overcome. The masks needed are products of three arbitrary subsets of modest alphabets, not merely affine flats. This distinction matters. Suppose each address $i$ acts by $(u,v)\mapsto (u,v+M_i u)$ in characteristic two, and $x$ is the horizontal plane. The displacement square for a mask is twice its matrix-sum rank divided by ambient dimension. Use a common scaling of rank so it equals that square.

Partition the address cube by fixing all but $3\log_2 q$ bits, where $q$ is a power of two. In each remaining chunk index the matrices by $i,j,k\in[q]$. If all rectangular sums on $A\times B\times C$ have scaled rank at most $R_q$, **every** linear combination of the matrices in this chunk has scaled rank at most $16(1+3q)R_q$. Thus the full group projection square is $O(n R_q/q^2)$ by rank subadditivity and the orbit variance bound. In particular $R_q\le q\,\mathrm{poly}(m)$ for arbitrarily large fixed polynomial choices of $q=q(m)$ with the *same overhead polynomial* suffices for $o(n)$. Such rectangles are available if arbitrary permutations of each of the three $q$-letter alphabets cost $O(q\,\mathrm{poly}(m))$: conjugate each subset to an initial segment, which is a union of at most $1+\log_2 q$ dyadic intervals, and apply the cheap subcube bound and rank telescoping. This last assertion is a sufficient word-cost condition, not a consequence of a bound for affine flats alone.

**Proof of the rectangular estimate.** Work with ordinary ranks first. Form the matrix polynomial
$$P(X,Y,Z)=\sum_{i,j,k}X_iY_jZ_k M_{ijk}.$$
Its generic rank $r$ is at most eight times the maximum Boolean evaluation rank. Indeed for a matrix pencil linear in one *whole block* of variables, a nonzero minor of generic size $s$ has degree at most $s$. At each Boolean point its multiplicity is at least $s$ minus the evaluated rank, by multilinearity of columns around that point. The average multiplicity of a nonzero degree-$s$ polynomial on a Boolean cube is at most $s/2$: induct on the variables, taking leading degree $b$ in the last variable. At each base point use a Taylor coefficient of lowest order nonzero for the leading coefficient polynomial; the corresponding coefficient polynomial in the last variable has degree $b$ and total order of vanishing at 0 and 1 at most $b$. This gives the bound by induction, including in characteristic two. Specialize one block at a time, over the field of rational functions of the remaining variables, retaining at least half the rank at each step.

Now expand at a generic point in $3q$ independent increments. Over formal power series about that point $P=UV$ with inner dimension $r$: select invertible pivot minor $D$, take the pivot columns times $D^{-1}$ times the pivot rows. In the degree-three Taylor coefficients, every term has degree at most one on at least one side. The columns of the constant and linear coefficients of $U$ thus span one common space of dimension at most $(1+3q)r$; the rows of those of $V$ span another of the same bound. Every $M_{ijk}$ is a cubic coefficient, hence every linear combination has rank at most $2(1+3q)r$ by this common row/column cover. Field extension does not change matrix rank. This argument does **not** identify the lower-left block of a general product of commuting involutions with an additive sum; even for unipotents there are higher mixed terms.

## Upgrade: additive shears need only affine masks, and have a power saving

In fact the rectangular argument above can be applied to **coefficients in the monomial basis of masks**, rather than to disjoint chunks in the address basis. This eliminates the extra rearrangement hypothesis. In characteristic two put $T(f)=\sum_{u\in\mathbb F_2^m} f(u)M_u$ and suppose all affine indicator masks have scaled rank at most $R$. Then for some absolute $c>0$,
$$\max_f\operatorname{rank} T(f)\lesssim R n^{1-c},$$
where $f$ can even be field-valued. This solves the polynomial-overhead problem for additive shears and excludes both shear constructions of `rank-transport.md` as counterexamples when arbitrary affine masks are tested.

Fix a large *constant* power of two $h$ and $b=\lfloor m/h\rfloor$ disjoint blocks of $h$ variables each. The basis masks are squarefree monomials $u_S=\prod_{i\in S}u_i$, $S\subseteq[m]$. Call a block good for $S$ if it has at least $h/4$ selected positions. All but $O(n e^{-c_0 b})$ monomials have at least $d=\lfloor b/2\rfloor$ good blocks by the binomial tail bound (a single block is good with probability at least $3/4$). Pay $R$ each for the exceptions. For every choice of $d$ active blocks, cover the monomials good in all of these blocks by stars: a center $A\subseteq[m]$ covers the sets formed by adjoining one new index in each active block to $A$. Each eligible $S$ has at least $(h/4)^d$ possible centers, by deleting one selected index per block. Hence at most $O(m n (4/h)^d)$ centers suffice: sample uniform centers with replacement and union bound over $n$ targets. Assign each non-exceptional monomial once to such a star.

All the masks
$$u_A\prod_{j=1}^d\left(\sum_{i\in B_j\setminus A} X_{ji}u_i\right),\qquad X_{ji}\in\{0,1\},$$
are affine indicators or zero, where the $B_j$ denote active blocks. Their $T$-images have generic rank at most $2^d R$ by the same blockwise multiplicity proof. Taylor factorization bounds the rank of any linear combination of the star coefficients by
$$2\cdot 2^d R\sum_{j\le d/2}\binom dj h^j\le 2\cdot 4^d h^{d/2} R.$$
Indeed only coefficients using at most one increment in each block occur in the target mixed terms, so only those need be counted in each factor. Summing over centers and at most $2^b\le 2\cdot4^d$ choices of active blocks gives at most $O(m n R(64/\sqrt h)^d)$ plus the exceptional cost. Take e.g. $h=2^{16}$ to obtain the claim. The simple fixed-$d$ version (block size growing with $m$) already saves any prescribed inverse power of $m$ by choosing $d$ sufficiently large.

The gap for general commuting involutions can now be localized: a **single star** is a family of $h^d$ commuting involutions with every Cartesian rectangle of them cheap (in characteristic two, addition of monomials is symmetric difference of masks, independently of the field of the representation). A power-saving rank-cost estimate for such a tensor family, e.g. $O_d(h^{d-\Omega(d)}R)$ for fixed $d$ and large $h$, would suffice by the fixed-$d$ cover. The nonlinearity is entirely in the action on subspaces, not in the Boolean monomial bookkeeping.

## Beyond shears: bounded augmentation length

The power saving extends to **arbitrary starting subspaces** and arbitrary representations in characteristic two with bounded augmentation length $L$, meaning that every product of $L$ differences $\Delta_g=g-I$ vanishes. The price below grows exponentially with $L$. Use common rank scaling, and put $C_g:X\to V/X$, $C_g=\pi\Delta_g|_X$. Assume the affine masks have $\operatorname{rank} C_g\le R$. A cover of cost $t$ means one common input restriction and one common output quotient of total cost (codimension plus dimension removed) at most $t$, killing all matrices in the family. Field extension is harmless, and we may work over an infinite field.

The additive proof actually gives a cover of cost $K=O(Rn^{1-c})$: sum the row and column spaces across all the stars, and pay individually for exceptions. Thus any *additive* family on masks with affine ranks bounded by $R$ has this cover. I claim that all $C_g$ admit a cover of cost $t_L$ with $t_1=0$, $t_L\le 2t_{L-1}+K$.

Use $A=\sum_g\Delta_g V$ and $Z=\sum_{g_1,\ldots,g_{L-1}}\Delta_{g_1}\cdots\Delta_{g_{L-1}}V\subseteq A$. Then $\Delta_g Z=0$, and both $A$ and $V/Z$ have length at most $L-1$. Split $V=X\oplus W$ compatibly with the nested $Z\subseteq A$ by an adapted basis. Write $X_A=X\cap A$, $W_Z=W\cap Z$, etc. Denote the diagonal blocks of $\Delta_g$ by $P_g,D_g$, so its lower left is $C_g$. Induction applies to $C_g|_{X_A}$ and to $C_g$ modulo $W_Z$ (which factors through $X/X_Z$); these subquotient tests cannot raise affine ranks. Thus:

* after projecting $W$ modulo a subspace of cost at most $t=t_{L-1}$, every $C_g|_{X_A}$ factors through a **fixed** input quotient of dimension at most $t$;
* after restricting $X$ by codimension at most $t$, all $C_h$ modulo $W_Z$ take values in one fixed space of dimension at most $t$.

Make just this output projection and input restriction. The compressed lower-left block of $\Delta_g\Delta_h$ is the compression of
$$C_gP_h+D_g C_h.$$
Since $P_h X\subseteq X_A$ and $D_g W_Z=0$, this factors as $B_g E_h$ through a **common** middle space of dimension at most $2t$, by direct sum of the two factorizations. Importantly the left factor depends only on $g$ and the right only on $h$. By commutation $B_g E_h=B_h E_g$.

Here is the symmetric factor lemma: if the middle dimension is $s$, all such products have a common cover of cost at most $2s$. Choose a linear combination $B_*$ of maximum rank in the span, and $E_*$ with the same coefficients. For $u\in\ker E_*$, $E_hu\in\ker B_*$ by symmetry. Every $B_g$ maps $\ker B_*$ to $\operatorname{im}B_*$: otherwise an enlarged pivot minor of $B_*+zB_g$ has nonzero linear term, contradicting maximality over the infinite field. Thus restricting to $\ker E_*$ and removing $\operatorname{im}B_*$ works.

Here the factor lemma actually costs at most $s$: $B_* E_*=0$ because the same linear combination of $\Delta_g$ squares to zero by commutation in characteristic two. Thus $\operatorname{rank}E_*+\operatorname{rank}B_*\le s$. Count the two inductive covers by their **actual** input and output costs: if the restriction to $A$ has costs $p_A,q_A$ and the quotient by $Z$ has costs $p_Z,q_Z$, the initial compression costs $q_A+p_Z$ and the middle dimension is $p_A+q_Z$. After total cost at most $2t$, every mixed block vanishes, so $C_{gh}=C_g+C_h$ **after this common compression**. Apply the additive bound at cost $K$, proving the recurrence. This yields an $o(n)$ full displacement and hence projection bound for polynomial $R$ and $L=o(m)$. In general the regular modular representation can have length $n+1$; the induction is not uniform in this parameter and does not address semisimple actions in other characteristics.

## What fails beyond this bound

The schedule's shortage is entropy. Each pairing doubles the conditional offset entropy that must be spread over the next blocks if the number of conditional objectives is to stay much smaller than $n$. With independent offsets and one retained nonzero direction per earlier block, the above counts require $\log q_j$ roughly at least the sum of earlier $\log q_i$ (up to $O(j)$ and the required safety margin). Thus a terminal mask with much more than $m$ points needs something qualitatively different, e.g. a sparse sampler for conditional **variance** that replaces iid pairing while keeping a strict gain. A scalar spectral estimate alone does not justify that in this metric.

I also tried an adaptive quotient argument for additive matrix shears. For a list of matrices of mean rank $R$ one can spend $R/\eta$ dimensions of row/column compression to ensure the residual images $S_i$ satisfy $\mathbb E_i\dim(S_i\cap W)\le\eta\dim W$ for every $W$, and likewise for row spaces: greedily quotient by any offender, which pays for itself in mean rank loss. Thus a random pair nearly adds rank, and one can choose a good *single* difference direction globally. Later compressions of small cost preserve the individual mean ranks. But they need not preserve the **pair** ranks: $W$ may intersect $S_i+S_{i+v}$ without intersecting either summand. For example $S_i=\langle(1,i)\rangle$ over $\mathbb F_2$ and $W=\langle(0,v)\rangle$ collapse every paired sum to a line, losing none of the singleton ranks. This example itself has small total span; it does not refute a more quantitative multiscale quotient theorem. It rules out charging the losses to the singleton intersections by plain subadditivity.
