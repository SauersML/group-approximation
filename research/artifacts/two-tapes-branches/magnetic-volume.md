# Magnetic volume: the threshold in general and the sharp law for a permutation skeleton

Let $p=2d$ (in particular $p=4$), $Q_s=[-s,s]^p\cap\mathbb Z^p$, and $e_g e_h=c(g,h)e_{g+h}$ with normalized nonzero complex scalar 2-cocycle $c$. Assume $e_g e_h=q^{\omega(g,h)}e_h e_g$ with $q$ of infinite multiplicative order and $\omega$ the standard integral symplectic pairing (coordinates paired in twos). Write $a$ for the largest rank error in $T_g T_h=c(g,h)T_{g+h}$ for triples in $Q_R$, $T_g\in GL_m(\mathbb C)$. Both $R,m$ are positive integers.

Results here:

* A finite Bernstein inequality for local twisted Hankels. Combined with wrapping, it proves $a/m\gtrsim_d\min(1,(R/m^{1/d})^2)$ in general. In particular the **threshold** $R\asymp_d m^{1/d}$ for constant relative obstruction is right, even without assuming any particular shape of the matrices.
* A full sharp lower bound $a/m\gtrsim_d\min(1,R/m^{1/d})$ if the matrices are monomial in a common basis and the underlying permutations are an **exact** action on the patch. The proof uses cup products of sparse curvature on a coarse torus. No restriction on the nonzero entries. It gives a stronger estimate for isotropically large orbits. The sharp order also holds for finite subspaces in genuine infinite modules by a different argument.
* The sharp lower bound also holds for arbitrary matrix patches whose different coordinate pair algebras commute exactly (§6). The within-plane maps need not be semisimple or exact.
* An upper bound $\lesssim_d\min(1,R/m^{1/d})$ already in this monomial class. The linear rather than quadratic lower bound for arbitrary matrices at $R\ll m^{1/d}$ remains open in this note.

## 1. Local Bernstein inequality

For a matrix function $L$ on $Q_{2s}$ denote by $H_{i,j}$ the array $[c(u,v)L(u+v)]_{u\in Q_i,v\in Q_j}$, and by $l_i$ the rank of $H_{i,i}$. If $L(0)\ne0$, then

$$l_{3n}\ge (2n+1)^d\qquad(3n\le s).$$

In fact $\operatorname{rank} H_{2n,2n}\cdot\operatorname{rank} H_{n,3n}\ge(2n+1)^p$. For each $g\in Q_n$ send column $v$ of the first matrix to $c(g,v)$ times column $g+v$ of the second, leaving the column-vector parameter unchanged. These maps on column spans are well defined: row $u$ of the answer is $c(u,g)$ times row $u+g$ of the input. Suppose a combination with coefficients $b_g$ vanishes. Extend $L$ linearly by $L(e_w)=L(w)$. For fixed $g_0\in Q_n$ evaluate on row $u\in Q_n$ and column $v=-u-g_0\in Q_{2n}$. Replacing $e_v$ by a nonzero multiple, one gets

$$0=\sum_g b_g L(e_u e_g e_u^{-1}e_{-g_0})=\sum_g b_g q^{\omega(u,g)} L(e_g e_{-g_0}).$$

The scalar matrix in $u,g$ is invertible: up to permutations it is a tensor product of Laurent Vandermonde matrices with distinct nodes. Hence $b_{g_0}L(0)=0$. Independence proves the claim. This uses no positivity, extension, or plateau. The same argument for a fixed nonsingular integral pairing works up to pairing-dependent constants by taking a larger $u$-box containing integral multiples of the dual coordinate vectors.

## 2. From the patch to the threshold

Here is the wrapping argument with dimension costs (the two-dimensional version is in `hankel-review.md`). Put $r=\lfloor R/4\rfloor\ge1$ for $R\ge4$, $N=2r$, $B=[0,N)^p\cap\mathbb Z^p$, $b=|B|$, $[\ ]$ reduction to $B$. On the sum of $m$-fibers over $B$, put $C=\operatorname{diag}(T_h)$; $R_t$ is ordinary torus translation. For $k\in Q_N$ put

$$W_k:h\to j=[h+k]\text{ by }\alpha(k,h)T_D,\qquad D=h+k-j,\quad e_k e_h=\alpha(k,h)e_j e_D,\qquad A_k=CW_kC^{-1}.$$

For every $t$, $C^{-1}R_t C$ agrees up to rank $ba$ with $E_t:h\to [h+t]$ by $c(h,s)T_s^{-1}$, $s=[h+t]-h$. Comparing $W_k E_t$ and $E_t W_k$ on $h$, put $s_*=[j+t]-j$, $D_*=h+s+k-[h+s+k]$. After left multiplication by $T_{s_*}$ and right multiplication by $T_s$ the weights are scalar multiples of $T_{s_*}T_{D_*}$ and $T_D T_s$. Their prescribed products coincide by expanding $e_k e_h e_s$, since $s_*+D_*=D+s$. Thus the difference has rank $\le 2a$. For fixed $h,t$, up to scalar the original difference depends only on $s_*,D_*$: the ratio of scalar prefactors is fixed by equality of prescribed products. There are at most $6^p$ patterns (two choices per coordinate of $s_*$, three of $D_*$). Intersect the kernels in the source fiber, then sum over fibers. With independent indeterminates $z_k$, $A=\sum z_k A_k$ satisfies

$$\operatorname{rank}[A,R_t]\le D_0=(2+2\cdot6^p)ba.$$

Over $\mathbb C(z)$ there is a shift-invariant matrix $F$ within rank $K\le 2D_0$ of $A$. Indeed use subspace distance $d(U,V)=\dim U+\dim V-2\dim(U\cap V)$. Minimize mean distance to the simultaneous shift translates of the graph of $A$; a minimizer exists by discreteness and sums of minimizers minimize by submodularity (intersection dimensions with any fixed space are supermodular). The largest minimizer is invariant and within distance $2D_0$ of the graph since the graph itself achieves mean at most that much. For this invariant relation, drop its vertical part by an invariant complement and extend the resulting partial graph arbitrarily equivariantly, e.g. by zero on a complement of its domain. Complements exist by Fourier splitting. The distance paid is the vertical dimension plus the domain codimension, at most the original distance to a graph: their intersection projects injectively into the domain. Distances of graphs equal twice the rank differences.

Factor $A-F=XY$ through $K$ dimensions and differentiate at a common regular specialization. All $F_k=\partial_k F$ preserve the Fourier blocks $M_j$, and $A_k,F_k$ agree on $U=\ker Y$ modulo $Z=\operatorname{im} X$ for all $k$. Both $\operatorname{codim} U,\dim Z\le K$. Order the blocks by any prefix filtration. Let $U_j,Z_j\subset M_j$ be the leading pieces obtained by intersecting with a prefix then projecting to its final block. On block $j$ project onto $U_j$, apply $F_k$, quotient by $Z_j$, take a section, then divide by the character $j(k)$, obtaining $L_j(k)$ (fixed projections/sections). For $k=0$ the compressed $A_0-I$ agrees with the compressed $F_0-I$, hence is filtered and its graded rank is at most its rank, at most $ba$ since $\operatorname{rank}(T_0-I)\le a$. The lifted compressed identity differs from identity by rank at most $\operatorname{codim} U_j+\dim Z_j$. Therefore

$$\mathbb E_j\operatorname{rank}(L_j(0)-I)\le 2K/b+a.$$

For $u,v\in Q_r$, the array $[c(u,v)W_{u+v}]$ differs from $[W_u W_v]$ by rank $\le 9^p ba$. Indeed group columns $(v,h)$ by $j=[v+h], D=v+h-j$, rows $(u,w)$ by $j=[w-u],D_*=u+j-w$. Only matching intermediate sites interact. Expanding $e_u e_v e_h$ gives the difference on such a rectangle as

$$\alpha(u,j)\alpha(v,h)(c(D_*,D)T_{D_*+D}-T_{D_*}T_D).$$

Each wrap has at most $3^p$ choices; the scalar splits by row and column. Thus the entire array has rank $\le bm+9^p ba$, unchanged by conjugating every entry by $C$. Compress the array from copies of $U$ to copies modulo $Z$. It agrees exactly with the compressed $F_{u+v}$ array with the same twists. Grade by the Fourier prefix simultaneously in all copies. This cannot increase rank (the graded image lies in the graded of the image). Fixed projections and sections preserve each compressed rank, and removing $j(u+v)$ is row and column scaling. Consequently

$$\mathbb E_j l_r(L_j)\le m+9^p a.$$

If $a/m$ is below a small constant depending only on $p$, at least half the blocks have $L_j(0)\ne0$. Section 1 with $n=\lfloor r/3\rfloor$ forces $R\le C_d m^{1/d}$, enlarging constants for small $R$. This proves the threshold assertion.

To get the quadratic bound, extend to $Q_{kR}$ by writing each coordinate as at most $k$ signed chunks of size at most $R$, all full except possibly one. Define the extended matrix by the ordered product of their $T$ matrices, times the scalar converting the corresponding word of $e$ elements back to $e_g$ (empty word identity). In a product, sorting chunks from different coordinates costs $O_d(k^2)$ swaps, each costing $2a$ since the two terms and their sum lie in $Q_R$. To combine the two runs on one axis one may commute same-sign unequal chunks even when their sum exceeds $R$: for $0<v<u\le R$, factor $T_u$ via $T_v,T_{u-v}$ in either order at cost $2a$ in total, which proves the swap bound by multiplying by $T_v$ on the appropriate sides, with the prescribed scalars. This works for both negative chunks too. Opposite signs combine directly, dropping a zero at extra cost $a$. Thus cancel opposite full chunks first, then residual opposite signs, then group full chunks first and merge the at most two partial chunks, splitting the latter into a full and a remainder if needed by first splitting one input at $R$ minus the other size. At most $O(k^2)$ tests suffice and all scalar identities hold in the twisted algebra. Hence the new defect is $O_d(k^2 a)$. Apply the threshold at $k=\lfloor C_d m^{1/d}/R\rfloor+1$.

## 3. Exact permutation skeleton: a coarse curvature proof of the sharp law

Suppose all $T_g$ are monomial in the same basis and their permutation parts already satisfy the untwisted product tests exactly. The permutation parts arise from an action of $\mathbb Z^p$: the generators commute, the negative ones are inverses, and products along coordinate paths in the patch determine the rest. Work on a transitive orbit $X=\mathbb Z^p/\Lambda$ of size $M$. Write $\epsilon_X$ for the relative commutation defect on this orbit averaged over independent $g,h\in Q_{\lfloor R/2\rfloor}$:

$$\mathbb E_{g,h}\operatorname{rank}(T_g T_h-q^{\omega(g,h)}T_h T_g)|_X/M.$$

For $R=1$ use instead the maximum over distinct positive coordinate generators. In both cases $\sum_X M\epsilon_X\le C_p a$, since the two product tests imply a commutation bound $2a$ and there are boundedly many generator pairs. Rank on an orbit counts the number of source points at which the two weights differ, since the output permutation is the same.

For $R\ge2$ set $D=\lfloor R/2\rfloor$, $s=\max(1,\lfloor D/2\rfloor)$. Any prescribed step $u\in Q_s$ can be implemented by the random monomial operator

$$S_u=T_{u+x}T_x^{-1},\qquad x\text{ uniform on }Q_D\cap(Q_D-u).$$

Both labels have densities at most $2^p$ times uniform. Thus for two independently implemented steps $u,v$ the expected relative rank of their commutation error with scalar $q^{\omega(u,v)}$ is $\le 4\cdot 2^{2p}\epsilon_X$: move each factor past the two opposite factors, using that inverting one operator in a commutation test inverts the scalar without changing the rank. For $R=1$ use the original positive generators as steps, without randomization.

### The grid

First take $R\ge2$. Choose successively shortest Euclidean lattice vectors $v_i\in\Lambda$ outside the span of those already chosen, with $L_i=|v_i|$. Then $\prod_i L_i\le C_p M$. Indeed in an orthonormal frame adapted to the successive spans, rescale coordinate $i$ by $1/L_i$. Every nonzero lattice vector whose last nonzero coordinate is $i$ has length at least $L_i$ before rescaling, hence at least one afterwards. Balls of radius $1/2$ pack, so the new covolume $M/\prod_i L_i$ is at least the volume of such a ball (integrate their indicators over a fundamental domain). No reduced basis theorem is needed.

If more than $d$ vectors have $L_i\le s$, two of these have nonzero pairing: an isotropic space has dimension at most $d$ by nondegeneracy. Their implementations are diagonal on $X$ and commute exactly, whereas the required scalar is not one. Hence $\epsilon_X\gtrsim_p 1$. Otherwise at least $d$ lengths exceed $s$, and the grid

$$G=\prod_i\mathbb Z/n_i,\qquad n_i=\lceil L_i/s\rceil,\qquad N=|G|\le C_p M/s^d$$

has the desired small volume (use $L_i\ge1$ on the short directions). For integer $t$, let $b_i(t)=\lfloor t v_i/n_i\rfloor$ coordinatewise. Then $u_i(t)=b_i(t+1)-b_i(t)\in Q_s$ is periodic of period $n_i$ and sums over its period to $v_i$. Choose independently an implementation $S_i(t)$ per direction and residue. Map the grid to $X$ by $z\mapsto y+\sum_i b_i(z_i)$ with $y$ uniform in $X$. A directed edge in direction $i$ is weighted by the scalar of $S_i(z_i)$ on its source point. Crucially, parallel opposite edges of an elementary $ij$-square use the same operator.

For $R=1$ instead take $G=X$ itself with steps the positive generators $f_i$ and use $z\mapsto y+z$. In both cases denote the grid translations by $\tau_i$ (on functions, forward shift) and the steps by $u_i$; for $R=1$ put $u_i=f_i$, $N=M$. Always $\tau_j u_i=u_i$ for $j\ne i$.

### Sparse curvature

Use an additive logarithm $\lambda:\mathbb C^*\to\mathbb Q$ with $\lambda(q)=1$: map to $\mathbb C^*\otimes_\mathbb Z\mathbb Q$, where the image of $q$ is nonzero because the kernel is torsion, and take a rational linear functional. Equivalently one only needs the finitely generated subgroup of scalars in the experiment. Let $A_i(z)$ be $\lambda$ of the edge weight. Put $\Delta_i=\tau_i-1$. On faces $i<j$ set

$$F_{ij}=\Delta_i A_j-\Delta_j A_i+\omega(u_i,u_j).$$

The first two terms are the log of path $i$ then $j$ divided by path $j$ then $i$, so $F_{ij}=0$ wherever the commutation test succeeds. With $S$ the number of vertices with at least one nonzero $F_{ij}$, uniform $y$ and the implementation bound give $\mathbb E S\le C_p N\epsilon_X$.

For completeness the cup calculation is elementary. Use forms $f\,dx_I$ on the abstract $p$ directions with ordinary exterior signs and with $dx_i f=(\tau_i f)dx_i$ in multiplication. The differential $df=\sum_i(\Delta_i f)dx_i$, $d(dx_i)=0$ squares to zero and obeys the graded product rule by $\Delta_i(fg)=(\Delta_i f)(\tau_i g)+f\Delta_i g$ and commutation of shifts. The sum of coefficients of an exact top form is zero by telescoping. The vector-valued one-form $U=\sum_i u_i dx_i$ differs from its constant mean $\bar U$ by an exact form: take the periodic potential $\sum_i(b_i(z_i)-z_i v_i/n_i)$ on the product grid; on $X$ the form is constant. Therefore $F=dA+\tfrac12\omega(U,U)$ is closed and differs by an exact form from the constant form $\Omega=\tfrac12\omega(\bar U,\bar U)$. Here the factor $1/2$ works because cross shifts fix $u_j$; the notation contracts coordinate components of the two forms against the skew matrix. The columns of $\bar U$ are the independent vectors $v_i/n_i$, or the standard basis. Hence $\Omega^d\ne0$.

For any $d$ translates of $F$ by grid elements, their ordered product has the same top sum as $\Omega^d$, by telescoping replacements and the graded product rule. Thus its support is nonempty. For independent uniform translates, each possible term at a given vertex uses $d$ independently translated curvature values at predetermined offsets (the offsets account for the shifted multiplication). Its probability of being nonzero is at most $(S/N)^d$. A union bound gives

$$1\le p! N(S/N)^d,\qquad \epsilon_X\gtrsim_p N^{-1/d}.$$

This also covers one-cell directions and non-rectangular $X$ without any assumption on the simplicity of the cell decomposition. For $d=2$, this says two sparse curvature supports cannot be translated apart, up to bounded offsets. Combining with the grid size and the short-vector case gives $\epsilon_X\gtrsim_d\min(1,R/M^{1/d})$. Sum over orbits and use $M\le m$. More precisely, when *all* successive lengths exceed $s$ the grid bound improves to $N\lesssim_p M/s^{2d}$, giving $\epsilon_X\gtrsim_d R^2/M^{1/d}$.

The proof extends to an exact permutation action on blocks of a fixed dimension $h$ using determinants of the edge maps and dividing the logarithm by $h$. Indeed the block determinants give a monomial patch with commutation scalar $q^{h\omega(u,v)}$; the short-vector argument applies to these scalar determinants, not to the possibly noncommuting block matrices. Count each bad block as at most one unit of rank charged to the actual error (a nonzero block costs at least one). Thus one obtains the same lower bound for absolute rank in terms of the **number of blocks**, sufficient for bounded $h$ but not uniform as $h\to\infty$.

## 4. Genuine modules: sharp isoperimetry

Let $V$ be a nonzero finite-dimensional subspace of any unital module for the full twisted algebra. Put $A_s V=\sum_{g\in Q_s}e_g V$. Then

$$\dim A_s V-\dim V\gtrsim_d s(\dim V)^{1-1/d}\qquad(s\ge1).$$

Indeed choose $0\ne U\subseteq V$ minimizing $K=\dim A_s U/\dim U$. For any finite collection of translates $e_t U$, let $W$ denote their sum. Then $\dim A_s W\le K\dim W$. To check this, add one translate at a time; if the intersection with the preceding sum is $e_t U_0$, the extra image dimension is at most $\dim A_s U-\dim A_s U_0\le K(\dim U-\dim U_0)$ by scalar commutation. Thus $\dim A_{ks}U\le K^k\dim U$. On the other hand for any nonzero $w\in U$, the monomials in $Q_n$ are independent as maps from $A_{2n}\langle w\rangle$ into $A_{3n}\langle w\rangle$: conjugate any relation using the test vectors $e_u^{-1}e_{-g_0}w$ exactly as in §1. Thus $\dim A_{3n} U\ge(2n+1)^d$. Writing $M=\dim V$, for $s\le 6M^{1/d}$ choose $k=\lceil 6 M^{1/d}/s\rceil$, so $K^k\ge2$ and $K-1\gtrsim_d s/M^{1/d}$. For larger $s$ use $n=\lfloor s/3\rfloor$ directly.

For a two-sided infinite matrix function, this bounds the growth of **full** column-span ranks under enlarging a finite column box, since the columns are genuine translates on all rows. It does not bound the growth of a square truncated Hankel block by this argument. The Plünnecke step translates the minimizing space repeatedly for a total radius of order $M^{1/d}$; local columns can lose relations at the unobserved rows. No extension theorem preserving these relations was established.

## 5. Examples and limits of the methods

**Optimal monomial model.** Let $n=\lfloor m^{1/d}\rfloor$. In dimension $n^d$ use $d$ tensor factors of dimension $n$. For pair $i$ take $X_i=\operatorname{diag}(1,q,\ldots,q^{n-1})$ and $Y_i$ the cyclic forward shift in that factor. Use the ordered words $\prod_i X_i^{g_{2i-1}}Y_i^{g_{2i}}$ with exactly the scalar converting the corresponding algebra word to $e_g$. In the product test only columns where an intervening cyclic shift wraps can be wrong; the union has relative size $\le dR/n$. On the remaining $m-n^d\le C_d n^{d-1}$ dimensions use identities. This proves the claimed upper bound, and the permutation parts form a genuine action.

**Quadratic accumulation is real.** On $\mathbb Z_n^2$, let $X(i,j)$ shift $i$ forward with weight $q^{nj}$ when $i=n-1$, weight 1 otherwise; let $Y$ shift $j$ forward with weight $q^{-i}$. Then $XY=qYX$ except at the corner $(n-1,n-1)$ where the additional ratio is $q^{-n^2}$, using representatives $0,\ldots,n-1$. Indeed the ratio $XY/YX$ equals $q^{[i+1]-i}$ times $q^{n([j+1]-j)}$ on the wrap in $i$, with brackets denoting reduction mod $n$. The large rectangle $X^kY^k$ versus $q^{k^2}Y^kX^k$ has rank defect exactly $k^2$ for $1\le k\le n$: the $k\times k$ plaquettes encounter the bad corner on precisely that many source points, at most once per point. Taking $d$ tensor factors gives dimension $n^{2d}$ with unit-box defect at most $dn^{2d-2}$, but for the canonical extension to $Q_R$, $1\le R\le n$, defect between $R^2 n^{2d-2}$ and $dR^2 n^{2d-2}$ (signed rectangles obey the same count). This realizes the strengthened grid bound in §3 and rules out a universal **linear cost for this word extension**. It does not rule out selecting a different large-patch approximation.

**Remaining gap.** In $d=2$ the general conclusion is $a\gtrsim\min(m,R^2)$, against $a\lesssim\min(m,R\sqrt m)$. Neither the local Bernstein inequality alone nor the no-plateau property gives the missing additive growth at small $R$. The cup proof uses counting on an actual finite orbit, with shifted scalar weights on each edge. Low matrix rank alone does not provide this: even rank-one matrices can have all entries nonzero, and replacing each error by its image subspace does not make products vanish when these subspaces have trivial intersection. No reduction of general matrices to the permutation skeleton, or even of almost commuting permutations to an exact skeleton at linear cost, is used or proved here.

## 6. Another exact-structure case: commuting pair algebras

The sharp law also holds for general matrices (not necessarily monomial) if the restrictions to distinct coordinate symplectic planes commute exactly with one another. This assumption does not impose any relation between the full patch matrices and products of the restrictions beyond the original tests. Let $A_i$ be the unital complex algebra generated by the plane-$i$ matrices. Pass to a composition series for their joint algebra. The inverses belong to the algebras by Cayley–Hamilton. Each simple factor is a tensor product of simple modules of the individual algebras: choose a simple $A_1$-submodule $U$, whose translates by the other algebras span the whole factor by simplicity. Each nonzero translate is isomorphic to $U$, so a direct sum of copies exhausts the factor (successively add copies not already contained). In this decomposition the other algebras act just on multiplicities, since endomorphisms commuting with a simple complex finite-dimensional action are scalar by taking an eigenspace. The multiplicity action is simple, and induction finishes.

One needs an **average**, not a worst-test, obstruction in each simple factor. Here are details avoiding a loss in $R$. For a single plane patch $T$ of dimension $h$, write $D(g,h_1)$ for the absolute product defect, and $b$ for the sum of $D$ over all valid triples divided by $|Q_R|^2$ (two-dimensional boxes here). For $R\ge16$ put $r=\lfloor R/8\rfloor$. For $x\in Q_{2r}$ and $s\in Q_r$ set

$$F_s(x)=c(s,x)T_{s+x}T_x^{-1}.$$

For independent $x,y$ uniform on $Q_{2r}$ the expected rank distance between $F_s(x)$ and $F_s(y)$ is $O(b)$ uniformly in $s$: use the two products at $(s+x,y-x)$ and $(x,y-x)$ and associativity. Their distribution has bounded density relative to uniform on pairs of box points by injectivity and the constant size ratio, and all tests lie in the patch. In detail, compare $F_s(x) T_x T_{y-x}$ with $c(x,y-x)F_s(y)T_y$. Thus choose an invertible sample $S_s$ with expected distance $O(b)$ to $F_s(x)$. For $s,t,s+t\in Q_r$, choose $x$ uniform in $Q_r$ and use

$$F_s(t+x) F_t(x)=c(s,t)F_{s+t}(x).$$

Both $x$ and $t+x$ have bounded density relative to uniform in $Q_{2r}$, giving uniform defect $O(b)$ for $S$. The two-dimensional no-plateau bound yields $b\gtrsim\min(R,h)$. To see that bound directly, in §2 use $p=2$ and note that if $l_0>0$ then $l_i$ strictly increases at every step. Indeed equality $l_i=l_{i+1}$ gives a factorization $Y_u X_v=c(u,v)L(u+v)$ through the common rank, with inner columns spanning and inner rows separating. For signed generators $g$, define $H_g X_v=c(g,v)X_{g+v}$ on inner columns. Pairing against inner rows gives $Y_u H_g=c(u,g)Y_{u+g}$, proving consistency. Now $Y_u H_g H_h X_v$ evaluates $e_u e_g e_h e_v$ by associativity, so the two positive generators are invertible (pair against negatives) and $q$-commute, impossible by determinants. Hence the mean bounds of §2 give $m+O(a)\ge m-O(a)+r(1-O(a/m))$ in its notation. For bounded radii the original determinant obstruction gives the asserted mean bound with an absolute constant, because there are boundedly many tests and at least one fails.

On a joint factor of dimension $M=\prod_i h_i$ the sum of mean defects of its plane restrictions is therefore at least

$$c M \sum_i\min(1,R/h_i)\ge c M\min(1,R/M^{1/d})$$

by picking a smallest $h_i$. Defect ranks dominate sums on the factors by the composition filtration. Summing gives $d a\gtrsim m\min(1,R/m^{1/d})$. For $d=2$ this case needs only that every patch operator on the first plane commute with every one on the second plane; neither plane algebra is assumed semisimple.

## 7. Unsuccessful routes and cautions

* Intersecting all source kernels of local commutation defects does give a large one-step domain. The next step must also require that its translates are in the domain. A naive codimension estimate for radius $k$ loses the number of sites times the original codimension, not the linear $k$ needed here. Similarly, the defect images of generators form a small space $E$, but composites land in **translates** of $E$, not $E$ itself. In a formal Bianchi identity for three operators, the derivative of one defect is a sum of derivatives of the other defects, not evidence that $E$ is invariant. The corner example explicitly has a one-dimensional plaquette error in each two-dimensional factor whose translates span the whole factor.
* The trace of a product of two errors need not be small even when both ranks are one. This blocks a direct replacement of support intersection in §3 by a trace pair: rank-one idempotents can have disjoint images but nonzero product trace (take projections onto the two coordinate lines along the same transverse line). No positivity, bounded operator norm, or bounded logarithm of the multiplier errors is assumed.
* Diagonalizing one generator is not a free passage to a sparse transport model. With $A=\operatorname{diag}(x_i)$ and $B_{ij}=1/(x_i-q x_j)$ for nonzero distinct $x_i$ avoiding all collisions, $AB-qBA$ has rank one while $B$ is dense and invertible. For invertibility a vanishing linear combination of columns would be a rational function with poles among the $q x_j$ and numerator degree below $m$ vanishing at all $m$ values $x_i$; residues then all vanish. This is an illustration of the obstacle, not a four-generator counterexample.
* For commuting diagonal position operators in $d=2$, a polynomial of degree $O(\sqrt m)$ can vanish on all joint eigenvalues by dimension count. Commuting this polynomial past an approximate translation term by term is too costly, and even a low-cost polynomial test on one translate may witness only boundary points if the spectrum already forms a grid. The interpolation idea here gave no general estimate. Likewise §6 does not justify correcting cross-commutation at linear cost: that would be an additional stability statement, not a consequence of the composition series.

## 8. Exact reduction of the remaining gap to a square-rank increment

For fixed $d$, the sharp patch inequality is equivalent up to constants to the following local statement for **all** finite matrix functions (no invertibility or positivity):

$$l_r-l_0\gtrsim_d \min(l_0,r\,l_0^{1-1/d}),\qquad l_0>0,\quad r\ge1.$$

Indeed, write $h=l_0$ and take fixed row and column operations selecting an invertible $h$-minor at zero and normalizing it to $I_h$; apply those operations to every coefficient to obtain $B$. Its Hankel rank is at most $l_r$. Taking the Schur complement at $(0,0)$, the **entire** error array $[c(u,v)B(u+v)-B(u)B(v)]$ on $Q_r$ has rank at most $b=l_r-h$. In particular each $B(u)$ there has nullity at most $b$ by the opposite pair. Add rank at most $b$ separately to each $B(u)$ to make it invertible. Every patch product defect is now at most $4b$ by telescoping. The sharp patch bound would give the displayed inequality.

Conversely use §2. If $a/m$ is small enough a positive fraction of the blocks have $l_0\ge m/2$ while $\mathbb E(l_r-l_0)\lesssim_d a$. Thus the displayed increment suffices at $R\ge4$. At $R<4$ the bounded-cost word construction of §2 expands to radius at least four. This identifies exactly what is missing: §1 proves the increment when $r\gg_d l_0^{1/d}$, §4 proves its untruncated analogue, but neither proves it for small square boxes. Normalizing the central coefficient does not by itself close the gap.
