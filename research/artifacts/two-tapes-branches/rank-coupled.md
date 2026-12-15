# Flag packing under arbitrary chart changes

**Partial.** I can drop all shared decomposition, homogeneous density and chart restrictions in `intrinsic-rank-audit.md`, using the stronger reader supply from 2V. The packing lemma has no algebra hypothesis. I lack the required weighted rank estimates for unrestricted good relations. The theorem applies if the graph-like parts of the two good families admit vanishing-error approximations by graphs of unital complex semisimple algebras, with no compatibility between these algebras. Precisely, require that each algebra graph be within $o(1)$ of some good relation and that every good relation at distance $o(1)$ from a graph be within $o(1)$ of an algebra graph (sequentially). Arbitrary good relations, e.g. the zero subspace, need not be graph-like.

## Simultaneous flag lemma

Write $A(t)$ for weights $\le t$ of a flag, $A(<t)$ for strict thresholds. Let $b(A,B)$ be the fraction of a common adapted basis with $a\ge b$, including ties, well-defined by intersection dimensions. This is the least codimension fraction of $U$ with
$$U\cap B(t)\subset A(<t)\quad\text{for every }t.$$
Indeed the strictly good span works. Any nonzero combination of bad vectors violates the condition at the largest $B$ weight present: some term there survives modulo $A(<t)$ by common adaptation. Thus $U$ must avoid their span.

For simultaneous transports $(A_i,B_i)=p_i(A,B)$,
$$ n b(A,B)\le 1+\sum_{i\ne j} b(A_j,B_i). \tag{1}$$
For each $i$ intersect the good subspaces for $j\ne i$ with the bad span on diagonal pair $i$. The resulting spaces have direct sum: in a dependence choose the largest $B_i$ weight occurring among nonzero summands, attained at $i$. Modulo $A_i(<t)$ only this summand survives. This proves (1). In reverse the left side becomes $n b(B,A)$ and $b(A,B)+b(B,A)\ge1$. For three charts one cannot have all cross bad fractions below $1/12$ in both orientations. No simultaneous apartment for six flags is used.

## Weighted rank estimate

For $A=\bigoplus_i M_{n_i}\otimes I_{m_i}$ in arbitrary coordinates, give summand $i$ weight $\alpha_i=n_i/m_i$, forming the density flag also called $A$. Do likewise for $B$ in its own coordinates with weights $\beta$. Suppose $W\subset V,C\subset V^*$ have codimensions $k,l$ and
$$A|_{W\times C}\subset B|_{W\times C}$$
for bilinear evaluation $c(Xw)$. Then for any $R>0$ the common adapted fraction with $\alpha\ge R\beta$ is at most
$$ (k+2l)/d+2/R.\tag{2}$$

Order simple summands by increasing $\alpha$ and within each list the $m_i$ separate copies. For $T\subset W$ let $x_{ir}(T)$ be the dimension of projection in copy $r$ of the intersection of $T$ with the prefix ending there (last nonzero coordinate). Let $y_{ir}$ be corresponding dimensions for $C$ in **reverse** order. Then $\sum(n_i-y_{ir})=l$ and
$$\dim A|_{T\times C}\ge\sum_i\max_r x_{ir}(T)y_{ir}\ge\sum_{ir} x_{ir}(T)y_{ir}/m_i.$$
Indeed prefix and suffix vectors meeting in just one copy evaluate on that matrix variable alone, giving that many independent functionals, and distinct simple summands have independent variables. For $T=W\cap B(t)$ the upper bound is $\dim B|_{B(t)\times V^*}=\sum_{\beta\le t}\beta$ counting vector-space multiplicities.

The increments of $x_{ir}$ with $t$ are nonnegative, the joint multiplicities on $W$ of the refined prefix flag and induced $B$ flag. Multiply each cumulative inequality by the drop to the next reciprocal $B$ price (end with zero after the last reciprocal) and sum to get
$$\sum_{ir,\beta}\Delta_\beta x_{ir}\frac{y_{ir}}{m_i\beta}\le d.$$
Copies with $y_{ir}<n_i/2$ have total dimension at most $2l$. Else each bad coordinate contributes at least $R/2$. The remaining good coordinates on $W$ give a subspace of dimension at least $d-k-2l-2d/R$ witnessing strict inequality for $(A,RB)$ in the first lemma. It works upstairs too. This proves (2).

If every element of $A$ is within normalized rank $u$ of some element of $B$, take $k,l\le ud$. Differentiate on a dominating component of the incidence variety at a smooth point where projection onto $A$ is submersive and the difference has maximal rank (`intrinsic-rank-audit.md`). Take the kernel of this difference and the annihilator of its image; differentiated differences vanish on this entire corner. This works for arbitrary linear spaces in characteristic zero.

## Reader amplification

Assume three ordinary charts plus an omitted reader chart as in `relation-game.md`, in each orientation. For all fixed $m$ take $H=S_3^m$ in the omitted chart, asymptotically regular on the active space, repaired to an exact action. Write $A_j,B_i$ for the transported semisimple algebras. For $i\ne j$ require:

* $A_j$ lies within directed rank $o(1)$ of $B_i$;
* every reader element lies within rank $o(1)$ of $B_i$;
* every reader element commutes up to $o(1)$ rank with every element of $A_j$, uniformly.

These pass from the good-relation diagram under the stated Hausdorff assumption by triangle inequalities on graphs and relations. No growth control in $m$ is required.

For each $j$ replace the reader by an exact representation in $A_j'$ at rank cost $o(1)$. For each reader matrix take its graph orbit under a finite group of units spanning $A_j$ (independent signed permutations in each simple summand suffice). A largest minimizer of mean subspace distance to the orbit exists by submodularity and discreteness, is invariant, and is within twice maximal displacement of the original graph by the triangle inequality. An invariant relation has invariant domain and vertical kernel; choose equivariant sections and complements by semisimplicity to get an equivariant graph at distance the domain deficiency plus vertical dimension, at most the distance to the original graph. The resulting matrices in $A_j'$ have multiplication defects $o(1)$. Intersect the kernels of all defects including the identity requirement. This is an $A_j$-invariant subspace of codimension $o(d)$ preserved by the matrices by associativity; extend the action trivially on an $A_j$-invariant complement. The repaired representation retains its limiting simple proportions by the fixed central idempotent formulas.

Let $D$ be the span of products of this repaired reader with $A_j$. It has directed rank distance $o(1)$ to $B_i$ since only $|H|$ terms are needed and $B_i$ is an algebra. Decompose each multiplicity space as $\bigoplus_\pi \pi\otimes\mathbb C^{m_{h\pi}}$ under the reader ($h$ denotes a simple block). Then $D$ is semisimple with weights $n_h\dim\pi/m_{h\pi}\ge\alpha_h\dim\pi$ on occupied blocks. For fixed large $R$, mass of $\dim\pi<R$ tends to zero as $m\to\infty$ after the model limit: under the regular law $\dim\pi=2^{\mathrm{Bin}(m,2/3)}$.

Apply (2) to $D,B_i$. On a subspace of codimension fraction at most $2/R+o(1)$ the $B_i(t)$ thresholds land in $D(<Rt)$. Intersect with the sum of reader types of dimension at least $R$; there $D(<Rt)$ lies in $A_j(<t)$ by the simultaneous block decomposition. Thus $b(A_j,B_i)\le2/R+\Pr[\dim\pi<R]+o(1)$. Choose $R$ then $m$ sufficiently large. This contradicts (1) and its reverse.

## Missing step

The one-sided polymatroid $T\mapsto\dim L|_{T\times V^*}$ for arbitrary pencils is submodular and gives canonical principal slopes, but these need not survive a small output cut. Even the unital algebra $L=\mathbb C I+e_1 V^*$ has full restriction dimension at least $\dim T$ on every input and becomes a scalar pencil after deleting one output row. It is uniformly rank-close to scalars. Thus using untrimmed principal slopes for good pencils could report an arbitrarily wrong price everywhere. A robust replacement needs lower bounds like (2) after adversarial small output deletion, and upper bounds for the opposite tests in the same gauge. The packing lemma needs only these bounds, not the algebra structure itself.
