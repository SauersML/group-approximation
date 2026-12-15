# Twin prices from a tensor matroid

**Partial.** For arbitrary linear pencils with (3) of `packing-audit.md` in both orientations I get canonical two-sided scaling and a rate-free obstruction if the scaled output loads are uniformly integrable. In fact the only term needed besides reader size and vanishing input losses is the scaled source load lost on the actual fixed agreement/inclusion output corner. Neither transport of an adversarial target flag nor collapse under further output trims costs anything extra. I do not know how to bound this term unconditionally, or transfer to unrestricted good relations.

## Balancing

Let $L$ be a complex pencil on $V$, $\dim V=d$, with no common input kernel. Write $A,C$ for ascending positive price flags on $V,V^*$ with prices $a_i,c_j$ in adapted bases $v_i,w_j$. Define
$$J_L(A,C)=\max_I\sum_{ij\in I}(a_i c_j)^{-1},$$
where $I$ runs through independent sets of evaluation functionals $X\mapsto w_j(Xv_i)$ on $L$. This is intrinsic: by greedy matroid optimization it is the integral in $u>0$ of the rank of evaluations on
$$\sum_{ts\le1/u} A(t)\otimes C(s).$$
We allow prices $+\infty$ on missing dimensions when testing restrictions.

For fixed $\sigma>0$ minimize
$$ J_L(A,C)+\sum_i\log a_i+\sigma^{-1}\sum_j c_j^\sigma,\qquad c_j\ge1.$$
There is a unique minimizing pair. In any fixed product of apartments this is convex in log prices, as a maximum of convex functions plus convex terms. There are only finitely many realizable labeled matroids in fixed dimension; minimize on one representative apartment for each. Sublevels are compact in each: $J\ge1/(a_{\min}c_{\max})$ by no common kernel, so substituting $z=\log(a_{\min}c_{\max})$ gives a lower bound $e^{-z}+dz-d\log c_{\max}+c_{\max}^\sigma/\sigma$ which bounds $z,c_{\max}$ and then the remaining logs. Any two optima admit common adapted bases on each factor. In **any** adapted bases the convex first-order condition gives a convex combination of maximizing sets with weights
$$m_{ij}=\Pr(ij\in I)/(a_i c_j),\qquad \sum_j m_{ij}=1,\qquad \sum_i m_{ij}\le c_j^\sigma,$$
with equality in the last condition if $c_j>1$. Indeed these are the negative log-coordinate derivatives of the active terms, with a one-sided condition at the floor. Thus $J=d$ and $\sum c_j^\sigma\le 2d$. Strict convexity of the output penalty identifies $C$ at two optima; a convex combination of active terms at their midpoint is strictly convex in every input log by its positive row sums, identifying $A$ too. The construction is equivariant under independent input and output coordinate changes. If $C$ is prescribed and fixed, with possible infinite terminal price, the same argument gives the unique minimizing $A$ and the row sums provided there is no common kernel on the tested corner; use the largest **finite** price in the compactness bound.

For a near-invertible pencil one may first adjoin the span of a single matrix of rank $o(d)$ completing some element to an invertible one. This costs $o(1)$ in directed normalized rank, uniformly on its scalar multiples, and preserves (3) for fixed readers.

## Corner comparison

Let $A,C$ be the optimizer, $G,D$ arbitrary test flags finite on $W\le V$, $C_0\le V^*$ respectively and infinite elsewhere. Assume
$$J_L(G,D)\le d/R,\qquad \sum_{j:D_j<\infty} D_j^\sigma\le 2d.$$
Take common adapted bases separately for the two pairs and use the maximizing mixture above. Put
$$\ell_C(C_0)=d^{-1}\sum_{j:w_j\notin C_0}c_j^\sigma;$$
this depends only on the induced filtration and is at most the normalized sum of the largest $\operatorname{codim} C_0$ loads. Testing the same independent sets gives
$$\sum_{ij}m_{ij}\frac{a_i}{g_i}\frac{c_j}{D_j}\le d/R.$$
The mass at finite outputs with $D_j>Kc_j$ is at most $2d/K^\sigma$ by the column bound. Consequently for $z,K>0$
$$d^{-1}\#\{i:v_i\in W,\ a_i\ge z g_i\}\le \ell_C(C_0)+2/K^\sigma+K/(zR).\tag{1}$$
As in `rank-coupled.md`, discarding these coordinates inside $W$ gives a strict threshold witness. The finite test output can have arbitrarily different weights and subspaces, provided its total penalty is bounded.

## Reader comparison on tensor thresholds

In one transported cross edge take $L,M,H,P,D_0=\mathbb C[H]P(L),W,C_0$ as in `packing-audit.md`: $W,C_0$ are invariant, $L=P(L)$ pointwise on the corner, $D_0$ restricts into $M$ there, and $W$ only uses types of degree $\ge R$. Write $A,C$ and $B,F$ for the optimizers on $L,M$. Remove from $W$ the common kernel of $D_0$ tested against $C_0$ by taking an invariant complement (right stability). This loses at most $\operatorname{codim} C_0$ additional dimensions by agreement and invertibility of some element in $L$. Thus $\operatorname{codim}W/d\le p+o(1)$ with $p$ the small-type fraction and $\operatorname{codim} C_0=o(d)$ for fixed reader.

Restrict $F$ to $C_0$ (infinite outside), calling this $F_0$. On $W$ optimize the input flag $G$ for $D_0$ against fixed $F_0$. Its thresholds are invariant by uniqueness and right stability. Extend $G$ by infinity off $W$. We have $J_{D_0}(G,F_0)=\dim W$. Testing the corresponding row-balanced mixture against $B|_W$ gives
$$\sum_{i\in W}g_i/b_i\le J_{D_0}(B|_W,F_0)\le J_M(B,F)=d,$$
using common bases on $W$, corner inclusion and monotonicity on tensor thresholds. The number of $g_i\ge h b_i$ is at most $d/h$ there.

For the other direction take $D$ to be the output flag obtained by row degeneration of $F_0$ as in `robust-trim.md`: in $\bigoplus_\pi E_\pi^*\otimes U_\pi^*$ order all reader rows $(\pi,r)$, taking in each row the last-pivot subspaces of each threshold. This preserves all finite multiplicities, inclusion and terminal $C_0$ by invariance of the latter. Then
$$J_L(G,D)\le R^{-1}J_{D_0}(G,F_0).\tag{2}$$
Here are details since the tensor threshold need not be one rectangle. Write $G(t)=\bigoplus E_\pi\otimes T_\pi(t)$, and $D_{\pi r}(s)$ for the pivot spaces. For each $u>0$ and row $(\pi,r)$ let $q_{\pi r}$ be the dimension of the evaluation span on the projected multiplicity pencil $P(L)_\pi$ of
$$\sum_{ts\le 1/u}T_\pi(t)\otimes D_{\pi r}(s).$$
On $L$ the integrand is at most $\sum q_{\pi r}$ by agreement, since matched copies evaluate the same multiplicity variables and unmatched copies vanish. On $D_0$ against $F_0$ it is at least $\sum (\dim E_\pi) q_{\pi r}$. Indeed for each output row lift each pivot vector at its own threshold and evaluate against each individual input copy of that type. The resulting functionals are supported in that and earlier output rows; in the last row their projections span exactly the desired space for each input copy, independently since $D_0$ has independent variables in every matrix position. Summing rank increments by row proves the claim, and integration gives (2).

Apply (1) with $z=1/h$ and compose the strict witnesses to obtain
$$b(A,B)\le p+o(1)+\ell_C(C_0)+1/h+2/K^\sigma+Kh/R.$$
Thus for fixed $\sigma>0$ and arbitrarily strong fixed regular readers the two orientations force some edge to lose normalized load at least $1/12-o(1)$, choosing $h,K$ large then $R$ sufficiently large then reader and models. In particular uniform integrability of the two optimized output-load lists excludes the diagrams. The proof also works with transposed pencils under (3): transposition reverses products but approximate reader commutation allows reordering at vanishing cost, and the contragredient group has the same simple degrees.

## Limitation

Unbounded output load is real even under a strong invertibility hypothesis. Take $L$ spanned by the identity and all matrices supported on the first $k=\lfloor d^\theta\rfloor$ rows, $1/(1+\sigma)<\theta<1$. By uniqueness and invariance under diagonal similarities and permutations within the two index classes, prices split along coordinates and are constant within each class for each factor. In this apartment greedy sets contain every free variable and just one scalar evaluation, so the column load on each index beyond $k$ is at most one by the input row sums. Hence all such output prices equal one (a price above one would have strictly larger load). Write $x$ for the common price of the first $k$ outputs. Averaging the maximizing mixture over the permutations, input prices are $k/x$ on the first $k$ columns and $k/x+1/(d-k)$ on the rest. Thus the free rows take $1-o(1)$ of the mass because $x\le(2d/k)^{1/\sigma}$ and $x/(k(d-k))\to0$. This pencil is uniformly rank-close to scalars. This does not constitute a chart diagram. Deleting those rows first would remove the artifact, but I lack a simultaneous selection preventing the costs from reappearing at preimages of the deletions. Taking $\sigma\to0$ removes the fixed-$K$ gain of (1); a reader growing at an uncontrolled slow speed does not justify this limit. Nor does the argument provide a linear pencil representing the unrestricted good relations.

## Simultaneous concentration in both currencies

Even a single transpose-stable pencil can have the preceding concentrated load for both choices of currency. Take all independent entries with input or output in the first $k$ coordinates, plus scalar identity, with the same $k$ as above. It lies within rank $2k$ of scalars. Diagonal similarities and permutations again force two input classes and two output classes. Write $x,y$ for first and remaining output prices. At each input outside the first $k$ the price is now $k/x+1/((d-k)y)$ by averaging the active mixture over permutations; all the free entries are independent and there is one more scalar evaluation. Since $y\ge1$ and $x\le(2d/k)^{1/\sigma}$, the first $k$ outputs take $1-o(1)$ of the mass, and exactly the same holds after transposition. Taking $k=\lfloor d/\log d\rfloor$ gives one sequence working for every fixed $\sigma>0$. This rules out simply choosing the better of the two loads using only the pencil and an a priori bound on the size of the corners. It does not show the forced corner losses in genuine reader diagrams.
