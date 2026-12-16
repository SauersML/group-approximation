# One finite test for all unitarily invariant norms

**Note, 2026-12-15.** Superseded for finitely generated groups by [finite-collapse.md](finite-collapse.md), which proves the direction left open here. The tensor-power paragraph after (1) is still used by [absorption-audit.md](absorption-audit.md).

**Proposed equivalence, with one stronger direction unresolved.** For every finitely generated group G, (1) and (3) are equivalent. Item (2) implies both; its converse at arbitrarily small scales remains open here:

1. Every homomorphism from G to any normalized Hilbert–Schmidt metric ultraproduct of finite unitary groups is trivial. Equivalently G has no nontrivial hyperlinear quotient.
2. For one (equivalently every) finite generating set S and presentation on it, there are finitely many defining relators F and an integer C such that for every dimension, every tuple U of unitaries and every t ≥ 0,

$$\sum_{s\in S} N_t(U_s)\le C\sum_{r\in F}N_{t/C}(r(U)),\qquad N_t(v)=\#\{i:s_i(v-I)>t\}.$$

3. For **each** choice of dimension-dependent unitarily invariant matrix norms, every sequence of unitary tuples on S with all fixed relator defects tending to zero in those norms tends generatorwise to the identity in those norms.

The implication 1 to 3 below uses no tapes, torsion, simplicity, or quantitative group geometry. It is a statement of *total collapse*, not a claim that nonhyperlinearity alone implies non-MF. It says nothing directly about arbitrary invertibles.

## The short argument

Write A(t) for the sum on the left and B(t) for the relator sum. Use unnormalized squared Hilbert–Schmidt energy H(U) summed over the generators. Assume S nonempty. By tracial collapse there are finite F and K with

$$H(U)\le K\sum_{r\in F}\|r(U)-I\|_{HS}^2.\tag{1}$$

Here are details for completeness. Some finite list and positive normalized HS tolerance force all generator errors below 1 by diagonal compactness (otherwise take an ultraproduct of counterexamples along an exhaustion). For a tuple with maximum generator normalized squared error a>0, replace each letter by the n-fold tensor power of its direct sum with the identity of the same size. The normalized trace of each padded word is z=(1+tr(v))/2 for normalized trace tr. We have |z|² ≤ Re z = 1 − ||v−I||₂²/4. For n=ceil(8/a) a maximizing generator now has trace modulus ≤ exp(−1), so normalized distance >1. Each word's new normalized squared error is 2(1−Re zⁿ) ≤ 2n²(1−Re z) by telescoping; this bound alone would be too weak. Instead first include also the conjugate tuple: take the tensor power of (v ⊕ bar v ⊕ I ⊕ I) on every word. Its base trace is exactly Re z in [0,1]. The same separation holds and now the squared error is ≤ n ||v−I||₂²/2. Since n≤12/a, the contrapositive finite tolerance test implies (1) after summing over S and clearing the dimension. The a=0 case is automatic.

**Only the active directions pay.** At t>0 round each generator eigenvalue at distance ≤t from 1 to 1, keeping other eigenvalues unchanged. Call the tuple V. The span W of the retained eigenspaces has dimension k ≤ A(t) and reduces every V_s because they fix its orthogonal complement. For every r the operator norm change in its evaluation is ≤ |r|t. Thus, except for at most N_t(r(U)) singular values, all deviations of r(V) on W are at most (1+|r|)t. None exceeds 2. Apply (1) on W and note H(V) is precisely the energy above t of U:

$$\sum_s\sum_{s_i(U_s-I)>t}s_i(U_s-I)^2\le K'\big[B(t)+t^2A(t)\big].\tag{2}$$

**A small movement must have a bigger parent.** G is perfect: any nonzero finitely generated abelian quotient provides a nontrivial circle character. Write every generator in the free group as a fixed product of commutators of words and conjugates of defining relators or inverses. Enlarge F by the finitely many used. There is a fixed integer D ≥ 1 such that for u,v>0,

$$ A(Du^2+Dv)\le D[A(u)+B(v)].\tag{3}$$

Indeed in the commutators alone replace letters at distance >u from 1 by 1 spectrally. Each such word changes by rank at most its length times A(u). The remaining commutator of two words p,q is within 2|p||q|u² of I in operator norm by expanding pq−qp. In the relator factors independently truncate each evaluated relator at v, leaving conjugators alone. Sum rank losses by telescoping and operator errors by unitarity, then sum over generators. This proves (3), including arbitrary overlapping exceptional spaces.

**Fixed-scale absorption and a failed shortcut.** Set u=√(t/(2D)), v=t/(2D). For 0<t<1/(2D) we have u>t. Equation (2) yields

$$ A(u)\le (2DK'/t) B(t)+2DK't A(t). $$

For any fixed sufficiently small $a>0$, use this at $t=a$ with $2D^2 K'a\le 1/2$. Combining with (3) and absorbing gives
$$ A(a)\le C_a B(a/(2D)),\qquad C_a=2D+4D^2K'/a.\tag{4}$$
For variable t the $1/t$ cost cannot be ignored. Iterating (3) loses a factor D each step; it does **not** give (2) of the opening list at threshold zero.

## Uniform norm transfer

Fix any unitarily invariant norm $n$ in the current dimension. Put $P=\sum_s n(U_s-I)$ and $Q=\sum_{r\in F}n(r(U)-I)$. Use the same perfect decompositions as in (3). Round large generator deviations above a to zero (replace their eigenvalues by 1); denote the resulting tuple by Z. In each commutator, replacing U by Z costs rank at most its word length times A(a), and the operator norm of this difference is at most two. Thus the total replacement cost in n is bounded by $2D\,n(P_{\min(d,A(a))})$, enlarging D for the number of occurrences and using $P_j$ for any rank-j orthogonal projection. By (4) this is at most $2D\lceil C_a\rceil(2D/a)Q$: cover the projection by at most that many copies of the spectral supports above $a/(2D)$ of the rules, truncating the final support if needed. Each support norm is at most $2D/a$ times its rule norm by singular-value monotonicity. If $B=0$ the replacement cost vanishes.

For the remaining commutators use $n([p,q]-I)=n(pq-qp)\le 2\|p-I\|_{op} n(q-I)$ on the rounded tuple. Here $\|p-I\|_{op}\le |p|a$ and $n(q-I)\le |q|P$ by telescoping and spectral monotonicity. Together their cost is at most $DaP$ for a sufficiently large fixed D. The conjugated relators cost at most DQ. Choose D first to cover all word constants, then a so (4) applies and $Da\le1/2$. Absorb. This proves
$$\sum_s n(U_s-I)\le C\sum_{r\in F} n(r(U)-I)$$
with C independent of both dimension and norm. This implies (3) of the opening list. The converse follows by taking normalized HS and diagonal selection; alternatively apply the sequence statement to a diagonal subsequence of tuples from any nontrivial ultraproduct image. The stronger count certificate implies (1) by integrating against $2t\,dt$. The HS collapse condition says exactly that there is no nontrivial hyperlinear quotient by taking the image of a homomorphism.

In particular for **any finitely generated simple group**, an MF embedding implies hyperlinearity: otherwise simplicity forces total tracial collapse, which implies total operator-norm collapse. This is not a result on arbitrary groups with a proper nontrivial hyperlinear radical. Any homomorphism of an invisible finitely generated subgroup into an operator norm ultraproduct is trivial even if the ambient group has visible generators.
